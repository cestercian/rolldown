//! Drop a `keepNames` `__name` helper that the finalizer will not call.
//!
//! Linking records `RuntimeHelper::Name` for every statement flagged `KeepNamesType`, before
//! deconflict knows whether a binding is renamed. The finalizer emits `__name` only when the
//! printed name differs from the source name, except anonymous default exports, which always
//! call `__name(..., "default")`. See internal-docs/linking/reference-needed-symbols/implementation.md
//! and internal-docs/code-splitting/implementation.md ("Unused `__name` helper").

use oxc::ast::ast::{ClassElement, ExportDefaultDeclarationKind, Expression, Statement};
use rolldown_common::{
  Chunk, ChunkIdx, ModuleIdx, PostChunkOptimizationOperation, RuntimeHelper, StmtInfoIdx, SymbolRef,
};
use rolldown_utils::IndexBitSet;
use rustc_hash::FxHashSet;

use crate::{chunk_graph::ChunkGraph, type_alias::IndexEcmaAst};

use super::{GenerateStage, order_wrap_state::OrderWrapState};

impl GenerateStage<'_> {
  /// Remove `__name` from chunks that will not call it. When no chunk calls it and nothing else
  /// needs the runtime module, un-include that module and drop imports of its chunk.
  ///
  /// Runs after `deconflict_chunk_symbols` and before `finalize_modules`. Cross-chunk links are
  /// already committed, so this edits them in place. `used_symbol_refs` is sealed.
  pub fn drop_unused_keep_names_runtime(
    &mut self,
    chunk_graph: &mut ChunkGraph,
    ast_table: &IndexEcmaAst,
    order_state: &OrderWrapState,
  ) {
    if !self.options.keep_names
      || self.options.treeshake.is_none()
      || self.inline_state.has_records()
    {
      return;
    }
    // Order wrapping does not ask for `__name` today. If it ever does, that demand is not a
    // renamed binding, so this pass cannot see it.
    if order_state.required_runtime_helpers().contains(RuntimeHelper::Name) {
      return;
    }

    let runtime_idx = self.link_output.runtime.id();
    if !self.link_output.metas[runtime_idx].is_included {
      return;
    }
    let Some(runtime_module) = self.link_output.module_table[runtime_idx].as_normal() else {
      return;
    };
    // A side-effectful runtime (dev/HMR mode, or a plugin transformed it) must load even when
    // no helper is called. See `has_side_effectful_runtime_dep`.
    if runtime_module.side_effects.has_side_effects() {
      return;
    }

    let name_symbol = self
      .link_output
      .symbol_db
      .canonical_ref_for(self.link_output.runtime.resolve_symbol("__name"));

    let chunk_needs_helper = chunk_graph
      .chunk_table
      .iter_enumerated()
      .filter(|(chunk_idx, _)| chunk_graph.chunk_is_live(*chunk_idx))
      .map(|(chunk_idx, chunk)| {
        (chunk_idx, self.chunk_needs_keep_names_helper(chunk, ast_table, runtime_idx))
      })
      .collect::<Vec<_>>();
    let any_chunk_needs_helper = chunk_needs_helper.iter().any(|(_, needs)| *needs);

    for (chunk_idx, needs) in &chunk_needs_helper {
      if *needs {
        continue;
      }
      self.strip_unused_name_helper(chunk_graph, *chunk_idx, name_symbol);
    }

    if any_chunk_needs_helper {
      return;
    }

    for meta in &mut self.link_output.metas {
      meta.depended_runtime_helper.remove(RuntimeHelper::Name);
    }

    // Order wrapping can still need the runtime for other helpers. So can any helper flag this
    // pass did not clear. Either way the module stays, and the unused `__name` binding goes.
    if !order_state.required_runtime_helpers().is_empty()
      || self.runtime_helpers_still_demanded(runtime_idx)
    {
      self.hide_unused_name_binding(chunk_graph, runtime_idx, name_symbol);
      return;
    }

    self.uninclude_name_only_runtime(chunk_graph, runtime_idx, name_symbol);
  }

  /// `true` when this chunk will emit a `__name` call.
  ///
  /// A renamed symbol owned by a module that already carries `Name` keeps the helper. That covers
  /// nested functions and arrows, not only top-level declarations. With no such rename, only an
  /// included anonymous default export forces the call. The runtime module's own helper arrows
  /// count only when one of them was renamed.
  fn chunk_needs_keep_names_helper(
    &self,
    chunk: &Chunk,
    ast_table: &IndexEcmaAst,
    runtime_idx: ModuleIdx,
  ) -> bool {
    if !chunk.depended_runtime_helper.contains(RuntimeHelper::Name) {
      return false;
    }
    let metas = &self.link_output.metas;
    let name_modules = chunk
      .modules
      .iter()
      .copied()
      .filter(|module_idx| metas[*module_idx].depended_runtime_helper.contains(RuntimeHelper::Name))
      .collect::<FxHashSet<_>>();
    if name_modules.is_empty() {
      return false;
    }

    let symbol_db = &self.link_output.symbol_db;
    let renamed = chunk.canonical_names.iter().any(|(symbol_ref, canonical_name)| {
      name_modules.contains(&symbol_ref.owner)
        && symbol_ref.name(symbol_db) != canonical_name.as_str()
    });
    if renamed {
      return true;
    }

    name_modules.iter().any(|module_idx| {
      *module_idx != runtime_idx && self.module_forces_name_helper(*module_idx, ast_table)
    })
  }

  /// Anonymous `export default` of a function, arrow, or class always emits `__name`.
  /// A missing AST keeps the helper. Mirrors `keep_name_for_class` / the export-default finalizer,
  /// including the static `name` member that suppresses the call.
  fn module_forces_name_helper(&self, module_idx: ModuleIdx, ast_table: &IndexEcmaAst) -> bool {
    let Some(ast) = &ast_table[module_idx] else {
      return true;
    };
    let included = &self.link_output.metas[module_idx].stmt_info_included;
    ast.program().body.iter().enumerate().any(|(idx, stmt)| {
      let Ok(raw) = u32::try_from(idx) else {
        return true;
      };
      // `0` is the namespace statement. Body statement `idx` is `idx + 1`. See `visit_program`.
      let stmt_idx = StmtInfoIdx::from_raw_unchecked(raw + 1);
      included.has_bit(stmt_idx) && statement_forces_name_helper(stmt)
    })
  }

  fn strip_unused_name_helper(
    &mut self,
    chunk_graph: &mut ChunkGraph,
    chunk_idx: ChunkIdx,
    name_symbol: SymbolRef,
  ) {
    let chunk = &mut chunk_graph.chunk_table[chunk_idx];
    chunk.depended_runtime_helper.remove(RuntimeHelper::Name);
    let module_idxs = chunk.modules.clone();
    strip_name_import(chunk, name_symbol, &self.link_output.symbol_db);
    for module_idx in module_idxs {
      self.link_output.metas[module_idx].depended_runtime_helper.remove(RuntimeHelper::Name);
    }
  }

  /// The runtime module stays for some other helper. Drop the `__name` binding and its export so
  /// the runtime chunk does not export a function nobody imports.
  fn hide_unused_name_binding(
    &mut self,
    chunk_graph: &mut ChunkGraph,
    runtime_idx: ModuleIdx,
    name_symbol: SymbolRef,
  ) {
    let resolved = self.link_output.runtime.resolve_symbol("__name");
    let stmt_idxs = name_helper_stmt_idxs(
      &self.link_output.stmt_infos[runtime_idx],
      resolved,
      name_symbol,
      &self.link_output.symbol_db,
    );
    for stmt_idx in stmt_idxs {
      self.link_output.metas[runtime_idx].stmt_info_included.clear_bit(stmt_idx);
    }
    if let Some(chunk_idx) = chunk_graph.module_to_chunk[runtime_idx] {
      forget_name_export(
        &mut chunk_graph.chunk_table[chunk_idx],
        name_symbol,
        &self.link_output.symbol_db,
      );
    }
  }

  /// Un-include the runtime module and, when its chunk becomes empty, tombstone that chunk and
  /// delete every import of it. Same shape as `sweep_unused_runtime_module`, without
  /// `used_symbol_refs_builder.remove_owned_by` (the builder is already sealed).
  fn uninclude_name_only_runtime(
    &mut self,
    chunk_graph: &mut ChunkGraph,
    runtime_idx: ModuleIdx,
    name_symbol: SymbolRef,
  ) {
    let runtime_stmt_count = self.link_output.stmt_infos[runtime_idx].len();
    let runtime_meta = &mut self.link_output.metas[runtime_idx];
    runtime_meta.is_included = false;
    runtime_meta.stmt_info_included = IndexBitSet::new(runtime_stmt_count);
    runtime_meta.depended_runtime_helper = RuntimeHelper::default();

    let Some(chunk_idx) = chunk_graph.module_to_chunk[runtime_idx] else {
      return;
    };
    chunk_graph.module_to_chunk[runtime_idx] = None;
    let chunk_is_empty = {
      let chunk = &mut chunk_graph.chunk_table[chunk_idx];
      chunk.modules.retain(|module_idx| *module_idx != runtime_idx);
      forget_name_export(chunk, name_symbol, &self.link_output.symbol_db);
      chunk.modules.is_empty()
    };
    if chunk_is_empty && !chunk_graph.post_chunk_optimization_operations.contains_key(&chunk_idx) {
      chunk_graph
        .post_chunk_optimization_operations
        .insert(chunk_idx, PostChunkOptimizationOperation::Removed);
    }
    if !chunk_is_empty {
      return;
    }
    for (other_idx, other) in chunk_graph.chunk_table.iter_mut_enumerated() {
      if other_idx == chunk_idx {
        continue;
      }
      drop_chunk_import(other, chunk_idx);
    }
  }
}

fn name_helper_stmt_idxs(
  stmt_infos: &rolldown_common::StmtInfos,
  resolved: SymbolRef,
  name_symbol: SymbolRef,
  symbol_db: &rolldown_common::SymbolRefDb,
) -> Vec<StmtInfoIdx> {
  let mut stmt_idxs = Vec::new();
  for symbol in [resolved, name_symbol] {
    for stmt_idx in stmt_infos.declared_stmts_by_symbol(&symbol) {
      let only_this_helper = stmt_infos[*stmt_idx].declared_symbols.iter().all(|declared| {
        !declared.is_normal()
          || declared.inner() == resolved
          || symbol_db.canonical_ref_for(declared.inner()) == name_symbol
      });
      if only_this_helper {
        stmt_idxs.push(*stmt_idx);
      }
    }
  }
  stmt_idxs.sort_unstable();
  stmt_idxs.dedup();
  stmt_idxs
}

fn statement_forces_name_helper(stmt: &Statement<'_>) -> bool {
  let Statement::ExportDefaultDeclaration(decl) = stmt else {
    return false;
  };
  match &decl.declaration {
    ExportDefaultDeclarationKind::FunctionDeclaration(func) => func.id.is_none(),
    ExportDefaultDeclarationKind::ClassDeclaration(class) => {
      class.id.is_none() && !class_body_has_static_name(&class.body)
    }
    declaration => declaration.as_expression().is_some_and(expression_forces_name_helper),
  }
}

fn expression_forces_name_helper(expr: &Expression<'_>) -> bool {
  match expr.without_parentheses() {
    Expression::FunctionExpression(func) => func.id.is_none(),
    Expression::ArrowFunctionExpression(_) => true,
    Expression::ClassExpression(class) => {
      class.id.is_none() && !class_body_has_static_name(&class.body)
    }
    _ => false,
  }
}

/// Same predicate as `ModuleFinalizer::class_body_has_static_name`.
fn class_body_has_static_name(body: &oxc::ast::ast::ClassBody<'_>) -> bool {
  body.body.iter().any(|element| match element {
    ClassElement::MethodDefinition(method) => {
      method.r#static && method.key.static_name().is_some_and(|name| name == "name")
    }
    ClassElement::PropertyDefinition(prop) => {
      prop.r#static && prop.key.static_name().is_some_and(|name| name == "name")
    }
    ClassElement::AccessorProperty(accessor) => {
      accessor.r#static && accessor.key.static_name().is_some_and(|name| name == "name")
    }
    _ => false,
  })
}

/// Drop `__name` specifiers. An import that existed only for that specifier is removed, including
/// its `static_imports` entry. A bare import that was already empty is left alone here; tombstoning
/// the runtime chunk removes those separately.
fn strip_name_import(
  chunk: &mut Chunk,
  name_symbol: SymbolRef,
  symbol_db: &rolldown_common::SymbolRefDb,
) {
  let emptied = chunk
    .imports_from_other_chunks
    .iter_mut()
    .filter_map(|(importee, items)| {
      let before = items.len();
      items.retain(|item| symbol_db.canonical_ref_for(item.import_ref) != name_symbol);
      (before > 0 && items.is_empty()).then_some(*importee)
    })
    .collect::<Vec<_>>();
  for importee in emptied {
    drop_chunk_import(chunk, importee);
  }
}

fn forget_name_export(
  chunk: &mut Chunk,
  name_symbol: SymbolRef,
  symbol_db: &rolldown_common::SymbolRefDb,
) {
  chunk
    .exports_to_other_chunks
    .retain(|symbol, _| symbol_db.canonical_ref_for(*symbol) != name_symbol);
}

fn drop_chunk_import(chunk: &mut Chunk, importee: ChunkIdx) {
  chunk.imports_from_other_chunks.shift_remove(&importee);
  chunk.require_binding_names_for_other_chunks.remove(&importee);
  chunk.static_imports.retain(
    |import| !matches!(import, rolldown_common::StaticImport::Chunk(idx) if *idx == importee),
  );
  chunk.cross_chunk_imports.retain(|idx| *idx != importee);
}
