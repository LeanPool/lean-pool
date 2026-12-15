/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
import Lean

/-! # Extract explicit types for the challenge migration

Pass a built project aggregate or a comma-delimited list of defining modules,
followed by the fully qualified card declarations. The output records the defining
module and the public import frontier of each type.
-/

open Lean Core Meta

private def origin (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index.toNat]?

private partial def publicImports (data : NameMap ModuleData)
    (pending : List Name) (seen : NameSet := {}) : NameSet :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then
      publicImports data rest seen
    else
      let next := (data.find? name).toList.flatMap fun entry =>
        entry.imports.toList.filterMap fun dep =>
          if dep.isExported && !dep.isMeta then some dep.module else none
      publicImports data (next ++ rest) (seen.insert name)

/-- Keep the defining module and the dependencies needed by an exported type.
A public import that is already in the public closure of another is redundant. -/
private def importFrontier (env : Environment) (source : Name) (type : Expr) : Array Name := Id.run do
  let data := (env.header.moduleNames.zip env.header.moduleData).foldl
    (fun map (name, entry) => map.insert name entry) ({} : NameMap ModuleData)
  let required := (type.getUsedConstants.filterMap (origin env)).push source
  let prelude := publicImports data [`Init]
  let required := required.foldl (fun names name =>
    if prelude.contains name then names else names.insert name) ({} : NameSet)
  let mut redundant : NameSet := {}
  for name in required.toArray do
    for imported in (publicImports data [name]).toArray do
      if imported != name && required.contains imported then
        redundant := redundant.insert imported
  return (required.toArray.filter (!redundant.contains ·)).qsort Name.quickLt

private def render (expr : Expr) (useNotation useUniverses useExplicit analyze : Bool) :
    MetaM String := do
  let format ← withOptions (fun opts =>
    opts.setBool `pp.fullNames true
      |>.setBool `pp.notation useNotation
      |>.setBool `pp.analyze analyze
      |>.setBool `pp.analyze.checkInstances analyze
      |>.setBool `pp.coercions.types analyze
      |>.setBool `pp.funBinderTypes analyze
      |>.setBool `pp.fieldNotation useNotation
      |>.setBool `pp.universes useUniverses
      |>.setBool `pp.explicit useExplicit
      |>.setBool `pp.deepTerms true
      |>.setBool `pp.proofs true
      |>.setBool `pp.unicode.fun true)
    (ppExpr expr)
  return format.pretty 88

private def describe (env : Environment) (name : Name) : MetaM Json := do
  let absent := Json.mkObj [("name", toJson name.toString), ("kind", toJson "missing")]
  let some info := env.find? name | return absent
  let some source := origin env name | return absent
  let metadata := [("name", toJson name.toString), ("module", toJson source.toString)]
  if !(match info with | .thmInfo _ => true | _ => false) then
    return Json.mkObj (metadata ++ [("kind", toJson "construction")])
  let type := info.type
  return Json.mkObj (metadata ++ [
    ("kind", toJson "theorem"),
    ("renderingVersion", toJson (2 : Nat)),
    ("imports", toJson ((importFrontier env source type).map Name.toString)),
    ("universes", toJson (info.levelParams.map Name.toString)),
    ("statement", toJson (← render type true false false true)),
    ("withUniverses", toJson (← render type true true false true)),
    ("withoutNotation", toJson (← render type false false false true)),
    ("explicit", toJson (← render type false true true false))])

unsafe def main (args : List String) : IO Unit := do
  let aggregate :: names := args | throw (IO.userError "expected a project aggregate and names")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := (aggregate.splitOn ",").toArray.map fun name => ({module := name.toName} : Import)
  let environment ← importModules imports {} (loadExts := true)
    (level := .private)
  let (records, _) ← CoreM.toIO (ctx := {fileName := "", fileMap := default}) (s := {env := environment}) do
    (names.toArray.mapM fun name => describe environment name.toName).run'
  IO.println (toJson records).compress
