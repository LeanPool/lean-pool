/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
import Lean

/-! # Validate project exercises against their checked submissions -/

open Lean Elab Core Meta

private structure PairSource where
  input : Parser.InputContext
  text : String
  imported : Environment
  state : Frontend.State

private def requireSilent (messages : MessageLog) : IO Unit := do
  unless messages.toList.isEmpty do
    let rendered ← messages.toList.mapM fun message => message.toString
    throw (IO.userError (String.join rendered))

private def readPairSource (project variant : String) (reuse : Option Environment := none) :
    IO PairSource := do
  let path := s!"LeanPool/{project}/{variant}.lean"
  let moduleName := s!"LeanPool.{project}.{variant}".toName
  let text ← IO.FS.readFile path
  let input := Parser.mkInputContext text path
  let (header, parser, messages) ← Parser.parseHeader input
  let opts := ({} : Options).setBool `Elab.async false |>.setBool `relaxedAutoImplicit false
    |>.set `maxSynthPendingDepth (3 : Nat)
  let (env, messages) ← match reuse with
    | some env => pure (env.setMainModule moduleName, messages)
    | none => processHeader ⟨header⟩ opts messages input (mainModule := moduleName)
  requireSilent messages
  let state ← Lean.Elab.IO.processCommands input parser (Command.mkState env messages opts)
  requireSilent state.commandState.messages
  return ⟨input, text, env, state⟩

private structure Exercise where
  name : Name
  proof : Syntax

private def exercise (command : Syntax) : Option Exercise := do
  guard (command.isOfKind ``Parser.Command.declaration)
  let declaration := command[1]
  guard (declaration.isOfKind ``Parser.Command.theorem)
  let signature := declaration[2]
  guard (signature[0].getArgs.isEmpty && signature[1].isOfKind ``Parser.Term.typeSpec)
  let value := declaration[3]
  guard (value.isOfKind ``Parser.Command.declValSimple)
  return ⟨declaration[1][0].getId, value[1]⟩

private def exercises (source : PairSource) : IO (Array Exercise) := do
  let mut results := #[]
  for command in source.state.commands do
    if let some entry := exercise command then
      results := results.push entry
    else
      let localInstance := command.isOfKind ``Parser.Command.attribute &&
        (command.getSubstring?.map (·.toString.startsWith "attribute [local instance")).getD false
      unless localInstance || [``Parser.Command.moduleDoc, ``Parser.Command.open,
          ``Parser.Command.eoi, `commandChallenge_pair].contains command.getKind do
        throw (IO.userError s!"unexpected command {command.getKind} in {source.input.fileName}")
  if results.isEmpty then
    throw (IO.userError s!"no exercises in {source.input.fileName}")
  return results

private def reconstructChallenge (source : PairSource) (entries : Array Exercise) : IO String := do
  let mut parts := #[]
  let mut cursor : String.Pos.Raw := 0
  for entry in entries do
    unless entry.proof.isIdent do
      throw (IO.userError s!"{entry.name}: the entire proof must be a single identifier")
    let some range := entry.proof.getRange? (canonicalOnly := true)
      | throw (IO.userError s!"{entry.name}: missing original proof range")
    parts := parts.push (source.input.extract cursor range.start) |>.push "sorry"
    cursor := range.stop
  parts := parts.push (source.input.extract cursor source.text.rawEndPos)
  return String.join parts.toList

private partial def proofHead (proof : Expr) : Option Name :=
  match proof.consumeMData with
  | .lam _ _ body _ => proofHead body
  | body => body.getAppFn.constName?

/-- Check the whole type without allowing a universe specialization. -/
private def sameType (env : Environment) (actual expected : ConstantInfo) : IO Bool := do
  if actual.levelParams.length != expected.levelParams.length then
    return false
  let (equivalent, _) ← CoreM.toIO (ctx := { fileName := "", fileMap := default })
      (s := { env }) do
    (do
      let positional := actual.levelParams.map Level.param
      let positionalType := expected.type.instantiateLevelParams expected.levelParams positional
      if ← isDefEq actual.type positionalType then return true
      let levels ← expected.levelParams.mapM fun _ => mkFreshLevelMVar
      let type := expected.type.instantiateLevelParams expected.levelParams levels
      unless ← isDefEq actual.type type do return false
      let levels ← levels.mapM instantiateLevelMVars
      return levels.eraseDups.length == levels.length && levels.all fun
        | .param name => actual.levelParams.contains name
        | _ => false).run'
  return equivalent

private def checkHoles (challenge : PairSource) (targets : Array Name)
    (checked : NameMap ConstantInfo) : IO Unit := do
  let env := challenge.state.commandState.env
  for (entry, target) in (← exercises challenge).zip targets do
    let name := env.mainModule ++ entry.name
    let some (.thmInfo info) := env.find? name
      | throw (IO.userError s!"{name}: missing elaborated theorem")
    unless entry.proof.isOfKind ``Parser.Term.sorry && proofHead info.value == some ``sorryAx &&
        !info.type.hasSorry do
      throw (IO.userError s!"{name}: expected one proof hole and a complete statement")
    -- Elaborating a statement can generate auxiliary declarations in its own module.
    let some original := checked.find? target
      | throw (IO.userError s!"{name}: missing original theorem")
    unless ← sameType env (.thmInfo info) original do
      throw (IO.userError s!"{name}: statement must have the full type of {target}")

/-- Read the original declaration kinds. The public environment represents
imported theorems as axioms, and we need private data only for the named modules. -/
private def cardConstants (env : Environment) (names : List Name) :
    IO (NameMap ConstantInfo) := do
  let mut modules : NameMap NameSet := {}
  for name in names do
    let some index := env.getModuleIdxFor? name
      | throw (IO.userError s!"unresolved card declaration {name}")
    let owner := env.header.moduleNames[index.toNat]!
    modules := modules.insert owner ((modules.find? owner).getD {} |>.insert name)
  let mut checked : NameMap ConstantInfo := {}
  for (owner, wanted) in modules.toList do
    let path ← findOLean owner
    let (publicData, _) ← readModuleData path
    let parts ← if publicData.isModule then
      (·.map Prod.fst) <$> readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
        OLeanLevel.private.adjustFileName path]
    else pure #[publicData]
    for data in parts do
      for info in data.constants do
        if wanted.contains info.name then
          checked := checked.insert info.name info
  return checked

private def checkReferences (source : PairSource) (entries : Array Exercise)
    (project : Name) (checked : NameMap ConstantInfo) : IO (Array Name) := do
  let env := source.state.commandState.env
  entries.mapM fun entry => do
    let name := env.mainModule ++ entry.name
    let some (.thmInfo info) := env.find? name
      | throw (IO.userError s!"{name}: missing elaborated theorem")
    let some target := proofHead info.value
      | throw (IO.userError s!"{name}: the identifier must resolve to a theorem")
    let some (original@(.thmInfo _)) := checked.find? target
      | throw (IO.userError s!"{name}: {target} is not an existing card theorem")
    let some index := env.getModuleIdxFor? target
      | throw (IO.userError s!"{name}: the proof must be defined in another module")
    let moduleName := env.header.moduleNames[index.toNat]!
    unless project.isPrefixOf moduleName && moduleName != env.mainModule &&
        moduleName != project ++ `Challenge &&
        !info.type.hasSorry && !info.value.hasSorry do
      throw (IO.userError s!"{name}: {target} must be a checked theorem of {project}")
    unless ← sameType env (.thmInfo info) original do
      throw (IO.userError s!"{name}: statement must have the full type of {target}")
    return target

unsafe def main (args : List String) : IO Unit := do
  let project :: declarations := args | throw (IO.userError "expected a project name and card results")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let submission ← readPairSource project "Submission"
  let entries ← exercises submission
  let challengeText ← IO.FS.readFile s!"LeanPool/{project}/Challenge.lean"
  unless (← reconstructChallenge submission entries) == challengeText do
    throw (IO.userError "Challenge and Submission must differ only at their proof terms")
  -- The exact source comparison has already established identical import headers.
  let challenge ← readPairSource project "Challenge" (some submission.imported)
  let projectName := s!"LeanPool.{project}".toName
  let declarations := declarations.map String.toName
  let env ← if declarations.all (submission.imported.getModuleIdxFor? · |>.isSome) then
    pure submission.imported
  else importModules #[{module := projectName ++ `Imports}] {} (level := .exported)
  let checked ← cardConstants env declarations
  let targets ← checkReferences submission entries projectName checked
  checkHoles challenge targets checked
  let expected := declarations.filter fun name =>
    match checked.find? name with
    | some (.thmInfo _) => true
    | _ => false
  unless targets.toList.mergeSort Name.quickLt == expected.mergeSort Name.quickLt do
    throw (IO.userError s!"expected proofs for the card theorems {expected}, found {targets.toList}")
