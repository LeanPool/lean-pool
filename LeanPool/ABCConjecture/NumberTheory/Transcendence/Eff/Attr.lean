/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Rules
public meta import Lean.ScopedEnvExtension

/-! # `[effect]`: rule database for eff -/

public meta section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

open Lean Meta

initialize
  registerTraceClass `Eff
  registerTraceClass `EffMatch

/-- The scoped environment extension storing the rules registered by the effect attribute. -/
initialize ruleExt : SimpleScopedEnvExtension Entry RuleTree ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := addRules
  }

/-- Read the effective proof-search rules in scope from the environment. -/
def getRules : MetaM RuleTree :=
  return ruleExt.getState (← getEnv)

private def compileDecl (name : Name) (localAttr : Bool) (priority : Nat) : MetaM Entry := do
  let info ← getAsyncConstInfo name
  let sig := info.sig.get
  let rules ← compileRules
    { origin := .attributeRule name localAttr, priority, levels := sig.levelParams }
    sig.type (mkConst name (sig.levelParams.map Level.param))
  if rules.isEmpty then
    throwError "no indexable eff conclusions"
  return rules

private def addEffect (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let localAttr := kind == .local
  if !localAttr && ((← getEnv).getModuleIdxFor? name).isSome then
    throwAttrDeclInImportedModule `effect name
  ensureAttrDeclIsPublic `effect name kind
  let prio ← Attribute.Builtin.getPrio stx
  let exporting := !localAttr || (← getEnv).isExporting
  let rules ← withExporting (isExporting := exporting) <|
    (compileDecl name localAttr prio).run'
  ruleExt.add rules kind

initialize
  registerBuiltinAttribute {
    name := `effect
    descr := "Rule for eff"
    applicationTime := .afterCompilation
    add := addEffect
  }

end OAI.NumberTheory.Transcendence.Effective.Tactic
