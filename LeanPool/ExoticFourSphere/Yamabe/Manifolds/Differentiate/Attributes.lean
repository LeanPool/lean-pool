/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public meta import Lean.ScopedEnvExtension
public meta import Lean.Elab.Attributes

/-!
# Attributes for the `dy` derivative computation tactic

The attributes only store the names; errors about unsupported rule
shape are reported (as traces) when running the tactic.
-/

namespace ExoticFourSphere

public meta section

namespace Yamabe.Manifolds.Differentiate
open Lean

/-- Add a rule rewrite. -/
syntax (name := dy) &"dy" (ppSpace prio)? : attr

/-- Register a differentiation operator. The identifier is the name of the
function-to-differentiate argument. The optional number is the arity of that
function (default 1). -/
syntax (name := dyOp) &"dy_op" ppSpace ident (ppSpace num)? : attr

/-- Unfold this wrapper of a differentiation operator to recognize it.
The wrapper should be an exposed abbrev. -/
syntax (name := dyAbbrev) &"dy_abbrev" : attr

/-- Add a fallback rule rewrite for differentiating `fun x => g (f x)`.
The identifiers are the names of `f` and `g`, in that order.
Only one such rule per shape is recommended. -/
syntax (name := dyChain) &"dy_chain" ppSpace ident ppSpace ident (ppSpace prio)? : attr

/-- Add a fallback rule rewrite for differentiating `fun x => f x i`.
The identifiers are the names of `f` and `i`. -/
syntax (name := dyEval) &"dy_eval" ppSpace ident ppSpace ident (ppSpace prio)? : attr

/-- The three registration forms for a differentiation rule. -/
inductive Kind where
  | direct
  | chain (inner outer : Name)
  | eval (fn arg : Name)
  deriving Inhabited

/-- Attribute entries for a differentiation rule, operation, or wrapper. -/
inductive Spec where
  | rule (priority : Nat) (kind : Kind)
  | op (fn : Name) (arity : Nat)
  | wrapper
  deriving Inhabited

/-- Data for entry consisting of `name`, `spec`. -/
structure Entry where
  /-- Name of `Entry`, of type `Name`. -/
  name : Name
  /-- Spec of `Entry`, of type `Spec`. -/
  spec : Spec
  deriving Inhabited

/-- The scoped registry of differentiation rules and their registration forms. -/
initialize ext : SimpleScopedEnvExtension Entry (List Entry) ← registerSimpleScopedEnvExtension {
  initial := []
  addEntry es e := e :: es
  exportEntry? _ e :=
    if isPrivateName e.name then ⟨none, none, some e⟩
    else .uniform (some e)
}

private def attr (name : Name) (descr : String) (spec : Syntax → CoreM Spec) : AttributeImpl where
  name := name
  descr := descr
  applicationTime := .afterCompilation
  add decl stx kind := do
    ext.add ⟨decl, ← spec stx⟩ kind

initialize registerBuiltinAttribute (attr `dy "Derivative computation rule" fun stx => do
  return .rule (← getAttrParamOptPrio stx[1]) .direct)

initialize registerBuiltinAttribute (attr `dyOp "Differentiation operator" fun stx => do
  let `(attr| dy_op $f:ident $[$n:num]?) := stx | throwError "expected [dy_op f]"
  return .op f.getId (n.map TSyntax.getNat |>.getD 1))

initialize registerBuiltinAttribute (attr `dyAbbrev "Differentiation operator wrapper" fun _ =>
  pure .wrapper)

initialize registerBuiltinAttribute (attr `dyChain "Chain rule" fun stx => do
  return .rule (← getAttrParamOptPrio stx[3]) (.chain stx[1].getId stx[2].getId))

initialize registerBuiltinAttribute (attr `dyEval "Function evaluation differentiation rule"
  fun stx => do
  return .rule (← getAttrParamOptPrio stx[3]) (.eval stx[1].getId stx[2].getId))

end Yamabe.Manifolds.Differentiate

end

end ExoticFourSphere
