/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom.Engine

/-! # The `oom` order-of-magnitude tactic -/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats
namespace Oom

open Lean Meta

meta section

/-- Boolean options of the `oom` tactic, including the use of hypotheses, unfolding of local
definitions and logarithmic clauses. -/
structure Config where
  /-- Boolean option `hyps` of the `oom` tactic, governing the use of local hypotheses; defaults to
  `true`. -/
  hyps : Bool := true
  /-- Boolean option `active` of the `oom` tactic, off by default. -/
  active : Bool := false
  /-- Boolean option governing whether `oom` unfolds local definitions (zeta-delta); off by default.
  -/
  zetaDelta : Bool := false
  /-- Boolean option governing whether `oom` uses logarithmic clauses; defaults to `true`. -/
  log : Bool := true
  /-- Boolean option `val` of the `oom` tactic, enabled by default. -/
  val : Bool := true
  /-- Boolean option `model` of the `oom` tactic, disabled by default. -/
  model : Bool := false

/-- The message listing each variable of a failed search with its value in the countermodel, under
the heading `label`. -/
def Failure.report (f : Failure) (label : String) : MessageData :=
  m!"\n{label} countermodel for the linear relaxation" ++
    (Array.zip f.v f.tr).foldl
      (fun acc (v, a) => acc ++ m!"\n  {a.val} : {v.expr}") m!""

/-- Proves `x < y` if `strict`, and `x ≤ y` otherwise, by refuting the negation with the `oom`
search. -/
def inequality (cfg : Config) (hints : Hints) (strict : Bool) (x y : Expr) :
    MetaM Expr := do
  if !strict && x == y then return mkApp (mkConst ``Nat.le_refl) x
  let name := if strict then ``Nat.lt_of_not_ge else ``Nat.le_of_not_gt
  let type := mkApp2 (mkConst (if strict then ``Nat.le else ``Nat.lt)) y x
  withLocalDeclD `contra type fun contra => do
    let d ← driver hints
    let f : Fact := ⟨⟨y, x, if strict then .le else .lt⟩, contra⟩
    let mut failure : MessageData := ""
    for log in [true, false] do
      if (if log then cfg.log else cfg.val) then
        match ← search d #[f.tmpl log] with
        | .ok pf =>
          return mkApp3 (mkConst name) y x (← mkLambdaFVars #[contra] pf)
        | .error model =>
          if cfg.model then failure := failure ++ model.report (if log then "log" else "value")
    if !cfg.model then failure := "\nUse +model for the relaxation model(s)."
    throwError "oom failed for {x} {if strict then "<" else "≤"} {y}.{failure}"

/-- Returns the engine's proof that the expression `x` is `Binary`, throwing an error if it cannot
be recognized. -/
def binary (hints : Hints) (x : Expr) : MetaM Expr := do
  let some pf ← (← driver hints).binary? x | throwError "oom: could not recognize Binary {x}"
  return pf

/-- Proves a goal type by the `oom` procedure, using the extra hint terms and the options in `cfg`.
-/
def prove (cfg : Config) (extra : Array Expr) (type : Expr) : MetaM Expr :=
  withNewMCtxDepth do
    let h ← mkHints extra cfg.hyps cfg.active cfg.zetaDelta
    let type ← h.norm (← instantiateMVars type)
    let le := inequality cfg h false
    let lt := inequality cfg h true
    if let some (⟨x, y, rel⟩, _) := cmp? type then
      match rel with
      | .le => return ← le x y
      | .lt => return ← lt x y
      | .eq =>
        return mkApp4 (mkConst ``Nat.le_antisymm) x y (← le x y) (← le y x)
    if type.isAppOfArity ``Binary 1 then return ← binary h type.appArg!
    if type.isAppOfArity ``Dvd.dvd 4 && type.getAppArgs[0]!.isConstOf ``Nat then
      let x := type.getAppArgs[2]!
      let y := type.appArg!
      return mkApp6 (mkConst ``Binary.dvd) x y (← binary h x) (← binary h y)
        (← lt (mkNatLit 0) x) (← le x y)
    throwError "oom: expected nat inequality, equality, Binary or divisibility; got {type}"

/-- Elaborates the configuration options of the `oom` tactic into a `Config`. -/
declare_config_elab elabConfig Config

open Elab Tactic

-- We build proof terms at low level here and in Wire. Final typing checked
-- by the kernel; for metavariable context/occurs discipline use checkedAssign.
/-- Assigns the proof `pf` to the goal `g` after checking it, failing if `g` is already assigned. -/
def commitProof (g : MVarId) (pf : Expr) : MetaM Unit := do
  if ← g.isAssignedOrDelayedAssigned then throwError "unexpected assigned goal"
  unless ← g.checkedAssign pf do throwError "assignment failed"

/-- Elaborates the hint terms, rejecting any that still contain metavariables. -/
def elabHints (hints : Array Term) : TacticM (Array Expr) :=
  hints.mapM fun hint => withoutRecover do
    let e ← instantiateMVars (← elabTermForApply hint (mayPostpone := false))
    if e.hasMVar then throwErrorAt hint "expected fully elaborated hint (check universes)"
    return e

end
end Oom

open Lean Elab Tactic

/-- The `oom` order-of-magnitude tactic, taking configuration options and an optional list of hint
terms. -/
scoped syntax (name := oomTac) &"oom" optConfig (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| oom $cfg:optConfig $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let hints ← Oom.elabHints ((hs.map (·.getElems)).getD #[])
    Oom.commitProof g (← Oom.prove (← Oom.elabConfig cfg) hints (← g.getType))
    replaceMainGoal []

end OAI.NumberTheory.HeckeWeil.Flats
