/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.MCash.Triangle
public meta import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.MCash.Solve

/-! # The `mcash` tactic front end -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
open Lean Meta Proof Parse

/-- Settings of the `mcash` tactic extended with `zeta`, `expand` and `checkProof` options. -/
structure Config extends Settings where
  /-- The `zeta` option of the `mcash` tactic, enabled by default. -/
  zeta : Bool := true
  /-- The natural number `expand` option of the `mcash` tactic, defaulting to `8`. -/
  expand : Nat := 8
  /-- The `checkProof` option of the `mcash` tactic, disabled by default. -/
  checkProof : Bool := false

/-- Elaborates the configuration options of the `mcash` tactic into a `Config`. -/
declare_config_elab elabConfig Config
/-- Proves a proposition goal in `MetaM` by negating it and searching for a refutation. -/
def proveMeta (goal : Expr) (cfg : Config := {}) (extras : Array Expr := #[])
    (useHyps : Bool := true) (toUnfold : NameSet := {})
    (field? : Option Expr := none) : MetaM Expr :=
  withNewMCtxDepth do
    let r : Reduce := { zeta := cfg.zeta, expand := cfg.expand, «unfold» := toUnfold }
    unless ← isProp goal do throwError "mcash: expected proposition"
    let neg := mkApp (mkConst ``Not) goal
    let x := Expr.fvar (← mkFreshFVarId)
    let mut cs ← Input.take r neg x
    let mut hints := #[]
    for e in extras do
      let type ← instantiateMVars (← inferType e)
      if ← isProp type then
        cs ← Input.take r type e cs
      else
        hints := hints.push e
    if useHyps then
      for e in (← getLocalHyps).reverse do
        let type ← instantiateMVars (← inferType e)
        cs ← Input.take r type e cs
    let (b,t) ← select r field? <| cs.foldl (fun es c => c.1.types es) #[] ++
        (← hints.mapM inferType)
    let collect : M Input := do
      let wide ← Input.add cs
      for h in hints do hint h
      complete t wide
    let (s, state) ← (collect b).run {}
    let w : World := ⟨b.toBase, state.atoms⟩
    trace[lcash] "field {b.K}, {w.atoms.size} atoms, {s.facts.size} facts, {s.clauses.size} clauses"
    match ← run t w state s cfg.toSettings with
    | .error e => report w e
    | .ok pf =>
      let pf := Lean.ShareCommon.shareCommon pf
      let pf := mkApp2 (mkConst ``Classical.byContradiction) goal
        (mkLambda `h .default neg (pf.abstract #[x]))
      if cfg.checkProof then Meta.check pf
      unless ← processPostponed false do throwError "mcash: unresolved universe constraints"
      let pf ← instantiateMVars pf
      if ← hasAssignableMVar pf then throwError "mcash: unresolved metavariables"
      return pf

open Elab Tactic
open Lean.Parser.Tactic

/-- Magnitude profile of lcash; syntax as there. -/
syntax (name := tacticMCash) &"mcash" optConfig (&" only")?
  (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")?
  (colGt &" over " term:max)? : tactic

elab_rules : tactic
| `(tactic| mcash $c:optConfig $[only%$o]? $[[$ts,*]]?
             $[unfold [$ds,*]]? $[over $k]?) =>
    closeMainGoalUsing ``tacticMCash fun goal _ => do
      let cfg ← elabConfig c
      let extras ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
      let field? ← k.mapM fun t => Term.withSynthesize (Term.elabType t)
      let un ← resolveUnfold (ds.map (·.getElems) |>.getD #[])
      proveMeta (← instantiateMVars goal) cfg (← extras.mapM instantiateMVars) o.isNone
        un (← field?.mapM instantiateMVars)

end OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
