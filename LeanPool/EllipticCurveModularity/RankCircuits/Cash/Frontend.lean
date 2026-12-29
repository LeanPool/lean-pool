/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.Cash.ParseLemmas
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Parse

/-! # Front end of the cash tactic -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Meta Elab Tactic

/-- Options for `cash`. -/
structure Config extends Search.Params where
  /-- Whether the parser performs zeta reduction of let bindings. -/
  zeta : Bool := true
  /-- The expansion limit passed to the parser's reduction settings. -/
  expand : Nat := 8
  /-- A Boolean option controlling whether the produced proof is checked. -/
  checkProof : Bool := false

/-- Elaborates the configuration of the `cash` tactic. -/
declare_config_elab elabConfig Config

/-- Build a parser context for the type `K` if `Field` and `LinearOrder` instances and ordering
compatibility can be synthesized. -/
def mkCtx? (r : Parse.Reduce) (K : Expr) : MetaM (Option Parse.Ctx) := do
  let some u ← Parse.level? K | return none
  let some field ← synthInstance? (mkApp (mkConst ``Field [u]) K) | return none
  let some order ← synthInstance? (mkApp (mkConst ``LinearOrder [u]) K) | return none
  let ctor := mkApp3 (mkConst ``Proof.Setup.mk [u]) K field order
  let ty ← whnf (← inferType ctor)
  let some h ← synthInstance? ty.bindingDomain! | return none
  return some { u, K, setup := mkApp ctor h, field, order, reduce := r }

/-- The type registered through a `Preferred` instance for `X`, if there is one. -/
def preferred? (X : Expr) : MetaM (Option Expr) := do
  let some u ← Parse.level? X | return none
  let some e ← synthInstance? (mkApp (mkConst ``Preferred [u]) X) | return none
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Preferred.mk 2 then return some e.appArg!
  return none

/-- Choose the ordered field in which to run the tactic, from an explicit override or the types in
the problem. -/
def select (r : Parse.Reduce) (over : Option Expr)
    (types : Array Expr) : MetaM Parse.Ctx := do
  if let some K := over then
    let some b ← mkCtx? r K | throwError "cash: couldn't synthesize ordered field for {K}"
    return b
  let mut rejected : ExprSet := {}
  for X in types do
    if !rejected.contains X then
      if let some K ← preferred? X then
        if let some b ← mkCtx? r K then return b
      if let some b ← mkCtx? r X then return b
      rejected := rejected.insert X
  let some b ← mkCtx? r (mkConst ``Rat)
    | throwError "cash: couldn't even use ℚ as fallback field"
  return b

initialize registerTraceClass `cash.model

/-- The string form of a rational, abbreviated to `[large]` when numerator or denominator exceeds
256 bits. -/
def ratStr (r : Rat) : String :=
  if r.num.natAbs.log2 > 256 || r.den.log2 > 256 then "[large]" else toString r

/-- Report a failed search, tracing the atom values of the last leaf's pseudo-model, and throw an
error. -/
def report (b : Parse.Ctx) (s : Parse.State) (e : Search.Failure) : MetaM Expr := do
  if ← isTracingEnabledFor `cash.model then
    trace[cash.model] "pseudo-model: individual atom values at last leaf (NOT multiplicative):"
    let lp := e.leaf.lp
    let y₀ := (LP.cell lp 0).y
    for i in [:s.atoms.size] do
      let y := (LP.cell lp (Key.atom i)).y/y₀
      trace[cash.model] "{s.atoms[i]!} = {ratStr y}"
  throwError "cash failed over {b.K}{if e.outOfSplits then " (out of splits)" else ""}. \
    See cash docs for advice or set trace.cash.model."

/-- Gather inequality from each local declaration, newest first. -/
def locals (r : Parse.Reduce) : MetaM (Array Parse.Claim) := do
  let mut out := #[]
  for e in (← getLocalHyps).reverse do
    let type ← instantiateMVars (← inferType e)
    out := (← Parse.gather r type e out).1
  return out

/-- Prove the proposition `goal` by negating it and searching for a polynomial certificate of
contradiction. -/
def proveMeta (goal : Expr) (cfg : Config := {}) (extras : Array Expr := #[])
    (useHyps : Bool := true) (toUnfold : NameSet := {})
    (field? : Option Expr := none) : MetaM Expr :=
  withNewMCtxDepth do
    let r : Parse.Reduce := { zeta := cfg.zeta, expand := cfg.expand, unfold := toUnfold }
    unless ← isProp goal do throwError "cash: expected proposition"
    let neg := mkApp (mkConst ``Not) goal
    let x := Expr.fvar (← mkFreshFVarId)
    let mut cs := (← Parse.gather r neg x).1
    let mut hints := #[]
    for e in extras do
      let type ← instantiateMVars (← inferType e)
      if ← isProp type then
        cs := (← Parse.gather r type e cs).1
      else
        hints := hints.push e
    let ambient ← if useHyps then locals r else pure #[]
    let b ← select r field? <| cs.map Parse.Claim.type ++ (← hints.mapM inferType) ++ ambient.map
        Parse.Claim.type
    cs := cs ++ ambient
    let collect : Parse.M Unit := do
      discard <| Parse.addAll cs
      for h in hints do Parse.hint h
      Parse.flush
    let (_, s) ← (collect b).run {}
    trace[cash] "field {b.K}, {s.atoms.size} atoms, {s.facts.size} facts, {s.clauses.size} clauses"
    match ← Search.search s.toProblem cfg.toParams with
    | .error e => report b s e
    | .ok cert =>
      let pf ← match Build.finish ⟨b.toBase, s.atoms⟩ cert.pf with
        | .ok pf => pure pf
        | .error error => throwError "cash: {error}"
      let pf := Lean.ShareCommon.shareCommon pf
      let pf := mkApp2 (mkConst ``Classical.byContradiction) goal
        (mkLambda `h .default neg (pf.abstract #[x]))
      if cfg.checkProof then Meta.check pf
      unless ← processPostponed false do throwError "cash: unresolved universe constraints"
      let pf ← instantiateMVars pf
      if ← hasAssignableMVar pf then throwError "cash: unresolved metavariables"
      return pf

/-- The set of names of the constants and local variables listed for unfolding. -/
def resolveUnfold (ids : Array Ident) : TermElabM NameSet := do
  let mut s := {}
  for i in ids do
    let n ← match ← Term.resolveId? i (withInfo := true) with
      | some (.const c _) => pure c
      | some (.fvar f) => pure f.name
      | _ => throwError "cash: unknown unfold name"
    s := s.insert n
  return s

open Lean.Parser.Tactic

/-- `cash` proves equalities and order relations in ordered fields: it normalizes the hypotheses and
the goal and combines them by certified linear and polynomial arithmetic. `cash [h, …]` adds facts,
`cash only` ignores the context, and `cash unfold [f, …]` unfolds definitions first. -/
syntax (name := tacticCash) &"cash" optConfig (&" only")?
  (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")?
  (colGt &" over " term:max)? : tactic

elab_rules : tactic
 | `(tactic| cash $c:optConfig $[only%$o]? $[[$ts,*]]?
             $[unfold [$ds,*]]? $[over $k]?) =>
    closeMainGoalUsing ``tacticCash fun goal _ => do
      let cfg ← elabConfig c
      let extras ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
      let field? ← k.mapM fun t => Term.withSynthesize (Term.elabType t)
      let un ← resolveUnfold (ds.map (·.getElems) |>.getD #[])
      proveMeta (← instantiateMVars goal) cfg (← extras.mapM instantiateMVars) o.isNone
        un (← field?.mapM instantiateMVars)

end OAI.NumberTheory.RankCircuits.Cash
