/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Match

/-! # Scopes of local hypotheses for the rich tactic -/

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

/-- A stored hypothesis term, flagged as extra or explicit and as lacking leading binders. -/
structure Hyp where
  /-- The stored hypothesis term. -/
  term : Expr
  /-- Explicit term, not necessarily local fvar -/
  extra : Bool
  /-- Without leading forall binders? -/
  bare : Bool
  deriving Inhabited

/-- Rules for this local context (+ extra term hints). Different sets
of rules for matching family predicates (also with some eta flexibility)
and discharging side conditions. -/
structure Scope where
  /-- The local context of the scope. -/
  lctx : LocalContext
  /-- The local instances of the scope. -/
  insts : LocalInstances
  /-- The table of local hypotheses usable as family rules. -/
  family : Rules Hyp := {}
  /-- The table of local hypotheses stored as compact rules. -/
  compact : Rules Hyp := {}
  /-- The table of local hypotheses used to discharge side conditions. -/
  side : Rules Hyp := {}
  /-- The collected hypothesis expressions, each with an optional name. -/
  hyps : Array (Expr × Option Name) := #[]
  deriving Inhabited

/-- Parses the type of the hypothesis `h` and records it in the scope's indexes. -/
def Scope.add (db : Database) (s : Scope) (h : Expr) (extra := false) : MetaM Scope := do
  let c? ← parse? db (← instantiateMVars (← inferType h))
  let s := { s with hyps := s.hyps.push (h,c?.bind fun c =>
      if c.family && c.num == 0 then some c.pat.pred else none) }
  let some c := c? | return s
  let a : Hyp := ⟨h,extra,c.num == 0⟩
  if c.family then
    if c.pat.point == .any && c.num != 0 && !extra then return s
    let s := { s with family := s.family.add c.pat 0 a }
    if c.pat.point == .lambda then
      -- Also index on the compacted point, when present.
      let x := c.type.appArg!
      let b ← betaHead (mkApp (x.liftLooseBVars 0 1) (.bvar 0))
      if let some t ← compact? b then
        let p := familyPattern c.pat.pred t
        if p.point == .any && c.num != 0 && !extra then return s
        return { s with compact := s.compact.add p 0 a }
    return s
  return { s with side := s.side.add c.pat 0 a }

/-- The initial scope built from the local context and the extra proofs. -/
def Scope.root (db : Database) (extras : Array Expr) : MetaM Scope := do
  let mut s : Scope := { lctx := ← getLCtx, insts := ← getLocalInstances }
  for d in s.lctx do
    unless d.isImplementationDetail do s ← s.add db d.toExpr
  for h in extras do s ← s.add db h true
  return s

/-- The child scope obtained by adding the variable `x` in the current local context. -/
def Scope.push (db : Database) (s : Scope) (x : Expr) : MetaM Scope := do
  let child := { s with lctx := ← getLCtx, insts := ← getLocalInstances }
  child.add db x

/-- Extract a legality fact via `rich_legal`. -/
def asLegal? (db : Database) (pred : Name) (h : Expr) : MetaM (Option Expr) := do
  let some n := db.legal.find? pred | return none
  unless (← getEnv).contains n do return none
  withReducibleAndInstances <| observing? do
    let r ← rawConst db n
    unless ← r.set db (r.args.size-1) h do failure
    r.instances
    freeze r.term

/-- Builds the legality frame from the scope's hypotheses and their legal consequences. -/
def Scope.initLegal (db : Database) (s : Scope) : MetaM LegalMeta.Frame := do
  let k : LegalMeta.M Unit := do
    -- Enrich with consequences of other facts; lower priority than legality facts.
    for (h,p) in s.hyps do
      if let some pred := p then
        if let some h' ← asLegal? db pred h then
          LegalMeta.addHyp h'
    for (h,_) in s.hyps do LegalMeta.addHyp h
  return (← k {}).2

end OAI.NumberTheory.RankCircuits.NSA.RichMeta
