/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Dependency
public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Pairs

/-!
Link up expressions that are aliases (up to scalar) by polynomial
normalization, so only a representative need occur in Lex's LP.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean

/-- Problem ready for solver. -/
structure Task where
  /-- The constraint problem to be solved. -/
  p : Problem
  /-- The atlas of polynomial forms of the variables. -/
  a : Atlas
  /-- The proof reconstruction cache. -/
  cache : ProofCache
  /-- The array of representative variable indices. -/
  reprs : Array Nat
  /-- The number of regular variables. -/
  regular : Nat

namespace Task

private def mirror (pc : ProofCache) (x y : Form) (c : Rat) : Input.M Unit := do
  -- c * y = x
  for minus in [false,true] do
    let d := if minus then -c else c
    let cl : Dep.Claim := ⟨true,x,minus,#[⟨y,d,.good⟩]⟩
    Input.clause (← cl.clause pc)
  let cl : Dep.Claim := ⟨false,x,false,#[⟨y,c,.small⟩]⟩
  Input.clause (← cl.clause pc)
  -- Encoder doesn't actually need explicit xNZ→yNZ: cmp enforces it.

private def classify (pc : ProofCache) (a : Atlas) (passive : Array Bool)
    (regular : Nat) : Input.M (Array Nat) := do
  let mut seen : Std.HashMap Cash.Vec (Nat × Rat) := {}
  let mut rep := #[]
  for x in a.forms do
    if passive[x.v.idx]! || x.v.idx ≥ regular then
      rep := rep.push x.v.idx
      continue
    let (m,c) := x.poly.monic
    if let some (i,d) := seen[m]? then
      let y := a.forms[i]!
      mirror pc x y (c/d)
      mirror pc y x (d/c)
      rep := rep.push i
    else
      seen := seen.insert m (x.v.idx,c)
      rep := rep.push x.v.idx
  return rep

/-- Finalizes the plan's problem and classifies variables into representatives for the alias task.
-/
def init (plan : Pairs.Plan) : CoreM Task := do
  let p := Input.finalize plan.s.p
  let a := plan.s.a
  let cache ← a.newCache p.f
  let (reprs,p) := (classify cache a p.passive plan.regular).run p
  return ⟨p,a,cache,reprs,plan.regular⟩

end Task
end OAI.NumberTheory.RankCircuits.Tropic.X
