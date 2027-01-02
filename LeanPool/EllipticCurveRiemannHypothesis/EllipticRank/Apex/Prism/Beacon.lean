/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.API
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Stencil

/-! # Colors and ports of problems and groupings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits

open scoped Classical in
/-- Inputs of a quadratic problem. -/
abbrev Problem.Wire (A : Problem ι) := A.X ⊕ A.Y

open scoped Classical in
/-- The map from wires of `A` to sectors, equal to `A.sx` on left wires and `A.sy` on right wires.
-/
def Problem.color (A : Problem ι) : A.Wire → Sector ι := Sum.elim A.sx A.sy

namespace Grouping
variable (G : Grouping A)

open scoped Classical in
/-- The sum type `G.X ⊕ G.Y` of ports. -/
abbrev Port := G.X ⊕ G.Y

open scoped Classical in
/-- The map from wires to ports given by `G.gx` on the left and `G.gy` on the right. -/
def mark : A.Wire → G.Port := Sum.map G.gx G.gy

open scoped Classical in
/-- The relation on ports that holds for a left port `x` and right port `y` exactly when `G.E x y
z`, and fails otherwise. -/
def parses (z : G.Z) : G.Port → G.Port → Prop
  | .inl x, .inr y => G.E x y z
  | _,_ => False

end Grouping

variable {S : Scene}

open scoped Classical in
/-- Physical tap depth used on outputs. Small enough to keep probe thresholds
safely below the valuation of `2`. -/
def beat := Real.log 2 / 8

open scoped Classical in
lemma beat_pos : 0 < beat := by unfold beat; positivity

open scoped Classical in
/-- Bottom of the spectral band for each input. -/
def Tint.minima (T : Tint) : A.Wire → ℝ := Sum.elim (fun _ => 1) (fun _ => T.δ)

open scoped Classical in
/-- Stencil for the Bank payout with additional control relating slots and
probes to sectors and bands. `point` assigns each probe an output group. -/
structure Beacon (A : Problem ι) (a : Chart S ι) where
  /-- The common laser profile of the beacon. -/
  T : Tint
  /-- The grouping of the problem `A` used by the beacon. -/
  G : Grouping A
  /-- The fleet of chunks on which the stencil is built. -/
  F : Fleet
  /-- The stencil over the chart's frame and the fleet `F`, tagged by `G.Port`. -/
  J : Stencil (frame a) F G.Port
  /-- The output group assigned to each probe, indexed by the entries of `F`. -/
  point : F.Entry → G.Z

namespace Beacon
variable {a : Chart S ι} (B : Beacon A a)

open scoped Classical in
/-- The `level` requirement will ensure Out can pay probe thresholds;
`margin` ensures robust momentum localization. -/
structure Good : Prop where
  tint : B.T.Good
  range : A.Range ((1-B.T.q)*B.T.δ) ((1+B.T.q)*B.T.δ)
  groups : B.G.Valid
  bank : B.J.Good
  edge (j) : B.J.edge j = B.G.parses (B.point j)
  cover : ∀ s, ∀ p ∈ closure (B.J.D s), ∃ i : A.Wire, B.J.tag s = B.G.mark i ∧
    mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (B.T.minima i) (2 * B.T.minima i)
  low k : B.J.h k ≤ 2 * beat
  level : ∀ j, ∀ p ∈ B.J.Z j, B.J.h j.1 ≤ beat * p.fst
  margin : ∀ j, ∀ p ∈ closure (B.J.Z j),
    mom ι p ∈ interior {q | B.G.CoverZ (B.point j) q} ∧
    p.fst ∈ Ioo (1+10*B.T.q) (2-10*B.T.q)

end Beacon
end OAI.NumberTheory.EllipticRank.Apex
