/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Clock
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Balance
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.RawPts

/-! # Variance and edge energy -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth

open HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {I J : NSA.Obj.{0}}

/-- An internal permutation net. Vertices I, seed J. -/
abbrev Net (I J : NSA.Obj.{0}) := J ⟶ᵢ HPerm I

section
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

/-- The average over `i` and `i'` of the squared distance `(F i).d (F i') ^ 2`. -/
def variance (F : I → V.Flag) := ravg fun i => ravg fun i' => (F i).d (F i') ^ 2
/-- The average over `j` and `i` of the squared distance `(F i).d (F (p j i)) ^ 2` along the net
`p`. -/
def edge (p : Net I J) (F : I → V.Flag) :=
  ravg fun j => ravg fun i => (F i).d (F (p j i)) ^ 2

@[legal] theorem legal_variance : Legal (@variance G kx C) := by unfold variance; legal
@[legal] theorem legal_edge : Legal (@edge G kx C) := by unfold edge; legal

/-- Poincaré inequality on flags, up to negligible additive errors. -/
def Expands (d : G.R) (V : C.Obj) (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), Legal F → (∀ i, (F i).Within 0 1) →
    variance F ≤ₐ[d] 100 * edge p F
end

/-- Some short-seeded expanding permutation net exists.

Geo target: **failure** of this property. Thus in XTR one can
extract a non-expansion witness for a net of one's choice.
-/
def Port (c : Clock G) (V : C.Obj) : Prop :=
  ∃ (I J : NSA.Obj.{0}) (_ : Testable I) (_ : Testable J)
    (_ : Nonempty I) (_ : Nonempty J)
    (h s : ℕˢ), 2^50 ≤ h ∧ h ≤ c.q ∧ 2^40 * s ≤ h ∧
      hcard I = 2^h ∧ hcard J = 2^s ∧
      ∃ p : Net I J, Expands c.d V p

end OAI.NumberTheory.EllipticRank.SAM
