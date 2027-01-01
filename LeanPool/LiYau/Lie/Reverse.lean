/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.DualSpace

/-! # Time reversal and the infimum of horizontal travel times -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


omit [LieGroup I ∞ X]

theorem Velocity.reverse (h : Velocity V γ (r - t) a) :
    Velocity V (fun s => γ (r-s)) t (-a) := by
  have b : HasDerivAt (fun s => r-s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub r
  apply (HasMFDerivAt.comp t h b.hasFDerivAt.hasMFDerivAt).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro scalar
  change ℝ at scalar
  change (scalar * -1) • mulInvariantVectorField (∑ i, a i • V i) (γ (r-t)) =
    scalar • mulInvariantVectorField (∑ i, (-a) i • V i) (γ (r-t))
  have reverseVector : mulInvariantVectorField (∑ i, (-a) i • V i) (γ (r - t)) =
      -mulInvariantVectorField (∑ i, a i • V i) (γ (r - t)) := by
    simp [mulInvariantVectorField, Finset.sum_neg_distrib]
    rfl
  rw [reverseVector, mul_neg, mul_one, neg_smul, smul_neg]

theorem Travel.reverse (h : Travel V x y r) : Travel V y x r := by
  induction h with
  | join _ _ a b => rw [add_comm]; exact b.join a
  | @arc r γ p c d =>
    have b : ContinuousOn (fun s => γ (r-s)) (Icc 0 r) :=
      c.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
    have k : Travel V (γ (r-0)) (γ (r-r)) r := by
      refine Travel.arc (γ:=fun s => γ (r-s)) p b ?_
      intro s i
      obtain ⟨a,l,u⟩ := d (r-s) ⟨sub_pos.mpr i.2,sub_lt_self _ i.1⟩
      exact ⟨-a,by simpa using l,u.reverse⟩
    simpa using k

theorem Travel.refl (V : ι → GroupLieAlgebra I X) (x : X) : Travel V x x 0 :=
  Travel.arc (γ:=fun _ => x) le_rfl continuousOn_const (by simp)

theorem Travel.nonneg (h : Travel V x y r) : 0 ≤ r := by
  induction h with
  | arc p _ _ => exact p
  | join _ _ a b => exact add_nonneg a b

/-- The infimum of travel times between two points. -/
def duration (V : ι → GroupLieAlgebra I X) (x y : X) := sInf {r | Travel V x y r}

theorem Travel.lower (h : Travel V x y r) : duration V x y ≤ r :=
  csInf_le ⟨0,fun _ i => Travel.nonneg i⟩ h

end Horizontal
end
end LiYau
