/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ScaleTangent

/-! # Contraction of subunit paths by the inverse dilation -/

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


variable {T : X ≃* X}

theorem Scales.inverse_sum (h : Scales V T 2) (m : CMDiff ∞ T) (n : CMDiff ∞ T.symm)
    (a : ι → ℝ) (x : X) :
    mfderiv I I T.symm x ((2:ℝ) • mulInvariantVectorField (∑ i, a i • V i) x) =
      mulInvariantVectorField (∑ i, a i • V i) (T.symm x) := by
  obtain ⟨z,rfl⟩ := T.surjective x
  rw [← h.sum m]
  have k := mfderiv_comp_apply z ((n (T z)).mdifferentiableAt (by simp))
    ((m z).mdifferentiableAt (by simp)) (mulInvariantVectorField (∑ i, a i • V i) z)
  refine k.symm.trans ?_
  rw [show T.symm ∘ T = id by ext; simp,mfderiv_id,T.symm_apply_apply]
  rfl

theorem Velocity.contract (p : Velocity V γ (2 * t) a) (h : Scales V T 2)
    (m : CMDiff ∞ T) (n : CMDiff ∞ T.symm) :
    Velocity V (fun s => T.symm (γ (2*s))) t a := by
  have b : HasDerivAt (fun s => 2*s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  apply (((n (γ (2*t))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (HasMFDerivAt.comp t p b.hasFDerivAt.hasMFDerivAt)).congr_mfderiv
  ext
  change mfderiv I I T.symm (γ (2*t)) (((1:ℝ)*2) •
    mulInvariantVectorField (∑ i, a i • V i) (γ (2*t))) =
      (1:ℝ) • mulInvariantVectorField (∑ i, a i • V i) (T.symm (γ (2*t)))
  rw [one_mul,one_smul,h.inverse_sum m n]

theorem Travel.contract (p : Travel V x y r) (h : Scales V T 2)
    (m : CMDiff ∞ T) (n : CMDiff ∞ T.symm) :
    Travel V (T.symm x) (T.symm y) (r/2) := by
  induction p with
  | join _ _ a b => rw [add_div]; exact a.join b
  | @arc r γ q c d =>
    have b : ContinuousOn (fun s => T.symm (γ (2*s))) (Icc 0 (r/2)) :=
      n.continuous.comp_continuousOn (c.comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs => ⟨mul_nonneg (by norm_num) hs.1,by change 2*s ≤ r; linarith [hs.2]⟩))
    have i := Travel.arc (V:=V) (γ:=fun s => T.symm (γ (2*s))) (by positivity : 0 ≤ r/2) b (by
      intro t ht
      obtain ⟨a,k,l⟩ := d (2*t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact ⟨a,k,l.contract h m n⟩)
    simpa [show 2*(r/2) = r by ring] using i

end Horizontal
end
end LiYau
