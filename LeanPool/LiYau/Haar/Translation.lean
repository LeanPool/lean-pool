/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.Jacobian
public import LeanPool.LiYau.Haar.Jacobian

/-! # Translation of compactly supported coordinate integrals -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
namespace HaarChart
variable [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph X E}
  {y x : X} {z : E} {ρ : E → ℝ}

variable [IsTopologicalGroup X] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  [ν.IsAddHaarMeasure] {f g : X → ℝ}
variable (a : Frame I e) (k : y ∈ e.source)
include a k

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] a k [LieGroup I ∞ X]
  [FiniteDimensional ℝ E] [IsTopologicalGroup X] [ν.IsAddHaarMeasure] in
theorem trim {U S : Set E} {F : E → ℝ} (w : MeasurableSet U) (i : S ⊆ U) (m : MeasurableSet S)
    (b : ∀ z ∈ U, F z ≠ 0 → z ∈ S) :
    ∫ z in U, F z ∂ν = ∫ z in S, F z ∂ν := by
  rw [← Set.inter_eq_right.mpr i,← setIntegral_indicator m]
  apply setIntegral_congr_fun w
  intro z h
  by_cases j : F z = 0
  · simp [Set.indicator,j]
  exact (indicator_of_mem (b z h j) _).symm

theorem Frame.translate (ν : Measure E) [ν.IsAddHaarMeasure]
    (s : tsupport f ⊆ e.source) (t : tsupport g ⊆ e.source) (l : HasCompactSupport g) (x : X) :
    (∫ z in e.target, density e y z * f (e.symm z) * g (x⁻¹ * e.symm z) ∂ν) =
      ∫ z in e.target, density e y z * g (e.symm z) * f (x * e.symm z) ∂ν := by
  let S := tsupport g ∩ (x * ·) ⁻¹' tsupport f
  have b : IsCompact S := l.isCompact.inter_right
    ((isClosed_tsupport _).preimage (continuous_const.mul continuous_id))
  have u : S ⊆ e.source := inter_subset_left.trans t
  have c := b.image_of_continuousOn (e.continuousOn.mono u)
  have i : e '' S ⊆ e.target := image_subset_iff.mpr fun _ j => e.map_source (u j)
  have j (z) (h : z ∈ e '' S) : x * e.symm z ∈ e.source := by
    obtain ⟨w,r,rfl⟩ := h
    rw [e.left_inv (u r)]
    exact s r.2
  have d := fun z h => a.diff (i h) (j z h)
  have o : trans e x '' (e '' S) ⊆ e.target :=
    image_subset_iff.mpr fun z h => e.map_source (j z h)
  have m := (c.image_of_continuousOn (fun z h =>
    (d z h).continuousAt.continuousWithinAt)).measurableSet
  have r : InjOn (trans e x) (e '' S) := by
    intro z h w q l
    exact e.symm.injOn (i h) (i q) (mul_left_cancel (e.injOn (j _ h) (j _ q) l))
  rw [trim e.open_target.measurableSet o m,trim e.open_target.measurableSet i c.measurableSet,
    integral_image_eq_integral_abs_det_fderiv_smul ν c.measurableSet
      (f':=fderiv ℝ (trans e x)) (fun z h => (d z h).hasFDerivAt.hasFDerivWithinAt) r]
  · apply setIntegral_congr_fun c.measurableSet
    intro z h
    dsimp only
    rw [smul_eq_mul,a.invariant k (i h) (j _ h)]
    simp only [trans,e.left_inv (j _ h),inv_mul_cancel_left]
    ring
  · intro z h l
    obtain ⟨n,p⟩ := mul_ne_zero_iff.mp l
    exact ⟨e.symm z,⟨subset_tsupport _ (mul_ne_zero_iff.mp n).2,subset_tsupport _ p⟩,e.right_inv h⟩
  · intro z h l
    obtain ⟨n,p⟩ := mul_ne_zero_iff.mp l
    have r : x⁻¹ * e.symm z ∈ S :=
      ⟨subset_tsupport _ p, by
        simp only [mem_preimage, mul_inv_cancel_left]
        exact subset_tsupport _ (mul_ne_zero_iff.mp n).2⟩
    exact ⟨_,mem_image_of_mem e r,by rw [trans,e.left_inv (u r),mul_inv_cancel_left,e.right_inv h]⟩

end HaarChart
end
end LiYau
