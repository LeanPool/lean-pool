/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The interval null-preimage lemma

For an absolutely continuous `l` on `[a, b]` and an arbitrary Lebesgue-null set `Z` of values,
`deriv l = 0` at almost every `t ∈ (a, b)` with `l t ∈ Z` (`ae_deriv_zero_on_null_preimage`).

The proof does not use absolute continuity: for every function `l: ℝ → ℝ`, the set of points
`t` with `l t ∈ Z` and `deriv l t ≠ 0` is null (`T1_volume_preimage_deriv_ne_zero`). It is covered
by countably many pieces on which `l` is close to a fixed nonzero linear map
`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`; on each piece `l` expands volume
by a positive factor (`MeasureTheory.mul_le_addHaar_image_of_lt_det`), and the image of the piece
lies in `Z`, so the piece is null. No injectivity, area formula or measurable hull of `Z` is needed.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T1Helpers

open scoped NNReal

/-- For a linear map `A : ℝ →L[ℝ] ℝ` with nonzero determinant there is a positive `δ` such that
any function `δ`-close to `A` on a set `s` (in the Lipschitz sense) with null image has `s`
null. -/
theorem T1_exists_radius (A : ℝ →L[ℝ] ℝ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (A.det ≠ 0 → ∀ (s : Set ℝ) (f : ℝ → ℝ),
      ApproximatesLinearOn f A s δ → volume (f '' s) = 0 → volume s = 0) := by
  by_cases hA : A.det = 0
  · exact ⟨1, one_pos, fun h => absurd hA h⟩
  have hpos : 0 < |A.det| := abs_pos.2 hA
  set m : ℝ≥0 := Real.toNNReal (|A.det| / 2) with hm_def
  have hm0 : m ≠ 0 := by
    rw [hm_def, Ne, Real.toNNReal_eq_zero, not_le]
    exact half_pos hpos
  have hm : (m : ENNReal) < ENNReal.ofReal |A.det| := by
    change ENNReal.ofReal (|A.det| / 2) < ENNReal.ofReal |A.det|
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
  obtain ⟨δ, hδ, hδpos⟩ :=
    ((mul_le_addHaar_image_of_lt_det volume A hm).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδpos, fun _ s f hf hnull => ?_⟩
  have h := hδ s f hf
  rw [hnull, nonpos_iff_eq_zero, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd (ENNReal.coe_eq_zero.1 h) hm0
  · exact h

/-- For every function `l : ℝ → ℝ` and every null set `Z`, the points `t` with `l t ∈ Z` and
`deriv l t ≠ 0` form a null set. -/
theorem T1_volume_preimage_deriv_ne_zero (l : ℝ → ℝ) {Z : Set ℝ} (hZ : volume Z = 0) :
    volume {t | l t ∈ Z ∧ deriv l t ≠ 0} = 0 := by
  set s : Set ℝ := {t | l t ∈ Z ∧ deriv l t ≠ 0} with hs_def
  have hf' : ∀ x ∈ s, HasFDerivWithinAt l
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv l x)) s x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero hx.2).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  choose r hrpos hr using T1_exists_radius
  obtain ⟨t, A, -, -, hst, htA, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt l s
      (fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv l x)) hf' r
      (fun A => (hrpos A).ne')
  have hcover : s ⊆ ⋃ n, s ∩ t n := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hst hx)
    exact Set.mem_iUnion.2 ⟨n, hx, hn⟩
  refine measure_mono_null hcover (measure_iUnion_null fun n => ?_)
  rcases (s ∩ t n).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, measure_empty]
  obtain ⟨y, hy, hAy⟩ := hA ⟨x, hx.1⟩ n
  have hdet : (A n).det ≠ 0 := by
    rw [hAy, ContinuousLinearMap.det_toSpanSingleton]
    exact hy.2
  refine hr (A n) hdet (s ∩ t n) l (htA n) (measure_mono_null ?_ hZ)
  rintro _ ⟨z, hz, rfl⟩
  exact hz.1.1

end T1Helpers

/-- For an absolutely continuous `l` on `[a, b]` and an arbitrary Lebesgue-null set `Z` of values,
the classical (totalized) derivative of `l` vanishes at a.e. `t ∈ (a, b)` with `l t ∈ Z`. -/
theorem ae_deriv_zero_on_null_preimage (a b : ℝ) (hab : a ≤ b) (l : ℝ → ℝ)
    (hl : AbsolutelyContinuousOnInterval l a b) {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo a b), l t ∈ Z → deriv l t = 0 := by
  -- the conclusion holds for every `l`; neither `a ≤ b` nor absolute continuity is used
  have _hunused : a ≤ b ∧ AbsolutelyContinuousOnInterval l a b := ⟨hab, hl⟩
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (T1_volume_preimage_deriv_ne_zero l hZ)
  exact not_imp.1 ht

end PLaplace

end
