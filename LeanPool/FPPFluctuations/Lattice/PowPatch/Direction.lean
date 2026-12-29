/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPFluctuations.Lattice.Dual
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Small support and triangle excess imply absolute distance bounds to an oriented ray. -/

public section

open Filter
open scoped Topology

namespace FPPLattice

open CurvatureVariance

/-- A displacement with small support excess is close to the forward ray, uniformly over all
unit supporting directions. The scale bound also covers arbitrarily short displacements. -/
theorem powPatch_ray_of_support_excess (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u e : Pt 1) (S : ℝ), ‖e‖ = 1 → 0 < S → ‖u‖ ≤ M * S →
      μ.val u - fderiv ℝ (fun z => μ.val z) e u ≤ δ * S →
      ‖u - ‖u‖ • e‖ ≤ ε * S := by
  obtain ⟨η, hη, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hstrict hC1.1
    (div_pos hε hM)
  obtain ⟨C, hC, hdual⟩ := exists_norm_fderiv_sub_le_rpow μ
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hC1
  norm_num at hdual
  let d := (η / C) ^ (5 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos hη hC) _
  have hCpow : C * d ^ (1 / 5 : ℝ) = η := by
    dsimp [d]
    rw [← Real.rpow_mul (div_nonneg hη.le hC.le)]
    norm_num
    field_simp
  let δ := d * (ε / 2)
  refine ⟨δ, by positivity, ?_⟩
  intro u e S he hS hu hgap
  by_cases hshort : ‖u‖ ≤ ε * S / 2
  · have hsmall := norm_sub_le u (‖u‖ • e)
    rw [norm_smul, norm_norm, he, mul_one] at hsmall
    linarith only [hsmall, hshort]
  have hu_pos : 0 < ‖u‖ := lt_trans (by positivity) (lt_of_not_ge hshort)
  let w := ‖u‖⁻¹ • u
  let D := fderiv ℝ (fun z => μ.val z) e
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hu_pos)
  have hsupp : 0 ≤ μ.val w - D w := sub_nonneg.mpr
    (fderiv_apply_le_norm μ (norm_ne_zero_iff.mp (by rw [he]; norm_num))
      (hC1.1 e (norm_ne_zero_iff.mp (by rw [he]; norm_num))) w)
  have hwgap : μ.val w - D w ≤ d := by
    dsimp [w]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), map_smul,
      smul_eq_mul, ← mul_sub, ← div_eq_inv_mul, div_le_iff₀ hu_pos]
    exact hgap.trans (by dsimp [δ]; nlinarith only [hd, lt_of_not_ge hshort])
  have hnorm := (hdual w e hw he).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsupp hwgap (by norm_num)) hC.le).trans_eq hCpow)
  have hnear := hinv w e hw he hnorm
  have heq : u - ‖u‖ • e = ‖u‖ • (w - e) := by
    rw [smul_sub, show ‖u‖ • w = u by simp [w, smul_smul, hu_pos.ne']]
  rw [heq, norm_smul, norm_norm]
  calc
    _ ≤ ‖u‖ * (ε / M) := mul_le_mul_of_nonneg_left hnear hu_pos.le
    _ ≤ (M * S) * (ε / M) := mul_le_mul_of_nonneg_right hu (div_nonneg hε.le hM.le)
    _ = _ := by field_simp

/-- A macroscopic reference chord fixes a ray for another displacement when their triangle
excess is small. The other displacement can be arbitrarily short. -/
theorem powPatch_ray_of_triangle_excess (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) {ε M m : ℝ} (hε : 0 < ε) (hM : 0 < M) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u v : Pt 1) (S : ℝ), 0 < S → ‖u‖ ≤ M * S → m * S ≤ ‖v‖ →
      μ.val u + μ.val v - μ.val (u + v) ≤ δ * S → ‖u - ‖u‖ • (‖v‖⁻¹ • v)‖ ≤ ε * S := by
  obtain ⟨θ, hθ, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hstrict hC1.1
    (div_pos hε hM)
  obtain ⟨B, hB, hdual⟩ := exists_pow_direct_support_compare μ hC1
  let d := (θ / B) ^ (5 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos hθ hB) _
  have hBpow : B * d ^ (1 / 5 : ℝ) = θ := by
    dsimp [d]
    rw [← Real.rpow_mul (div_nonneg hθ.le hB.le)]
    norm_num
    field_simp
  let ρ := min m (ε / 2)
  have hρ : 0 < ρ := lt_min hm (by positivity)
  refine ⟨d * ρ, by positivity, ?_⟩
  intro u v S hS hu hv hgap
  have hv_pos : 0 < ‖v‖ := (mul_pos hm hS).trans_le hv
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hv_pos)
  by_cases hshort : ‖u‖ ≤ ε * S / 2
  · have hsmall := norm_sub_le u (‖u‖ • e)
    rw [norm_smul, norm_norm, he, mul_one] at hsmall
    linarith only [hsmall, hshort]
  have hρu : ρ * S ≤ ‖u‖ := by
    have h := mul_le_mul_of_nonneg_right (min_le_right m (ε / 2)) hS.le
    linarith only [h, lt_of_not_ge hshort]
  have hρv : ρ * S ≤ ‖v‖ := (mul_le_mul_of_nonneg_right (min_le_left _ _) hS.le).trans hv
  have hr : 0 < ρ * S := mul_pos hρ hS
  have hdiv : d * ρ * S / (ρ * S) = d := by field_simp
  have hclose := hdual u v (ρ * S) (d * ρ * S) hr hρu hρv (Or.inr (Or.inr hgap))
  rw [hdiv, hBpow] at hclose
  have hu_pos : 0 < ‖u‖ := hr.trans_le hρu
  let w := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hu_pos)
  have hnear := hinv w e hw he (by
    dsimp [w, e]
    rw [fderiv_smul_eq μ (inv_pos.mpr hu_pos), fderiv_smul_eq μ (inv_pos.mpr hv_pos)]
    exact hclose)
  have heq : u - ‖u‖ • e = ‖u‖ • (w - e) := by
    rw [smul_sub, show ‖u‖ • w = u by simp [w, smul_smul, hu_pos.ne']]
  change ‖u - ‖u‖ • e‖ ≤ _
  rw [heq, norm_smul, norm_norm]
  calc
    _ ≤ ‖u‖ * (ε / M) := mul_le_mul_of_nonneg_left hnear hu_pos.le
    _ ≤ (M * S) * (ε / M) := mul_le_mul_of_nonneg_right hu (div_nonneg hε.le hM.le)
    _ = _ := by field_simp

end FPPLattice
