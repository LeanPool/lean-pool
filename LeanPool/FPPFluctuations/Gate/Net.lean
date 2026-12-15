/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Coords
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Cardinality and mesh of the gate direction net -/

public section

open IsotropicVariance IsotropicVariance.Paper

namespace FPPFluctuations.Gate

open Strip

/-- At most `2πℓ² + 2` net directions. -/
theorem card_dirNet_le (ℓ : ℝ) : ((dirNet ℓ).card : ℝ) ≤ 2 * Real.pi * ℓ ^ 2 + 2 := by
  have hc : (dirNet ℓ).card ≤ netCard ℓ :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hceil := Nat.ceil_lt_add_one (a := 2 * Real.pi * ℓ ^ 2)
    (mul_nonneg (by positivity) (sq_nonneg _))
  refine (Nat.cast_le.mpr hc).trans ?_
  unfold netCard
  push_cast
  linarith

/-- At most `4πℓ² + 4` candidate rectangles (l.668, l.761: "at most `Cℓ²` choices"). -/
theorem card_gateCands_le (ℓ : ℝ) : ((gateCands ℓ).card : ℝ) ≤ 4 * Real.pi * ℓ ^ 2 + 4 := by
  have hc : ({-1, 1} : Finset ℝ).card = 2 := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · norm_num
  rw [gateCands, Finset.card_product, hc, Nat.cast_mul]
  norm_num
  linarith [card_dirNet_le ℓ]

private theorem gate_dir_dist_le (a b : ℝ) : dist (dirVec a) (dirVec b) ≤ |a - b| := by
  have hsq : dist (dirVec a) (dirVec b) ^ 2 = (2 * Real.sin ((a - b) / 2)) ^ 2 := by
    simp only [gate_dist_sq_lon_trv, dirVec, gate_lon_pt, gate_trv_pt]
    have hcos := Real.cos_sub a b
    have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      conv_lhs => rw [show a - b = 2 * ((a - b) / 2) by ring, Real.cos_two_mul_eq_one_sub]
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b +
      2 * hcos - 2 * hhalf
  apply (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).mp
  rw [hsq, sq_abs]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  have hs : |2 * Real.sin ((a - b) / 2)| ≤ |a - b| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact sq_le_sq.mpr hs

private theorem gate_exists_angle {v : Pt 1} (hv : ‖v‖ = 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 2 * Real.pi ∧ dirVec a = v := by
  let z : ℂ := ⟨Pt.lon v, trv v⟩
  have hz : ‖z‖ = 1 := by
    have hh := gate_dist_sq_lon_trv v 0
    rw [dist_zero_right, hv, Pt.lon_zero] at hh
    have ht : trv (0 : Pt 1) = 0 := rfl
    rw [ht, sub_zero, sub_zero] at hh
    have hzsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change Pt.lon v * Pt.lon v + trv v * trv v = 1
      linarith [show Pt.lon v * Pt.lon v + trv v * trv v =
        Pt.lon v ^ 2 + trv v ^ 2 by ring]
    nlinarith [norm_nonneg z]
  have hzc : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hdir : dirVec z.arg = v := by
    apply gate_pt_ext
    · simp [dirVec, Complex.cos_arg hzc, hz, z]
    · simp [dirVec, gate_trv_pt, Complex.sin_arg, hz, z]
  by_cases ha : 0 ≤ z.arg
  · exact ⟨z.arg, ha, by linarith [Complex.arg_le_pi z, Real.pi_pos], hdir⟩
  · refine ⟨z.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
      by linarith, ?_⟩
    simpa only [dirVec, Real.cos_add_two_pi, Real.sin_add_two_pi] using hdir

/-- The mesh: every unit vector is within `ℓ⁻²` of a net direction. -/
theorem exists_mem_dirNet_dist_le {ℓ : ℝ} (hℓ : 0 < ℓ) {v : Pt 1} (hv : ‖v‖ = 1) :
    ∃ θ ∈ dirNet ℓ, dist (dirVec θ) v ≤ (ℓ ^ 2)⁻¹ := by
  obtain ⟨a, ha, ha', rfl⟩ := gate_exists_angle hv
  let N : ℝ := netCard ℓ
  have hN : 0 < N := by
    unfold N netCard
    positivity
  have hN' : 2 * Real.pi * ℓ ^ 2 < N := by
    have := Nat.le_ceil (2 * Real.pi * ℓ ^ 2)
    unfold N netCard
    push_cast
    linarith
  let t := a * N / (2 * Real.pi)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t < N := by
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  let j := ⌊t⌋₊
  have hj : (j : ℝ) ≤ t := Nat.floor_le ht
  have hj' : t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjN : j < netCard ℓ := Nat.cast_lt.mp (hj.trans_lt ht')
  refine ⟨2 * Real.pi * j / N, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjN, rfl⟩, ?_⟩
  apply (gate_dir_dist_le _ _).trans
  have hstep : 0 < 2 * Real.pi / N := by positivity
  have heq : a = (2 * Real.pi / N) * t := by
    unfold t
    field_simp
  have hgrid : 2 * Real.pi * (j : ℝ) / N = (2 * Real.pi / N) * j := by ring
  rw [hgrid, heq, ← mul_sub, abs_mul, abs_of_pos hstep, abs_of_nonpos (sub_nonpos.mpr hj)]
  calc
    _ ≤ 2 * Real.pi / N * 1 := by gcongr; linarith
    _ ≤ (ℓ ^ 2)⁻¹ := by
      rw [mul_one, inv_eq_one_div, div_le_div_iff₀ hN (sq_pos_of_pos hℓ), one_mul]
      exact hN'.le

end FPPFluctuations.Gate
