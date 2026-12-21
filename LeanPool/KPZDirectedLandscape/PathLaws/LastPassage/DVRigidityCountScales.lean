/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # DV rigidity count scales -/

@[expose] public section

namespace PathLaws.DL

private lemma rpow_two_thirds_eq_mul_neg_one_third {i : ℝ} (hi : 0 < i) :
    i ^ ((2 : ℝ) / 3) = i * i ^ (-(1 : ℝ) / 3) := by
  have he : (-(1 : ℝ) / 3) + 1 = (2 : ℝ) / 3 := by norm_num
  rw [← he, Real.rpow_add_one (ne_of_gt hi) (-(1 : ℝ) / 3)]
  ring

/-- The `x_m` count-deficit estimate after (42) and the `y_{m,+}` count-excess
estimate after (43) in Dauvergne–Virág Corollary 5.3. The factorizations and
power comparisons below derive the scalar comparisons stated there. -/
theorem dv_rigidity_count_scale_bounds {kappa i m : ℝ}
    (hk : 0 < kappa) (hi : 0 < i) (hm : 0 < m) :
    let x := kappa * i^((2 : ℝ)/3) + m * i^(-(1 : ℝ)/3)
    let y := kappa * i^((2 : ℝ)/3) - m * i^(-(1 : ℝ)/3)
    (3 / (2 * kappa)) * m ≤ (x / kappa)^((3 : ℝ)/2) - i ∧
    min i (m / kappa) ≤ i - ((max y 0) / kappa)^((3 : ℝ)/2) := by
  dsimp only
  let a : ℝ := i ^ ((2 : ℝ) / 3)
  let b : ℝ := i ^ (-(1 : ℝ) / 3)
  let t : ℝ := m / (kappa * i)
  have ha : 0 < a := Real.rpow_pos_of_pos hi _
  have ht : 0 < t := div_pos hm (mul_pos hk hi)
  -- Factor both normalized thresholds using the adjacent powers of i.

  have hab : a = i * b := by
    dsimp [a, b]
    exact rpow_two_thirds_eq_mul_neg_one_third hi
  have hap : a ^ ((3 : ℝ) / 2) = i := by
    dsimp [a]
    rw [← Real.rpow_mul hi.le]
    norm_num
  have hfplus : (kappa * a + m * b) / kappa = a * (1 + t) := by
    dsimp [t]
    rw [hab]
    field_simp
  have hfminus : (kappa * a - m * b) / kappa = a * (1 - t) := by
    dsimp [t]
    rw [hab]
    field_simp
  have hit : i * t = m / kappa := by
    dsimp [t]
    field_simp
  constructor
  · -- The x_m count deficit bounds the lower particle tail.
    change (3 / (2 * kappa)) * m ≤ ((kappa * a + m * b) / kappa) ^ ((3 : ℝ) / 2) - i
    rw [hfplus, Real.mul_rpow ha.le (by linarith : 0 ≤ 1 + t), hap]
    have h := one_add_mul_self_le_rpow_one_add (s := t) (by linarith) (p := (3 : ℝ) / 2) (by
      norm_num)
    have h' := mul_le_mul_of_nonneg_left h hi.le
    rw [mul_add, mul_one] at h'
    have he : i * (3 / 2 * t) = (3 / (2 * kappa)) * m := by
      rw [show i * (3 / 2 * t) = (3 / 2) * (i * t) by ring, hit]
      field_simp
    linarith
  · -- The y_m,+ count excess bounds the upper particle tail; split at t = 1.
    change min i (m / kappa) ≤ i - ((max (kappa * a - m * b) 0) / kappa) ^ ((3 : ℝ) / 2)
    by_cases h : 1 ≤ t
    · have hy : kappa * a - m * b ≤ 0 := by
        have hfac := hfminus
        have : a * (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
        have hz : (kappa * a - m * b) / kappa ≤ 0 := hfac ▸ this
        have := (div_le_iff₀ hk).mp hz
        simpa only [zero_mul] using this
      rw [max_eq_right hy]
      simp only [zero_div, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), sub_zero]
      exact min_le_left _ _
    · have ht1 : t < 1 := lt_of_not_ge h
      have hy : 0 ≤ kappa * a - m * b := by
        have hfac := hfminus
        have : 0 ≤ a * (1 - t) := mul_nonneg ha.le (by linarith)
        have hz : 0 ≤ (kappa * a - m * b) / kappa := hfac ▸ this
        have hh := (le_div_iff₀ hk).mp hz
        simpa only [zero_mul] using hh
      rw [max_eq_left hy, hfminus, Real.mul_rpow ha.le (by linarith : 0 ≤ 1 - t), hap]
      have hpow := Real.rpow_le_self_of_le_one (x := 1 - t) (y := (3 : ℝ) / 2)
        (by linarith) (by linarith) (by norm_num)
      have h' := mul_le_mul_of_nonneg_left hpow hi.le
      rw [mul_sub, mul_one, hit] at h'
      exact (min_le_right _ _).trans (by linarith)

/-- The numerical count and top-row thresholds in Dauvergne–Virág Corollary 5.3. -/
theorem dv_rigidity_count_scale_pi_bounds {i m : ℝ} (hi : 0 < i) (hm : 0 < m) :
    let kappa := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
    let x := kappa * i ^ ((2 : ℝ) / 3) + m * i ^ (-(1 : ℝ) / 3)
    let y := kappa * i ^ ((2 : ℝ) / 3) - m * i ^ (-(1 : ℝ) / 3)
    m / 5 ≤ (x / kappa) ^ ((3 : ℝ) / 2) - i ∧
    min i (m / 5) ≤ i - ((max y 0) / kappa) ^ ((3 : ℝ) / 2) ∧
    (5 * i ≤ m → 2 * m * i ^ (-(1 : ℝ) / 3) / 5 ≤ -y) := by
  dsimp only
  let k : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  -- The bound on π gives κ³ < 27, hence κ < 3.

  have hk3 : k < 3 := by
    have hp : 0 < 3 * Real.pi / 2 := by positivity
    have hpow : k ^ (3 : ℝ) = (3 * Real.pi / 2) ^ (2 : ℕ) := by
      dsimp [k]
      rw [← Real.rpow_mul hp.le]
      norm_num [Real.rpow_natCast]
    have hcube : k ^ (3 : ℝ) < (3 : ℝ) ^ (3 : ℝ) := by
      rw [hpow]
      nlinarith [Real.pi_pos, Real.pi_lt_d2, sq_nonneg (Real.pi - 3)]
    exact (Real.rpow_lt_rpow_iff hk.le (by norm_num) (by norm_num)).mp hcube
  -- Apply the general count inequalities and compare their constants.

  have hbase := dv_rigidity_count_scale_bounds hk hi hm
  dsimp only at hbase
  have hmk : m / 5 ≤ m / k := by
    apply (div_le_div_iff₀ (by norm_num) hk).2
    nlinarith
  have hplus : m / 5 ≤ (3 / (2 * k)) * m := by
    have : 0 ≤ m / k := le_of_lt (div_pos hm hk)
    have he : (3 / (2 * k)) * m = (3 / 2) * (m / k) := by field_simp
    rw [he]
    linarith
  refine ⟨hplus.trans hbase.1, (min_le_min_left i hmk).trans hbase.2, ?_⟩
  intro hlarge
  -- When m ≥ 5i, κ < 3 leaves at least two fifths of the shift.
  have hb : 0 < i ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hi _
  have hab : i ^ ((2 : ℝ) / 3) = i * i ^ (-(1 : ℝ) / 3) := by
    exact rpow_two_thirds_eq_mul_neg_one_third hi
  rw [hab]
  have hki : k * i ≤ 3 * i := mul_le_mul_of_nonneg_right hk3.le hi.le
  have hbound : k * i ≤ 3 * m / 5 := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hbound hb.le
  nlinarith

end PathLaws.DL
