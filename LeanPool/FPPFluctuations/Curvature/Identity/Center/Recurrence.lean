/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absorption and summation of the displacement recurrence in l:center (pl:3793–3801). -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

private theorem center_log_rpow_le_sqrt (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → Real.log x ^ p ≤ C * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop p (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  let S := max T 2
  have hS : 2 ≤ S := le_max_right _ _
  have hpos : 0 ≤ Real.log S ^ p := Real.rpow_nonneg
    (Real.log_nonneg (by linarith only [hS])) _
  refine ⟨1 + Real.log S ^ p, by linarith only [hpos], fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hC : 1 ≤ 1 + Real.log S ^ p := by linarith only [hpos]
  by_cases hlarge : S ≤ x
  · have hb := hT x ((le_max_left T 2).trans hlarge)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hx])) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul, ← Real.sqrt_eq_rpow] at hb
    exact hb.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC)
  · have hsmall : x ≤ S := le_of_not_ge hlarge
    have hlog := Real.log_le_log (by linarith only [hx]) hsmall
    have hb := Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hx])) hlog hp
    have hsqrt : 1 ≤ Real.sqrt x := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ x by linarith only [hx])
    exact hb.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) hsqrt))

/-- The log error in the doubling step is absorbed by an arbitrarily small multiple of
`X + Y`, at the cost of squaring the outside factor. -/
theorem center_absorb_log_error (A p δ : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a X Y : ℝ, 1 ≤ a → 0 ≤ X → 0 ≤ Y →
      A * a * (1 + Real.log (2 + X + Y)) ^ p ≤ δ * (X + Y) + C * a ^ 2 := by
  obtain ⟨H, hH, hbound⟩ := center_log_rpow_le_sqrt p hp
  let K := (1 + (Real.log 2)⁻¹) ^ p * H * A
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨2 * δ + K ^ 2 / (4 * δ), by positivity, fun a X Y ha hX hY => ?_⟩
  let x := 2 + X + Y
  have hx : 2 ≤ x := by dsimp [x]; linarith only [hX, hY]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hbase : 1 + Real.log x ≤ (1 + (Real.log 2)⁻¹) * Real.log x := by
    have hle := (le_div_iff₀ hlog2).2 (one_mul (Real.log 2) ▸ hlog)
    rw [add_mul, one_mul, ← div_eq_inv_mul]
    linarith only [hle]
  have hpow := Real.rpow_le_rpow (by linarith only [hlog, hlog2]) hbase hp
  rw [Real.mul_rpow (by positivity) (hlog2.le.trans hlog)] at hpow
  have hfirst : A * a * (1 + Real.log x) ^ p ≤ K * a * Real.sqrt x := by
    calc
      _ ≤ A * a * ((1 + (Real.log 2)⁻¹) ^ p * Real.log x ^ p) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ A * a * ((1 + (Real.log 2)⁻¹) ^ p * (H * Real.sqrt x)) := by
        gcongr
        exact hbound x hx
      _ = _ := by dsimp [K]; ring
  refine hfirst.trans ?_
  have hyoung : K * a * Real.sqrt x ≤ δ * x + K ^ 2 * a ^ 2 / (4 * δ) := by
    have h := two_mul_le_add_mul_sq (a := Real.sqrt x) (b := K * a / 2) hδ
    rw [Real.sq_sqrt hx0] at h
    calc
      K * a * Real.sqrt x = 2 * Real.sqrt x * (K * a / 2) := by ring
      _ ≤ δ * x + δ⁻¹ * (K * a / 2) ^ 2 := h
      _ = _ := by
        field_simp
        ring
  calc
    _ ≤ δ * x + K ^ 2 * a ^ 2 / (4 * δ) := hyoung
    _ = δ * (X + Y) + 2 * δ + K ^ 2 * a ^ 2 / (4 * δ) := by dsimp [x]; ring
    _ ≤ δ * (X + Y) + 2 * δ * a ^ 2 + K ^ 2 * a ^ 2 / (4 * δ) := by
      have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
      linarith only [mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 2 * δ by positivity)]
    _ = _ := by ring

/-- Backward iteration of a doubling recurrence. The two geometric factors record the
attenuation of the terminal value and the amplification of the error, respectively. -/
theorem center_iterate_displacement (X : ℕ → ℝ) (ρ b E : ℝ) (hρ : 0 ≤ ρ) (M : ℕ)
    (hstep : ∀ j < M, X j ≤ ρ * X (j + 1) + E * b ^ j) :
    X 0 ≤ ρ ^ M * X M + E * ∑ j ∈ Finset.range M, (ρ * b) ^ j := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstart := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    apply hstart.trans
    rw [Finset.sum_range_succ, pow_succ]
    have hlast := mul_le_mul_of_nonneg_left (hstep M (Nat.lt_succ_self M))
      (pow_nonneg hρ M)
    rw [mul_add] at hlast
    rw [mul_pow]
    linarith only [hlast]

/-- The finite displacement bound after absorbing the log error, with the terminal displacement
retained explicitly. `b` is the factor `2 ^ γ` in the error before absorption. -/
theorem center_iterate_log_displacement (A p ρ₂ ρ₃ b : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hρ₂ : 0 ≤ ρ₂) (hρ : ρ₂ < ρ₃) (hb : 1 ≤ b) (hcontract : ρ₃ * b ^ 2 < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ → ℝ) (M : ℕ) (a : ℝ), 1 ≤ a →
      (∀ j ≤ M, 0 ≤ X j) →
      (∀ j < M, X j ≤ ρ₂ * X (j + 1) +
        A * (a * b ^ j) * (1 + Real.log (2 + X j + X (j + 1))) ^ p) →
      X 0 ≤ ρ₃ ^ M * X M + C * a ^ 2 := by
  have hρ₃ : 0 < ρ₃ := hρ₂.trans_lt hρ
  let δ := (ρ₃ - ρ₂) / (2 * (1 + ρ₃))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hρ) (by positivity)
  have hδbound : δ * (1 + ρ₃) = (ρ₃ - ρ₂) / 2 := by
    dsimp [δ]
    field_simp
  have hδlt : δ < 1 := by
    have hmul := mul_nonneg hδ.le hρ₃.le
    have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
    have hr : ρ₃ < 1 := (le_mul_of_one_le_right hρ₃.le hb2).trans_lt hcontract
    linarith only [show δ + δ * ρ₃ = (ρ₃ - ρ₂) / 2 by simpa only [mul_add, mul_one] using hδbound,
      hmul, hr, hρ₂]
  have hδratio : ρ₂ + δ ≤ (1 - δ) * ρ₃ := by
    linarith only [show δ + δ * ρ₃ = (ρ₃ - ρ₂) / 2 by simpa only [mul_add, mul_one] using hδbound,
      hρ]
  obtain ⟨E, hE, herror⟩ := center_absorb_log_error A p δ hA hp hδ
  let E' := E / (1 - δ)
  have hE' : 0 < E' := div_pos hE (sub_pos.mpr hδlt)
  let q := ρ₃ * b ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : 0 < 1 - q := sub_pos.mpr hcontract
  refine ⟨E' / (1 - q), div_pos hE' hq', fun X M a ha hX hstep => ?_⟩
  have hstep' (j : ℕ) (hj : j < M) :
      X j ≤ ρ₃ * X (j + 1) + (E' * a ^ 2) * (b ^ 2) ^ j := by
    have hab : 1 ≤ a * b ^ j := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb)
    have he := herror (a * b ^ j) (X j) (X (j + 1)) hab (hX j hj.le) (hX (j + 1) hj)
    have hs := (hstep j hj).trans (add_le_add_right he _)
    have hr := mul_le_mul_of_nonneg_right hδratio (hX (j + 1) hj)
    have hscaled : X j * (1 - δ) ≤ (1 - δ) * (ρ₃ * X (j + 1)) + E * (a * b ^ j) ^ 2 := by
      linarith only [hs, hr]
    calc
      X j ≤ ((1 - δ) * (ρ₃ * X (j + 1)) + E * (a * b ^ j) ^ 2) / (1 - δ) :=
        (le_div_iff₀ (sub_pos.mpr hδlt)).mpr hscaled
      _ = _ := by
        dsimp [E']
        rw [add_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hδlt.ne')]
        rw [← pow_mul, Nat.mul_comm 2 j, pow_mul]
        rw [div_eq_mul_inv]
        ring
  refine (center_iterate_displacement X ρ₃ (b ^ 2) (E' * a ^ 2) hρ₃.le M hstep').trans ?_
  have hsum : ∑ j ∈ Finset.range M, q ^ j ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hq').mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hq _)
  change ρ₃ ^ M * X M + (E' * a ^ 2) * ∑ j ∈ Finset.range M, q ^ j ≤ _
  calc
    _ ≤ ρ₃ ^ M * X M + (E' * a ^ 2) * (1 - q)⁻¹ := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

end FPPCurvature
