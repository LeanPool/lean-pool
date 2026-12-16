/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat

/-! Counting the dyadic mark radii and extracting their dyadic divisibility. -/

public section

namespace FPPCurvature

theorem mem_markRadii_iff (h₀ : ℝ) (k r : ℕ) :
    r ∈ markRadii h₀ k ↔ ∃ j : ℕ, j ≤ k ∧ r = 2 ^ j * k ^ 19 ∧
      ((k : ℝ) ^ 20) ^ (1 - h₀ / 4) ≤ (r : ℝ) ∧ (r : ℝ) ≤ ((k : ℝ) ^ 20) ^ (1 - h₀ / 8) := by
  classical
  simp only [markRadii, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨j, hj, hr⟩, hlo, hhi⟩
    exact ⟨j, hj, hr.symm, hlo, hhi⟩
  · rintro ⟨j, hj, hr, hlo, hhi⟩
    exact ⟨⟨j, hj, hr.symm⟩, hlo, hhi⟩

private theorem mark_exponent_window (h : ℝ) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    let r : ℝ := ((2 ^ j * k ^ 19 : ℕ) : ℝ)
    (((k : ℝ) ^ 20) ^ (1 - h / 4) ≤ r ∧ r ≤ ((k : ℝ) ^ 20) ^ (1 - h / 8)) ↔
      (1 - 5 * h) * (Real.log k / Real.log 2) ≤ (j : ℝ) ∧
        (j : ℝ) ≤ (1 - 5 * h / 2) * (Real.log k / Real.log 2) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    ← Real.log_le_log_iff (x := (2 : ℝ) ^ j * (k : ℝ) ^ 19) (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat, ← mul_div_assoc,
    div_le_iff₀ h2, le_div_iff₀ h2]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith only [hlo, hhi]

private theorem mark_log_ratio_le (k : ℕ) :
    Real.log k / Real.log 2 ≤ (k : ℝ) := by
  have hpow : k ≤ 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpos : 0 < (2 : ℕ) ^ k := by positivity
      rw [pow_succ]
      omega
  by_cases hk : k = 0
  · simp [hk]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hl := Real.log_le_log hkR (show (k : ℝ) ≤ (2 : ℝ) ^ k by exact_mod_cast hpow)
  rw [Real.log_pow] at hl
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).2 hl

private theorem mark_card_eq (h : ℝ) (hh : 0 < h) (hh' : h < 1 / 10000)
    {k : ℕ} (hk : 0 < k) :
    let x := Real.log k / Real.log 2
    (markRadii h k).card = ⌊(1 - 5 * h / 2) * x⌋₊ + 1 - ⌈(1 - 5 * h) * x⌉₊ := by
  intro x
  let a := (1 - 5 * h) * x
  let b := (1 - 5 * h / 2) * x
  have hx : 0 ≤ x := div_nonneg (Real.log_natCast_nonneg k) (Real.log_nonneg (by norm_num))
  have hb : 0 ≤ b := mul_nonneg (by linarith only [hh']) hx
  have hb_le : b ≤ (k : ℝ) := by
    calc
      b ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith only [hh]) hx
      _ = x := one_mul x
      _ ≤ k := mark_log_ratio_le k
  have hset : markRadii h k = (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).image (fun j => 2 ^ j * k ^ 19) := by
    classical
    ext r
    rw [mem_markRadii_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl, hlo, hhi⟩
      obtain ⟨haj, hjb⟩ := (mark_exponent_window h hk j).1 ⟨hlo, hhi⟩
      exact ⟨j, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr haj, (Nat.le_floor_iff hb).mpr hjb⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨haj, hjb⟩ := Finset.mem_Icc.mp hj
      have hjb' := (Nat.le_floor_iff hb).mp hjb
      exact ⟨j, by exact_mod_cast hjb'.trans hb_le, rfl,
        (mark_exponent_window h hk j).mpr ⟨Nat.ceil_le.mp haj, hjb'⟩⟩
  have hinj : Function.Injective (fun j : ℕ => 2 ^ j * k ^ 19) :=
    fun _ _ he => (Nat.pow_right_injective (by decide : 1 < 2))
      (mul_right_cancel₀ (pow_ne_zero _ hk.ne') he)
  rw [hset, Finset.card_image_of_injective _ hinj, Nat.card_Icc]

theorem markRadii_card_le : ∃ C : ℝ, 0 < C ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 →
    ∀ k : ℕ, 2 ≤ k → ((markRadii h₀ k).card : ℝ) ≤ C * Real.log k := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 2, by positivity, ?_⟩
  intro h hh hh' k hk
  let x := Real.log k / Real.log 2
  let a := (1 - 5 * h) * x
  let b := (1 - 5 * h / 2) * x
  have hx : 1 ≤ x := (le_div_iff₀ h2).mpr (by
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hb : 0 ≤ b := mul_nonneg (by linarith only [hh']) (by linarith only [hx])
  have hwidth : b - a ≤ x := by
    have h := mul_le_mul_of_nonneg_right (show 5 * h / 2 ≤ 1 by linarith only [hh'])
      (show 0 ≤ x by linarith only [hx])
    dsimp [a, b]
    linarith only [h]
  rw [mark_card_eq h hh hh' (by omega : 0 < k)]
  change (↑(⌊b⌋₊ + 1 - ⌈a⌉₊) : ℝ) ≤ (2 / Real.log 2) * Real.log k
  rw [div_mul_eq_mul_div, mul_div_assoc]
  change (↑(⌊b⌋₊ + 1 - ⌈a⌉₊) : ℝ) ≤ 2 * x
  by_cases hab : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1
  · rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le hb, Nat.le_ceil a, hwidth, hx]
  · have hz : ⌊b⌋₊ + 1 - ⌈a⌉₊ = 0 := by omega
    rw [hz, Nat.cast_zero]
    linarith only [hx]

theorem markRadii_card_ge (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → c * Real.log k ≤ ((markRadii h₀ k).card : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := (5 * h₀ / 4) / Real.log 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp (1 / c))
  refine ⟨c, hc, max 2 m, ?_⟩
  intro k hk
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left _ _).trans hk)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hlarge : 1 ≤ c * Real.log k := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp <| (Real.le_log_iff_exp_le hkR).mpr <|
      hm.trans (by exact_mod_cast (le_max_right 2 m).trans hk)
  let x := Real.log k / Real.log 2
  let a := (1 - 5 * h₀) * x
  let b := (1 - 5 * h₀ / 2) * x
  have ha : 0 ≤ a := mul_nonneg (by linarith only [hh₀'])
    (div_nonneg (Real.log_natCast_nonneg k) h2.le)
  have hwidth : b - a = 2 * (c * Real.log k) := by
    dsimp [a, b, x, c]
    ring
  rw [mark_card_eq h₀ hh₀ hh₀' hkpos]
  change c * Real.log k ≤ (↑(⌊b⌋₊ + 1 - ⌈a⌉₊) : ℝ)
  have hsub : ⌊b⌋₊ + 1 ≤ (⌊b⌋₊ + 1 - ⌈a⌉₊) + ⌈a⌉₊ := by omega
  have hsubR : (⌊b⌋₊ : ℝ) + 1 ≤ ↑(⌊b⌋₊ + 1 - ⌈a⌉₊) + (⌈a⌉₊ : ℝ) := by
    exact_mod_cast hsub
  linarith only [Nat.ceil_lt_add_one ha, Nat.sub_one_lt_floor b, hwidth, hlarge, hsubR]

theorem pow_dvd_of_mem_markRadii (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (b : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) → 2 ^ b ∣ ℓ := by
  refine ⟨2 ^ (2 * (b + 1)), ?_⟩
  intro k hk r hr α hα ℓ hℓ
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : 0 < k := lt_of_lt_of_le (by positivity) hk
  obtain ⟨j, _, rfl, hlo, hhi⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hj := ((mark_exponent_window h₀ hkpos j).mp ⟨hlo, hhi⟩).1
  let x := Real.log k / Real.log 2
  have hx : 0 ≤ x := div_nonneg (Real.log_natCast_nonneg k) h2.le
  have hlarge : 2 * ((b : ℝ) + 1) ≤ x := by
    apply (le_div_iff₀ h2).mpr
    have hlog := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (2 * (b + 1)) ≤ (k : ℝ) by exact_mod_cast hk)
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hlog
  have hj' : b + 1 ≤ j := by
    have hhhalf : (1 / 2 : ℝ) ≤ 1 - 5 * h₀ := by linarith only [hh₀, hh₀']
    have hhalf := mul_le_mul_of_nonneg_right hhhalf hx
    have hjR : (b : ℝ) + 1 ≤ j := by linarith only [hlarge, hhalf, hj]
    exact_mod_cast hjR
  have hℓ' : (ℓ : ℝ) = α * (2 : ℝ) ^ j := by
    apply mul_right_cancel₀ (show ((k ^ 19 : ℕ) : ℝ) ≠ 0 by positivity)
    rw [hℓ]
    push_cast
    ring
  rcases hα with rfl | rfl
  · rw [one_mul] at hℓ'
    have hnat : ℓ = 2 ^ j := by exact_mod_cast hℓ'
    rw [hnat]
    exact pow_dvd_pow _ (by omega)
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [pow_succ] at hℓ'
    have heq : (ℓ : ℝ) = (2 : ℝ) ^ j' := by linarith only [hℓ']
    have hnat : ℓ = 2 ^ j' := by exact_mod_cast heq
    rw [hnat]
    exact pow_dvd_pow _ (by omega)

end FPPCurvature
