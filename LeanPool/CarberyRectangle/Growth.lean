/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Schedule
public import LeanPool.CarberyRectangle.Extrema
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! The number of assigned fields gives a bound for three iterated
logarithms. Bracketing uses the first level whose guaranteed density is
below the requested density. No monotonicity of the example densities is needed. -/

@[expose] public section
namespace Carbery
open Real

/-- Order of the final field in the construction for parameter `s`. -/
def fieldOrder (s : ℕ) : ℕ := 3 ^ (2 ^ Schedule.before s (3 ^ s))

theorem fieldOrder_pos (s : ℕ) : 0 < fieldOrder s := by unfold fieldOrder; positivity

theorem index_lt_fieldOrder {s : ℕ} (hs : 0 < s) : s < fieldOrder s :=
  (Schedule.s_le_height s hs).trans_lt <|
    ((Schedule.before s (3 ^ s)).lt_two_pow_self).trans
      (Nat.lt_pow_self (by decide : 1 < 3))

/-- A uniform upper bound for the triple logarithm up to the next field size. -/
theorem triple_log_le {x : ℝ} (h₀ : 0 < x) (h₁ : 0 < log x) (h₂ : 0 < log (log x))
    (s : ℕ) (hx : x ≤ 12 * (fieldOrder s : ℝ)) :
    log (log (log x)) ≤ 23 * (3 : ℝ) ^ s := by
  let d := Schedule.before s (3 ^ s)
  let P := (3 : ℕ) ^ s
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0 < 3))
  have hsP : s ≤ 3 ^ P := (s.lt_pow_self (by decide : 1 < 3)).le.trans
    (P.lt_pow_self (by decide : 1 < 3)).le
  have hd : (d : ℝ) ≤ 3 * (3 : ℝ) ^ P := by
    have h : d ≤ 3 * 3 ^ P := by
      have e := Schedule.height_le s (3 ^ s)
      change d ≤ 2 * s + 3 ^ P at e
      omega
    exact_mod_cast h
  have htwo : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hpow : (1 : ℝ) ≤ 3 ^ P := one_le_pow₀ (by norm_num)
  have hlog₁ : log x ≤ 15 * (2 : ℝ) ^ d := by
    apply (Real.log_le_log h₀ hx).trans
    change log (12 * ((3 ^ (2 ^ d) : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have h := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 12)
    have g := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ 2 ^ d by positivity)]
  have hlog₂ : log (log x) ≤ 21 * (3 : ℝ) ^ P := by
    apply (Real.log_le_log h₁ hlog₁).trans
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 15)
    have g := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]
  apply (Real.log_le_log h₂ hlog₂).trans
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21)
  have g := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3)
  have hP' : (P : ℝ) = (3 : ℝ) ^ s := by simp [P]
  rw [← hP']
  nlinarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg P)]

/-- The threshold also makes all iterated logarithms used in denominators positive. -/
noncomputable def smallDensity : ℝ :=
  min (1 / (12 * (fieldOrder 1 : ℝ))) (1 / exp (exp (exp 1)))

theorem smallDensity_pos : 0 < smallDensity := by
  have := fieldOrder_pos 1
  unfold smallDensity
  positivity

theorem smallDensity_le_one : smallDensity ≤ 1 := by
  apply (min_le_right _ _).trans
  apply (div_le_iff₀ (Real.exp_pos _)).2
  simpa using (Real.one_le_exp (by positivity : (0 : ℝ) ≤ exp (exp 1)))

theorem small_logs {α : ℝ} (ha : 0 < α) (hsmall : α < smallDensity) :
    1 ≤ log (1 / α) ∧ 0 < log (log (log (1 / α))) := by
  have ht := hsmall.trans_le (min_le_right _ _)
  have hexp : exp (exp (exp 1)) < 1 / α := by
    apply (lt_div_iff₀ ha).2
    have h := (lt_div_iff₀ (Real.exp_pos _)).1 ht
    linarith
  have hL : exp (exp 1) < log (1 / α) := (Real.lt_log_iff_exp_lt (by positivity)).2 hexp
  have hLL : exp 1 < log (log (1 / α)) :=
    (Real.lt_log_iff_exp_lt ((exp_pos _).trans hL)).2 hL
  exact ⟨(Real.one_le_exp (by positivity)).trans hL.le,
    Real.log_pos ((Real.one_le_exp (by norm_num)).trans_lt hLL)⟩

/-- Pick a seed dense enough to dilute; the next level bounds `1/α` above. -/
theorem bracket {α : ℝ} (ha : 0 < α) (hsmall : α < smallDensity) :
    ∃ s : ℕ, 0 < s ∧ α ≤ 1 / (12 * (fieldOrder s:ℝ)) ∧
      1 / α ≤ 12 * (fieldOrder (s + 1):ℝ) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / α)
  have hkpos : 0 < k := by
    by_contra! hz
    have hzero : k = 0 := by omega
    simp [hzero] at hk
    linarith [one_div_pos.mpr ha]
  let p := fun j : ℕ ↦ 1 / (12 * (fieldOrder (j + 1):ℝ)) < α
  have hex : ∃ j, p j := by
    refine ⟨k, ?_⟩
    have hq : (k : ℝ) < fieldOrder (k + 1) := by
      exact_mod_cast (Nat.lt_succ_self k).trans (index_lt_fieldOrder (Nat.succ_pos _))
    have hqr : (0 : ℝ) < fieldOrder (k + 1) := by exact_mod_cast fieldOrder_pos _
    exact (div_lt_iff₀ (by positivity)).2 <| by
      have h := (div_lt_iff₀ ha).1
        (lt_of_lt_of_le hk (show (k : ℝ) ≤ 12 * (fieldOrder (k + 1) : ℝ) by linarith))
      linarith
  let s := Nat.find hex
  have hnext : p s := Nat.find_spec hex
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    have hbad : 1 / (12 * (fieldOrder 1:ℝ)) < α := by rw [he] at hnext; exact hnext
    exact (not_le_of_gt hbad) (hsmall.trans_le (min_le_left _ _)).le
  refine ⟨s, hs,?_,?_⟩
  · have e := Nat.find_min hex (m := s - 1) (by change s - 1 < s; omega)
    simpa only [p, Nat.sub_add_cancel hs, not_lt] using e
  · have hqr : (0 : ℝ) < fieldOrder (s + 1) := by exact_mod_cast fieldOrder_pos _
    apply (div_le_iff₀ ha).2
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * (fieldOrder (s + 1):ℝ))).1 hnext
    linarith

end Carbery
