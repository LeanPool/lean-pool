/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PencilFive
public import LeanPool.Gichev.Extension.ConeBounds

/-!
# Explicit parameter bounds for harmonic quintics
-/

@[expose] public section

noncomputable section
namespace Conic.Five

/-- The larger possible sum of the two normalized cone coefficients. -/
def plus := 1 + 2 * Real.sqrt 2
/-- The smaller possible sum of the two normalized cone coefficients. -/
def minus := 1 - 2 * Real.sqrt 2
/-- The plus branch of the quadratic formula for a cone coefficient with sum `s`. -/
def A₀ (s : ℝ) := (s+√(s ^ 2 + 28 * s + 52)) / 2
/-- The minus branch of the quadratic formula for a cone coefficient with sum `s`. -/
def B₀ (s : ℝ) := (s-√(s ^ 2 + 28 * s + 52)) / 2

theorem signs_s {s : ℝ} : s ^ 2 = 2 * s + 7 ↔ s = plus ∨ s = minus := by
  have hh : (s - plus) * (s - minus) = s ^ 2 - 2 * s - 7 := by
    unfold plus minus
    linear_combination -4 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  constructor
  · intro h
    have hr := mul_eq_zero.mp (show (s - plus) * (s - minus) = 0 by linarith)
    rcases hr with h'|h'
    · left; linarith
    · right; linarith
  · rintro (h|h)
    · rw [show s - plus = 0 by linarith, zero_mul] at hh
      linarith
    rw [show s - minus = 0 by linarith, mul_zero] at hh
    linarith

theorem ordered {s : ℝ} (h : s = plus ∨ s = minus) :
    Roots (A₀ s) (B₀ s) ∧ 0 < A₀ s ∧ B₀ s < 0 := by
  have eq := signs_s.mpr h
  have hl : -183 / 100 < s := by by_contra! h'; nlinarith [sq_nonneg (s + 183 / 100)]
  have he := Real.sq_sqrt (show 0 ≤ s ^ 2 + 28 * s + 52 by nlinarith)
  have hn := Real.sqrt_nonneg (s ^ 2 + 28 * s + 52)
  have h₁ : s < √(s ^ 2 + 28 * s + 52) := by
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (hn.trans hc) hn)]
  have h₂ : -s < √(s ^ 2 + 28 * s + 52) := by
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (hn.trans hc) hn)]
  unfold A₀ B₀ Roots
  exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, by linarith⟩

theorem Roots.list {a b : ℝ} (h : Roots a b) :
    ∃ s, (s = plus ∨ s = minus) ∧ ((a = A₀ s ∧ b = B₀ s) ∨ (a = B₀ s ∧ b = A₀ s)) := by
  have eq : (a + b) ^ 2 + 28 * (a + b) + 52 = (a - b) ^ 2 := by nlinarith [h.2]
  refine ⟨a + b, signs_s.mp h.1, ?_⟩
  unfold A₀ B₀
  rw [eq, Real.sqrt_sq_eq_abs]
  rcases le_total b a with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    left; constructor <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    right; constructor <;> ring

theorem a_bounds : 8 < A₀ plus ∧ A₀ plus < 9 ∧ 1 / 10 < A₀ minus ∧ A₀ minus < 11 / 100 := by
  have sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : 0 ≤ √2 := Real.sqrt_nonneg _
  have l : 1.41421 < √2 := by by_contra! h'; nlinarith [mul_nonneg (sub_nonneg.mpr h') h]
  have r : √2 < 1.41422 := by by_contra! h'; nlinarith [sq_nonneg (√2 - 1.41422)]
  have h₁ : 3.82842 < plus ∧ plus < 3.82844 := by unfold plus; constructor <;> linarith
  have h₂ : -1.82844 < minus ∧ minus < -1.82842 := by unfold minus; constructor <;> linarith
  have eq₁ := signs_s.mpr (Or.inl (rfl : plus = plus))
  have eq₂ := signs_s.mpr (Or.inr (rfl : minus = minus))
  have sp := Real.sq_sqrt (show 0 ≤ plus ^ 2 + 28 * plus + 52 by linarith [h₁.1])
  have sm := Real.sq_sqrt (show 0 ≤ minus ^ 2 + 28 * minus + 52 by linarith [h₂.1])
  have p := Real.sqrt_nonneg (plus ^ 2 + 28 * plus + 52)
  have m := Real.sqrt_nonneg (minus ^ 2 + 28 * minus + 52)
  have lo : 12.5 < √(plus ^ 2 + 28 * plus + 52) := by
    by_contra! hh
    nlinarith only [sp, h₁.1, eq₁, hh, mul_nonneg (sub_nonneg.mpr hh) p]
  have up : √(plus ^ 2 + 28 * plus + 52) < 14 := by
    by_contra! hh
    nlinarith only [sp, h₁.2, eq₁, hh, sq_nonneg (√(plus ^ 2 + 28 * plus + 52) - 14)]
  have lm : 2.03 < √(minus ^ 2 + 28 * minus + 52) := by
    by_contra! hh
    nlinarith only [sm, h₂.1, eq₂, hh, mul_nonneg (sub_nonneg.mpr hh) m]
  have um : √(minus ^ 2 + 28 * minus + 52) < 2.048 := by
    by_contra! hh
    nlinarith only [sm, h₂.2, eq₂, hh, sq_nonneg (√(minus ^ 2 + 28 * minus + 52) - 2.048)]
  unfold A₀
  exact ⟨by linarith [h₁.1], by linarith [h₁.2], by linarith [h₂.1], by linarith [h₂.2]⟩
end Conic.Five
end
