/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Final.Conic

/-!
# Bounds and signs for the normalized quadratic cone
-/

@[expose] public section

noncomputable section
namespace Conic
/-- First quadratic coefficient in the cubic factor of the quintic `U`. -/
def A (a b : ℝ) := a * (3 * a + b + 5)
/-- Third quadratic coefficient in the cubic factor of the quintic `U`. -/
def Cc (a b : ℝ) := 7 * a + b + 1
/-- Second quadratic coefficient in the cubic factor of the quintic `U`. -/
def B (a b : ℝ) := -3 * A a b - (3 * a + b + 6) * Cc a b
/-- Quintic built from the diagonal cone and the first coordinate. -/
def U (a b : ℝ) := F 0 a b (A a b) (B a b) (Cc a b)
/-- Companion quintic built from the same cone and the second coordinate. -/
def V (a b : ℝ) := F 1 a b (B b a) (A b a) (Cc b a)
/-- The diagonal quadratic form with coefficients `a`, `b` and one. -/
def cone (a b : ℝ) (z : Fin 3 → ℝ) := a * z 0 ^ 2 + b * z 1 ^ 2 + z 2 ^ 2

/-- Normalized cone parameters satisfying the sum and product laws on the positive-sum branch. -/
structure Plus (a b : ℝ) : Prop where
  ha : 1 < a
  hb : b < 0
  rel : (a + b) ^ 2 = 2 * (a + b) + 7
  prod : a * b = -7 * (a + b) - 13
  pos : 0 < a + b

theorem plus_exists : ∃ a b, Plus a b := by
  obtain ⟨a, b, ha, hb, h, p, hp, _⟩ := params
  exact ⟨a, b, ha, hb, h, p, hp⟩

theorem Plus.bounds {a b : ℝ} (p : Plus a b) :
    850 / 100 < a ∧ a < 851 / 100 ∧ -468 / 100 < b ∧ b < -467 / 100 := by
  have h₁ : 3828 / 1000 < a + b := by
    by_contra! h
    nlinarith [p.rel, p.pos, mul_nonneg (sub_nonneg.mpr h) p.pos.le]
  have h₂ : a + b < 3829 / 1000 := by
    by_contra! h
    nlinarith [p.rel, sq_nonneg (a + b - 3829 / 1000)]
  have l : -4679 / 1000 < b := by
    by_contra! h
    nlinarith [p.prod, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a by linarith [p.ha])]
  have r : b < -4678 / 1000 := by
    by_contra! h
    nlinarith [p.prod, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a by linarith [p.ha])]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Plus.signs {a b : ℝ} (p : Plus a b) :
    0 < A a b ∧ 0 < Cc a b ∧ 5 * A a b < -B a b ∧ 5 * Cc a b < -B a b ∧
    0 < B b a ∧ 0 < A b a ∧ Cc b a < -20 ∧ A b a < 3 := by
  obtain ⟨ha, ha', hb, hb'⟩ := p.bounds
  have hc : 50 < Cc a b := by unfold Cc; linarith
  have hf : Cc b a < -20 := by unfold Cc; linarith
  have hA : 0 < A a b := mul_pos (by linarith) (by linarith)
  have ht : A a b < 240 := by
    unfold A
    nlinarith [mul_pos (show 0 < a by linarith) (show 0 < (27 - (3 * a + b + 5)) by linarith)]
  have he : 0 < A b a := mul_pos_of_neg_of_neg p.hb (by linarith)
  have he' : A b a < 27 / 10 := by
    unfold A
    nlinarith [mul_pos (show 0 < -b by linarith) (show 0 < (3 * b + a + 5) + 54 / 100 by linarith)]
  refine ⟨hA, by linarith, ?_, ?_, ?_, he, hf, by linarith⟩
  · unfold B
    nlinarith [mul_pos (show 0 < (3 * a + b + 6) - 20 by linarith) (show 0 < Cc a b by linarith)]
  · unfold B
    nlinarith [mul_pos (show 0 < (3 * a + b + 6) - 20 by linarith) (show 0 < Cc a b by linarith)]
  · unfold B
    nlinarith [mul_pos (show 0 < (3 * b + a + 6) - 45 / 100 by linarith)
      (show 0 < -Cc b a by linarith)]
end Conic
end
