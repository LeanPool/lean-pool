/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Precision
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget

/-! # Complexity of a product of exponentially many factors

One application of growth covers the product geometry and the Lipschitz
loss of taking the coordinate observations. The second application
adjoins the fixed fiber. All these quantities are *logarithmic* budgets.
-/

@[expose] public section
noncomputable section
open Real OAI.Erdos3

namespace Chowla.Direct.ProductScale

/-- Polynomial upper bound for the cost of a product construction. -/
def growth (x : ℝ) : ℝ := x + (x + 2) ^ 2 + (x ^ 2 + x + 3) ^ 2

theorem le_growth (x : ℝ) : x ≤ growth x :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem geometry {x : ℝ} (hx : 0 ≤ x) : (x + 2) ^ 2 ≤ growth x :=
  (le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem readout {x : ℝ} (hx : 0 ≤ x) : (x + 2) ^ 2 + (x ^ 2 + x + 3) ^ 2 ≤ growth x := by
  unfold growth
  rw [add_assoc x]
  exact le_add_of_nonneg_left hx

theorem projection {x : ℝ} (hx : 0 ≤ x) : (x ^ 2 + x + 3) ^ 2 ≤ growth x :=
  le_add_of_nonneg_left (add_nonneg hx (sq_nonneg _))

/-- Starting complexity accounting for the two factors and the dimension parameter. -/
def initial (q q₀ : ℝ) (m : ℕ) := q + q₀ + m + 2

/-- Budget absorbing two successive product constructions. -/
def total (x : ℝ) := x + growth x + growth (growth x) + 10

/-- Size allowance for tests lifted to the product geometry. -/
def liftedSize (q q₀ x : ℝ) : ℕ :=
  Minimax.testSize q (exp q₀) * (⌈exp (growth x + growth (growth x))⌉₊ + 1)

theorem initial_bounds {q q₀ : ℝ} (hq : 2 ≤ q) (h₀ : 0 ≤ q₀) (m : ℕ) :
    let x := initial q q₀ m
    2 ≤ x ∧ q ≤ x ∧ q₀ ≤ x ∧ (m : ℝ) ≤ x := by
  dsimp only [initial]
  have hm := Nat.cast_nonneg (α := ℝ) m
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem total_bounds {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ total x ∧ growth (growth x) ≤ total x := by
  have h := le_growth x
  have h' := le_growth (growth x)
  unfold total
  exact ⟨by linarith, by linarith⟩

theorem liftedSize_bounds {x q q₀ : ℝ} (hx : 0 ≤ x) (hq : q ≤ x) (h₀ : q₀ ≤ x) :
    1 ≤ liftedSize q q₀ x ∧ (liftedSize q q₀ x : ℝ) ≤ exp (total x) := by
  obtain ⟨hQ, _, hu⟩ := Minimax.testSize_bounds q (exp_pos q₀).le
  unfold liftedSize
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _), ?_⟩
  let y := growth x + growth (growth x)
  have h₁ : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have h₂ : 1 ≤ exp y := one_le_exp_iff.mpr
    (add_nonneg (hx.trans (le_growth x)) (hx.trans ((le_growth x).trans (le_growth _))))
  have hQ' : (Minimax.testSize q (exp q₀) : ℝ) ≤ exp (x + 6) := by
    rw [exp_add x 6]
    have h6 : (6 : ℝ) ≤ exp 6 := by linarith [add_one_le_exp (6 : ℝ)]
    linarith only [hu, exp_le_exp.mpr hq, exp_le_exp.mpr h₀, h₁,
      mul_le_mul_of_nonneg_left h6 (exp_pos x).le]
  have hR : (⌈exp y⌉₊:ℝ) + 1 ≤ exp (y + 4) := by
    rw [exp_add y 4]
    have h4 : (4 : ℝ) ≤ exp 4 := by linarith [add_one_le_exp (4 : ℝ)]
    linarith only [h₂, Nat.ceil_lt_add_one (exp_pos y).le,
      mul_le_mul_of_nonneg_left h4 (exp_pos y).le]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  refine (mul_le_mul hQ' hR (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  unfold y total
  ring

/-- One exponent depending only on the original precision q₀ covers
both the model parameters and the enlarged testing size. -/
theorem bound (q₀ : ℝ) (h₀ : 0 ≤ q₀) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ}, 2 ≤ q → (m : ℝ) ≤ 5 * exp (2 * q) →
      total (initial q q₀ m) ≤ exp ((q + d) ^ d) := by
  let X : Polynomial ℕ := Polynomial.X
  let G (Y : Polynomial ℕ) := Y + (Y + 2) ^ 2 + (Y ^ 2 + Y + 3) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + G X + G (G X) + 10)
  let d := 3 * C + ⌈q₀⌉₊ + 10
  have hd : 2 ≤ d := by unfold d; omega
  refine ⟨d, hd, ?_⟩
  intro q m hq hm
  let x := initial q q₀ m
  have hx : 0 ≤ x := by unfold x initial; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ : total x ≤ (x + C) ^ C := by
    simpa [total, growth, X, G, Polynomial.eval₂_pow] using hbudget x hx
  have h₂ : x + C ≤ exp (3 * q + q₀ + C + 7) := by
    have he : 1 ≤ exp (2 * q) := one_le_exp_iff.mpr (by linarith)
    have hQ : 0 ≤ q + q₀ + C + 2 := by linarith [Nat.cast_nonneg (α:=ℝ) C]
    rw [show 3 * q + q₀ + C + 7 = q + q₀ + C + 7 + 2 * q by ring, exp_add]
    unfold x initial
    linarith only [hm, le_mul_of_one_le_right hQ he,
      mul_le_mul_of_nonneg_right (add_one_le_exp (q + q₀ + C + 7)) (exp_pos (2 * q)).le,
      exp_pos (2 * q)]
  have h₃ : (C : ℝ) * (3 * q + q₀ + C + 7) ≤ (q + d) ^ d := by
    have hd' : 3 * (C : ℝ) + q₀ + 10 ≤ d := by
      unfold d
      push_cast
      linarith [Nat.le_ceil q₀]
    have hc : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
    have hy : 1 ≤ q + d := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ hy hd)
    calc
      _ ≤ (C : ℝ) * (3 * (q + d)) := mul_le_mul_of_nonneg_left (by linarith) hc
      _ = (3 * C) * (q + d) := by ring
      _ ≤ (q + d) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ C).trans ?_)
  rw [← exp_natCast_mul]
  exact exp_le_exp.mpr h₃

end Chowla.Direct.ProductScale
