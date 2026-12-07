/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedTransition
public import LeanPool.FiniteStateNormality.Agafonov.PositiveGambler

/-! Fair finite-state capital relative to a fixed Bernoulli letter law.
The multipliers in this superclass are real; rational wagers are a separate subclass. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators
noncomputable section

/-- Nonnegative fair multipliers. Finiteness is imposed only at finite-state endpoints. -/
structure WeightedGambler {b : ℕ} (α : LetterDistribution b) (Q : Type*) where
  /-- State transition after reading one letter. -/
  step : Q → Fin b → Q
  /-- Initial control state before any letters are read. -/
  start : Q
  /-- Nonnegative multiplier applied to capital on the given state and letter. -/
  factor : Q → Fin b → ℝ
  factor_nonneg : ∀ q a, 0 ≤ factor q a
  fair : ∀ q, ∑ a, α.prob a * factor q a = 1

namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- Selector carrying only the weighted gambler's control transitions. -/
def machine (G : WeightedGambler α Q) : Selector (Fin b) Q where
  step := G.step
  start := G.start
  keep _ := false

/-- State reached after reading a finite word from a given control state. -/
abbrev run (G : WeightedGambler α Q) := G.machine.run

/-- Capital multiplier of a finite word from a given control state. -/
def capital (G : WeightedGambler α Q) (q : Q) : List (Fin b) → ℝ
  | [] => 1
  | a :: w => G.factor q a * G.capital (G.step q a) w

/-- Strict positivity is useful for logarithms, but is not part of the gambler definition. -/
def Positive (G : WeightedGambler α Q) : Prop := ∀ q a, 0 < G.factor q a

/-- The corresponding wager is the probability mass placed on a symbol. -/
def wager (G : WeightedGambler α Q) (q : Q) (a : Fin b) : ℝ := α.prob a * G.factor q a

/-- ADSD's rational-wager restriction concerns wagers, not real payoff multipliers. -/
def RationalWagers (G : WeightedGambler α Q) : Prop :=
  ∀ q a, ∃ r : ℚ, (r : ℝ) = G.wager q a

theorem capital_nonneg (G : WeightedGambler α Q) (q : Q) (w : List (Fin b)) :
    0 ≤ G.capital q w := by
  induction w generalizing q with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (G.factor_nonneg q a) (ih _)

theorem capital_pos (G : WeightedGambler α Q) (hG : G.Positive) (q : Q)
    (w : List (Fin b)) : 0 < G.capital q w := by
  induction w generalizing q with
  | nil => exact zero_lt_one
  | cons a w ih => exact mul_pos (hG q a) (ih _)

theorem capital_append (G : WeightedGambler α Q) (q : Q) (u v : List (Fin b)) :
    G.capital q (u ++ v) = G.capital q u * G.capital (G.run q u) v := by
  induction u generalizing q with
  | nil => simp [capital, run, Selector.run]
  | cons a u ih => simp [capital, run, machine, Selector.run, ih, mul_assoc]

theorem capital_prefix_succ (G : WeightedGambler α Q) (x : ℕ → Fin b) (q : Q) (n : ℕ) :
    G.capital q (prefixList x (n + 1)) = G.capital q (prefixList x n) *
      G.factor (G.run q (prefixList x n)) (x n) := by
  rw [prefix_add, capital_append]
  simp [prefixList, capital]

/-- Exact weighted martingale identity at every finite history. -/
theorem weighted_sum_capital_next (G : WeightedGambler α Q) (q : Q) (u : List (Fin b)) :
    (∑ a, α.prob a * G.capital q (u ++ [a])) = G.capital q u := by
  simp only [capital_append, capital, mul_one]
  simp_rw [mul_left_comm (α.prob _) (G.capital q u), ← Finset.mul_sum, G.fair, mul_one]

theorem eventual_zero_of_zero_prefix (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (N : ℕ) (hN : G.capital G.start (prefixList x N) = 0) :
    ∀ n : ℕ, N ≤ n → G.capital G.start (prefixList x n) = 0 := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add, capital_append, hN, zero_mul]

/-- Fairness bounds the expected log multiplier from above by zero. -/
theorem meanLog_nonpos (G : WeightedGambler α Q) (q : Q)
    (hpos : ∀ a, 0 < G.factor q a) :
    (∑ a, α.prob a * Real.log (G.factor q a)) ≤ 0 := by
  calc
    _ ≤ ∑ a, α.prob a * (G.factor q a - 1) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (hpos a)) (α.nonneg a)
    _ = 0 := by simp [mul_sub, Finset.sum_sub_distrib, G.fair, α.sum_eq_one]

/-- Full support makes the log inequality strict at any nonneutral positive state. -/
theorem meanLog_neg (G : WeightedGambler α Q) (hα : α.FullSupport) (q : Q)
    (hpos : ∀ a, 0 < G.factor q a) (hbad : ∃ a, G.factor q a ≠ 1) :
    (∑ a, α.prob a * Real.log (G.factor q a)) < 0 := by
  obtain ⟨a, ha⟩ := hbad
  calc
    _ < ∑ a, α.prob a * (G.factor q a - 1) := by
      apply Finset.sum_lt_sum
      · intro c _
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hpos c)) (α.nonneg c)
      · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (Real.log_lt_sub_one_of_pos (hpos a) ha) (hα a)⟩
    _ = 0 := by simp [mul_sub, Finset.sum_sub_distrib, G.fair, α.sum_eq_one]

/-- Eventual constant capital includes the value left by arbitrary transient bets. -/
def EventuallyConstant (G : WeightedGambler α Q) (x : ℕ → Fin b) : Prop :=
  ∃ N, ∀ n, N ≤ n → G.capital G.start (prefixList x n) = G.capital G.start (prefixList x N)

/-- Whether capital is eventually bounded above by an exponentially decreasing sequence. -/
def ExponentialLoss (G : WeightedGambler α Q) (x : ℕ → Fin b) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    G.capital G.start (prefixList x n) ≤ r ^ n

/-- Whether capital exceeds an exponentially growing threshold infinitely often. -/
def FrequentExponentialGain (G : WeightedGambler α Q) (x : ℕ → Fin b) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ r ^ n ≤ G.capital G.start (prefixList x n)

end WeightedGambler
end
end Agafonov
