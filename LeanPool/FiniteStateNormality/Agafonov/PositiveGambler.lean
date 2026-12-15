/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Selector
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive Gambler
-/

@[expose] public section

namespace Agafonov
open scoped BigOperators
noncomputable section

/-- A strictly positive fair finite-state betting model.
Finiteness of the state space is supplied when a finite-state theorem needs it. -/
structure PositiveGambler (α : Type u) (Q : Type v) [Fintype α] where
  /-- Next control state after reading a symbol. -/
  step : Q → α → Q
  /-- Initial control state before the first letter. -/
  start : Q
  /-- Strictly positive capital multiplier on a state and symbol. -/
  factor : Q → α → ℝ
  factor_pos : ∀ q a, 0 < factor q a
  fair : ∀ q, ∑ a, factor q a = Fintype.card α

namespace PositiveGambler
variable {α : Type u} {Q : Type v} {R : Type w} [Fintype α]

/-- Run the control transitions on a finite word from the given state. -/
def run (G : PositiveGambler α Q) (q : Q) (u : List α) : Q := List.foldl G.step q u

/-- Multiply the wager factors of a word from unit capital. -/
def capital (G : PositiveGambler α Q) (q : Q) : List α → ℝ
  | [] => 1
  | a :: u => G.factor q a * G.capital (G.step q a) u

theorem capital_pos (G : PositiveGambler α Q) (q : Q) (u : List α) :
    0 < G.capital q u := by
  induction u generalizing q with
  | nil => exact zero_lt_one
  | cons a u ih => exact mul_pos (G.factor_pos q a) (ih (G.step q a))

theorem capital_append (G : PositiveGambler α Q) (q : Q) (u v : List α) :
    G.capital q (u ++ v) = G.capital q u * G.capital (G.run q u) v := by
  induction u generalizing q with
  | nil => simp [capital, run]
  | cons a u ih => simp [capital, run, ih, mul_assoc]

/-- Lift a betting strategy through an oblivious selector, betting neutrally elsewhere. -/
def lift (M : Selector α Q) (G : PositiveGambler α R) : PositiveGambler α (Q × R) where
  step qr a := (M.step qr.1 a, if M.keep qr.1 then G.step qr.2 a else qr.2)
  start := (M.start, G.start)
  factor qr a := if M.keep qr.1 then G.factor qr.2 a else 1
  factor_pos qr a := by cases M.keep qr.1 <;> simp [G.factor_pos]
  fair qr := by cases M.keep qr.1 <;> simp [G.fair]

/-- The lift preserves capital exactly on every finite input word. -/
theorem capital_lift (M : Selector α Q) (G : PositiveGambler α R)
    (q : Q) (r : R) (u : List α) :
    (lift M G).capital (q, r) u = G.capital r (M.select q u) := by
  induction u generalizing q r with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q
    · simp only [capital, lift, Selector.select, h, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ih _ _
    · simp only [capital, lift, Selector.select, h, ↓reduceIte]
      exact congrArg (G.factor r a * ·) (ih _ _)

/-- Fairness gives total capital equal to the number of words of each fixed length. -/
theorem sum_capital (G : PositiveGambler α Q) (q : Q) (n : ℕ) :
    (∑ w : Fin n → α, G.capital q (List.ofFn w)) = (Fintype.card α : ℝ) ^ n := by
  induction n generalizing q with
  | zero => simp [capital]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons,
      capital]
    simp_rw [← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, G.fair, pow_succ, mul_comm]

/-- A state-independent upper bound obtained by summing capital over all states. -/
def envelope [Fintype Q] (G : PositiveGambler α Q) (u : List α) : ℝ :=
  ∑ q, G.capital q u

theorem capital_le_envelope [Fintype Q] (G : PositiveGambler α Q) (q : Q) (u : List α) :
    G.capital q u ≤ G.envelope u := by
  exact Finset.single_le_sum (fun r _ => le_of_lt (G.capital_pos r u)) (Finset.mem_univ q)

theorem envelope_pos [Fintype Q] (G : PositiveGambler α Q) (u : List α) :
    0 < G.envelope u :=
  lt_of_lt_of_le (G.capital_pos G.start u) (G.capital_le_envelope G.start u)

theorem sum_envelope [Fintype Q] (G : PositiveGambler α Q) (n : ℕ) :
    (∑ w : Fin n → α, G.envelope (List.ofFn w)) =
      (Fintype.card Q : ℝ) * (Fintype.card α : ℝ) ^ n := by
  simp only [envelope]
  rw [Finset.sum_comm]
  simp [sum_capital]

/-- Finite concavity bound, proved directly from `log t ≤ t - 1`. -/
theorem sum_log_le_of_sum_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) (a : ℝ)
    (hf : ∀ i, 0 < f i) (ha : 0 < a)
    (hsum : ∑ i, f i = (Fintype.card ι : ℝ) * a) :
    (∑ i, Real.log (f i)) ≤ (Fintype.card ι : ℝ) * Real.log a := by
  have hi (i : ι) : Real.log (f i) ≤ Real.log a + f i / a - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i) ha)
    rw [Real.log_div (ne_of_gt (hf i)) (ne_of_gt ha)] at h
    linarith
  calc
    (∑ i, Real.log (f i)) ≤ ∑ i, (Real.log a + f i / a - 1) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = (Fintype.card ι : ℝ) * Real.log a := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum]
      simp [ha.ne']

/-- The average log of the state-independent envelope is bounded by log state-count. -/
theorem sum_log_envelope_le [Fintype Q] (G : PositiveGambler α Q) (n : ℕ) :
    (∑ w : Fin n → α, Real.log (G.envelope (List.ofFn w))) ≤
      (Fintype.card α : ℝ) ^ n * Real.log (Fintype.card Q) := by
  have hQ : 0 < (Fintype.card Q : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨G.start⟩
  have hsum : (∑ w : Fin n → α, G.envelope (List.ofFn w)) =
      (Fintype.card (Fin n → α) : ℝ) * (Fintype.card Q : ℝ) := by
    rw [G.sum_envelope]
    simp [mul_comm]
  simpa [Fintype.card_fun] using sum_log_le_of_sum_eq
    (fun w : Fin n → α => G.envelope (List.ofFn w))
    (Fintype.card Q) (fun w => G.envelope_pos _) hQ hsum

end PositiveGambler
end
end Agafonov
