/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveGamblerRisk
public import Mathlib.Basic.ENNReal.BigOperators

/-! Source-faithful finite-alphabet KL divergence with a genuine infinity branch.
This module does not assert an identification with measure-theoretic `klDiv`. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators ENNReal
noncomputable section

namespace LetterDistribution
variable {b : ℕ}

open Classical in
/-- Base-two finite-alphabet KL. A positive numerator with a zero denominator
has infinite divergence; only the nonsingular branch uses a finite real sum. -/
def klBits (α β : LetterDistribution b) : ℝ≥0∞ :=
  if ∃ a, 0 < α.prob a ∧ β.prob a = 0 then ∞ else
    ENNReal.ofReal ((∑ a, α.prob a * Real.log (α.prob a / β.prob a)) / Real.log 2)

open Classical in
theorem klBits_eq_top_iff (α β : LetterDistribution b) :
    α.klBits β = ∞ ↔ ∃ a, 0 < α.prob a ∧ β.prob a = 0 := by
  simp [klBits]

open Classical in
/-- Zero reference coordinates contribute zero, rather than a spurious infinity,
when comparing a law with itself. -/
@[simp] theorem klBits_self (α : LetterDistribution b) : α.klBits α = 0 := by
  have hn : ¬ ∃ a, 0 < α.prob a ∧ α.prob a = 0 := by
    rintro ⟨a, hp, hz⟩
    exact (ne_of_gt hp) hz
  have he (a : Fin b) : α.prob a * Real.log (α.prob a / α.prob a) = 0 := by
    by_cases h : α.prob a = 0 <;> simp [h]
  simp only [klBits, ite_eq_right hn, he, Finset.sum_const_zero, zero_div, ENNReal.ofReal_zero]

open Classical in
theorem klBits_of_zero (α β : LetterDistribution b) (a : Fin b)
    (hα : 0 < α.prob a) (hβ : β.prob a = 0) : α.klBits β = ∞ :=
  (α.klBits_eq_top_iff β).mpr ⟨a, hα, hβ⟩

open Classical in
theorem klBits_of_fullSupport_right (α β : LetterDistribution b) (hβ : β.FullSupport) :
    α.klBits β = ENNReal.ofReal
      ((∑ a, α.prob a * Real.log (α.prob a / β.prob a)) / Real.log 2) := by
  rw [klBits, ite_eq_right]
  rintro ⟨a, _, hz⟩
  exact (ne_of_gt (hβ a)) hz

open Classical in
/-- Gibbs nonnegativity for the actual finite sum, before embedding it in ENNReal. -/
theorem klBits_finite_sum_nonneg (α β : LetterDistribution b)
    (hα : α.FullSupport) (hβ : β.FullSupport) :
    0 ≤ (∑ a, α.prob a * Real.log (α.prob a / β.prob a)) / Real.log 2 := by
  have hpoint (a : Fin b) : α.prob a * Real.log (β.prob a / α.prob a) ≤ β.prob a - α.prob a := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hβ a) (hα a))) (hα a).le
    have he : α.prob a * (β.prob a / α.prob a - 1) = β.prob a - α.prob a := by
      field_simp [ne_of_gt (hα a)]
    rwa [he] at h
  have hs : (∑ a, α.prob a * Real.log (β.prob a / α.prob a)) ≤ 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
    simpa only [Finset.sum_sub_distrib, β.sum_eq_one, α.sum_eq_one, sub_self] using h
  have he : (∑ a, α.prob a * Real.log (α.prob a / β.prob a)) =
      -(∑ a, α.prob a * Real.log (β.prob a / α.prob a)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Real.log_div (ne_of_gt (hα a)) (ne_of_gt (hβ a)),
      Real.log_div (ne_of_gt (hβ a)) (ne_of_gt (hα a))]
    ring
  rw [he]
  exact div_nonneg (neg_nonneg.mpr hs) (Real.log_pos (by norm_num)).le

open Classical in
/-- On the finite branch, full support makes the real-value projection the exact
KL sum: the ENNReal embedding has not clipped a negative number. -/
theorem klBits_toReal_of_ne_top (α β : LetterDistribution b) (hα : α.FullSupport)
    (hfin : α.klBits β ≠ ∞) :
    (α.klBits β).toReal = (∑ a, α.prob a * Real.log (α.prob a / β.prob a)) / Real.log 2 := by
  have hβ : β.FullSupport := by
    intro a
    apply lt_of_le_of_ne (β.nonneg a)
    intro h
    exact hfin (α.klBits_of_zero β a (hα a) h.symm)
  rw [α.klBits_of_fullSupport_right β hβ,
    ENNReal.toReal_ofReal (α.klBits_finite_sum_nonneg β hα hβ)]

end LetterDistribution

namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

open Classical in
/-- The existing fair multipliers induce an actual probability vector of wagers. -/
def wagerDistribution (G : WeightedGambler α Q) (q : Q) : LetterDistribution b where
  prob := G.wager q
  nonneg a := mul_nonneg (α.nonneg a) (G.factor_nonneg q a)
  sum_eq_one := G.fair q

open Classical in
/-- Extended cumulative-risk state contribution, allowing zero wagers. -/
def extendedStateRisk (G : WeightedGambler α Q) (q : Q) : ℝ≥0∞ :=
  α.klBits (G.wagerDistribution q)

open Classical in
/-- Sum over the actual pre-read state sequence, with ENNReal addition. -/
def extendedRisk (G : WeightedGambler α Q) (q : Q) : List (Fin b) → ℝ≥0∞
  | [] => 0
  | a :: w => G.extendedStateRisk q + G.extendedRisk (G.step q a) w

open Classical in
/-- Under full support, exactly the states with a zero multiplier have infinite risk. -/
theorem extendedStateRisk_eq_top_iff (G : WeightedGambler α Q) (hα : α.FullSupport) (q : Q) :
    G.extendedStateRisk q = ∞ ↔ ∃ a, G.factor q a = 0 := by
  rw [extendedStateRisk, LetterDistribution.klBits_eq_top_iff]
  simp only [wagerDistribution, wager, mul_eq_zero, ne_of_gt (hα _), false_or]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, hα a, ha⟩

open Classical in
/-- The finite branch agrees with the already checked real KL risk in bits. -/
theorem extendedStateRisk_of_positive (G : WeightedGambler α Q) (hG : G.Positive)
    (hα : α.FullSupport) (q : Q) :
    G.extendedStateRisk q = ENNReal.ofReal (G.stateRisk hG q) := by
  rw [extendedStateRisk, LetterDistribution.klBits_of_fullSupport_right]
  · rw [G.stateRisk_eq_KL hG hα q]
    congr 1
    simp only [wagerDistribution, ← mul_div_assoc, Finset.sum_div]
  · intro a
    exact mul_pos (hα a) (hG q a)

open Classical in
/-- Positivity in a reachable restriction suffices for the original state's finite risk. -/
theorem extendedStateRisk_restrict (G : WeightedGambler α Q) (root : Q)
    (q : {q : Q // G.machine.Reaches root q}) :
    (G.restrict root).extendedStateRisk q = G.extendedStateRisk q.val := rfl

open Classical in
@[simp] theorem extendedRisk_restrict (G : WeightedGambler α Q) (root : Q)
    (q : {q : Q // G.machine.Reaches root q}) (w : List (Fin b)) :
    (G.restrict root).extendedRisk q w = G.extendedRisk q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact congrArg (G.extendedStateRisk q.val + ·) (ih _)

open Classical in
theorem extendedRisk_restrict_start (G : WeightedGambler α Q) (root : Q)
    (w : List (Fin b)) :
    (G.restrict root).extendedRisk (G.restrict root).start w = G.extendedRisk root w :=
  G.extendedRisk_restrict root _ w

open Classical in
theorem extendedRisk_append (G : WeightedGambler α Q) (q : Q) (u v : List (Fin b)) :
    G.extendedRisk q (u ++ v) = G.extendedRisk q u + G.extendedRisk (G.run q u) v := by
  induction u generalizing q with
  | nil => simp [extendedRisk, run, Selector.run]
  | cons a u ih => simp [extendedRisk, run, machine, Selector.run, ih, add_assoc]

open Classical in
theorem extendedRisk_of_positive (G : WeightedGambler α Q) (hG : G.Positive)
    (hα : α.FullSupport) (q : Q) (w : List (Fin b)) :
    G.extendedRisk q w = ENNReal.ofReal (G.risk hG q w) := by
  induction w generalizing q with
  | nil => simp [extendedRisk]
  | cons a w ih =>
    rw [extendedRisk, G.extendedStateRisk_of_positive hG hα, ih, risk_cons,
      ENNReal.ofReal_add (G.stateRisk_nonneg hG _) (G.risk_nonneg hG _ _)]

open Classical in
/-- Infinite accumulated risk is absorbing under actual extended addition. -/
theorem extendedRisk_top_of_prefix (G : WeightedGambler α Q) (q : Q)
    (u v : List (Fin b)) (h : G.extendedRisk q u = ∞) : G.extendedRisk q (u ++ v) = ∞ := by
  rw [G.extendedRisk_append, h, top_add]

open Classical in
/-- The natural extended exponential for a strictly positive γ: its value at
infinite risk is zero. No convention at γ=0 or γ<0 is imposed. -/
def riskBudget (γ : ℝ) (_hγ : 0 < γ) (R : ℝ≥0∞) : ℝ :=
  if R = ∞ then 0 else (2 : ℝ) ^ (-γ * R.toReal)

open Classical in
@[simp] theorem riskBudget_top (γ : ℝ) (hγ : 0 < γ) : riskBudget γ hγ ∞ = 0 := by
  simp [riskBudget]

open Classical in
theorem riskBudget_ofReal (γ : ℝ) (hγ : 0 < γ) (R : ℝ) (hR : 0 ≤ R) :
    riskBudget γ hγ (ENNReal.ofReal R) = (2 : ℝ) ^ (-γ * R) := by
  simp [riskBudget, ENNReal.toReal_ofReal hR]

end WeightedGambler
end
end Agafonov
