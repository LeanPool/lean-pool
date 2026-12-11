/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173RightExpTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! # Right-sided polynomial jets of the physical path action -/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

namespace C173

noncomputable section

/-- In the q-th exponential term, j quadratic action factors contribute
total degree q+j in the physical coupling. -/
def actionJetRow (a b : ℝ) (q j : ℕ) : ℝ :=
  (-a)^(q-j) * (-b)^j * (q.choose j : ℝ) / (q ! : ℝ)

/-- All coupling powers through the requested order, with the quadratic
action factors counted twice. -/
def physicalActionJet (n : ℕ) (a b u : ℝ) : ℝ :=
  ∑ q ∈ range (n+1), ∑ j ∈ range (q+1),
    if q+j ≤ n then actionJetRow a b q j * u^(q+j) else 0

private theorem action_row_eq (a b u : ℝ) (q j : ℕ) :
    actionJetRow a b q j * u^(q + j) =
      (((-1 : ℝ)^(q - j) * (-1)^j * q.choose j / q.factorial) * u^(q + j)) * (a^(q - j)*b^j) := by
  rw [actionJetRow, show -a = (-1)*a by ring, show -b = (-1)*b by ring, mul_pow, mul_pow]
  ring

/-- Integrate the action jet termwise using the integrable mixed action moments. -/
theorem integral_physicalActionJet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : X → ℝ) (m : ℕ) (u : ℝ)
    (hi : ∀ r s, r + 2 * s ≤ m → Integrable (fun x ↦ (A x) ^ r * (B x) ^ s) μ) :
    (∫ x, physicalActionJet m (A x) (B x) u ∂μ) =
    ∑ q ∈ range (m + 1), ∑ j ∈ range (q + 1),
      if q + j ≤ m then
        (((-1 : ℝ)^(q - j) * (-1)^j * q.choose j / q.factorial) * u^(q + j)) *
          (∫ x, (A x)^(q - j)*(B x)^j ∂μ) else 0 := by
  let f (q j : ℕ) (x : X) :=
    if q + j ≤ m then actionJetRow (A x) (B x) q j * u^(q + j) else 0
  have hf (q j : ℕ) (hj : j ∈ range (q + 1)) : Integrable (f q j) μ := by
    by_cases h : q + j ≤ m
    · have hjq : j ≤ q := by have := mem_range.mp hj; omega
      have hh : q - j+2*j ≤ m := by omega
      simpa only [f, ite_eq_left h, action_row_eq] using
        (hi (q - j) j hh).const_mul
          (((-1 : ℝ)^(q - j) * (-1)^j * q.choose j / q.factorial) * u^(q + j))
    · simpa only [f, ite_eq_right h, ← Pi.zero_def] using (integrable_zero X ℝ μ)
  change (∫ x, ∑ q ∈ range (m + 1), ∑ j ∈ range (q + 1), f q j x ∂μ) = _
  rw [integral_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun j hj ↦ hf q j hj))]
  apply sum_congr rfl
  intro q _
  rw [integral_finsetSum _ (fun j hj ↦ hf q j hj)]
  apply sum_congr rfl
  intro j _
  by_cases h : q + j ≤ m
  · simp only [f, ite_eq_left h, action_row_eq, integral_const_mul]
  · simp only [f, ite_eq_right h, integral_zero]

theorem rawActionTaylor_eq (n : ℕ) (a b u : ℝ) :
    (∑ q ∈ range (n+1), (-u*a-u^2*b)^q / (q ! : ℝ)) =
      ∑ q ∈ range (n+1), ∑ j ∈ range (q+1), actionJetRow a b q j * u^(q+j) := by
  apply Finset.sum_congr rfl
  intro q _
  rw [show -u*a-u^2*b = (-b)*u^2 + (-a)*u by ring, add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp : 2*j + (q-j) = q+j := by omega
  simp only [actionJetRow, mul_pow, ← pow_mul]
  calc
    _ = ((-a)^(q-j) * (-b)^j * (q.choose j : ℝ) / (q ! : ℝ)) *
      (u^(2*j) * u^(q-j)) := by ring
    _ = _ := by rw [← pow_add, hp]

/-- Truncating at pure coupling order n retains a uniform polynomial
majorant without an exponential moment of the absolute quartic action. -/
theorem physicalActionJet_error (n : ℕ) {C a b u : ℝ}
    (hC : 0 ≤ C) (ha : -C ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp (-u*a-u^2*b) - physicalActionJet n a b u| ≤ u^(n+1) *
      (Real.exp C * (|a|+b)^(n+1) / ((n+1)! : ℝ) +
        ∑ q ∈ range (n+1), ∑ j ∈ range (q+1), |actionJetRow a b q j|) := by
  classical
  let R := ∑ q ∈ range (n+1), (-u*a-u^2*b)^q / (q ! : ℝ)
  have hT := physical_right_exp_taylor_bound n hC ha hb hu hu1
  change |Real.exp (-u*a-u^2*b) - R| ≤ _ at hT
  have htail : R - physicalActionJet n a b u =
      ∑ q ∈ range (n+1), ∑ j ∈ range (q+1),
        if q+j ≤ n then 0 else actionJetRow a b q j * u^(q+j) := by
    dsimp only [R]
    rw [rawActionTaylor_eq]
    simp only [physicalActionJet, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hq : q+j ≤ n <;> simp [hq]
  have htail' : |R - physicalActionJet n a b u| ≤
      u^(n+1) * (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), |actionJetRow a b q j|) := by
    rw [htail]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hq : q+j ≤ n
    · simp only [hq, ite_true, abs_zero]
      positivity
    · simp only [hq, ite_false, abs_mul, abs_of_nonneg (pow_nonneg hu _)]
      rw [mul_comm (u^(n+1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu1 (by omega)) (abs_nonneg _)
  calc
    _ ≤ |Real.exp (-u*a-u^2*b) - R| + |R - physicalActionJet n a b u| := abs_sub_le _ _ _
    _ ≤ _ := by
      refine (add_le_add hT htail').trans_eq ?_
      rw [mul_pow]
      ring

end
end C173
