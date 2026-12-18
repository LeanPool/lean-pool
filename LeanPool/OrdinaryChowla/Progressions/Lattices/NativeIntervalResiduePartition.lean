/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NativeResidueNiltests
public import LeanPool.OrdinaryChowla.Progressions.Geometry.NativeProductOrbitMetric
public import LeanPool.OrdinaryChowla.Progressions.Estimates.ProjectedNativeCoefficient
public import LeanPool.OrdinaryChowla.Progressions.Estimates.TranslatedShiftTesting

/-! # Native Interval Residue Partition -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residue_indicator_positiveCyclicNiltest {q N : ℕ} [NeZero q] [NeZero N]
    (j : ZMod q) {p : ℝ} (hp : 0 ≤ p) (hq : (q : ℝ) ≤ Real.exp p) :
    PositiveCyclicNiltest.{0} 1 N (p + 2)
      (fun x => if (x.val : ZMod q) = j then 1 else 0) := by
  classical
  refine .of_test (RationalTorus.nilmanifold 1) le_rfl (RationalTorus.residueNiltest j)
    (RationalTorus.residueNiltest_unit_interval j) (RationalTorus.residueNiltest_complexity j hp hq)
      ?_
  intro x
  rw [RationalTorus.residueNiltest_evalCyclic]
  split_ifs <;> rfl

theorem refine_positive_partition_by_residue {I : Type*} [Fintype I]
    {degree q N : ℕ} [NeZero q] [NeZero N] (A : I → ZMod N → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hdegree : 1 ≤ degree) (hq : (q : ℝ) ≤ Real.exp p)
    (hA : ∀ i, PositiveCyclicNiltest.{0} degree N p (A i)) (hsum : ∀ x, ∑ i, A i x = 1) :
    ∃ B : (I × ZMod q) → ZMod N → ℝ,
      (∀ j, PositiveCyclicNiltest.{0} degree N
        (productNiltestBudget (raisedNiltestBudget (p + 2))) (B j)) ∧
      (∀ x, ∑ j, B j x = 1) ∧
      (∀ j x, 0 < B j x → 0 < A j.1 x ∧ (x.val : ZMod q) = j.2) := by
  classical
  let B : (I × ZMod q) → ZMod N → ℝ := fun j x =>
    A j.1 x * if (x.val : ZMod q) = j.2 then 1 else 0
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    exact ((hA j.1).mono le_rfl (by linarith)).mul
      ((residue_indicator_positiveCyclicNiltest j.2 hp hq).mono hdegree le_rfl) (by linarith)
  · intro x
    simpa [B, Fintype.sum_prod_type, mul_ite] using hsum x
  · intro j x hx
    by_cases h : (x.val : ZMod q) = j.2
    · exact ⟨by simpa only [B, h, ↓reduceIte, mul_one] using hx, h⟩
    · simp only [B, h, ↓reduceIte, mul_zero, lt_self_iff_false] at hx

theorem exists_controlled_residue_refinement :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I]
      {degree q N : ℕ} [NeZero q] [NeZero N] (A : I → ZMod N → ℝ) {p : ℝ},
      0 ≤ p → 1 ≤ degree → (Fintype.card I : ℝ) ≤ Real.exp p → (q : ℝ) ≤ Real.exp p →
      (∀ i, PositiveCyclicNiltest.{0} degree N p (A i)) → (∀ x, ∑ i, A i x = 1) →
      ∃ B : (I × ZMod q) → ZMod N → ℝ,
        (Fintype.card (I × ZMod q) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ j, PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (B j)) ∧
        (∀ x, ∑ j, B j x = 1) ∧
        ∀ j x, 0 < B j x → 0 < A j.1 x ∧ (x.val : ZMod q) = j.2 := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 2) + (X + 4) ^ 2 + 3
  let Q := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * X + Q)
  refine ⟨C, hC, ?_⟩
  intro I _ degree q N _ _ A p hp hdegree hcard hq hA hsum
  obtain ⟨B, hB, hBsum, hsupport⟩ := refine_positive_partition_by_residue A hp hdegree hq hA hsum
  have hcost : 2 * p + productNiltestBudget (raisedNiltestBudget (p + 2)) ≤ (p + C) ^ C := by
    simpa [X, Q, R, Polynomial.eval₂_pow, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, show p + 2 + 2 = p + 4 by ring] using hbudget p hp
  have hnonneg : 0 ≤ productNiltestBudget (raisedNiltestBudget (p + 2)) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  refine ⟨B, ?_, fun j => (hB j).mono le_rfl (by linarith), hBsum, hsupport⟩
  calc
    _ = (Fintype.card I : ℝ) * q := by rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    _ ≤ Real.exp p * Real.exp p := mul_le_mul hcard hq (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * p) := by rw [← Real.exp_add, two_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_interval_residue_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N M : ℕ) [NeZero N] [NeZero M] {p ρ : ℝ},
      0 ≤ p → (M : ℝ) ≤ Real.exp p → 0 < ρ →
      1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (Fintype.card (Fin n × ZMod M) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : (Fin n × ZMod M) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} 1 N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          ∀ j x y, x ∉ cyclicWrapExceptional 0 ρ → y ∉ cyclicWrapExceptional 0 ρ →
            0 < A j x → 0 < A j y →
            |(x.val : ℝ) - y.val| ≤ N * ρ ∧ (M : ℤ) ∣ (x.val : ℤ) - y.val := by
  obtain ⟨b, _, hpart⟩ := exists_interval_circle_partition a
  obtain ⟨c, _, hrefine⟩ := exists_controlled_residue_refinement
  let B : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((B + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro N M _ _ p ρ hp hM hρ hprec
  classical
  obtain ⟨n, hn, hnb, V, hV, hsum, hdiam⟩ := hpart N hp hρ hprec
  let t := p + (p + b) ^ b
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hbt : (p + b) ^ b ≤ t := le_add_of_nonneg_left hp
  have hcost : (t + c) ^ c ≤ (p + C) ^ C := by
    simpa [B, t, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨A, hcard, hA, hAsum, hsupport⟩ := hrefine V (hp.trans hpt) le_rfl
    (by simpa only [Fintype.card_fin] using hnb.trans (Real.exp_le_exp.mpr hbt))
    (hM.trans (Real.exp_le_exp.mpr hpt)) (fun j => (hV j).mono le_rfl hbt) hsum
  refine ⟨n, hn, hcard.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hAsum, ?_⟩
  intro j x y hx hy hAx hAy
  obtain ⟨hVx, hMx⟩ := hsupport j x hAx
  obtain ⟨hVy, hMy⟩ := hsupport j y hAy
  have hnear := good_circle_observations_control_representatives 0 x y hρ hx hy
    (hdiam j.1 x y hVx hVy)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [← sub_div, abs_div, abs_of_pos hN] at hnear
  refine ⟨by simpa only [mul_comm] using (div_le_iff₀ hN).mp hnear, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val : ℤ) - y.val) M).mp
  push_cast
  rw [hMx, hMy, sub_self]

end Erdos3

end

end OAI
