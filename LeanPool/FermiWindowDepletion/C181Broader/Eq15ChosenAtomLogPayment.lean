/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Eq15 Chosen Atom Log Payment -/

public section
noncomputable section

open Filter
open scoped BigOperators

namespace C181Broader

private theorem low_failure_payment {p : ℝ} (hp : 0 ≤ p) (hhalf : p ≤ 1 / 2) :
    -Real.log (1 - p) ≤ 2 * p := by
  have hq : 0 < 1 - p := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  have he : (1-p)⁻¹ - 1 = p / (1-p) := by
    apply (eq_div_iff hq.ne').2
    rw [sub_mul, inv_mul_cancel₀ hq.ne', one_mul]
    ring
  rw [he] at h
  exact h.trans ((div_le_iff₀ hq).2 (by
    nlinarith only [mul_nonneg hp (show 0 ≤ 1 - 2 * p by linarith)]))

private theorem high_success_payment {p : ℝ} (hp : (1 : ℝ) / 2 ≤ p) :
    -Real.log p ≤ Real.log 2 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hp
  rw [one_div, Real.log_inv] at h
  linarith

/-- Literal right-hand payment of Eq. (18) from one selected native pattern.
Its consumer takes the measured singleton bound produced by
`eq15_native_original_count_chosen_atom` and takes `H` to be the actual
cutoff `p ≥ 1/2`. The selected successes (J) need not yet be sorted.
The trace factor stays the true `∑' i, p i`; no radius asymptotic enters. -/
theorem eq15_chosen_atom_log_payment (p : ℕ → ℝ) (hp : Summable p)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i < 1)
    (H J : Finset ℕ) (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ p i) (hJ : J ⊆ H)
    {m : ℝ} (hAtom : (∏' i : ℕ, if i ∈ J then p i else 1 - p i) ≤ m) :
    0 < m ∧ -Real.log m ≤ (∑ i ∈ H \ J, -Real.log (1 - p i)) +
      (J.card : ℝ) * Real.log 2 + 2 * (∑' i : ℕ, p i) := by
  let q (i : ℕ) := if i ∈ J then p i else 1 - p i
  have hq (i : ℕ) : 0 < q i := by
    by_cases hi : i ∈ J
    · rw [show q i = p i from ite_eq_left hi]
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((hH i).1 (hJ hi))
    · rw [show q i = 1 - p i from ite_eq_right hi]
      exact sub_pos.mpr (hp₁ i)
  have hsLog : Summable (fun i : ℕ => Real.log (q i)) := by
    apply (Real.summable_log_one_add_of_summable hp.neg).congr_cofinite
    filter_upwards [J.finite_toSet.compl_mem_cofinite] with i hi
    have hn : i ∉ J := hi
    simp only [q, ite_eq_right hn, sub_eq_add_neg]
  change (∏' i : ℕ, q i) ≤ m at hAtom
  rw [(Real.hasProd_of_hasSum_log hq hsLog.hasSum).tprod_eq] at hAtom
  have hExp : 0 < Real.exp (∑' i : ℕ, Real.log (q i)) := Real.exp_pos _
  refine ⟨hExp.trans_le hAtom, ?_⟩
  have hpay : -Real.log m ≤ ∑' i : ℕ, -Real.log (q i) := by
    rw [tsum_neg]
    have h := Real.log_le_log hExp hAtom
    rw [Real.log_exp] at h
    exact neg_le_neg h
  let a (i : ℕ) := if i ∈ H \ J then -Real.log (1 - p i) else 0
  let b (i : ℕ) := if i ∈ J then Real.log 2 else 0
  have ha : Summable a := summable_of_ne_finset_zero (s := H \ J)
    (fun i hi => ite_eq_right hi)
  have hb : Summable b := summable_of_ne_finset_zero (s := J)
    (fun i hi => ite_eq_right hi)
  have hterm (i : ℕ) : -Real.log (q i) ≤ ((a i + b i) + 2 * p i) := by
    have hpn : 0 ≤ 2 * p i := mul_nonneg (by norm_num) (hp₀ i)
    by_cases hiJ : i ∈ J
    · have hiD : i ∉ H \ J := fun hi => (Finset.mem_sdiff.mp hi).2 hiJ
      simpa only [q, a, b, ite_eq_left hiJ, ite_eq_right hiD, zero_add] using
        (high_success_payment ((hH i).1 (hJ hiJ))).trans (le_add_of_nonneg_right hpn)
    · by_cases hiH : i ∈ H
      · have hiD : i ∈ H \ J := Finset.mem_sdiff.mpr ⟨hiH, hiJ⟩
        simp only [q, a, b, ite_eq_right hiJ, ite_eq_left hiD, add_zero]
        exact le_add_of_nonneg_right hpn
      · have hiD : i ∉ H \ J := fun hi => hiH (Finset.mem_sdiff.mp hi).1
        simpa only [q, a, b, ite_eq_right hiJ, ite_eq_right hiD, zero_add] using
          low_failure_payment (hp₀ i) (le_of_not_ge (fun hi => hiH ((hH i).2 hi)))
  have hsa : (∑' i : ℕ, a i) = ∑ i ∈ H \ J, -Real.log (1 - p i) := calc
    _ = ∑ i ∈ H \ J, a i := tsum_eq_sum (s := H \ J) (fun i hi => ite_eq_right hi)
    _ = _ := Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
  have hsb : (∑' i : ℕ, b i) = (J.card : ℝ) * Real.log 2 := calc
    _ = ∑ i ∈ J, b i := tsum_eq_sum (s := J) (fun i hi => ite_eq_right hi)
    _ = ∑ _i ∈ J, Real.log 2 := Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  calc
    -Real.log m ≤ ∑' i : ℕ, -Real.log (q i) := hpay
    _ ≤ ∑' i : ℕ, ((a i + b i) + 2 * p i) :=
      hsLog.neg.tsum_le_tsum hterm ((ha.add hb).add (hp.mul_left 2))
    _ = _ := by
      rw [(ha.add hb).tsum_add (hp.mul_left 2), ha.tsum_add hb, hsa, hsb, tsum_mul_left]

end C181Broader
