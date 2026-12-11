/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixStructure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

/-! # Eq15 Bernoulli Prefix Chosen Atom -/

public section
noncomputable section

open Polynomial

namespace C181Broader

private theorem prefix_chosen_coeff_zero (P : Polynomial ℝ) (b : ℝ) :
    ((C (1 - b) + C b * X) * P).coeff 0 = (1 - b) * P.coeff 0 := by
  simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

private theorem prefix_chosen_coeff_succ (P : Polynomial ℝ) (b : ℝ) (k : ℕ) :
    ((C (1 - b) + C b * X) * P).coeff (k + 1) =
      (1 - b) * P.coeff (k + 1) + b * P.coeff k := by
  simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

/-- The count atom of the authentic Bernoulli spectral prefix dominates
the probability of any one prescribed success set of that cardinality.
Modes outside the chosen set pay their failure factors, including modes
that occur earlier than a selected mode. No ordering or gap premise. -/
theorem eq15_bernoulli_prefix_chosen_atom (p : ℕ → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (n : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.range n) :
    (∏ i ∈ Finset.range n, if i ∈ J then p i else 1 - p i)
      ≤ (eq16BernoulliPrefix p n).coeff J.card := by
  induction n generalizing J with
  | zero =>
    have hJe : J = ∅ := Finset.subset_empty.mp (by simpa only [Finset.range_zero] using hJ)
    subst J
    simp only [eq16BernoulliPrefix, Finset.range_zero, Finset.prod_empty,
      Finset.card_empty, coeff_one, ite_eq_left, le_refl]
  | succ n ih =>
    have hPref : eq16BernoulliPrefix p (n + 1) =
        (C (1 - p n) + C (p n) * X) * eq16BernoulliPrefix p n := by
      simp only [eq16BernoulliPrefix, Finset.prod_range_succ_comm]
    have hnonneg (k : ℕ) : 0 ≤ (eq16BernoulliPrefix p n).coeff k :=
      (eq16_bernoulli_prefix_structure p n hp₀ hp₁).1 k
    rw [Finset.prod_range_succ_comm, hPref]
    by_cases hn : n ∈ J
    · have hs : J.erase n ⊆ Finset.range n := by
        intro i hi
        obtain ⟨hin, hiJ⟩ := Finset.mem_erase.mp hi
        have hil := Finset.mem_range.mp (hJ hiJ)
        exact Finset.mem_range.mpr (by omega)
      have hprod :
          (∏ i ∈ Finset.range n, if i ∈ J then p i else 1 - p i) =
            ∏ i ∈ Finset.range n, if i ∈ J.erase n then p i else 1 - p i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hi)
        by_cases hiJ : i ∈ J
        · have hiE : i ∈ J.erase n := Finset.mem_erase.mpr ⟨hne, hiJ⟩
          exact (ite_eq_left hiJ).trans (ite_eq_left hiE).symm
        · have hiE : i ∉ J.erase n := fun hij => hiJ (Finset.mem_erase.mp hij).2
          exact (ite_eq_right hiJ).trans (ite_eq_right hiE).symm
      rw [ite_eq_left hn, hprod, ← Finset.card_erase_add_one hn, prefix_chosen_coeff_succ]
      exact (mul_le_mul_of_nonneg_left (ih _ hs) (hp₀ n)).trans
        (le_add_of_nonneg_left
          (mul_nonneg (sub_nonneg.mpr (hp₁ n)) (hnonneg ((J.erase n).card + 1))))
    · have hs : J ⊆ Finset.range n := by
        intro i hi
        have hil := Finset.mem_range.mp (hJ hi)
        have hin : i ≠ n := fun h => hn (h ▸ hi)
        exact Finset.mem_range.mpr (by omega)
      rw [ite_eq_right hn]
      have hb := mul_le_mul_of_nonneg_left (ih J hs) (sub_nonneg.mpr (hp₁ n))
      cases hc : J.card with
      | zero =>
        rw [prefix_chosen_coeff_zero]
        simpa only [hc] using hb
      | succ k =>
        rw [prefix_chosen_coeff_succ]
        exact (by simpa only [hc] using hb :
          (1 - p n) * (∏ i ∈ Finset.range n, if i ∈ J then p i else 1 - p i)
            ≤ (1 - p n) * (eq16BernoulliPrefix p n).coeff (k + 1)).trans
          (le_add_of_nonneg_right (mul_nonneg (hp₀ n) (hnonneg k)))

end C181Broader
