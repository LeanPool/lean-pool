/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
public import LeanPool.LargePrimeGaps.Section3.Integrality

/-!
# Theorem 3.3, Step 2: the Laplace bound by iterated column expansion

A matrix is described by an entry function `F i j` on labels `i, j : Fin N` together with row
labels `ρ` and column labels `c` (`subMat F ρ c`). The column labels in a set `T` are special:
their entries satisfy `|F i t| ≤ η W t`. Expanding along one special column at a time gives
`abs_det_subMat_le`:

`|det| ≤ s! C(k, s) η ^ s ∏_{special t} W t · B`,

where `s` is the number of special columns, `k` the size, and `B` bounds every determinant that
is left once all special columns are removed. This replaces the paper's Laplace expansion along
the columns in `S` followed by Leibniz's bound for the `s × s` minors (the same `C(N, r) r!`
factor); only an upper bound is needed, so no signs are tracked.

`det_add_cols` is the multilinear expansion of `det (U + P)` over sets of columns.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Matrix

variable {N : ℕ}

/-- The matrix with row labels `ρ` and column labels `c`. -/
def subMat (F : Fin N → Fin N → ℝ) {k : ℕ} (ρ c : Fin k → Fin N) :
    Matrix (Fin k) (Fin k) ℝ :=
  of fun i j => F (ρ i) (c j)

/-- Removing the column `j₀` removes the label `c j₀` from the set of column labels. -/
theorem image_comp_succAbove {k : ℕ} {c : Fin (k + 1) → Fin N} (hc : Function.Injective c)
    (j0 : Fin (k + 1)) : univ.image (c ∘ j0.succAbove) = (univ.image c).erase (c j0) := by
  ext t
  simp only [mem_image, mem_univ, true_and, mem_erase, Function.comp]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j0 b (hc h), _, rfl⟩
  · rintro ⟨hne, a, rfl⟩
    have ha : a ≠ j0 := fun h => hne (h ▸ rfl)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
    exact ⟨b, rfl⟩

/-- **Iterated column expansion.** -/
theorem abs_det_subMat_le (F : Fin N → Fin N → ℝ) (T Q : Finset (Fin N)) {η B : ℝ}
    (W : Fin N → ℝ) (hη : 0 ≤ η) (hW : ∀ t, 0 ≤ W t)
    (hF : ∀ i, ∀ t ∈ T, |F i t| ≤ η * W t)
    (H : ∀ (k : ℕ) (ρ c : Fin k → Fin N), StrictMono ρ → Function.Injective c →
      univ.image c = Q → |(subMat F ρ c).det| ≤ B) :
    ∀ (s k : ℕ) (ρ c : Fin k → Fin N), StrictMono ρ → Function.Injective c →
      ((univ.image c).filter (· ∈ T)).card = s → (univ.image c).filter (· ∉ T) = Q →
      |(subMat F ρ c).det| ≤
        s.factorial * k.choose s * η ^ s * (∏ t ∈ (univ.image c).filter (· ∈ T), W t) * B := by
  intro s
  induction s with
  | zero =>
    intro k ρ c hρ hc hs hQ
    have hemp := card_eq_zero.1 hs
    have himg : univ.image c = Q := by
      rw [← hQ, filter_true_of_mem]
      intro t ht htT
      have : t ∈ (univ.image c).filter (· ∈ T) := mem_filter.2 ⟨ht, htT⟩
      rw [hemp] at this
      exact notMem_empty t this
    rw [hemp]
    simpa using H k ρ c hρ hc himg
  | succ s ih =>
    intro k ρ c hρ hc hs hQ
    obtain ⟨t, ht⟩ := card_pos.1 (by rw [hs]; exact Nat.succ_pos s)
    obtain ⟨ht1, htT⟩ := mem_filter.1 ht
    obtain ⟨j0, -, rfl⟩ := mem_image.1 ht1
    cases k with
    | zero => exact j0.elim0
    | succ k =>
      set P' := ∏ u ∈ ((univ.image c).filter (· ∈ T)).erase (c j0), W u
      have hprod : ∏ u ∈ (univ.image c).filter (· ∈ T), W u = W (c j0) * P' :=
        (mul_prod_erase _ W ht).symm
      have hc' : Function.Injective (c ∘ j0.succAbove) :=
        hc.comp (Fin.succAbove_right_injective)
      have himg := image_comp_succAbove hc j0
      have hminor : ∀ i : Fin (k + 1),
          |((subMat F ρ c).submatrix i.succAbove j0.succAbove).det| ≤
            s.factorial * k.choose s * η ^ s * P' * B := by
        intro i
        have h := ih k (ρ ∘ i.succAbove) (c ∘ j0.succAbove)
          (hρ.comp (Fin.strictMono_succAbove i)) hc' (by
            rw [himg, filter_erase, card_erase_of_mem ht, hs, Nat.add_sub_cancel]) (by
            have hn : c j0 ∉ (univ.image c).filter (· ∉ T) := fun h => (mem_filter.1 h).2 htT
            rw [himg, filter_erase, erase_eq_of_notMem hn, hQ])
        rw [himg, filter_erase] at h
        exact h
      have hentry : ∀ i : Fin (k + 1), |subMat F ρ c i j0| ≤ η * W (c j0) :=
        fun i => hF (ρ i) (c j0) htT
      rw [det_succ_column _ j0]
      calc |∑ i : Fin (k + 1), (-1) ^ (i + j0 : ℕ) * subMat F ρ c i j0 *
            ((subMat F ρ c).submatrix i.succAbove j0.succAbove).det|
          ≤ ∑ i : Fin (k + 1), |(-1) ^ (i + j0 : ℕ) * subMat F ρ c i j0 *
            ((subMat F ρ c).submatrix i.succAbove j0.succAbove).det| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (k + 1), (η * W (c j0)) * (s.factorial * k.choose s * η ^ s * P' * B) := by
            refine sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact mul_le_mul (hentry i) (hminor i) (abs_nonneg _)
              (mul_nonneg hη (hW _))
        _ = (s + 1).factorial * (k + 1).choose (s + 1) * η ^ (s + 1) *
              (∏ u ∈ (univ.image c).filter (· ∈ T), W u) * B := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hprod]
            have h1 : ((k + 1 : ℕ) : ℝ) * (k.choose s : ℝ) =
                ((k + 1).choose (s + 1) : ℝ) * (s + 1 : ℝ) := by
              exact_mod_cast Nat.add_one_mul_choose_eq k s
            rw [Nat.factorial_succ]
            push_cast at h1 ⊢
            linear_combination (η * W (c j0) * s.factorial * η ^ s * P' * B) * h1

/-- Multilinear expansion of `det (U + P)` over the set of columns taken from `U`. -/
theorem det_add_cols (U P : Matrix (Fin N) (Fin N) ℝ) :
    (U + P).det = ∑ s : Finset (Fin N), (of fun i j => if j ∈ s then U i j else P i j).det := by
  have h := (detRowAlternating : (Fin N → ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ).map_add_univ
    (fun j i => U i j) (fun j i => P i j)
  rw [← det_transpose, transpose_add]
  refine h.trans (sum_congr rfl fun s _ => ?_)
  rw [← det_transpose]
  congr 1
  ext i j
  simp only [transpose_apply, of_apply, Finset.piecewise]
  split_ifs <;> rfl

end LargePrimeGaps
