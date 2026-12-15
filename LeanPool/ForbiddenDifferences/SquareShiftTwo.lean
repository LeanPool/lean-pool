/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.Defs

import Mathlib.Tactic.Ring
import LeanPool.ForbiddenDifferences.RuzsaMeasure
import LeanPool.ForbiddenDifferences.SquareShiftTwoBounds

/-!
# Extremal Lower Bounds and Computational Exact Values for Forbidden Differences $S + 2$

This module formalizes the lower bounds on the finitary extremal function `D(S + 2, N)` for
positive squares shifted by `2`, modeled by `forbidDiffMax (shiftSet posSquareSet 2) N`, together
with the kernel-verified exact formula `D(S + 2, N) = sp2LowerBound N` for `51 ≤ N ≤ 150`,
`D(S + 2, 149) = 38`, and `μ(S + 2) ≤ 38 / 149`.

## Main declarations

- `forbidDiffMax_posSquareSet_add_two_one`,
  `not_ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two_one`,
  `sp2_piecewise_fails_at_one`: exact value `D(S + 2, 1) = 1` and explicit disproofs at `N = 1`
  of both the strict bound `⌈N / 4⌉ < D(S + 2, N)` and the piecewise lower bound.
- `sp2LowerBound`, `sp2LowerBound_def`, `sp2LowerBound_mod_two`,
  `sp2LowerBound_mod_zero_or_three`, `sp2LowerBound_mod_one`, `sp2LowerBound_one`,
  `sp2LowerBound_149`: the piecewise lower-bound expression in terms of `j = (N + 3) / 4`.
- `ceil_div_four_eq`: identity `⌈(N : ℝ) / 4⌉₊ = (N + 3) / 4` for every `N : ℕ`.
- `sp2LowerBound_le_forbidDiffMax`: repaired piecewise lower bound
  `sp2LowerBound N ≤ forbidDiffMax (shiftSet posSquareSet 2) N` for all `2 ≤ N`.
- `ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two`: repaired strict inequality
  `⌈(N : ℝ) / 4⌉₊ < forbidDiffMax (shiftSet posSquareSet 2) N` for all `2 ≤ N` satisfying
  `N ≠ 4 * k ^ 2 + 5` for every `0 < k`.
- `thirtyEight_le_forbidDiffMax_posSquareSet_add_two_149`: explicit lower bound
  `38 ≤ forbidDiffMax (shiftSet posSquareSet 2) 149` at the exceptional value `N = 149`.
- `forbidDiffMax_posSquareSet_add_two_eq_sp2LowerBound`: exact equality
  `forbidDiffMax (shiftSet posSquareSet 2) N = sp2LowerBound N` for all `51 ≤ N ≤ 150`.
- `forbidDiffMax_posSquareSet_add_two_149`, `intersectivityMeasure_posSquareSet_add_two_le`:
  exact evaluation `D(S + 2, 149) = 38` and upper bound `μ(S + 2) ≤ 38 / 149`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), Section 3 (`Sp2`):
- Lower-bound theorem for `D(S + 2, N)` via the `(S + 2)`-sets `{1} ∪ {4r + 2 : r < j - 1}` and
  its extensions `{1, 2, 6, ..., 4j - 6} ∪ {4j - 2}` and `{1, 2, 6, ..., 4j - 6} ∪ {4j - 5}`,
  restricted to `2 ≤ N`.
- Concluding computational remark of Section 3 (`D(S + 2, N) = sp2LowerBound N` for
  `51 ≤ N ≤ 150`, `D(S + 2, 149) = 38`, and `μ(S + 2) ≤ 38 / 149`).

## Formalization Notes

In `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), Section 3 (`Sp2`) states both
`D(S + 2, N) > ⌈N / 4⌉` (for `N` not of the form `4k^2 + 5` with `k ∈ ℕ`) and the piecewise lower
bound `sp2LowerBound N ≤ D(S + 2, N)` for all positive integers `N ∈ ℕ` (`1 ≤ N`). At `N = 1`,
`1` is not of the form `4k^2 + 5`, `⌈1 / 4⌉ = 1`, and `4 * 1 - 6 = -2 ∉ S + 2`, so the piecewise
formula gives `2`, whereas `D(S + 2, 1) = 1`. Restricting both statements to `2 ≤ N` repairs the
discrepancy.
-/

public section

namespace ForbiddenDifferences

section ArithmeticHelpers

private lemma three_le_of_mem_posSquareSet_add_two {z : ℤ}
    (hz : z ∈ shiftSet posSquareSet 2) : 3 ≤ z := by
  obtain ⟨n, hn, hsub⟩ := (mem_posSquareSet_iff (z - 2)).mp
    ((mem_shiftSet_sub_iff posSquareSet 2 z).mp hz)
  have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hsqZ : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hsq
  omega

private lemma mod_four_of_mem_posSquareSet_add_two {z : ℤ}
    (hz : z ∈ shiftSet posSquareSet 2) : z % 4 = 2 ∨ z % 4 = 3 := by
  obtain ⟨n, -, hsub⟩ := (mem_posSquareSet_iff (z - 2)).mp
    ((mem_shiftSet_sub_iff posSquareSet 2 z).mp hz)
  have hzn : z = (n : ℤ) ^ 2 + 2 := by omega
  let q : ℤ := (n : ℤ) / 2
  have hpar : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
  rcases hpar with h0 | h1
  · left
    have hnq : (n : ℤ) = 2 * q := by omega
    have h4 : z = 4 * q ^ 2 + 2 := by rw [hzn, hnq]; ring
    omega
  · right
    have hnq : (n : ℤ) = 2 * q + 1 := by omega
    have h4 : z = 4 * (q ^ 2 + q) + 3 := by rw [hzn, hnq]; ring
    omega

private lemma notMem_posSquareSet_add_two_of_le_two {z : ℤ} (hz : z ≤ 2) :
    z ∉ shiftSet posSquareSet 2 :=
  fun h ↦ absurd (three_le_of_mem_posSquareSet_add_two h) (by omega)

private lemma notMem_posSquareSet_add_two_of_mod_four {z : ℤ} (hz : z % 4 = 0 ∨ z % 4 = 1) :
    z ∉ shiftSet posSquareSet 2 := by
  intro h
  rcases mod_four_of_mem_posSquareSet_add_two h with h2 | h3 <;> omega

private lemma eq_four_mul_sq_add_five_of_mem {N : ℕ} (hmod : N % 4 = 1)
    (hmem : (4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) ∈ shiftSet posSquareSet 2) :
    ∃ k : ℕ, 0 < k ∧ N = 4 * k ^ 2 + 5 := by
  let j : ℕ := (N + 3) / 4
  have hjN : (N : ℤ) = 4 * (j : ℤ) - 3 := by omega
  obtain ⟨n, hn, hsub⟩ := (mem_posSquareSet_iff ((4 * (j : ℤ) - 6) - 2)).mp
    ((mem_shiftSet_sub_iff posSquareSet 2 (4 * (j : ℤ) - 6)).mp hmem)
  have hneven : (n : ℤ) % 2 = 0 := by
    by_contra hodd
    have h1 : (n : ℤ) % 2 = 1 := by omega
    let m : ℤ := (n : ℤ) / 2
    have hnm : (n : ℤ) = 2 * m + 1 := by omega
    have h4 : 4 * (j : ℤ) - 8 = 4 * (m ^ 2 + m) + 1 := by
      have : (n : ℤ) ^ 2 = 4 * (m ^ 2 + m) + 1 := by rw [hnm]; ring
      omega
    omega
  let k : ℕ := n / 2
  have hk : 0 < k := by omega
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by omega
  have h4 : 4 * (j : ℤ) - 8 = 4 * (k : ℤ) ^ 2 := by
    have : (n : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 := by rw [hnk]; ring
    omega
  have hN_int : (N : ℤ) = 4 * (k : ℤ) ^ 2 + 5 := by omega
  exact ⟨k, hk, by exact_mod_cast hN_int⟩

end ArithmeticHelpers

section LowerBoundDefinition

/-- At $N = 1$, the extremal forbidden-difference count $D(S + 2, 1)$ equals $1$. -/
theorem forbidDiffMax_posSquareSet_add_two_one :
    forbidDiffMax (shiftSet posSquareSet 2) 1 = 1 :=
  forbidDiffMax_one (shiftSet posSquareSet 2)

/-- Disproof at $N = 1$ of the strict inequality $\lceil N / 4 \rceil < D(S + 2, N)$: since
$(1 + 3) / 4 = 1$ and $D(S + 2, 1) = 1$, strict inequality fails at $N = 1$. -/
theorem not_ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two_one :
    ¬ ((1 + 3) / 4 < forbidDiffMax (shiftSet posSquareSet 2) 1) := by
  rw [forbidDiffMax_posSquareSet_add_two_one]
  decide

/-- Piecewise lower bound expression for $D(S + 2, N)$ in terms of $j = (N + 3) / 4$:
- `j + 1` when `N ≡ 2 (mod 4)`;
- `j + 1` if `4j - 2 ∈ S + 2`, else `j + 2`, when `N ≡ 0` or `3 (mod 4)`;
- `j` if `4j - 6 ∈ S + 2`, else `j + 1`, when `N ≡ 1 (mod 4)`. -/
noncomputable def sp2LowerBound (N : ℕ) : ℕ :=
  let j := (N + 3) / 4
  if N % 4 = 2 then j + 1
  else if N % 4 = 0 ∨ N % 4 = 3 then
    @ite ℕ ((4 * (j : ℤ) - 2) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
      (j + 1) (j + 2)
  else
    @ite ℕ ((4 * (j : ℤ) - 6) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
      j (j + 1)

/-- Definitional unfolding of `sp2LowerBound`. -/
theorem sp2LowerBound_def (N : ℕ) :
    sp2LowerBound N =
      let j := (N + 3) / 4
      if N % 4 = 2 then j + 1
      else if N % 4 = 0 ∨ N % 4 = 3 then
        @ite ℕ ((4 * (j : ℤ) - 2) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
          (j + 1) (j + 2)
      else
        @ite ℕ ((4 * (j : ℤ) - 6) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
          j (j + 1) := by
  rfl

/-- Evaluation of `sp2LowerBound N` when $N \equiv 2 \pmod{4}$. -/
theorem sp2LowerBound_mod_two {N : ℕ} (h : N % 4 = 2) :
    sp2LowerBound N = (N + 3) / 4 + 1 := by
  rw [sp2LowerBound_def]
  simp only [h, ↓reduceIte]

/-- Evaluation of `sp2LowerBound N` when $N \equiv 0$ or $3 \pmod{4}$. -/
theorem sp2LowerBound_mod_zero_or_three {N : ℕ} (h : N % 4 = 0 ∨ N % 4 = 3) :
    sp2LowerBound N =
      @ite ℕ ((4 * (((N + 3) / 4 : ℕ) : ℤ) - 2) ∈ shiftSet posSquareSet 2)
        (Classical.propDecidable _) ((N + 3) / 4 + 1) ((N + 3) / 4 + 2) := by
  have hne2 : N % 4 ≠ 2 := by omega
  rw [sp2LowerBound_def]
  simp only [hne2, ↓reduceIte, h]

/-- Evaluation of `sp2LowerBound N` when $N \equiv 1 \pmod{4}$. -/
theorem sp2LowerBound_mod_one {N : ℕ} (h : N % 4 = 1) :
    sp2LowerBound N =
      @ite ℕ ((4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) ∈ shiftSet posSquareSet 2)
        (Classical.propDecidable _) ((N + 3) / 4) ((N + 3) / 4 + 1) := by
  have hne2 : N % 4 ≠ 2 := by omega
  have hne03 : ¬ (N % 4 = 0 ∨ N % 4 = 3) := by omega
  rw [sp2LowerBound_def]
  simp only [hne2, ↓reduceIte, hne03]

/-- At $N = 1$, `sp2LowerBound 1` evaluates to $2$ because $4 \cdot 1 - 6 = -2 \notin S + 2$. -/
theorem sp2LowerBound_one : sp2LowerBound 1 = 2 := by
  rw [sp2LowerBound_mod_one (by decide : (1 : ℕ) % 4 = 1)]
  split_ifs with hmem
  · exact absurd hmem (notMem_posSquareSet_add_two_of_le_two (by decide))
  · decide

/-- Disproof at $N = 1$ of the piecewise lower bound `sp2LowerBound N ≤ D(S + 2, N)`:
`sp2LowerBound 1 = 2`, whereas `forbidDiffMax (shiftSet posSquareSet 2) 1 = 1`. -/
theorem sp2_piecewise_fails_at_one :
    ¬ (sp2LowerBound 1 ≤ forbidDiffMax (shiftSet posSquareSet 2) 1) := by
  rw [sp2LowerBound_one, forbidDiffMax_posSquareSet_add_two_one]
  decide

/-- For every natural number $N$, the real ceiling $\lceil N / 4 \rceil$ equals $(N + 3) / 4$. -/
theorem ceil_div_four_eq (N : ℕ) : ⌈(N : ℝ) / 4⌉₊ = (N + 3) / 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hk : (N + 3) / 4 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hk]
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hlo : (((N + 3) / 4 - 1 : ℕ) : ℝ) * 4 < (N : ℝ) := by
      exact_mod_cast (by omega : ((N + 3) / 4 - 1) * 4 < N)
    have hhi : (N : ℝ) ≤ (((N + 3) / 4 : ℕ) : ℝ) * 4 := by
      exact_mod_cast (by omega : N ≤ ((N + 3) / 4) * 4)
    exact ⟨(lt_div_iff₀ h4).mpr hlo, (div_le_iff₀ h4).mpr hhi⟩

end LowerBoundDefinition

section Construction

private def sp2BaseSet (j : ℕ) : Finset ℕ :=
  insert 1 ((Finset.range (j - 1)).image (fun r ↦ 4 * r + 2))

private lemma mem_sp2BaseSet_iff (j x : ℕ) :
    x ∈ sp2BaseSet j ↔ x = 1 ∨ ∃ r < j - 1, x = 4 * r + 2 := by
  simp [sp2BaseSet, eq_comm]

private lemma sp2BaseSet_card {j : ℕ} (hj : 1 ≤ j) : (sp2BaseSet j).card = j := by
  have h1 : 1 ∉ (Finset.range (j - 1)).image (fun r ↦ 4 * r + 2) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro r _
    omega
  have hinj : Function.Injective (fun r : ℕ ↦ 4 * r + 2) := by
    intro a b hab
    dsimp only at hab
    omega
  rw [sp2BaseSet, Finset.card_insert_of_notMem h1, Finset.card_image_of_injective _ hinj,
    Finset.card_range]
  omega

private lemma sp2BaseSet_subset_Icc {j M : ℕ} (h1 : 1 ≤ M)
    (h4 : ∀ r < j - 1, 4 * r + 2 ≤ M) :
    sp2BaseSet j ⊆ Finset.Icc 1 M := by
  intro x hx
  rw [mem_sp2BaseSet_iff] at hx
  rcases hx with rfl | ⟨r, hr, rfl⟩
  · exact Finset.mem_Icc.mpr ⟨le_rfl, h1⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, h4 r hr⟩

private lemma sp2BaseSet_diffFree (j : ℕ) :
    IsDiffFreeFinset (shiftSet posSquareSet 2) (sp2BaseSet j) := by
  rw [isDiffFreeFinset_def]
  intro a ha b hb hab
  rcases le_or_gt a b with hle | hlt
  · exact notMem_posSquareSet_add_two_of_le_two (by omega)
  · rw [mem_sp2BaseSet_iff] at ha hb
    rcases ha with rfl | ⟨r₁, -, rfl⟩
    · rcases hb with rfl | ⟨r₂, -, rfl⟩ <;> omega
    · rcases hb with rfl | ⟨r₂, -, rfl⟩
      · exact notMem_posSquareSet_add_two_of_mod_four (Or.inr (by omega))
      · exact notMem_posSquareSet_add_two_of_mod_four (Or.inl (by omega))

private lemma sp2ExtSet_subset_Icc {j M : ℕ} (hj : 2 ≤ j) (h1 : 1 ≤ M) (hc : 4 * j - 5 ≤ M)
    (h4 : ∀ r < j - 1, 4 * r + 2 ≤ M) :
    insert (4 * j - 5) (sp2BaseSet j) ⊆ Finset.Icc 1 M := by
  intro x hx
  rw [Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · exact Finset.mem_Icc.mpr ⟨by omega, hc⟩
  · exact sp2BaseSet_subset_Icc h1 h4 hx

private lemma sp2ExtSet_card {j : ℕ} (hj : 2 ≤ j) :
    (insert (4 * j - 5) (sp2BaseSet j)).card = j + 1 := by
  have hnot : 4 * j - 5 ∉ sp2BaseSet j := by
    rw [mem_sp2BaseSet_iff]
    rintro (h | ⟨r, _, h⟩) <;> omega
  rw [Finset.card_insert_of_notMem hnot, sp2BaseSet_card (by omega)]

private lemma sp2ExtSet_diffFree {j : ℕ} (hj : 2 ≤ j)
    (hnot : (4 * (j : ℤ) - 6) ∉ shiftSet posSquareSet 2) :
    IsDiffFreeFinset (shiftSet posSquareSet 2) (insert (4 * j - 5) (sp2BaseSet j)) := by
  rw [isDiffFreeFinset_def]
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · rw [mem_sp2BaseSet_iff] at hb
    rcases hb with rfl | ⟨r, _, rfl⟩
    · have hsub : ((4 * j - 5 : ℕ) : ℤ) - (1 : ℕ) = 4 * (j : ℤ) - 6 := by omega
      rw [hsub]
      exact hnot
    · exact notMem_posSquareSet_add_two_of_mod_four (Or.inr (by omega))
  · rw [mem_sp2BaseSet_iff] at ha
    rcases ha with rfl | ⟨r, hr, rfl⟩
    · exact notMem_posSquareSet_add_two_of_le_two (by omega)
    · exact notMem_posSquareSet_add_two_of_le_two (by omega)
  · exact (isDiffFreeFinset_def _ _).mp (sp2BaseSet_diffFree j) a ha b hb hab

private lemma exists_finset_sp2_mod_one {M : ℕ} (hM : 5 ≤ M) (hmod : M % 4 = 1) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (M - 2) ∧
      IsDiffFreeFinset (shiftSet posSquareSet 2) A ∧ A.card = sp2LowerBound M := by
  let j : ℕ := (M + 3) / 4
  have hj : 2 ≤ j := by omega
  have hM2 : M - 2 = 4 * j - 5 := by omega
  have h4 : ∀ r < j - 1, 4 * r + 2 ≤ M - 2 := fun r hr ↦ by omega
  rw [sp2LowerBound_mod_one hmod]
  split_ifs with hmem
  · refine ⟨sp2BaseSet j, sp2BaseSet_subset_Icc (by omega) h4, sp2BaseSet_diffFree j, ?_⟩
    exact sp2BaseSet_card (by omega)
  · refine ⟨insert (4 * j - 5) (sp2BaseSet j), ?_, sp2ExtSet_diffFree hj hmem, ?_⟩
    · exact sp2ExtSet_subset_Icc hj (by omega) (by omega) h4
    · exact sp2ExtSet_card hj

private lemma sp2LowerBound_eq_of_mod_zero_or_three {N M : ℕ} (hN : N % 4 = 0 ∨ N % 4 = 3)
    (hM : M % 4 = 1) (hj : (M + 3) / 4 = (N + 3) / 4 + 1) :
    sp2LowerBound N = sp2LowerBound M := by
  rw [sp2LowerBound_mod_zero_or_three hN, sp2LowerBound_mod_one hM, hj]
  have hz : 4 * (((((N + 3) / 4 + 1 : ℕ) : ℤ))) - 6 = 4 * (((N + 3) / 4 : ℕ) : ℤ) - 2 := by
    push_cast
    ring
  rw [hz]

end Construction

section MainTheorems

/-- Repaired piecewise lower bound on $D(S + 2, N)$ for all $N \ge 2$:
`sp2LowerBound N ≤ forbidDiffMax (shiftSet posSquareSet 2) N`. -/
theorem sp2LowerBound_le_forbidDiffMax {N : ℕ} (hN : 2 ≤ N) :
    sp2LowerBound N ≤ forbidDiffMax (shiftSet posSquareSet 2) N := by
  have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨A, hsub, hfree, hcard⟩ :=
      exists_finset_sp2_mod_one (by omega : 5 ≤ N + 1) (by omega : (N + 1) % 4 = 1)
    have hsubN : A ⊆ Finset.Icc 1 N := hsub.trans (Finset.Icc_subset_Icc_right (by omega))
    have heq := sp2LowerBound_eq_of_mod_zero_or_three (Or.inl h0)
      (by omega : (N + 1) % 4 = 1) (by omega : (N + 1 + 3) / 4 = (N + 3) / 4 + 1)
    rw [heq, ← hcard]
    exact card_le_forbidDiffMax hsubN hfree
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_finset_sp2_mod_one (by omega : 5 ≤ N) h1
    have hsubN : A ⊆ Finset.Icc 1 N := hsub.trans (Finset.Icc_subset_Icc_right (by omega))
    rw [← hcard]
    exact card_le_forbidDiffMax hsubN hfree
  · let j : ℕ := (N + 3) / 4
    have h4 : ∀ r < j + 1 - 1, 4 * r + 2 ≤ N := fun r hr ↦ by omega
    have hsub : sp2BaseSet (j + 1) ⊆ Finset.Icc 1 N :=
      sp2BaseSet_subset_Icc (by omega) h4
    have hcard : (sp2BaseSet (j + 1)).card = j + 1 := sp2BaseSet_card (by omega)
    rw [sp2LowerBound_mod_two h2, ← hcard]
    exact card_le_forbidDiffMax hsub (sp2BaseSet_diffFree (j + 1))
  · obtain ⟨A, hsub, hfree, hcard⟩ :=
      exists_finset_sp2_mod_one (by omega : 5 ≤ N + 2) (by omega : (N + 2) % 4 = 1)
    have hsubN : A ⊆ Finset.Icc 1 N := hsub.trans (Finset.Icc_subset_Icc_right (by omega))
    have heq := sp2LowerBound_eq_of_mod_zero_or_three (Or.inr h3)
      (by omega : (N + 2) % 4 = 1) (by omega : (N + 2 + 3) / 4 = (N + 3) / 4 + 1)
    rw [heq, ← hcard]
    exact card_le_forbidDiffMax hsubN hfree

/-- Repaired strict inequality for $D(S + 2, N)$: for all $N \ge 2$ not of the form
$4k^2 + 5$ with $k \ge 1$, $\lceil N / 4 \rceil < D(S + 2, N)$. -/
theorem ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two {N : ℕ} (hN : 2 ≤ N)
    (hne : ∀ k : ℕ, 0 < k → N ≠ 4 * k ^ 2 + 5) :
    ⌈(N : ℝ) / 4⌉₊ < forbidDiffMax (shiftSet posSquareSet 2) N := by
  rw [ceil_div_four_eq]
  refine lt_of_lt_of_le ?_ (sp2LowerBound_le_forbidDiffMax hN)
  have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [sp2LowerBound_mod_zero_or_three (Or.inl h0)]
    split_ifs <;> omega
  · rw [sp2LowerBound_mod_one h1]
    split_ifs with hmem
    · exfalso
      obtain ⟨k, hk, hNk⟩ := eq_four_mul_sq_add_five_of_mem h1 hmem
      exact hne k hk hNk
    · omega
  · rw [sp2LowerBound_mod_two h2]
    omega
  · rw [sp2LowerBound_mod_zero_or_three (Or.inr h3)]
    split_ifs <;> omega

/-- At $N = 149 = 4 \cdot 6^2 + 5$, the piecewise lower bound evaluates to $38$. -/
theorem sp2LowerBound_149 : sp2LowerBound 149 = 38 := by
  rw [sp2LowerBound_mod_one (by decide : (149 : ℕ) % 4 = 1)]
  split_ifs with hmem
  · decide
  · exfalso
    apply hmem
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨12, by decide, by decide⟩

/-- Explicit lower bound $38 \le D(S + 2, 149)$ deduced from `sp2LowerBound_le_forbidDiffMax` at
$N = 149$. -/
theorem thirtyEight_le_forbidDiffMax_posSquareSet_add_two_149 :
    38 ≤ forbidDiffMax (shiftSet posSquareSet 2) 149 := by
  rw [← sp2LowerBound_149]
  exact sp2LowerBound_le_forbidDiffMax (by omega)

/-- Exact evaluation $D(S + 2, 149) = 38$. -/
theorem forbidDiffMax_posSquareSet_add_two_149 :
    forbidDiffMax (shiftSet posSquareSet 2) 149 = 38 :=
  le_antisymm forbidDiffMax_posSquareSet_add_two_149_le
    thirtyEight_le_forbidDiffMax_posSquareSet_add_two_149

/-- Upper bound on Ruzsa's intersectivity measure: $\mu(S + 2) \le 38 / 149$. -/
theorem intersectivityMeasure_posSquareSet_add_two_le :
    intersectivityMeasure (shiftSet posSquareSet 2) ≤ (38 : ℝ) / 149 := by
  rw [intersectivityMeasure_eq_forbidDensityLimsup]
  have h := limsup_mul_le_forbidDiffMax (shiftSet posSquareSet 2) 149 (by decide)
  rw [forbidDiffMax_posSquareSet_add_two_149] at h
  norm_num at h
  linarith

private def posSqAddTwoList150 : List ℤ :=
  [3, 6, 11, 18, 27, 38, 51, 66, 83, 102, 123, 146]

private lemma mem_posSqAddTwoList150_iff {z : ℤ} (hz : z ≤ 150) :
    z ∈ posSqAddTwoList150 ↔ z ∈ shiftSet posSquareSet 2 := by
  constructor
  · intro h
    simp only [posSqAddTwoList150, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨10, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨12, by decide, by decide⟩
  · intro h
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff] at h
    obtain ⟨n, hn, hsub⟩ := h
    have hn13 : n < 13 := by
      by_contra hge
      have hn13z : (13 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith
    have h12 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
        n = 10 ∨ n = 11 ∨ n = 12 := by omega
    have hz_eq : z = (n : ℤ) ^ 2 + 2 := by omega
    rw [hz_eq]
    rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private def isPosSqAddTwoBool (z : ℤ) : Bool :=
  posSqAddTwoList150.any (fun d ↦ z == d)

private lemma isPosSqAddTwoBool_eq_true_iff {z : ℤ} (hz : z ≤ 150) :
    isPosSqAddTwoBool z = true ↔ z ∈ shiftSet posSquareSet 2 := by
  rw [isPosSqAddTwoBool, List.any_eq_true]
  simp only [beq_iff_eq, exists_eq_right']
  exact mem_posSqAddTwoList150_iff hz

private def sp2LowerBoundComp (N : ℕ) : ℕ :=
  let j := (N + 3) / 4
  if N % 4 = 2 then j + 1
  else if N % 4 = 0 ∨ N % 4 = 3 then
    if isPosSqAddTwoBool (4 * (j : ℤ) - 2) then j + 1 else j + 2
  else
    if isPosSqAddTwoBool (4 * (j : ℤ) - 6) then j else j + 1

private lemma sp2LowerBound_eq_comp {N : ℕ} (hN : N ≤ 150) :
    sp2LowerBound N = sp2LowerBoundComp N := by
  rw [sp2LowerBound_def, sp2LowerBoundComp]
  dsimp only
  by_cases h2 : N % 4 = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h03 : N % 4 = 0 ∨ N % 4 = 3
    · rw [ite_eq_left h03, ite_eq_left h03]
      have hz : 4 * (((N + 3) / 4 : ℕ) : ℤ) - 2 ≤ 150 := by omega
      by_cases hmem : (4 * (((N + 3) / 4 : ℕ) : ℤ) - 2) ∈ shiftSet posSquareSet 2
      · have hb : isPosSqAddTwoBool (4 * (((N + 3) / 4 : ℕ) : ℤ) - 2) = true :=
          (isPosSqAddTwoBool_eq_true_iff hz).mpr hmem
        rw [ite_eq_left hmem, ite_eq_left hb]
      · have hb : isPosSqAddTwoBool (4 * (((N + 3) / 4 : ℕ) : ℤ) - 2) ≠ true :=
          fun h ↦ hmem ((isPosSqAddTwoBool_eq_true_iff hz).mp h)
        rw [ite_eq_right hmem, ite_eq_right hb]
    · rw [ite_eq_right h03, ite_eq_right h03]
      have hz : 4 * (((N + 3) / 4 : ℕ) : ℤ) - 6 ≤ 150 := by omega
      by_cases hmem : (4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) ∈ shiftSet posSquareSet 2
      · have hb : isPosSqAddTwoBool (4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) = true :=
          (isPosSqAddTwoBool_eq_true_iff hz).mpr hmem
        rw [ite_eq_left hmem, ite_eq_left hb]
      · have hb : isPosSqAddTwoBool (4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) ≠ true :=
          fun h ↦ hmem ((isPosSqAddTwoBool_eq_true_iff hz).mp h)
        rw [ite_eq_right hmem, ite_eq_right hb]

private def sp2UpperPairs : List (ℕ × ℕ) :=
  [(54, 15), (58, 16), (62, 17), (69, 18), (70, 19), (74, 20), (78, 21), (82, 22),
   (86, 23), (90, 24), (94, 25), (98, 26), (105, 27), (106, 28), (110, 29), (114, 30),
   (118, 31), (122, 32), (126, 33), (130, 34), (134, 35), (138, 36), (142, 37),
   (149, 38), (150, 39)]

private lemma sp2UpperPairs_all :
    (List.range 100).all (fun k ↦
      sp2UpperPairs.any (fun p ↦
        decide (k + 51 ≤ p.1 ∧ p.2 ≤ sp2LowerBoundComp (k + 51)))) = true := by
  decide

private lemma forbidDiffMax_posSquareSet_add_two_70_le :
    forbidDiffMax (shiftSet posSquareSet 2) 70 ≤ 19 := by
  have h := forbidDiffMax_add_le (shiftSet posSquareSet 2) 1 69
  rw [forbidDiffMax_posSquareSet_add_two_one] at h
  exact h.trans (by have := forbidDiffMax_posSquareSet_add_two_69_le; omega)

private lemma forbidDiffMax_posSquareSet_add_two_78_le :
    forbidDiffMax (shiftSet posSquareSet 2) 78 ≤ 21 := by
  have h : forbidDiffMax (shiftSet posSquareSet 2) 78 ≤
      forbidDiffMax (shiftSet posSquareSet 2) 9 +
        forbidDiffMax (shiftSet posSquareSet 2) 69 :=
    forbidDiffMax_add_le (shiftSet posSquareSet 2) 9 69
  have h9 := forbidDiffMax_posSquareSet_add_two_9_le
  have h69 := forbidDiffMax_posSquareSet_add_two_69_le
  omega

private lemma forbidDiffMax_posSquareSet_add_two_90_le :
    forbidDiffMax (shiftSet posSquareSet 2) 90 ≤ 24 := by
  have h : forbidDiffMax (shiftSet posSquareSet 2) 90 ≤
      forbidDiffMax (shiftSet posSquareSet 2) 21 +
        forbidDiffMax (shiftSet posSquareSet 2) 69 :=
    forbidDiffMax_add_le (shiftSet posSquareSet 2) 21 69
  have h21 := forbidDiffMax_posSquareSet_add_two_21_le
  have h69 := forbidDiffMax_posSquareSet_add_two_69_le
  omega

private lemma forbidDiffMax_posSquareSet_add_two_106_le :
    forbidDiffMax (shiftSet posSquareSet 2) 106 ≤ 28 := by
  have h : forbidDiffMax (shiftSet posSquareSet 2) 106 ≤
      forbidDiffMax (shiftSet posSquareSet 2) 1 +
        forbidDiffMax (shiftSet posSquareSet 2) 105 :=
    forbidDiffMax_add_le (shiftSet posSquareSet 2) 1 105
  rw [forbidDiffMax_posSquareSet_add_two_one] at h
  have h105 := forbidDiffMax_posSquareSet_add_two_105_le
  omega

private lemma forbidDiffMax_posSquareSet_add_two_114_le :
    forbidDiffMax (shiftSet posSquareSet 2) 114 ≤ 30 := by
  have h : forbidDiffMax (shiftSet posSquareSet 2) 114 ≤
      forbidDiffMax (shiftSet posSquareSet 2) 9 +
        forbidDiffMax (shiftSet posSquareSet 2) 105 :=
    forbidDiffMax_add_le (shiftSet posSquareSet 2) 9 105
  have h9 := forbidDiffMax_posSquareSet_add_two_9_le
  have h105 := forbidDiffMax_posSquareSet_add_two_105_le
  omega

private lemma forbidDiffMax_posSquareSet_add_two_126_le :
    forbidDiffMax (shiftSet posSquareSet 2) 126 ≤ 33 := by
  have h : forbidDiffMax (shiftSet posSquareSet 2) 126 ≤
      forbidDiffMax (shiftSet posSquareSet 2) 21 +
        forbidDiffMax (shiftSet posSquareSet 2) 105 :=
    forbidDiffMax_add_le (shiftSet posSquareSet 2) 21 105
  have h21 := forbidDiffMax_posSquareSet_add_two_21_le
  have h105 := forbidDiffMax_posSquareSet_add_two_105_le
  omega

private lemma forbidDiffMax_posSquareSet_add_two_138_le :
    forbidDiffMax (shiftSet posSquareSet 2) 138 ≤ 36 := by
  have h : forbidDiffMax (shiftSet posSquareSet 2) 138 ≤
      forbidDiffMax (shiftSet posSquareSet 2) 69 +
        forbidDiffMax (shiftSet posSquareSet 2) 69 :=
    forbidDiffMax_add_le (shiftSet posSquareSet 2) 69 69
  have h69 := forbidDiffMax_posSquareSet_add_two_69_le
  omega

private lemma forbidDiffMax_posSquareSet_add_two_150_le :
    forbidDiffMax (shiftSet posSquareSet 2) 150 ≤ 39 := by
  have h := forbidDiffMax_add_le (shiftSet posSquareSet 2) 1 149
  rw [forbidDiffMax_posSquareSet_add_two_one, forbidDiffMax_posSquareSet_add_two_149] at h
  exact h

private lemma forbidDiffMax_sp2_upper_pair {p : ℕ × ℕ} (hp : p ∈ sp2UpperPairs) :
    forbidDiffMax (shiftSet posSquareSet 2) p.1 ≤ p.2 := by
  simp only [sp2UpperPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbidDiffMax_posSquareSet_add_two_54_le
  · exact forbidDiffMax_posSquareSet_add_two_58_le
  · exact forbidDiffMax_posSquareSet_add_two_62_le
  · exact forbidDiffMax_posSquareSet_add_two_69_le
  · exact forbidDiffMax_posSquareSet_add_two_70_le
  · exact forbidDiffMax_posSquareSet_add_two_74_le
  · exact forbidDiffMax_posSquareSet_add_two_78_le
  · exact forbidDiffMax_posSquareSet_add_two_82_le
  · exact forbidDiffMax_posSquareSet_add_two_86_le
  · exact forbidDiffMax_posSquareSet_add_two_90_le
  · exact forbidDiffMax_posSquareSet_add_two_94_le
  · exact forbidDiffMax_posSquareSet_add_two_98_le
  · exact forbidDiffMax_posSquareSet_add_two_105_le
  · exact forbidDiffMax_posSquareSet_add_two_106_le
  · exact forbidDiffMax_posSquareSet_add_two_110_le
  · exact forbidDiffMax_posSquareSet_add_two_114_le
  · exact forbidDiffMax_posSquareSet_add_two_118_le
  · exact forbidDiffMax_posSquareSet_add_two_122_le
  · exact forbidDiffMax_posSquareSet_add_two_126_le
  · exact forbidDiffMax_posSquareSet_add_two_130_le
  · exact forbidDiffMax_posSquareSet_add_two_134_le
  · exact forbidDiffMax_posSquareSet_add_two_138_le
  · exact forbidDiffMax_posSquareSet_add_two_142_le
  · exact forbidDiffMax_posSquareSet_add_two_149_le
  · exact forbidDiffMax_posSquareSet_add_two_150_le

/-- Exact formula from the concluding computational remark of Section 3 (`Sp2`): for every
$51 \le N \le 150$, $D(S + 2, N)$ equals the piecewise lower bound `sp2LowerBound N`. -/
theorem forbidDiffMax_posSquareSet_add_two_eq_sp2LowerBound {N : ℕ}
    (h51 : 51 ≤ N) (h150 : N ≤ 150) :
    forbidDiffMax (shiftSet posSquareSet 2) N = sp2LowerBound N := by
  apply le_antisymm _ (sp2LowerBound_le_forbidDiffMax (by omega))
  have hmem : N - 51 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp sp2UpperPairs_all (N - 51) hmem
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp, hprop⟩ := hany
  rw [decide_eq_true_eq, show N - 51 + 51 = N by omega] at hprop
  calc forbidDiffMax (shiftSet posSquareSet 2) N
      ≤ forbidDiffMax (shiftSet posSquareSet 2) p.1 :=
        forbidDiffMax_mono (shiftSet posSquareSet 2) hprop.1
    _ ≤ p.2 := forbidDiffMax_sp2_upper_pair hp
    _ ≤ sp2LowerBoundComp N := hprop.2
    _ = sp2LowerBound N := (sp2LowerBound_eq_comp h150).symm

end MainTheorems

end ForbiddenDifferences
