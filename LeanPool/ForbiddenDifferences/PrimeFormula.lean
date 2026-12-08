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

import Mathlib.Tactic.NormNum

/-!
# Exact Formula for Prime Forbidden Differences

This module formalizes the exact formula for the finitary forbidden-difference extremal count
`D(ℙ, N) = forbidDiffMax primeSet N`, proving that for every `N : ℕ`,
`D(ℙ, N) = ⌈(N : ℝ) / 4⌉₊ + 1_E(N)`, where `E = {2, 3, 4, 11, 12}`.

The lower bound is witnessed by `{1, 2}` for `N ∈ {2, 3, 4}`, `{1, 2, 10, 11}` for
`N ∈ {11, 12}`, and `{4r + 1 : 4r + 1 ≤ N}` elsewhere. The upper bound proceeds by
translation-invariance reduction to sets containing `1` (`exists_forbidDiffMax_one_mem`), finite
case analysis at `N = 8, 10, 20` (and `N = 16` via subadditivity), monotonicity for `N ≤ 20`,
and subadditive decomposition `N = 8q + k` with `k ∈ {0, 1, 5, 6, 7, 10, 19, 20}` for `N > 20`.
All proofs hold under standard Lean axioms.

## Main declarations

- `primeExceptSet`, `primeExceptSet_def`, `mem_primeExceptSet_iff`: the exceptional finite set
  `E = {2, 3, 4, 11, 12}`.
- `primeFormula`, `primeFormula_def`, `primeFormula_eq_nat_div`: the closed-form formula
  `⌈(N : ℝ) / 4⌉₊ + if N ∈ primeExceptSet then 1 else 0` and its integer-division identity.
- `primeFormula_le_forbidDiffMax`: lower bound `primeFormula N ≤ forbidDiffMax primeSet N`.
- `exists_forbidDiffMax_one_mem`: translation-invariance witness for `1 ≤ N` containing `1`.
- `forbidDiffMax_primeSet_eight`, `forbidDiffMax_primeSet_ten`,
  `forbidDiffMax_primeSet_sixteen`, `forbidDiffMax_primeSet_twenty`,
  `forbidDiffMax_primeSet_le_of_le_twenty`: base-case exact evaluations and `N ≤ 20` upper bound.
- `forbidDiffMax_primeSet_eq_primeFormula`, `forbidDiffMax_primeSet`: exact formula for
  `forbidDiffMax primeSet N` for all `N : ℕ`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`):
- Introduction (`pform`): statement of the exact formula for `D(ℙ, N)`.
- Exact formulas and estimates (`forms`, proof of `pform`): lower-bound constructions, exact
  evaluations at `N = 8, 10, 16, 20`, and modulo-`8` subadditive reduction for `N > 20`.

## Formalization Notes

None.
-/

public section

namespace ForbiddenDifferences

section FormulaDefinition

/-- The finite exceptional set $E = \{2, 3, 4, 11, 12\}$ in the formula for
$D(\mathbb{P}, N)$. -/
def primeExceptSet : Finset ℕ :=
  {2, 3, 4, 11, 12}

/-- Definitional unfolding of `primeExceptSet`. -/
theorem primeExceptSet_def : primeExceptSet = ({2, 3, 4, 11, 12} : Finset ℕ) := by
  rfl

/-- Elementwise membership characterization for `primeExceptSet`. -/
theorem mem_primeExceptSet_iff (N : ℕ) :
    N ∈ primeExceptSet ↔ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 11 ∨ N = 12 := by
  rw [primeExceptSet_def]
  simp

/-- The closed-form value $\lceil N / 4 \rceil + \mathbf{1}_E(N)$ for the prime
forbidden-difference extremal count $D(\mathbb{P}, N)$. -/
noncomputable def primeFormula (N : ℕ) : ℕ :=
  ⌈(N : ℝ) / 4⌉₊ + if N ∈ primeExceptSet then 1 else 0

/-- Definitional unfolding of `primeFormula`. -/
theorem primeFormula_def (N : ℕ) :
    primeFormula N = ⌈(N : ℝ) / 4⌉₊ + if N ∈ primeExceptSet then 1 else 0 := by
  rfl

private lemma ceil_div_four_eq (N : ℕ) : ⌈(N : ℝ) / 4⌉₊ = (N + 3) / 4 := by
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

/-- Integer-division form of `primeFormula N`, replacing `⌈(N : ℝ) / 4⌉₊` by `(N + 3) / 4`. -/
theorem primeFormula_eq_nat_div (N : ℕ) :
    primeFormula N = (N + 3) / 4 + if N ∈ primeExceptSet then 1 else 0 := by
  rw [primeFormula_def, ceil_div_four_eq]

end FormulaDefinition

section PrimeDiffHelpers

private lemma notMem_primeSet_of_nonpos {z : ℤ} (hz : z ≤ 0) : z ∉ primeSet :=
  fun h ↦ absurd (pos_of_mem_primeSet h) (by omega)

private lemma natCast_mem_primeSet_iff (n : ℕ) : (n : ℤ) ∈ primeSet ↔ n.Prime := by
  rw [mem_primeSet_iff]
  constructor
  · rintro ⟨p, hp, hpn⟩
    have hEq : p = n := by omega
    rwa [← hEq]
  · intro hn
    exact ⟨n, hn, rfl⟩

private lemma sub_notMem_primeSet_of_le {a b : ℕ} (hab : a ≤ b) :
    (a : ℤ) - (b : ℤ) ∉ primeSet :=
  notMem_primeSet_of_nonpos (by omega)

private lemma sub_mem_primeSet_iff {a b : ℕ} (hab : b < a) :
    (a : ℤ) - (b : ℤ) ∈ primeSet ↔ (a - b).Prime := by
  have hsub : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
  rw [hsub, natCast_mem_primeSet_iff]

private lemma isDiffFreeFinset_primeSet_iff (A : Finset ℕ) :
    IsDiffFreeFinset primeSet A ↔ ∀ a ∈ A, ∀ b ∈ A, b < a → ¬ (a - b).Prime := by
  rw [isDiffFreeFinset_def]
  constructor
  · intro h a ha b hb hba hp
    exact h a ha b hb (by omega) ((sub_mem_primeSet_iff hba).mpr hp)
  · intro h a ha b hb hab
    rcases le_or_gt a b with hle | hlt
    · exact sub_notMem_primeSet_of_le hle
    · rw [sub_mem_primeSet_iff hlt]
      exact h a ha b hb hlt

private lemma ne_of_one_mem_of_prime {A : Finset ℕ} (hfree : IsDiffFreeFinset primeSet A)
    (h1 : 1 ∈ A) {x a : ℕ} (hx : x ∈ A) (ha1 : 1 < a) (hp : (a - 1).Prime) : x ≠ a := by
  rintro rfl
  exact ((isDiffFreeFinset_primeSet_iff A).mp hfree) x hx 1 h1 ha1 hp

end PrimeDiffHelpers

section LowerBound

private lemma one_two_diffFree : IsDiffFreeFinset primeSet {1, 2} := by
  rw [isDiffFreeFinset_primeSet_iff]
  intro a ha b hb hba
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try omega
  exact Nat.not_prime_one

private lemma one_two_ten_eleven_diffFree :
    IsDiffFreeFinset primeSet {1, 2, 10, 11} := by
  rw [isDiffFreeFinset_primeSet_iff]
  intro a ha b hb hba
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> first | omega | decide

private def modFourOneSet (N : ℕ) : Finset ℕ :=
  (Finset.range ((N + 3) / 4)).image (fun r ↦ 4 * r + 1)

private lemma modFourOneSet_subset (N : ℕ) : modFourOneSet N ⊆ Finset.Icc 1 N := by
  intro x hx
  rw [modFourOneSet, Finset.mem_image] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [Finset.mem_range] at hr
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma modFourOneSet_card (N : ℕ) : (modFourOneSet N).card = (N + 3) / 4 := by
  have hinj : Function.Injective (fun r : ℕ ↦ 4 * r + 1) := by
    intro r₁ r₂ h
    dsimp only at h
    omega
  rw [modFourOneSet, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma modFourOneSet_diffFree (N : ℕ) :
    IsDiffFreeFinset primeSet (modFourOneSet N) := by
  rw [isDiffFreeFinset_primeSet_iff]
  intro a ha b hb hba hp
  rw [modFourOneSet, Finset.mem_image] at ha hb
  obtain ⟨r₁, -, rfl⟩ := ha
  obtain ⟨r₂, -, rfl⟩ := hb
  have hsub : (4 * r₁ + 1) - (4 * r₂ + 1) = 4 * (r₁ - r₂) := by omega
  rw [hsub] at hp
  have hdvd2 : 2 ∣ 4 * (r₁ - r₂) := ⟨2 * (r₁ - r₂), by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 hdvd2 with h21 | h2eq
  · omega
  · have hge4 : 4 ≤ 4 * (r₁ - r₂) := by omega
    omega

/-- Lower bound $D(\mathbb{P}, N) \ge \lceil N / 4 \rceil + \mathbf{1}_E(N)$ for all
$N : \mathbb{N}$. -/
theorem primeFormula_le_forbidDiffMax (N : ℕ) :
    primeFormula N ≤ forbidDiffMax primeSet N := by
  rw [primeFormula_eq_nat_div]
  by_cases hE : N ∈ primeExceptSet
  · simp only [hE, ↓reduceIte]
    rw [mem_primeExceptSet_iff] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
      have hcard : (2 + 3) / 4 + 1 = ({1, 2} : Finset ℕ).card := by decide
      rw [hcard]
      exact card_le_forbidDiffMax hsub one_two_diffFree
    · have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 3 := by decide
      have hcard : (3 + 3) / 4 + 1 = ({1, 2} : Finset ℕ).card := by decide
      rw [hcard]
      exact card_le_forbidDiffMax hsub one_two_diffFree
    · have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
      have hcard : (4 + 3) / 4 + 1 = ({1, 2} : Finset ℕ).card := by decide
      rw [hcard]
      exact card_le_forbidDiffMax hsub one_two_diffFree
    · have hsub : ({1, 2, 10, 11} : Finset ℕ) ⊆ Finset.Icc 1 11 := by decide
      have hcard : (11 + 3) / 4 + 1 = ({1, 2, 10, 11} : Finset ℕ).card := by decide
      rw [hcard]
      exact card_le_forbidDiffMax hsub one_two_ten_eleven_diffFree
    · have hsub : ({1, 2, 10, 11} : Finset ℕ) ⊆ Finset.Icc 1 12 := by decide
      have hcard : (12 + 3) / 4 + 1 = ({1, 2, 10, 11} : Finset ℕ).card := by decide
      rw [hcard]
      exact card_le_forbidDiffMax hsub one_two_ten_eleven_diffFree
  · simp only [hE, ↓reduceIte, add_zero]
    rw [← modFourOneSet_card N]
    exact card_le_forbidDiffMax (modFourOneSet_subset N) (modFourOneSet_diffFree N)

end LowerBound

section BaseCases

private lemma shift_one_mem_of_nonempty {X : Set ℤ} {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hfree : IsDiffFreeFinset X A) (hne : A.Nonempty) :
    ∃ A' : Finset ℕ, A' ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A' ∧
      1 ∈ A' ∧ A'.card = A.card := by
  let t : ℕ := A.min' hne - 1
  let A' : Finset ℕ := A.image (· - t)
  have ht_le : ∀ a ∈ A, t ≤ a := by
    intro a ha
    have hmin : A.min' hne ≤ a := Finset.min'_le A a ha
    omega
  have hsub' : A' ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have haIcc := Finset.mem_Icc.mp (hsub ha)
    have hmin : A.min' hne ≤ a := Finset.min'_le A a ha
    have hmin1 : 1 ≤ A.min' hne := (Finset.mem_Icc.mp (hsub (Finset.min'_mem A hne))).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree' : IsDiffFreeFinset X A' := hfree.shift_sub t ht_le
  have h1 : 1 ∈ A' := by
    refine Finset.mem_image.mpr ⟨A.min' hne, Finset.min'_mem A hne, ?_⟩
    have hmin1 : 1 ≤ A.min' hne := (Finset.mem_Icc.mp (hsub (Finset.min'_mem A hne))).1
    omega
  have hinj : Set.InjOn (· - t) (A : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have hta : t ≤ a := ht_le a ha
    have htb : t ≤ b := ht_le b hb
    omega
  exact ⟨A', hsub', hfree', h1, Finset.card_image_of_injOn hinj⟩

/-- For every $N \ge 1$ and $X \subseteq \mathbb{Z}$, some $X$-set $A \subseteq \{1, \dots, N\}$
of maximum cardinality $D(X, N)$ contains $1$. -/
theorem exists_forbidDiffMax_one_mem (X : Set ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧
      1 ∈ A ∧ A.card = forbidDiffMax X N := by
  obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X N
  have h1le : 1 ≤ A.card := by
    calc 1 = forbidDiffMax X 1 := (forbidDiffMax_one X).symm
      _ ≤ forbidDiffMax X N := forbidDiffMax_mono X hN
      _ = A.card := hcard.symm
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A', hsub', hfree', h1, hcard'⟩ := shift_one_mem_of_nonempty hsub hfree hne
  exact ⟨A', hsub', hfree', h1, hcard'.trans hcard⟩

private lemma card_inter_two_five_seven_le_one {A : Finset ℕ}
    (hfree : IsDiffFreeFinset primeSet A) :
    (A ∩ ({2, 5, 7} : Finset ℕ)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  rw [Finset.mem_inter] at hx hy
  by_contra hne
  have hfree' := (isDiffFreeFinset_primeSet_iff A).mp hfree
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hprime : (y - x).Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;>
        first | omega | decide
    exact hfree' y hy.1 x hx.1 hxy hprime
  · have hprime : (x - y).Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;>
        first | omega | decide
    exact hfree' x hx.1 y hy.1 hyx hprime

private lemma primeSet_Icc_eight_subset {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 8)
    (hfree : IsDiffFreeFinset primeSet A) (h1 : 1 ∈ A) :
    A ⊆ insert 1 (A ∩ ({2, 5, 7} : Finset ℕ)) := by
  intro x hx
  have hxIcc := Finset.mem_Icc.mp (hsub hx)
  have hx3 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 3) (by decide)
  have hx4 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 4) (by decide)
  have hx6 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 6) (by decide)
  have hx8 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 8) (by decide)
  rw [Finset.mem_insert, Finset.mem_inter]
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  · refine Or.inr ⟨hx, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Exact value $D(\mathbb{P}, 8) = 2$. -/
theorem forbidDiffMax_primeSet_eight : forbidDiffMax primeSet 8 = 2 := by
  apply le_antisymm
  · obtain ⟨A, hsub, hfree, h1, hcard⟩ := exists_forbidDiffMax_one_mem primeSet (by decide : 1 ≤ 8)
    rw [← hcard]
    have hAsub := primeSet_Icc_eight_subset hsub hfree h1
    have hle1 := card_inter_two_five_seven_le_one hfree
    calc A.card ≤ (insert 1 (A ∩ ({2, 5, 7} : Finset ℕ))).card := Finset.card_le_card hAsub
      _ ≤ (A ∩ ({2, 5, 7} : Finset ℕ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 := by omega
  · have h := primeFormula_le_forbidDiffMax 8
    rw [primeFormula_eq_nat_div] at h
    have hnot : (8 : ℕ) ∉ primeExceptSet := by decide
    simp only [hnot, ↓reduceIte] at h
    omega

/-- Exact value $D(\mathbb{P}, 10) = 3$. -/
theorem forbidDiffMax_primeSet_ten : forbidDiffMax primeSet 10 = 3 := by
  apply le_antisymm
  · obtain ⟨A, hsub, hfree, h1, hcard⟩ :=
      exists_forbidDiffMax_one_mem primeSet (by decide : 1 ≤ 10)
    rw [← hcard]
    by_cases h257 : 2 ∈ A ∨ 5 ∈ A ∨ 7 ∈ A
    · have hAsub : A ⊆ insert 1 ((A ∩ ({2, 5, 7} : Finset ℕ)) ∪ (A ∩ ({9, 10} : Finset ℕ))) := by
        intro x hx
        have hxIcc := Finset.mem_Icc.mp (hsub hx)
        have hx3 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 3) (by decide)
        have hx4 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 4) (by decide)
        have hx6 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 6) (by decide)
        have hx8 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 8) (by decide)
        rw [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · refine Or.inr ?_
          by_cases hx910 : x = 9 ∨ x = 10
          · exact Or.inr ⟨hx, by simpa only [Finset.mem_insert, Finset.mem_singleton]⟩
          · refine Or.inl ⟨hx, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
      have hfree' := (isDiffFreeFinset_primeSet_iff A).mp hfree
      have h910 : (A ∩ ({9, 10} : Finset ℕ)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        rw [Finset.mem_inter] at hx hy
        have hx910 : x = 9 ∨ x = 10 := by simpa using hx.2
        have hy910 : y = 9 ∨ y = 10 := by simpa using hy.2
        have h9not : ¬ (9 ∈ A ∧ 10 ∈ A) := by
          rintro ⟨h9, h10⟩
          rcases h257 with h2 | h5 | h7
          · exact hfree' 9 h9 2 h2 (by decide) (by decide)
          · exact hfree' 10 h10 5 h5 (by decide) (by decide)
          · exact hfree' 9 h9 7 h7 (by decide) (by decide)
        rcases hx910 with rfl | rfl <;> rcases hy910 with rfl | rfl
        · rfl
        · exact absurd ⟨hx.1, hy.1⟩ h9not
        · exact absurd ⟨hy.1, hx.1⟩ h9not
        · rfl
      have hle1 := card_inter_two_five_seven_le_one hfree
      calc A.card ≤ (insert 1 ((A ∩ ({2, 5, 7} : Finset ℕ)) ∪
            (A ∩ ({9, 10} : Finset ℕ)))).card := Finset.card_le_card hAsub
        _ ≤ ((A ∩ ({2, 5, 7} : Finset ℕ)) ∪ (A ∩ ({9, 10} : Finset ℕ))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (A ∩ ({2, 5, 7} : Finset ℕ)).card + (A ∩ ({9, 10} : Finset ℕ)).card + 1 := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ 3 := by omega
    · have hAsub : A ⊆ ({1, 9, 10} : Finset ℕ) := by
        intro x hx
        have hxIcc := Finset.mem_Icc.mp (hsub hx)
        have hx2 : x ≠ 2 := by rintro rfl; exact h257 (Or.inl hx)
        have hx3 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 3) (by decide)
        have hx4 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 4) (by decide)
        have hx5 : x ≠ 5 := by rintro rfl; exact h257 (Or.inr (Or.inl hx))
        have hx6 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 6) (by decide)
        have hx7 : x ≠ 7 := by rintro rfl; exact h257 (Or.inr (Or.inr hx))
        have hx8 := ne_of_one_mem_of_prime hfree h1 hx (by decide : 1 < 8) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard3 : ({1, 9, 10} : Finset ℕ).card = 3 := by decide
      calc A.card ≤ ({1, 9, 10} : Finset ℕ).card := Finset.card_le_card hAsub
        _ = 3 := hcard3
  · have h := primeFormula_le_forbidDiffMax 10
    rw [primeFormula_eq_nat_div] at h
    have hnot : (10 : ℕ) ∉ primeExceptSet := by decide
    simp only [hnot, ↓reduceIte] at h
    omega

/-- Exact value $D(\mathbb{P}, 16) = 4$. -/
theorem forbidDiffMax_primeSet_sixteen : forbidDiffMax primeSet 16 = 4 := by
  apply le_antisymm
  · calc forbidDiffMax primeSet 16 = forbidDiffMax primeSet (8 + 8) := by norm_num
      _ ≤ forbidDiffMax primeSet 8 + forbidDiffMax primeSet 8 :=
          forbidDiffMax_add_le primeSet 8 8
      _ = 4 := by rw [forbidDiffMax_primeSet_eight]
  · have h := primeFormula_le_forbidDiffMax 16
    rw [primeFormula_eq_nat_div] at h
    have hnot : (16 : ℕ) ∉ primeExceptSet := by decide
    simp only [hnot, ↓reduceIte] at h
    omega

/-- Exact value $D(\mathbb{P}, 20) = 5$. -/
theorem forbidDiffMax_primeSet_twenty : forbidDiffMax primeSet 20 = 5 := by
  apply le_antisymm
  · obtain ⟨A, hsub, hfree, h1, hcard⟩ :=
      exists_forbidDiffMax_one_mem primeSet (by decide : 1 ≤ 20)
    rw [← hcard]
    let B : Finset ℕ := A.filter (· ≤ 16)
    let C : Finset ℕ := A.filter (16 < ·)
    have hBsub : B ⊆ Finset.Icc 1 16 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hx.1)).1, hx.2⟩
    have hBcard : B.card ≤ 4 := by
      calc B.card ≤ forbidDiffMax primeSet 16 :=
            card_le_forbidDiffMax hBsub (hfree.subset (Finset.filter_subset _ _))
        _ = 4 := forbidDiffMax_primeSet_sixteen
    have hfree' := (isDiffFreeFinset_primeSet_iff A).mp hfree
    have hCcard : C.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rw [Finset.mem_filter] at hx hy
      have hxIcc := Finset.mem_Icc.mp (hsub hx.1)
      have hyIcc := Finset.mem_Icc.mp (hsub hy.1)
      have hx18 := ne_of_one_mem_of_prime hfree h1 hx.1 (by decide : 1 < 18) (by decide)
      have hx20 := ne_of_one_mem_of_prime hfree h1 hx.1 (by decide : 1 < 20) (by decide)
      have hy18 := ne_of_one_mem_of_prime hfree h1 hy.1 (by decide : 1 < 18) (by decide)
      have hy20 := ne_of_one_mem_of_prime hfree h1 hy.1 (by decide : 1 < 20) (by decide)
      have hx1719 : x = 17 ∨ x = 19 := by omega
      have hy1719 : y = 17 ∨ y = 19 := by omega
      rcases hx1719 with rfl | rfl <;> rcases hy1719 with rfl | rfl
      · rfl
      · exact absurd (by decide : (19 - 17).Prime) (hfree' 19 hy.1 17 hx.1 (by decide))
      · exact absurd (by decide : (19 - 17).Prime) (hfree' 19 hx.1 17 hy.1 (by decide))
      · rfl
    have hdisj : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      rw [Finset.mem_filter] at hxB hxC
      omega
    have hunion : A = B ∪ C := by
      ext x
      simp only [B, C, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx ↦ (le_or_gt x 16).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    calc A.card = (B ∪ C).card := by rw [hunion]
      _ = B.card + C.card := Finset.card_union_of_disjoint hdisj
      _ ≤ 5 := by omega
  · have h := primeFormula_le_forbidDiffMax 20
    rw [primeFormula_eq_nat_div] at h
    have hnot : (20 : ℕ) ∉ primeExceptSet := by decide
    simp only [hnot, ↓reduceIte] at h
    omega

/-- Upper bound $D(\mathbb{P}, N) \le \lceil N / 4 \rceil + \mathbf{1}_E(N)$ for all $N \le 20$. -/
theorem forbidDiffMax_primeSet_le_of_le_twenty {N : ℕ} (hN : N ≤ 20) :
    forbidDiffMax primeSet N ≤ primeFormula N := by
  rw [primeFormula_eq_nat_div]
  rcases eq_or_ne N 0 with rfl | h0
  · simp
  · rcases eq_or_ne N 1 with rfl | h1
    · rw [forbidDiffMax_one]
      have hnot : (1 : ℕ) ∉ primeExceptSet := by decide
      simp only [hnot, ↓reduceIte]
      omega
    · by_cases h8 : N ≤ 8
      · have hle : forbidDiffMax primeSet N ≤ 2 :=
          (forbidDiffMax_mono primeSet h8).trans forbidDiffMax_primeSet_eight.le
        by_cases hE : N ∈ primeExceptSet
        · simp only [hE, ↓reduceIte]
          rw [mem_primeExceptSet_iff] at hE
          omega
        · simp only [hE, ↓reduceIte]
          rw [mem_primeExceptSet_iff] at hE
          omega
      · by_cases h10 : N ≤ 10
        · have hle : forbidDiffMax primeSet N ≤ 3 :=
            (forbidDiffMax_mono primeSet h10).trans forbidDiffMax_primeSet_ten.le
          have hnot : N ∉ primeExceptSet := by
            rw [mem_primeExceptSet_iff]
            omega
          simp only [hnot, ↓reduceIte]
          omega
        · by_cases h16 : N ≤ 16
          · have hle : forbidDiffMax primeSet N ≤ 4 :=
              (forbidDiffMax_mono primeSet h16).trans forbidDiffMax_primeSet_sixteen.le
            by_cases hE : N ∈ primeExceptSet
            · simp only [hE, ↓reduceIte]
              rw [mem_primeExceptSet_iff] at hE
              omega
            · simp only [hE, ↓reduceIte]
              rw [mem_primeExceptSet_iff] at hE
              omega
          · have hle : forbidDiffMax primeSet N ≤ 5 :=
              (forbidDiffMax_mono primeSet hN).trans forbidDiffMax_primeSet_twenty.le
            have hnot : N ∉ primeExceptSet := by
              rw [mem_primeExceptSet_iff]
              omega
            simp only [hnot, ↓reduceIte]
            omega

end BaseCases

section MainTheorem

private lemma forbidDiffMax_primeSet_step_eight {N k : ℕ} (hkN : k ≤ N) (hk20 : k ≤ 20)
    (hmod : (N - k) % 8 = 0) (hkE : k ∉ primeExceptSet) (hNE : N ∉ primeExceptSet)
    (heq : ((N - k) / 8) * 2 + (k + 3) / 4 = (N + 3) / 4) :
    forbidDiffMax primeSet N ≤ primeFormula N := by
  have hN : N = ((N - k) / 8) * 8 + k := by omega
  have hfk : primeFormula k = (k + 3) / 4 := by
    rw [primeFormula_eq_nat_div]
    simp only [hkE, ↓reduceIte, add_zero]
  have hfN : primeFormula N = (N + 3) / 4 := by
    rw [primeFormula_eq_nat_div]
    simp only [hNE, ↓reduceIte, add_zero]
  rw [hfN, ← heq]
  calc forbidDiffMax primeSet N
      = forbidDiffMax primeSet (((N - k) / 8) * 8 + k) := by rw [← hN]
    _ ≤ ((N - k) / 8) * forbidDiffMax primeSet 8 + forbidDiffMax primeSet k :=
        forbidDiffMax_mul_add_le primeSet ((N - k) / 8) 8 k
    _ = ((N - k) / 8) * 2 + forbidDiffMax primeSet k := by
        rw [forbidDiffMax_primeSet_eight]
    _ ≤ ((N - k) / 8) * 2 + primeFormula k :=
        Nat.add_le_add_left (forbidDiffMax_primeSet_le_of_le_twenty hk20) _
    _ = ((N - k) / 8) * 2 + (k + 3) / 4 := by rw [hfk]

/-- Exact formula for prime forbidden differences in terms of `primeFormula`:
`forbidDiffMax primeSet N = primeFormula N` for all `N : ℕ`. -/
theorem forbidDiffMax_primeSet_eq_primeFormula (N : ℕ) :
    forbidDiffMax primeSet N = primeFormula N := by
  apply le_antisymm _ (primeFormula_le_forbidDiffMax N)
  by_cases hN : N ≤ 20
  · exact forbidDiffMax_primeSet_le_of_le_twenty hN
  · have hNE : N ∉ primeExceptSet := by
      rw [mem_primeExceptSet_iff]
      omega
    have hmod : N % 8 = 0 ∨ N % 8 = 1 ∨ N % 8 = 2 ∨ N % 8 = 3 ∨
        N % 8 = 4 ∨ N % 8 = 5 ∨ N % 8 = 6 ∨ N % 8 = 7 := by
      omega
    rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact forbidDiffMax_primeSet_step_eight (k := 0) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 1) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 10) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 19) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 20) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 5) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 6) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)
    · exact forbidDiffMax_primeSet_step_eight (k := 7) (by omega) (by decide)
        (by omega) (by decide) hNE (by omega)

/-- Exact formula for $D(\mathbb{P}, N)$: for all $N : \mathbb{N}$,
$D(\mathbb{P}, N) = \lceil N / 4 \rceil + \mathbf{1}_E(N)$ where $E = \{2, 3, 4, 11, 12\}$. -/
theorem forbidDiffMax_primeSet (N : ℕ) :
    forbidDiffMax primeSet N = ⌈(N : ℝ) / 4⌉₊ + if N ∈ primeExceptSet then 1 else 0 :=
  (forbidDiffMax_primeSet_eq_primeFormula N).trans (primeFormula_def N)

end MainTheorem

end ForbiddenDifferences
