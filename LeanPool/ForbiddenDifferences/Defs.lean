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

public import LeanPool.ForbiddenDifferences.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Forbidden-Difference Sets, Finitary Extremal Counts, and Intersectivity Measure

Foundational definitions and basic APIs for forbidden-difference sets (`X`-sets), the finitary
extremal counting function `D(X, N)`, subadditivity under translation invariance, natural density,
Ruzsa's intersectivity measure `μ(X)`, intersective sets, and canonical integer difference sets
(`ℙ`, positive squares `S`, and shifts `X + k`).

In the source paper, `ℕ = {1, 2, 3, ...}` and `[N] = {1, 2, ..., N}`. We represent `[N]` by
`Finset.Icc 1 N` and positive-integer subsets `A ⊆ ℕ` via `IsNatDiffFree X A` (requiring
`0 < n` for every `n ∈ A`).

## Main declarations

- `IsDiffFreeSet`, `isDiffFreeSet_def`, `isDiffFreeSet_iff`, `isDiffFreeSet_empty`,
  `isDiffFreeSet_singleton`, `IsDiffFreeSet.mono_set`, `IsDiffFreeSet.anti_forbid`,
  `IsDiffFreeSet.vadd_int`, `IsDiffFreeSet.neg_set`, `isDiffFreeSet_sdiff_zero`.
- `IsNatDiffFree`, `isNatDiffFree_def`, `isNatDiffFree_iff`, `isNatDiffFree_empty`,
  `IsNatDiffFree.mono_set`, `IsNatDiffFree.anti_forbid`, `isNatDiffFree_sdiff_zero`.
- `IsDiffFreeFinset`, `isDiffFreeFinset_def`, `isDiffFreeFinset_iff_set`,
  `isDiffFreeFinset_iff_natDiffFree`, `isDiffFreeFinset_empty`, `isDiffFreeFinset_singleton`,
  `IsDiffFreeFinset.subset`, `IsDiffFreeFinset.anti_forbid`, `IsDiffFreeFinset.shift_add`,
  `IsDiffFreeFinset.shift_sub`, `isDiffFreeFinset_sdiff_zero`.
- `forbidDiffMax`, `forbidDiffMax_def`, `exists_forbidDiffMax`, `card_le_forbidDiffMax`,
  `forbidDiffMax_le_iff`, `le_forbidDiffMax_iff`, `forbidDiffMax_zero`, `forbidDiffMax_one`,
  `forbidDiffMax_le_self`, `forbidDiffMax_mono`, `forbidDiffMax_anti_set`,
  `forbidDiffMax_sdiff_zero`, `forbidDiffMax_empty`, `forbidDiffMax_univ`,
  `forbidDiffMax_add_le`, `forbidDiffMax_mul_add_le`.
- `HasNaturalDensity`, `hasNaturalDensity_def`, `HasNaturalDensity.upperNaturalDensity_eq`,
  `intersectivityMeasure`, `intersectivityMeasure_def`, `intersectivityMeasure_nonneg`,
  `intersectivityMeasure_le_one`, `upperNaturalDensity_le_intersectivityMeasure`,
  `intersectivityMeasure_le_of_forall`, `intersectivityMeasure_anti_set`,
  `intersectivityMeasure_sdiff_zero`, `intersectivityMeasure_empty`,
  `intersectivityMeasure_univ`, `IsIntersective`, `isIntersective_def`, `isIntersective_iff`.
- `primeSet`, `mem_primeSet_iff`, `zero_notMem_primeSet`, `pos_of_mem_primeSet`, `posSquareSet`,
  `mem_posSquareSet_iff`, `zero_notMem_posSquareSet`, `pos_of_mem_posSquareSet`, `shiftSet`,
  `mem_shiftSet_iff`, `mem_shiftSet_sub_iff`, `mem_shiftSet_neg_iff`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`):
- Introduction (finitary extremal function `D(X, N)`, natural density, upper density,
  intersectivity measure `μ(X)`, `X`-sets, intersectivity, and examples `P`, `S`, `S + k`, `P - 1`).
- Exact formulas and estimates (subadditivity of `D(X, N)` via translation invariance).

## Formalization Notes

None.
-/

public section

namespace ForbiddenDifferences

open scoped Pointwise

section DiffFreeSet

/-- A subset $A \subseteq \mathbb{Z}$ is an $X$-set (difference-free with respect to $X$) if no
two distinct elements of $A$ differ by an element of $X$, equivalently
$(A - A) \cap X \subseteq \{0\}$. -/
def IsDiffFreeSet (X : Set ℤ) (A : Set ℤ) : Prop :=
  (A - A) ∩ X ⊆ {0}

/-- Definitional unfolding of `IsDiffFreeSet`. -/
theorem isDiffFreeSet_def (X A : Set ℤ) :
    IsDiffFreeSet X A = ((A - A) ∩ X ⊆ {0}) := by
  rfl

/-- Elementwise characterization of `IsDiffFreeSet`: `A` is an `X`-set iff no two distinct
elements `a, b ∈ A` have `a - b ∈ X`. -/
@[simp, grind =]
theorem isDiffFreeSet_iff (X A : Set ℤ) :
    IsDiffFreeSet X A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a - b ∉ X := by
  rw [isDiffFreeSet_def]
  constructor
  · intro h a ha b hb hab hx
    have hmem : a - b ∈ (A - A) ∩ X := ⟨Set.sub_mem_sub ha hb, hx⟩
    have hzero : a - b = 0 := Set.mem_singleton_iff.mp (h hmem)
    exact hab (sub_eq_zero.mp hzero)
  · intro h z hz
    rcases hz with ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
    by_cases hab : a = b
    · subst hab
      simp
    · exact False.elim (h a ha b hb hab hx)

/-- The empty set $\emptyset \subseteq \mathbb{Z}$ is an $X$-set for every $X \subseteq \mathbb{Z}$.
-/
theorem isDiffFreeSet_empty (X : Set ℤ) : IsDiffFreeSet X ∅ := by
  simp

/-- Every singleton `{a} ⊆ ℤ` is an `X`-set for every `X ⊆ ℤ`. -/
theorem isDiffFreeSet_singleton (X : Set ℤ) (a : ℤ) : IsDiffFreeSet X {a} := by
  simp

/-- Any subset of an `X`-set in `ℤ` is again an `X`-set. -/
theorem IsDiffFreeSet.mono_set {X A B : Set ℤ} (hB : IsDiffFreeSet X B) (hAB : A ⊆ B) :
    IsDiffFreeSet X A :=
  (isDiffFreeSet_iff X A).mpr fun a ha b hb hab ↦
    (isDiffFreeSet_iff X B).mp hB a (hAB ha) b (hAB hb) hab

/-- Reducing the forbidden difference set preserves the `X`-set property. -/
theorem IsDiffFreeSet.anti_forbid {X Y A : Set ℤ} (hY : IsDiffFreeSet Y A) (hXY : X ⊆ Y) :
    IsDiffFreeSet X A :=
  (isDiffFreeSet_iff X A).mpr fun a ha b hb hab hx ↦
    (isDiffFreeSet_iff Y A).mp hY a ha b hb hab (hXY hx)

/-- Translation invariance of `X`-sets: shifting an `X`-set by `t : ℤ` yields an `X`-set. -/
theorem IsDiffFreeSet.vadd_int {X A : Set ℤ} (hA : IsDiffFreeSet X A) (t : ℤ) :
    IsDiffFreeSet X ((· + t) '' A) := by
  rw [isDiffFreeSet_iff] at hA ⊢
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hx
  have hab : a ≠ b := fun h ↦ hne (congrArg (· + t) h)
  have hsub : (a + t) - (b + t) = a - b := by ring
  rw [hsub] at hx
  exact hA a ha b hb hab hx

/-- Reflection invariance of `X`-sets: negating an `X`-set yields an `X`-set. -/
theorem IsDiffFreeSet.neg_set {X A : Set ℤ} (hA : IsDiffFreeSet X A) :
    IsDiffFreeSet X (Neg.neg '' A) := by
  rw [isDiffFreeSet_iff] at hA ⊢
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hx
  have hba : b ≠ a := fun h ↦ hne (congrArg Neg.neg h.symm)
  have hsub : (-a) - (-b) = b - a := by ring
  rw [hsub] at hx
  exact hA b hb a ha hba hx

/-- Removing `0` from `X` does not change which sets are `X`-sets. -/
theorem isDiffFreeSet_sdiff_zero (X A : Set ℤ) :
    IsDiffFreeSet (X \ {0}) A ↔ IsDiffFreeSet X A := by
  constructor
  · intro h
    rw [isDiffFreeSet_iff] at h ⊢
    intro a ha b hb hab hx
    exact h a ha b hb hab ⟨hx, sub_ne_zero.mpr hab⟩
  · intro h
    exact h.anti_forbid Set.sdiff_subset

end DiffFreeSet

section NatDiffFree

/-- A subset $A \subseteq \mathbb{N}$ of positive integers is an $X$-set if every element of $A$
is positive and its integer image has no distinct elements differing by an element of $X$. -/
def IsNatDiffFree (X : Set ℤ) (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 0 < n) ∧ IsDiffFreeSet X (Nat.cast '' A)

/-- Definitional unfolding of `IsNatDiffFree`. -/
theorem isNatDiffFree_def (X : Set ℤ) (A : Set ℕ) :
    IsNatDiffFree X A = ((∀ n ∈ A, 0 < n) ∧ IsDiffFreeSet X (Nat.cast '' A)) := by
  rfl

/-- Elementwise characterization of `IsNatDiffFree`. -/
@[simp, grind =]
theorem isNatDiffFree_iff (X : Set ℤ) (A : Set ℕ) :
    IsNatDiffFree X A ↔
      (∀ n ∈ A, 0 < n) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a : ℤ) - (b : ℤ) ∉ X := by
  rw [isNatDiffFree_def, isDiffFreeSet_iff]
  constructor
  · rintro ⟨hpos, hdiff⟩
    refine ⟨hpos, fun a ha b hb hab ↦ ?_⟩
    exact hdiff a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ (fun h ↦ hab (Int.ofNat.inj h))
  · rintro ⟨hpos, hdiff⟩
    refine ⟨hpos, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hdiff a ha b hb (fun h ↦ hne (congrArg Nat.cast h))

/-- The empty subset of `ℕ` satisfies `IsNatDiffFree X ∅` for every `X : Set ℤ`. -/
theorem isNatDiffFree_empty (X : Set ℤ) : IsNatDiffFree X ∅ := by
  simp

/-- Subsets of positive-integer `X`-sets are positive-integer `X`-sets. -/
theorem IsNatDiffFree.mono_set {X : Set ℤ} {A B : Set ℕ} (hB : IsNatDiffFree X B)
    (hAB : A ⊆ B) : IsNatDiffFree X A :=
  ⟨fun n hn ↦ hB.1 n (hAB hn), hB.2.mono_set (Set.image_mono hAB)⟩

/-- Reducing the forbidden set preserves `IsNatDiffFree`. -/
theorem IsNatDiffFree.anti_forbid {X Y : Set ℤ} {A : Set ℕ} (hY : IsNatDiffFree Y A)
    (hXY : X ⊆ Y) : IsNatDiffFree X A :=
  ⟨hY.1, hY.2.anti_forbid hXY⟩

/-- Removing `0` from `X` does not change `IsNatDiffFree X A`. -/
theorem isNatDiffFree_sdiff_zero (X : Set ℤ) (A : Set ℕ) :
    IsNatDiffFree (X \ {0}) A ↔ IsNatDiffFree X A := by
  rw [isNatDiffFree_def, isNatDiffFree_def, isDiffFreeSet_sdiff_zero]

end NatDiffFree

section DiffFreeFinset

/-- A finite set `A : Finset ℕ` has no forbidden differences in `X` if no two distinct elements
`a, b ∈ A` satisfy `(a : ℤ) - (b : ℤ) ∈ X`. -/
def IsDiffFreeFinset (X : Set ℤ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a : ℤ) - (b : ℤ) ∉ X

/-- Definitional unfolding of `IsDiffFreeFinset`. -/
theorem isDiffFreeFinset_def (X : Set ℤ) (A : Finset ℕ) :
    IsDiffFreeFinset X A = (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a : ℤ) - (b : ℤ) ∉ X) := by
  rfl

/-- Equivalence between `IsDiffFreeFinset X A` and `IsDiffFreeSet X` on the integer image of `A`.
-/
theorem isDiffFreeFinset_iff_set (X : Set ℤ) (A : Finset ℕ) :
    IsDiffFreeFinset X A ↔ IsDiffFreeSet X (Nat.cast '' (A : Set ℕ)) := by
  rw [isDiffFreeFinset_def, isDiffFreeSet_iff]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact h a ha b hb (fun heq ↦ hne (congrArg Nat.cast heq))
  · intro h a ha b hb hab
    exact h a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ (fun heq ↦ hab (Int.ofNat.inj heq))

/-- On a finite set `A` of positive integers, `IsDiffFreeFinset X A` coincides with
`IsNatDiffFree X (A : Set ℕ)`. -/
theorem isDiffFreeFinset_iff_natDiffFree (X : Set ℤ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    IsDiffFreeFinset X A ↔ IsNatDiffFree X (A : Set ℕ) := by
  rw [isDiffFreeFinset_iff_set, isNatDiffFree_def]
  exact ⟨fun h ↦ ⟨fun n hn ↦ hpos n hn, h⟩, fun h ↦ h.2⟩

/-- The empty `Finset ℕ` has no forbidden differences in `X`. -/
@[simp]
theorem isDiffFreeFinset_empty (X : Set ℤ) : IsDiffFreeFinset X ∅ := by
  intro a ha
  exact absurd ha (Finset.notMem_empty a)

/-- Any singleton `{a} : Finset ℕ` has no forbidden differences in `X`. -/
@[simp]
theorem isDiffFreeFinset_singleton (X : Set ℤ) (a : ℕ) : IsDiffFreeFinset X {a} := by
  intro x hx y hy hne
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hne

/-- Any subset of a finite difference-free set is difference-free. -/
theorem IsDiffFreeFinset.subset {X : Set ℤ} {A B : Finset ℕ} (hB : IsDiffFreeFinset X B)
    (hAB : A ⊆ B) : IsDiffFreeFinset X A :=
  fun a ha b hb hab ↦ hB a (hAB ha) b (hAB hb) hab

/-- Reducing the forbidden difference set preserves `IsDiffFreeFinset`. -/
theorem IsDiffFreeFinset.anti_forbid {X Y : Set ℤ} {A : Finset ℕ} (hY : IsDiffFreeFinset Y A)
    (hXY : X ⊆ Y) : IsDiffFreeFinset X A :=
  fun a ha b hb hab hx ↦ hY a ha b hb hab (hXY hx)

/-- Right-shifting a finite difference-free set by `t : ℕ` preserves difference-freeness. -/
theorem IsDiffFreeFinset.shift_add {X : Set ℤ} {A : Finset ℕ} (hA : IsDiffFreeFinset X A)
    (t : ℕ) : IsDiffFreeFinset X (A.image (· + t)) := by
  intro _ ha _ hb hne
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hb
  have hab : a ≠ b := fun h ↦ hne (by omega)
  have hsub : ((a + t : ℕ) : ℤ) - ((b + t : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
  rw [hsub]
  exact hA a haA b hbA hab

/-- Left-shifting a finite difference-free set `A` by `t : ℕ`, provided `t ≤ a` for all `a ∈ A`,
preserves difference-freeness. -/
theorem IsDiffFreeFinset.shift_sub {X : Set ℤ} {A : Finset ℕ} (hA : IsDiffFreeFinset X A)
    (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) : IsDiffFreeFinset X (A.image (· - t)) := by
  intro _ ha _ hb hne
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hb
  have hta : t ≤ a := ht a haA
  have htb : t ≤ b := ht b hbA
  have hab : a ≠ b := fun h ↦ hne (by omega)
  have hsub : ((a - t : ℕ) : ℤ) - ((b - t : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
  rw [hsub]
  exact hA a haA b hbA hab

/-- Removing `0` from `X` does not affect `IsDiffFreeFinset`. -/
theorem isDiffFreeFinset_sdiff_zero (X : Set ℤ) (A : Finset ℕ) :
    IsDiffFreeFinset (X \ {0}) A ↔ IsDiffFreeFinset X A := by
  constructor
  · intro h a ha b hb hab hx
    exact h a ha b hb hab ⟨hx, fun h0 ↦ hab (Int.ofNat.inj (sub_eq_zero.mp h0))⟩
  · intro h
    exact h.anti_forbid Set.sdiff_subset

end DiffFreeFinset

section ForbidDiffMax

/-- The finitary forbidden-difference extremal count $D(X, N)$, defined as the maximum
cardinality of an $X$-set $A \subseteq \{1, \dots, N\}$. -/
noncomputable def forbidDiffMax (X : Set ℤ) (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧ A.card = k}

/-- Definitional unfolding of `forbidDiffMax`. -/
theorem forbidDiffMax_def (X : Set ℤ) (N : ℕ) :
    forbidDiffMax X N =
      sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧ A.card = k} := by
  rfl

private lemma forbidDiffMax_set_nonempty (X : Set ℤ) (N : ℕ) :
    {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, isDiffFreeFinset_empty X, rfl⟩

private lemma forbidDiffMax_set_bddAbove (X : Set ℤ) (N : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧ A.card = k} := by
  refine ⟨N, ?_⟩
  rintro k ⟨A, hsub, _, rfl⟩
  calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by rw [Nat.card_Icc]; omega

/-- The maximum `forbidDiffMax X N` is attained by some `X`-set `A ⊆ Finset.Icc 1 N`. -/
theorem exists_forbidDiffMax (X : Set ℤ) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧ A.card = forbidDiffMax X N := by
  rw [forbidDiffMax_def]
  exact Nat.sSup_mem (forbidDiffMax_set_nonempty X N) (forbidDiffMax_set_bddAbove X N)

/-- Every `X`-set `A ⊆ Finset.Icc 1 N` has cardinality at most `forbidDiffMax X N`. -/
theorem card_le_forbidDiffMax {X : Set ℤ} {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hfree : IsDiffFreeFinset X A) :
    A.card ≤ forbidDiffMax X N :=
  le_csSup (forbidDiffMax_set_bddAbove X N) ⟨A, hsub, hfree, rfl⟩

/-- Upper-bound characterization of `forbidDiffMax X N ≤ k`. -/
theorem forbidDiffMax_le_iff {X : Set ℤ} {N k : ℕ} :
    forbidDiffMax X N ≤ k ↔
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsDiffFreeFinset X A → A.card ≤ k := by
  constructor
  · intro hle A hsub hfree
    exact (card_le_forbidDiffMax hsub hfree).trans hle
  · intro h
    obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X N
    rw [← hcard]
    exact h A hsub hfree

/-- Lower-bound characterization of `k ≤ forbidDiffMax X N`. -/
theorem le_forbidDiffMax_iff {X : Set ℤ} {N k : ℕ} :
    k ≤ forbidDiffMax X N ↔
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsDiffFreeFinset X A ∧ k ≤ A.card := by
  constructor
  · intro hle
    obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X N
    exact ⟨A, hsub, hfree, hcard ▸ hle⟩
  · rintro ⟨A, hsub, hfree, hle⟩
    exact hle.trans (card_le_forbidDiffMax hsub hfree)

/-- When `N = 0`, `Finset.Icc 1 0` is empty, so `forbidDiffMax X 0 = 0`. -/
@[simp]
theorem forbidDiffMax_zero (X : Set ℤ) : forbidDiffMax X 0 = 0 := by
  obtain ⟨A, hsub, _, hcard⟩ := exists_forbidDiffMax X 0
  have hIcc : Finset.Icc 1 0 = ∅ := rfl
  rw [hIcc, Finset.subset_empty] at hsub
  rw [← hcard, hsub, Finset.card_empty]

/-- For every `X : Set ℤ`, `forbidDiffMax X 1 = 1`, witnessed by `{1}`. -/
theorem forbidDiffMax_one (X : Set ℤ) : forbidDiffMax X 1 = 1 := by
  apply le_antisymm
  · rw [forbidDiffMax_le_iff]
    intro A hsub _
    calc A.card ≤ (Finset.Icc 1 1).card := Finset.card_le_card hsub
      _ = 1 := by decide
  · refine card_le_forbidDiffMax ?_ (isDiffFreeFinset_singleton X 1)
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp

/-- Trivial upper bound: `forbidDiffMax X N ≤ N`. -/
theorem forbidDiffMax_le_self (X : Set ℤ) (N : ℕ) : forbidDiffMax X N ≤ N := by
  rw [forbidDiffMax_le_iff]
  intro A hsub _
  calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by rw [Nat.card_Icc]; omega

/-- Monotonicity of `forbidDiffMax X N` in `N`. -/
theorem forbidDiffMax_mono (X : Set ℤ) {N M : ℕ} (hNM : N ≤ M) :
    forbidDiffMax X N ≤ forbidDiffMax X M := by
  obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X N
  rw [← hcard]
  exact card_le_forbidDiffMax (hsub.trans (Finset.Icc_subset_Icc_right hNM)) hfree

/-- Antitonicity of `forbidDiffMax X N` in the forbidden difference set `X`. -/
theorem forbidDiffMax_anti_set {X Y : Set ℤ} (hXY : X ⊆ Y) (N : ℕ) :
    forbidDiffMax Y N ≤ forbidDiffMax X N := by
  obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax Y N
  rw [← hcard]
  exact card_le_forbidDiffMax hsub (hfree.anti_forbid hXY)

/-- Removing `0` from `X` does not change `forbidDiffMax`. -/
theorem forbidDiffMax_sdiff_zero (X : Set ℤ) (N : ℕ) :
    forbidDiffMax (X \ {0}) N = forbidDiffMax X N := by
  simp only [forbidDiffMax_def, isDiffFreeFinset_sdiff_zero]

/-- When no differences are forbidden (`X = ∅`), `forbidDiffMax ∅ N = N`. -/
theorem forbidDiffMax_empty (N : ℕ) : forbidDiffMax ∅ N = N := by
  apply le_antisymm (forbidDiffMax_le_self ∅ N)
  have hfree : IsDiffFreeFinset ∅ (Finset.Icc 1 N) := fun _ _ _ _ _ hx ↦ hx
  have hle := card_le_forbidDiffMax (Finset.Subset.refl (Finset.Icc 1 N)) hfree
  rwa [Nat.card_Icc, show N + 1 - 1 = N by omega] at hle

/-- When every difference is forbidden (`X = Set.univ`), `forbidDiffMax Set.univ N = min N 1`. -/
theorem forbidDiffMax_univ (N : ℕ) : forbidDiffMax Set.univ N = min N 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hmin : min N 1 = 1 := Nat.min_eq_right hN
    rw [hmin]
    apply le_antisymm
    · rw [forbidDiffMax_le_iff]
      intro A _ hfree
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hab
      exact hfree a ha b hb hab (Set.mem_univ _)
    · rw [← forbidDiffMax_one Set.univ]
      exact forbidDiffMax_mono Set.univ hN

end ForbidDiffMax

section Subadditivity

/-- Subadditivity of `D(X, N)` via translation invariance:
`D(X, N + M) ≤ D(X, N) + D(X, M)` for all `X ⊆ ℤ` and `N, M : ℕ`. -/
theorem forbidDiffMax_add_le (X : Set ℤ) (N M : ℕ) :
    forbidDiffMax X (N + M) ≤ forbidDiffMax X N + forbidDiffMax X M := by
  obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X (N + M)
  let B : Finset ℕ := A.filter (· ≤ N)
  let C : Finset ℕ := A.filter (N < ·)
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxA := Finset.mem_Icc.mp (hsub hx.1)
    exact Finset.mem_Icc.mpr ⟨hxA.1, hx.2⟩
  have hBfree : IsDiffFreeFinset X B := hfree.subset (Finset.filter_subset _ _)
  have hBcard : B.card ≤ forbidDiffMax X N := card_le_forbidDiffMax hBsub hBfree
  let C' : Finset ℕ := C.image (· - N)
  have hCsub : C' ⊆ Finset.Icc 1 M := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hc
    have hcA := Finset.mem_Icc.mp (hsub hc.1)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hCfree : IsDiffFreeFinset X C := hfree.subset (Finset.filter_subset _ _)
  have hCle : ∀ c ∈ C, N ≤ c := fun c hc ↦ le_of_lt (Finset.mem_filter.mp hc).2
  have hC'free : IsDiffFreeFinset X C' := hCfree.shift_sub N hCle
  have hCinj : Set.InjOn (· - N) (C : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have haN : N < a := (Finset.mem_filter.mp ha).2
    have hbN : N < b := (Finset.mem_filter.mp hb).2
    omega
  have hCcard : C.card ≤ forbidDiffMax X M := by
    rw [← Finset.card_image_of_injOn hCinj]
    exact card_le_forbidDiffMax hCsub hC'free
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rw [Finset.mem_filter] at hxB hxC
    omega
  have hunion : A = B ∪ C := by
    ext x
    simp only [B, C, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (le_or_gt x N).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  calc forbidDiffMax X (N + M) = A.card := hcard.symm
    _ = (B ∪ C).card := by rw [hunion]
    _ = B.card + C.card := Finset.card_union_of_disjoint hdisj
    _ ≤ forbidDiffMax X N + forbidDiffMax X M := Nat.add_le_add hBcard hCcard

/-- Iterated subadditivity of `D(X, N)` on arithmetic block decompositions:
`D(X, q * M + k) ≤ q * D(X, M) + D(X, k)`. -/
theorem forbidDiffMax_mul_add_le (X : Set ℤ) (q M k : ℕ) :
    forbidDiffMax X (q * M + k) ≤ q * forbidDiffMax X M + forbidDiffMax X k := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : (q + 1) * M + k = M + (q * M + k) := by ring
    rw [heq]
    calc forbidDiffMax X (M + (q * M + k))
        ≤ forbidDiffMax X M + forbidDiffMax X (q * M + k) :=
          forbidDiffMax_add_le X M (q * M + k)
      _ ≤ forbidDiffMax X M + (q * forbidDiffMax X M + forbidDiffMax X k) :=
          Nat.add_le_add_left ih _
      _ = (q + 1) * forbidDiffMax X M + forbidDiffMax X k := by ring

end Subadditivity

section DensityAndMeasure

/-- A subset $A \subseteq \mathbb{N}$ has natural density $d$ if
$|A \cap \{1, \dots, N\}| / N \to d$ as $N \to \infty$. -/
def HasNaturalDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ))
    Filter.atTop (nhds d)

/-- Definitional unfolding of `HasNaturalDensity`. -/
theorem hasNaturalDensity_def (A : Set ℕ) (d : ℝ) :
    HasNaturalDensity A d =
      Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ))
        Filter.atTop (nhds d) := by
  rfl

/-- If `A` has natural density `d`, then its upper natural density equals `d`. -/
theorem HasNaturalDensity.upperNaturalDensity_eq {A : Set ℕ} {d : ℝ}
    (h : HasNaturalDensity A d) : Dynamics.upperNaturalDensity A = d := by
  rw [Dynamics.upperNaturalDensity_def]
  exact h.limsup_eq

/-- Ruzsa's intersectivity measure $\mu(X)$, defined as the supremum of upper natural densities
$\overline{\delta}(A)$ over all positive-integer $X$-sets $A \subseteq \mathbb{N}$. -/
noncomputable def intersectivityMeasure (X : Set ℤ) : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℕ, IsNatDiffFree X A ∧ d = Dynamics.upperNaturalDensity A}

/-- Definitional unfolding of `intersectivityMeasure`. -/
theorem intersectivityMeasure_def (X : Set ℤ) :
    intersectivityMeasure X =
      sSup {d : ℝ | ∃ A : Set ℕ, IsNatDiffFree X A ∧ d = Dynamics.upperNaturalDensity A} := by
  rfl

private lemma intersectivityMeasure_set_nonempty (X : Set ℤ) :
    {d : ℝ | ∃ A : Set ℕ, IsNatDiffFree X A ∧ d = Dynamics.upperNaturalDensity A}.Nonempty :=
  ⟨0, ∅, isNatDiffFree_empty X, Dynamics.upperNaturalDensity_empty.symm⟩

private lemma intersectivityMeasure_set_bddAbove (X : Set ℤ) :
    BddAbove {d : ℝ | ∃ A : Set ℕ, IsNatDiffFree X A ∧ d = Dynamics.upperNaturalDensity A} := by
  refine ⟨1, ?_⟩
  rintro d ⟨A, _, rfl⟩
  exact Dynamics.upperNaturalDensity_le_one A

/-- Ruzsa's intersectivity measure is always nonnegative. -/
theorem intersectivityMeasure_nonneg (X : Set ℤ) : 0 ≤ intersectivityMeasure X :=
  le_csSup (intersectivityMeasure_set_bddAbove X)
    ⟨∅, isNatDiffFree_empty X, Dynamics.upperNaturalDensity_empty.symm⟩

/-- Ruzsa's intersectivity measure is always at most `1`. -/
theorem intersectivityMeasure_le_one (X : Set ℤ) : intersectivityMeasure X ≤ 1 :=
  Real.sSup_le (fun _ ⟨A, _, hd⟩ ↦ hd ▸ Dynamics.upperNaturalDensity_le_one A) zero_le_one

/-- Every positive-integer `X`-set has upper natural density at most `intersectivityMeasure X`. -/
theorem upperNaturalDensity_le_intersectivityMeasure {X : Set ℤ} {A : Set ℕ}
    (hA : IsNatDiffFree X A) :
    Dynamics.upperNaturalDensity A ≤ intersectivityMeasure X :=
  le_csSup (intersectivityMeasure_set_bddAbove X) ⟨A, hA, rfl⟩

/-- Upper-bound characterization for `intersectivityMeasure X`: if every positive-integer `X`-set
has upper natural density at most `c`, then `intersectivityMeasure X ≤ c`. -/
theorem intersectivityMeasure_le_of_forall {X : Set ℤ} {c : ℝ}
    (hc : ∀ A : Set ℕ, IsNatDiffFree X A → Dynamics.upperNaturalDensity A ≤ c) :
    intersectivityMeasure X ≤ c :=
  csSup_le (intersectivityMeasure_set_nonempty X) fun _ ⟨A, hA, hd⟩ ↦ hd ▸ hc A hA

/-- Antitonicity of `intersectivityMeasure`: enlarging `X` decreases `μ(X)`. -/
theorem intersectivityMeasure_anti_set {X Y : Set ℤ} (hXY : X ⊆ Y) :
    intersectivityMeasure Y ≤ intersectivityMeasure X :=
  intersectivityMeasure_le_of_forall fun _ hA ↦
    upperNaturalDensity_le_intersectivityMeasure (hA.anti_forbid hXY)

/-- Removing `0` from `X` leaves `intersectivityMeasure X` unchanged. -/
theorem intersectivityMeasure_sdiff_zero (X : Set ℤ) :
    intersectivityMeasure (X \ {0}) = intersectivityMeasure X := by
  simp only [intersectivityMeasure_def, isNatDiffFree_sdiff_zero]

/-- When no differences are forbidden (`X = ∅`), `intersectivityMeasure ∅ = 1`. -/
theorem intersectivityMeasure_empty : intersectivityMeasure ∅ = 1 := by
  apply le_antisymm (intersectivityMeasure_le_one ∅)
  let posN : Set ℕ := Set.Ici 1
  have hpos : IsNatDiffFree ∅ posN := by
    rw [isNatDiffFree_def]
    refine ⟨fun n hn ↦ hn, ?_⟩
    rw [isDiffFreeSet_def]
    simp
  have hdens : Dynamics.upperNaturalDensity posN = 1 := by
    have heq : posN = (Set.univ : Set ℕ) \ {0} := by
      ext n
      simp only [posN, Set.mem_Ici, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      omega
    rw [heq, Dynamics.upperNaturalDensity_diff_finite Set.univ (Set.finite_singleton 0),
      Dynamics.upperNaturalDensity_univ]
  rw [← hdens]
  exact upperNaturalDensity_le_intersectivityMeasure hpos

/-- When every difference is forbidden (`X = Set.univ`), `intersectivityMeasure Set.univ = 0`. -/
theorem intersectivityMeasure_univ : intersectivityMeasure Set.univ = 0 := by
  refine le_antisymm ?_ (intersectivityMeasure_nonneg Set.univ)
  refine intersectivityMeasure_le_of_forall fun A hA ↦ ?_
  have hsub : A.Subsingleton := by
    intro a ha b hb
    by_contra hab
    exact (isNatDiffFree_iff Set.univ A).mp hA |>.2 a ha b hb hab (Set.mem_univ _)
  rw [Dynamics.upperNaturalDensity_eq_zero_of_finite hsub.finite]

/-- A set $X \subseteq \mathbb{Z}$ is *intersective* if $\mu(X) = 0$. -/
def IsIntersective (X : Set ℤ) : Prop :=
  intersectivityMeasure X = 0

/-- Definitional unfolding of `IsIntersective`. -/
theorem isIntersective_def (X : Set ℤ) :
    IsIntersective X = (intersectivityMeasure X = 0) := by
  rfl

/-- Characterization of intersectivity: `X` is intersective iff every positive-integer `X`-set has
upper natural density `0`. -/
theorem isIntersective_iff (X : Set ℤ) :
    IsIntersective X ↔ ∀ A : Set ℕ, IsNatDiffFree X A → Dynamics.upperNaturalDensity A = 0 := by
  rw [isIntersective_def]
  constructor
  · intro h A hA
    have hle : Dynamics.upperNaturalDensity A ≤ 0 :=
      h ▸ upperNaturalDensity_le_intersectivityMeasure hA
    exact le_antisymm hle (Dynamics.upperNaturalDensity_nonneg A)
  · intro h
    have hle : intersectivityMeasure X ≤ 0 :=
      intersectivityMeasure_le_of_forall fun A hA ↦ (h A hA).le
    exact le_antisymm hle (intersectivityMeasure_nonneg X)

end DensityAndMeasure

section CanonicalSets

/-- The set `ℙ` of prime numbers viewed as a subset of `ℤ`. -/
def primeSet : Set ℤ :=
  {z : ℤ | ∃ p : ℕ, p.Prime ∧ z = (p : ℤ)}

/-- Membership characterization for `primeSet`. -/
theorem mem_primeSet_iff (z : ℤ) : z ∈ primeSet ↔ ∃ p : ℕ, p.Prime ∧ z = (p : ℤ) :=
  Iff.rfl

/-- Zero does not belong to `primeSet`. -/
theorem zero_notMem_primeSet : (0 : ℤ) ∉ primeSet := by
  rintro ⟨p, hp, h0⟩
  have hp0 : p = 0 := by omega
  exact hp.ne_zero hp0

/-- Every element of `primeSet` is strictly positive. -/
theorem pos_of_mem_primeSet {z : ℤ} (hz : z ∈ primeSet) : 0 < z := by
  obtain ⟨p, hp, rfl⟩ := hz
  exact Int.natCast_pos.mpr hp.pos

/-- The set `S = {n^2 : n ∈ ℕ}` of positive integer squares viewed as a subset of `ℤ`. -/
def posSquareSet : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 0 < n ∧ z = (n : ℤ) ^ 2}

/-- Membership characterization for `posSquareSet`. -/
theorem mem_posSquareSet_iff (z : ℤ) :
    z ∈ posSquareSet ↔ ∃ n : ℕ, 0 < n ∧ z = (n : ℤ) ^ 2 :=
  Iff.rfl

/-- Zero does not belong to `posSquareSet`. -/
theorem zero_notMem_posSquareSet : (0 : ℤ) ∉ posSquareSet := by
  rintro ⟨n, hn, h0⟩
  have hn0 : (n : ℤ) = 0 := sq_eq_zero_iff.mp h0.symm
  omega

/-- Every element of `posSquareSet` is strictly positive. -/
theorem pos_of_mem_posSquareSet {z : ℤ} (hz : z ∈ posSquareSet) : 0 < z := by
  obtain ⟨n, hn, rfl⟩ := hz
  positivity

/-- The additive shift `X + k = {x + k : x ∈ X}` of a set `X ⊆ ℤ` by `k : ℤ`. -/
def shiftSet (X : Set ℤ) (k : ℤ) : Set ℤ :=
  {z : ℤ | ∃ x ∈ X, z = x + k}

/-- Existential membership characterization for `shiftSet X k`. -/
theorem mem_shiftSet_iff (X : Set ℤ) (k z : ℤ) :
    z ∈ shiftSet X k ↔ ∃ x ∈ X, z = x + k :=
  Iff.rfl

/-- Subtraction membership characterization for `shiftSet X k`: `z ∈ shiftSet X k ↔ z - k ∈ X`. -/
theorem mem_shiftSet_sub_iff (X : Set ℤ) (k z : ℤ) :
    z ∈ shiftSet X k ↔ z - k ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [add_sub_cancel_right] using hx
  · intro hz
    exact ⟨z - k, hz, by ring⟩

/-- Existential membership characterization for negative shifts `shiftSet X (-k)`. -/
theorem mem_shiftSet_neg_iff (X : Set ℤ) (k z : ℤ) :
    z ∈ shiftSet X (-k) ↔ ∃ x ∈ X, z = x - k := by
  simp only [mem_shiftSet_iff, sub_eq_add_neg]

end CanonicalSets

end ForbiddenDifferences
