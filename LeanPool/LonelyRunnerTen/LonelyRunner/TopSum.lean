/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import LeanPool.LonelyRunnerTen.LonelyRunner.Search

/-!
# T3(b), implementation side: the sum of the `s` largest values

`topSum f R s` is what the engine computes: sort the values `f x`, `x ∈ R`, in decreasing order,
keep the first `s`, add them up.  `isTop_topSum` shows it satisfies the abstract specification
`IsTop` used by `bound_B` / `bound_E` / `prune_B` / `prune_E` in `Search.lean`.

NOTE (unbuilt): this file leans on more of the `List`/`Multiset` API than the rest of the project
and is the most likely to need lemma-name repairs.  Nothing else imports it.
-/

@[expose] public section

namespace LonelyRunner.Search

variable {X : Type*} [DecidableEq X]

/-- For a list sorted in decreasing order, any sublist of length `≤ s` has sum at most the sum of
the first `s` entries. -/
theorem sum_sublist_le_take (l : List ℕ) :
    ∀ (l' : List ℕ) (s : ℕ), l.Pairwise (· ≥ ·) → l'.Sublist l → l'.length ≤ s →
      l'.sum ≤ (l.take s).sum := by
  induction l with
  | nil =>
    intro l' s _ hsub _
    rw [List.sublist_nil] at hsub
    rw [hsub]
    simp
  | cons a t ih =>
    intro l' s hsort hsub hlen
    cases l' with
    | nil => simp
    | cons b l'' =>
      cases s with
      | zero => simp at hlen
      | succ s =>
        have hlen' : l''.length ≤ s := by simpa using hlen
        have ht : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
        have hab : b ≤ a ∧ l''.Sublist t := by
          cases hsub with
          | cons _ h =>
            exact ⟨(List.pairwise_cons.mp hsort).1 b (h.subset (by simp)),
              (List.sublist_cons_self b l'').trans h⟩
          | cons_cons _ h => exact ⟨le_refl _, h⟩
        obtain ⟨hba, hsubt⟩ := hab
        have hrec := ih l'' s ht hsubt hlen'
        simp only [List.take_succ_cons, List.sum_cons]
        omega

/-- The sum of the `s` largest values of `f` on `R`. -/
def topSum (f : X → ℕ) (R : Finset X) (s : ℕ) : ℕ :=
  (((R.val.map f).sort (· ≥ ·)).take s).sum

omit [DecidableEq X] in
/-- `topSum` bounds the sum of `f` over every subset of `R` with at most `s` elements. -/
theorem isTop_topSum (f : X → ℕ) (R : Finset X) (s : ℕ) : IsTop f R s (topSum f R s) := by
  intro Y hY hcard
  unfold topSum
  have hsorted : ((R.val.map f).sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hle : Y.val.map f ≤ R.val.map f := Multiset.map_le_map (Finset.val_le_iff.mpr hY)
  have hle' : (((Y.val.map f).toList : List ℕ) : Multiset ℕ)
      ≤ (((R.val.map f).sort (· ≥ ·) : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_toList, Multiset.sort_eq]
    exact hle
  obtain ⟨l, hperm, hsub⟩ := Multiset.coe_le.mp hle'
  have hsum : ∑ y ∈ Y, f y = l.sum := by
    rw [hperm.sum_eq, Multiset.sum_toList]
    rfl
  have hlen : l.length ≤ s := by
    rw [hperm.length_eq, Multiset.length_toList, Multiset.card_map]
    exact hcard
  rw [hsum]
  exact sum_sublist_le_take _ l s hsorted hsub hlen

/-- (B) and (E) with the implemented quantity. -/
theorem prune_B_topSum {T : Type*} [DecidableEq T] [Fintype T] {A : X → Finset T} {K : ℕ}
    {S R : Finset X} (w : T → ℕ)
    (hfail : topSum (gain A w (uncov A S)) R (K - S.card) < ∑ t ∈ uncov A S, w t) :
    ∀ C, ¬ InE A K S R C :=
  prune_B w _ (isTop_topSum _ R _) hfail

theorem prune_E_topSum {T : Type*} [DecidableEq T] [Fintype T] {A : X → Finset T} {K : ℕ}
    {S R : Finset X} (w : T → ℕ) (x : X)
    (hfail : gain A w (uncov A S) x + topSum (gain A w (uncov A S)) R (K - S.card - 1)
      < ∑ t ∈ uncov A S, w t) :
    ∀ C, InE A K S R C → C \ S ⊆ R.erase x :=
  prune_E w x _ (isTop_topSum _ R _) hfail

end LonelyRunner.Search
