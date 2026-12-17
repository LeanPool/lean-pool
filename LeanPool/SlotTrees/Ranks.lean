/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Cuts
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Grouping consecutive ranks

Use the same operation on all three lists, reversing the order on ends.
We use zero-based ranks; i is represented by rank t*i. This description
also covers ties, since the sorting map is an equivalence of occurrences.
-/
@[expose] public section

namespace SlotTree
open Finset
noncomputable section

variable {α : Type} [LinearOrder α] {R : Rows} {k t : ℕ}

open scoped Classical in
/-- The permutation that orders row indices by the chosen coordinate. -/
def ranks (R : Rows) (f : Slot → α) := Tuple.sort (f ∘ R.get)

open scoped Classical in
/-- The sorted row indices partitioned into consecutive blocks of the given size. -/
def grouped (h : R.length = k * t) (f : Slot → α) :
    Fin k × Fin t ≃ Fin R.length :=
  finProdFinEquiv.trans ((finCongr h.symm).trans (ranks R f))

open scoped Classical in
/-- The least value of the coordinate in the specified sorted block. -/
def first (ht : 0 < t) (h : R.length = k * t) (f : Slot → α) (i : Fin k) :=
  f (R.get (grouped h f (i, ⟨0, ht⟩)))

open scoped Classical in
theorem first_le (ht : 0 < t) (h : R.length = k * t) (f : Slot → α)
    (u : Fin k × Fin t) :
    first ht h f u.1 ≤ f (R.get (grouped h f u)) := by
  apply Tuple.monotone_sort (f ∘ R.get)
  change 0 + t * u.1.val ≤ u.2.val + t * u.1.val
  omega

open scoped Classical in
theorem first_mono (ht : 0 < t) (h : R.length = k * t) (f : Slot → α) :
    Monotone (first ht h f) := by
  intro i j hij
  apply Tuple.monotone_sort (f ∘ R.get)
  change 0 + t * i.val ≤ 0 + t * j.val
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _

open scoped Classical in
/-- For *any* set of values we choose a subset of the original labels. -/
theorem subset_count (ht : 0 < t) (h : R.length = k * t) (f : Slot → α)
    (p : α → Prop) :
    #{i | p (first ht h f i)} ≤ count R (fun x => p (f x)) := by
  rw [count_indices]
  apply card_le_card_of_injOn (fun i => grouped h f (i, ⟨0, ht⟩))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro i _ j _ e
    exact congrArg Prod.fst ((grouped h f).injective e)

open scoped Classical in
/-- For an initial segment, rounding up loses strictly less than one block. -/
theorem round_up (ht : 0 < t) (h : R.length = k * t) (f : Slot → α)
    (p : α → Prop) (down : ∀ a b, a ≤ b → p b → p a) :
    t * #{i | p (first ht h f i)} < count R (fun x => p (f x)) + t := by
  let c := #{i | p (first ht h f i)}
  change t * c < _
  by_cases hc : c = 0
  · rw [hc, Nat.mul_zero]; omega
  have hc' : c ≤ k := (card_filter_le _ _).trans_eq (by simp)
  let i : Fin k := ⟨c - 1, by omega⟩
  have hi : p (first ht h f i) :=
    (Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun u => p (first ht h f u))
      fun a b hab => down _ _ (first_mono ht h f hab)).mp (show c - 1 < c by omega)
  let v : Fin R.length := finCongr h.symm (finProdFinEquiv (i, (⟨0, ht⟩ : Fin t)))
  have step : v.val < #{u | p (f (R.get (ranks R f u)))} :=
    (Fin.lt_card_filter_univ_iff_apply_of_imp (j := v)
      (fun u => p (f (R.get (ranks R f u))))
      fun a b hab => down _ _ (Tuple.monotone_sort (f ∘ R.get) hab)).mpr hi
  rw [count_indices]
  have sub : #{u | p (f (R.get (ranks R f u)))} ≤
      #{u | p (f (R.get u))} := by
    apply card_le_card_of_injOn (ranks R f) _ (ranks R f).injective.injOn
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have ve : v.val = 0 + t * (c - 1) := rfl
  have eq : t * c = t * (c - 1) + t := by
    rw [← Nat.mul_succ, show (c - 1).succ = c by omega]
  omega

open scoped Classical in
/-- The start, duration, and finish lists of equal length. -/
structure ThreeLists (k : ℕ) where
  /-- The start coordinate at a start-list label. -/
  start : Fin k → ℕ
  /-- The duration coordinate at a duration-list label. -/
  duration : Fin k → ℕ
  /-- The finish coordinate at a finish-list label. -/
  finish : Fin k → ℕ

namespace ThreeLists

open scoped Classical in
/-- t copies of each label, independently permuted into legal rows. -/
def Plan (P : ThreeLists k) (t : ℕ) : Prop :=
  ∃ x y z : Fin (k * t) ≃ Fin k × Fin t, ∀ i,
    P.start (x i).1 + P.duration (y i).1 ≤ P.finish (z i).1

open scoped Classical in
/-- A list of legal triples using each label at most once on its own side. -/
structure Matching (P : ThreeLists k) (r : ℕ) where
  /-- The injective assignment of start labels to the matched triples. -/
  x : Fin r ↪ Fin k
  /-- The injective assignment of duration labels to the matched triples. -/
  y : Fin r ↪ Fin k
  /-- The injective assignment of finish labels to the matched triples. -/
  z : Fin r ↪ Fin k
  fits : ∀ i, P.start (x i) + P.duration (y i) ≤ P.finish (z i)

open scoped Classical in
/-- Every matching leaves at least the prescribed number of labels unused on each side. -/
def deficit (P : ThreeLists k) (q : ℕ) : Prop :=
  ∀ r, ∀ _ : Matching P r, r + q ≤ k

open scoped Classical in
/-- The finish coordinate in the reverse order. -/
def ends (x : Slot) : ℕᵒᵈ := OrderDual.toDual x.finish

open scoped Classical in
/-- The three-list instance obtained from the consecutive groups of sorted slots. -/
def merge (ht : 0 < t) (h : R.length = k * t) : ThreeLists k where
  start := first ht h Slot.start
  duration := first ht h Slot.duration
  finish := fun i => OrderDual.ofDual (first ht h ends i)

open scoped Classical in
theorem plan (ht : 0 < t) (h : R.length = k * t) : (merge ht h).Plan t := by
  let assign := fun {β : Type} [LinearOrder β] (f : Slot → β) =>
    (finCongr h.symm).trans (grouped h f).symm
  refine ⟨assign Slot.start, assign Slot.duration, assign ends, ?_⟩
  intro i
  have rep {β : Type} [LinearOrder β] (f : Slot → β) :
      first ht h f (assign f i).1 ≤ f (R.get (finCongr h.symm i)) := by
    have := first_le ht h f (assign f i)
    simpa [assign] using this
  exact (Nat.add_le_add (rep Slot.start) (rep Slot.duration)).trans
    ((R.get (finCongr h.symm i)).fits.trans (rep ends))

end ThreeLists
end
end SlotTree
