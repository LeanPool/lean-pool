/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import LeanPool.RelationalDependencies.Armstrong

/-!
# Computing the closure of a set of attributes

`attrClosure F X` starts from `X` and, as long as some dependency of the list `F` has its left
side inside the current set and its right side not yet inside, adds that right side.

* `mem_attrClosure_iff`: the result is the closure of `X` under Armstrong's rules.
* `derives_iff_subset_attrClosure`: `X → Y` follows from `F` exactly when `Y ⊆ attrClosure F X`,
  so that implication between dependencies is decidable.
* `isSuperkey_iff`: `X` determines every attribute of `S` exactly when `S ⊆ attrClosure F X`.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

variable {U : Type*} [DecidableEq U]

/-- The dependencies of a list, as a set. -/
def deps (F : List (Finset U × Finset U)) : Set (Finset U × Finset U) :=
  {p | p ∈ F}

/-- At most `n` rounds of the closure algorithm. -/
def grow (F : List (Finset U × Finset U)) : ℕ → Finset U → Finset U
  | 0, X => X
  | n + 1, X =>
    match F.find? fun p ↦ decide (p.1 ⊆ X ∧ ¬ p.2 ⊆ X) with
    | none => X
    | some p => grow F n (X ∪ p.2)

/-- The closure algorithm: each dependency is used at most once, so `F.length` rounds suffice. -/
def attrClosure (F : List (Finset U × Finset U)) (X : Finset U) : Finset U :=
  grow F F.length X

theorem subset_grow (F : List (Finset U × Finset U)) (n : ℕ) (X : Finset U) :
    X ⊆ grow F n X := by
  induction n generalizing X with
  | zero => exact Finset.Subset.refl X
  | succ n ih =>
    rw [grow]
    split
    · exact Finset.Subset.refl X
    · exact Finset.subset_union_left.trans (ih _)

/-- Every attribute the algorithm adds is derived. -/
theorem derives_grow (F : List (Finset U × Finset U)) (n : ℕ) (X : Finset U) :
    Derives (deps F) X (grow F n X) := by
  induction n generalizing X with
  | zero => exact Derives.refl (Finset.Subset.refl X)
  | succ n ih =>
    rw [grow]
    split
    · exact Derives.refl (Finset.Subset.refl X)
    · rename_i p hp
      have hfound := List.find?_some hp
      have hsub : p.1 ⊆ X := (of_decide_eq_true hfound).1
      have hmem : Derives (deps F) p.1 p.2 := Derives.mem (List.mem_of_find?_eq_some hp)
      exact ((Derives.refl (Finset.Subset.refl X)).union
        ((Derives.refl hsub).trans hmem)).trans (ih _)

/-- The dependencies whose right side is not yet inside `X`. -/
def pending (F : List (Finset U × Finset U)) (X : Finset U) : Finset (Finset U × Finset U) :=
  F.toFinset.filter fun p ↦ ¬ p.2 ⊆ X

/-- With enough rounds, the result is closed under the dependencies of `F`. -/
theorem grow_closed (F : List (Finset U × Finset U)) (n : ℕ) (X : Finset U)
    (hn : (pending F X).card ≤ n) :
    ∀ p ∈ F, p.1 ⊆ grow F n X → p.2 ⊆ grow F n X := by
  induction n generalizing X with
  | zero =>
    intro p hp _
    by_contra h
    have hmem : p ∈ pending F X := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hp, h⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at hmem
    exact Finset.notMem_empty p hmem
  | succ n ih =>
    rw [grow]
    split
    · rename_i hnone
      intro p hp hsub
      by_contra h
      exact List.find?_eq_none.1 hnone p hp (decide_eq_true ⟨hsub, h⟩)
    · rename_i q hq
      refine ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn))
      have hfound := List.find?_some hq
      have hq' : ¬ q.2 ⊆ X := (of_decide_eq_true hfound).2
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hpF, hp2⟩ := Finset.mem_filter.1 hp
        exact Finset.mem_filter.2 ⟨hpF, fun h ↦ hp2 (h.trans Finset.subset_union_left)⟩
      · have hmem : q ∈ pending F X :=
          Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_of_find?_eq_some hq), hq'⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.1 hmem).2 Finset.subset_union_right

theorem attrClosure_closed (F : List (Finset U × Finset U)) (X : Finset U) :
    ∀ p ∈ F, p.1 ⊆ attrClosure F X → p.2 ⊆ attrClosure F X :=
  grow_closed F _ X ((Finset.card_filter_le _ _).trans (List.toFinset_card_le F))

/-- A set closed under `F` contains whatever is derived from its subsets. -/
theorem Derives.subset_of_closed {F : Set (Finset U × Finset U)} {X Y C : Finset U}
    (h : Derives F X Y) (hC : ∀ p ∈ F, p.1 ⊆ C → p.2 ⊆ C) : X ⊆ C → Y ⊆ C := by
  induction h with
  | mem hp => exact hC _ hp
  | refl hYX => exact hYX.trans
  | augment Z _ ih =>
    exact fun h ↦ Finset.union_subset (ih (Finset.subset_union_left.trans h))
      (Finset.subset_union_right.trans h)
  | trans _ _ ih₁ ih₂ => exact fun h ↦ ih₂ (ih₁ h)

/-- **The algorithm decides implication.** `X → Y` follows from `F` by Armstrong's rules exactly
when `Y` lies in the computed closure. -/
theorem derives_iff_subset_attrClosure {F : List (Finset U × Finset U)} {X Y : Finset U} :
    Derives (deps F) X Y ↔ Y ⊆ attrClosure F X :=
  ⟨fun h ↦ h.subset_of_closed (attrClosure_closed F X) (subset_grow F _ X),
    fun h ↦ (derives_grow F _ X).mono h⟩

/-- **Correctness.** The algorithm computes the closure. -/
theorem mem_attrClosure_iff {F : List (Finset U × Finset U)} {X : Finset U} {a : U} :
    a ∈ attrClosure F X ↔ a ∈ closure (deps F) X :=
  Finset.singleton_subset_iff.symm.trans derives_iff_subset_attrClosure.symm

instance (F : List (Finset U × Finset U)) (X Y : Finset U) : Decidable (Derives (deps F) X Y) :=
  decidable_of_iff _ derives_iff_subset_attrClosure.symm

/-- `X` is a superkey of the schema `S`: it determines all of its attributes. -/
def IsSuperkey (F : Set (Finset U × Finset U)) (S X : Finset U) : Prop :=
  Derives F X S

theorem isSuperkey_iff {F : List (Finset U × Finset U)} {S X : Finset U} :
    IsSuperkey (deps F) S X ↔ S ⊆ attrClosure F X :=
  derives_iff_subset_attrClosure

end LeanPool.RelationalDependencies
