/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Complete ortholattices and the orthomodular law

A *complete ortholattice* is a complete lattice `α` with an *orthocomplement* `orth : α → α`
that is an order-reversing involution with `x ⊓ orth x = ⊥`. The De Morgan laws, `orth ⊥ = ⊤`
and `x ⊔ orth x = ⊤` follow. Two elements are *orthogonal* when `x ≤ orth y`.

The lattice is *orthomodular* when `b ⊔ (orth b ⊓ c) = c` whenever `b ≤ c`. For `b ≤ c` the
element `orth b ⊓ c` is the largest `e` orthogonal to `b` with `b ⊔ e ≤ c`, and some `e`
orthogonal to `b` has `b ⊔ e = c` exactly when `orth b ⊓ c` does
(`exists_orthogonal_sup_eq_iff`, `le_orth_inf_of_sup_eq`). Every complete Boolean algebra,
with its complement, is an orthomodular complete ortholattice
(`CompleteBooleanAlgebra.isOrthomodular`).

## Main definitions

* `CompleteOrtholattice`: the orthocomplement of a complete lattice, as a mixin.
* `IsOrthomodular`: the orthomodular law.

## References

* G. Birkhoff, *Lattice theory*, 3rd ed., AMS Colloquium Publications 25 (1967), chapter II.
* G. Kalmbach, *Orthomodular lattices*, Academic Press (1983).
-/

@[expose] public section

namespace LeanPool.OrthogonalitySpaces

/-- A *complete ortholattice*: a complete lattice with an order-reversing involution `orth`
such that `x ⊓ orth x = ⊥`. -/
class CompleteOrtholattice (α : Type*) [CompleteLattice α] where
  /-- The orthocomplement. -/
  orth : α → α
  /-- The orthocomplement is an involution. -/
  orth_orth : ∀ x, orth (orth x) = x
  /-- The orthocomplement reverses the order. -/
  le_iff_orth_le_orth : ∀ x y, x ≤ y ↔ orth y ≤ orth x
  /-- An element meets its orthocomplement in `⊥`. -/
  inf_orth_self : ∀ x, x ⊓ orth x = ⊥

namespace CompleteOrtholattice

attribute [simp] orth_orth inf_orth_self

variable {α : Type*} [CompleteLattice α] [CompleteOrtholattice α]

lemma orth_le_orth {x y : α} (h : x ≤ y) : orth y ≤ orth x := (le_iff_orth_le_orth x y).1 h

@[simp] lemma orth_le_orth_iff {x y : α} : orth y ≤ orth x ↔ x ≤ y :=
  (le_iff_orth_le_orth x y).symm

lemma orth_antitone : Antitone (orth : α → α) := fun _ _ h => orth_le_orth h

lemma le_orth_comm {x y : α} : x ≤ orth y ↔ y ≤ orth x := by
  rw [← orth_le_orth_iff, orth_orth]

lemma orth_injective : Function.Injective (orth : α → α) := fun x y h => by
  rw [← orth_orth x, h, orth_orth]

@[simp] lemma orth_inj {x y : α} : orth x = orth y ↔ x = y := orth_injective.eq_iff

lemma orth_eq_iff_eq_orth {x y : α} : orth x = y ↔ x = orth y := by
  rw [← orth_inj, orth_orth]

lemma orth_sup (x y : α) : orth (x ⊔ y) = orth x ⊓ orth y :=
  le_antisymm (le_inf (orth_le_orth le_sup_left) (orth_le_orth le_sup_right))
    (le_orth_comm.1 (sup_le (le_orth_comm.1 inf_le_left) (le_orth_comm.1 inf_le_right)))

lemma orth_inf (x y : α) : orth (x ⊓ y) = orth x ⊔ orth y := by
  rw [← orth_orth (orth x ⊔ orth y), orth_sup, orth_orth, orth_orth]

lemma orth_sSup (A : Set α) : orth (sSup A) = ⨅ a ∈ A, orth a :=
  le_antisymm (le_iInf₂ fun _ ha => orth_le_orth (le_sSup ha))
    (le_orth_comm.1 (sSup_le fun a ha => le_orth_comm.1 (iInf₂_le a ha)))

lemma sInf_eq_orth_sSup (A : Set α) : sInf A = orth (sSup (orth '' A)) := by
  rw [orth_sSup, iInf_image, sInf_eq_iInf]
  simp only [orth_orth]

@[simp] lemma orth_bot : orth (⊥ : α) = ⊤ := top_unique (le_orth_comm.1 bot_le)

@[simp] lemma orth_top : orth (⊤ : α) = ⊥ := by rw [← orth_bot, orth_orth]

@[simp] lemma sup_orth_self (x : α) : x ⊔ orth x = ⊤ := by
  rw [← orth_bot, ← inf_orth_self x, orth_inf, orth_orth, sup_comm]

/-- An element orthogonal to itself is `⊥`. -/
lemma eq_bot_of_le_orth_self {x : α} (h : x ≤ orth x) : x = ⊥ := by
  simpa [inf_eq_left.2 h] using inf_orth_self x

end CompleteOrtholattice

open CompleteOrtholattice

variable {α : Type*} [CompleteLattice α] [CompleteOrtholattice α]

/-- The *orthomodular law*: `b ⊔ (orth b ⊓ c) = c` whenever `b ≤ c`. -/
def IsOrthomodular (α : Type*) [CompleteLattice α] [CompleteOrtholattice α] : Prop :=
  ∀ b c : α, b ≤ c → b ⊔ (orth b ⊓ c) = c

/-- For `b ≤ c`, some `e` orthogonal to `b` has `b ⊔ e = c` if and only if `orth b ⊓ c`
does. -/
theorem exists_orthogonal_sup_eq_iff {b c : α} (hbc : b ≤ c) :
    (∃ e, e ≤ orth b ∧ b ⊔ e = c) ↔ b ⊔ (orth b ⊓ c) = c := by
  constructor
  · rintro ⟨e, he, rfl⟩
    refine le_antisymm (sup_le le_sup_left inf_le_right) (sup_le_sup_left ?_ b)
    exact le_inf he le_sup_right
  · intro h
    exact ⟨orth b ⊓ c, inf_le_left, h⟩

/-- Every `e` orthogonal to `b` with `b ⊔ e = c` lies below `orth b ⊓ c`. -/
theorem le_orth_inf_of_sup_eq {b c e : α} (he : e ≤ orth b) (hc : b ⊔ e = c) :
    e ≤ orth b ⊓ c :=
  le_inf he (hc ▸ le_sup_right)

/-- A complete Boolean algebra is a complete ortholattice for its complement. -/
abbrev CompleteBooleanAlgebra.toCompleteOrtholattice (β : Type*) [CompleteBooleanAlgebra β] :
    CompleteOrtholattice β where
  orth := compl
  orth_orth := compl_compl
  le_iff_orth_le_orth _ _ := compl_le_compl_iff_le.symm
  inf_orth_self := inf_compl_self

/-- A complete Boolean algebra is orthomodular. -/
theorem CompleteBooleanAlgebra.isOrthomodular (β : Type*) [CompleteBooleanAlgebra β] :
    letI := CompleteBooleanAlgebra.toCompleteOrtholattice β
    IsOrthomodular β := fun b c hbc => by
  change b ⊔ (bᶜ ⊓ c) = c
  rw [sup_inf_left, sup_compl_eq_top, top_inf_eq, sup_eq_right.2 hbc]

end LeanPool.OrthogonalitySpaces
