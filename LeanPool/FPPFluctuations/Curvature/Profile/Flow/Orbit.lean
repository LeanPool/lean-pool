/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.OrderOfElement

/-! Segments of a finite permutation cut at the distinguished vertices. -/

public section

open Function

namespace FPPCurvature

/-- Each distinguished vertex has a first positive return to the distinguished set.
The corresponding half-open segments are pairwise disjoint, with no repeats. -/
theorem flow_perm_return {α β : Type*} [Finite α] [Finite β]
    (σ : Equiv.Perm (α ⊕ β)) :
    ∃ n : β → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, ∃ j, (σ^[n i]) (Sum.inr i) = Sum.inr j) ∧
      (∀ i t, 0 < t → t < n i → ∃ x, (σ^[t]) (Sum.inr i) = Sum.inl x) ∧
      Injective (fun p : Σ i, Fin (n i) => (σ^[p.2.val]) (Sum.inr p.1)) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hex (i : β) : ∃ t : ℕ, 0 < t ∧ ∃ j, (σ^[t]) (Sum.inr i) = Sum.inr j := by
    refine ⟨orderOf σ, orderOf_pos σ, i, ?_⟩
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  let n (i : β) := Nat.find (hex i)
  have hn (i : β) := Nat.find_spec (hex i)
  have hmid (i : β) (t : ℕ) (ht : 0 < t) (hlt : t < n i) :
      ∃ x, (σ^[t]) (Sum.inr i) = Sum.inl x := by
    cases he : (σ^[t]) (Sum.inr i) with
    | inl x => exact ⟨x, rfl⟩
    | inr j => exact (Nat.not_lt_of_ge (Nat.find_min' (hex i) ⟨ht, j, he⟩) hlt).elim
  refine ⟨n, fun i => (hn i).1, fun i => (hn i).2, hmid, ?_⟩
  have hcancel {i j : β} {t u : ℕ} (ht : t < n i) (h : u ≤ t)
      (he : (σ^[t]) (Sum.inr i) = (σ^[u]) (Sum.inr j)) : t = u ∧ i = j := by
    have hh : (σ^[t - u]) (Sum.inr i) = Sum.inr j := by
      apply σ.injective.iterate u
      rw [← iterate_add_apply, Nat.add_sub_of_le h]
      exact he
    rcases h.eq_or_lt with rfl | hlt
    · simpa using hh
    · obtain ⟨x, hx⟩ := hmid i (t - u) (by omega) (by omega)
      rw [hh] at hx
      cases hx
  rintro ⟨i, t⟩ ⟨j, u⟩ he
  change (σ^[t.val]) (Sum.inr i) = (σ^[u.val]) (Sum.inr j) at he
  rcases le_total u.val t.val with h | h
  · obtain ⟨ht, rfl⟩ := hcancel t.isLt h he
    congr
    exact Fin.ext ht
  · obtain ⟨ht, rfl⟩ := hcancel u.isLt h he.symm
    congr
    exact Fin.ext ht.symm

end FPPCurvature
