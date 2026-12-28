/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenRooms
public import LeanPool.PuncturedSimplex.SimplexFifteenSavings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finding a short subset with one or two independent column relations. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {F : Finset V}

private theorem first_collision {A : Finset (Finset V)} {h : ℕ}
    (allowed : ∀ X ∈ A, X ⊆ F ∧ X.card ≤ h)
    (many : Fintype.card V < A.card) :
    ∃ Y ⊆ F, Y.card ≤ 2 * h ∧ saving Y 1 ∧ Y.Nonempty := by
  classical
  obtain ⟨Y, sub, w, x, hx, mem⟩ := collision (S := ∅) (offsets := {0}) allowed
    (by intro a ha; rw [mem_singleton.mp ha]; exact Submodule.zero_mem _)
    (by simpa using many)
  exact ⟨Y, sub, w, by simpa using add_pivot (trivial_saving ∅) (by simp) hx mem, ⟨x, hx⟩⟩

/-- Triple sums force a relation among at most six columns. -/
theorem save_one (big : 32768 ≤ Fintype.card V) (many : Fintype.card V ≤ 2 * F.card ^ 2) :
    ∃ Y ⊆ F, Y.card ≤ 6 ∧ saving Y 1 := by
  have allowed : ∀ X ∈ F.powersetCard 3, X ⊆ F ∧ X.card ≤ 3 := by
    intro X hx
    exact ⟨(mem_powersetCard.mp hx).1, (mem_powersetCard.mp hx).2.le⟩
  obtain ⟨Y, sub, w, sp, _⟩ := first_collision allowed
    (by rw [card_powersetCard]; exact triples_room big many)
  exact ⟨Y, sub, w, sp⟩

/-- Singletons and pairs force one pivot. Pairs among the remaining
columns, translated by zero and by one old column, force a second. -/
theorem save_two (big : 32768 ≤ Fintype.card V) (many : 2 * Fintype.card V ≤ F.card ^ 2)
    (nz : 0 ∉ F) : ∃ S ⊆ F, S.card ≤ 8 ∧ saving S 2 := by
  classical
  let A := F.powersetCard 1 ∪ F.powersetCard 2
  have allowed : ∀ X ∈ A, X ⊆ F ∧ X.card ≤ 2 := by
    intro X hx
    rcases mem_union.mp hx with u | u
    · exact ⟨(mem_powersetCard.mp u).1, (mem_powersetCard.mp u).2.le.trans (by decide)⟩
    · exact ⟨(mem_powersetCard.mp u).1, (mem_powersetCard.mp u).2.le⟩
  have one : Fintype.card V < A.card := by
    unfold A
    rw [card_union_of_disjoint (pairwise_disjoint_powersetCard F (by decide : 1 ≠ 2)),
      card_powersetCard, card_powersetCard, Nat.choose_one_right]
    exact short_room big many
  obtain ⟨S, sub, w, sp, z, hz⟩ := first_collision allowed one
  have next : ∀ X ∈ (F \ S).powersetCard 2, X ⊆ F \ S ∧ X.card ≤ 2 := by
    intro X hx
    exact ⟨(mem_powersetCard.mp hx).1, (mem_powersetCard.mp hx).2.le⟩
  have opt : ∀ a ∈ ({0, z} : Finset V), a ∈ flipHull S := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact Submodule.zero_mem _
    · rw [mem_singleton.mp h]
      exact Submodule.subset_span hz
  have zero : 0 ≠ z := fun eq => nz (eq ▸ sub hz)
  have room : Fintype.card V < ((F \ S).powersetCard 2).card * ({0, z} : Finset V).card := by
    rw [card_powersetCard, card_sdiff_of_subset sub, card_pair zero]
    exact shifted_room big many (by omega)
  obtain ⟨Y, fresh, t, x, hx, mem⟩ := collision next opt room
  have dis : Disjoint Y S := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (fresh hy)).2
  refine ⟨Y ∪ S, union_subset (fun _ hy => (mem_sdiff.mp (fresh hy)).1) sub,
    (card_union_le Y S).trans (by omega), add_pivot sp dis hx mem⟩

end
end ThreeWeight.General.IntegralWalsh.Fifteen
