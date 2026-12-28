/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetIncidence

/-!
# Punctures spanning a codimension-two subspace and summing to zero

Each admissible pair uses two distinct nonzero classes of the quotient.
-/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

open Classical in
private theorem outside_insert (T : Finset V) (x y : V) :
    y ∉ flipHull (insert x T) ↔ y ∉ flipHull T ∧ x + y ∉ flipHull T := by
  unfold flipHull
  rw [coe_insert, Submodule.mem_span_insert']
  constructor
  · intro h
    exact ⟨fun hy => h ⟨0, by simpa using hy⟩,
      fun he => h ⟨1, by simpa [add_comm] using he⟩⟩
  · rintro ⟨hy, he⟩ ⟨c, h⟩
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with e | e
    · exact hy (by simpa [e] using h)
    · exact he (by simpa [e, add_comm] using h)

variable [Fintype V] {I : Type*} [Fintype I] {g : I → V}

/-- A basis of the two-dimensional quotient, in either order. -/
theorem partner_two_iff (few : (missing g).card < Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = Module.finrank (ZMod 2) V)
    (zero : (∑ v ∈ missing g, v) = 0)
    (x y : V) :
    y ∈ partners g x ↔
      x ∉ flipHull (missing g) ∧ y ∉ flipHull (missing g) ∧ x + y ∉ flipHull (missing g) := by
  classical
  rw [partner_test, flip_span_pair_rank few, zero]
  constructor
  · rintro ⟨_, _, ⟨d, _⟩ | ⟨_, h⟩, _⟩
    · omega
    · exact h
  · rintro ⟨hx, hy, he⟩
    refine ⟨?_, insert_subset (flip_outside_column hx)
      (singleton_subset_iff.mpr (flip_outside_column hy)),
      Or.inr ⟨dim, hx, hy, he⟩, Submodule.zero_mem _⟩
    intro e
    subst y
    rw [add_own] at he
    exact he (Submodule.zero_mem _)

open Classical in
theorem partner_two_card (few : (missing g).card < Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = Module.finrank (ZMod 2) V)
    (zero : (∑ v ∈ missing g, v) = 0)
    (x : V) :
    (partners g x).card =
      if x ∉ flipHull (missing g) then
        Fintype.card V - 2 ^ (Module.finrank (ZMod 2) (flipHull (missing g)) + 1)
      else 0 := by
  by_cases hx : x ∈ flipHull (missing g)
  · rw [ite_eq_right (not_not.mpr hx), card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    exact fun y hy => ((partner_two_iff few dim zero x y).mp hy).1 hx
  · have eq : partners g x = outside (flipHull (insert x (missing g))) := by
      ext y
      rw [outside_mem, outside_insert, partner_two_iff few dim zero, and_iff_right hx]
    have raised : Module.finrank (ZMod 2) (flipHull (insert x (missing g))) =
        Module.finrank (ZMod 2) (flipHull (missing g)) + 1 := by
      unfold flipHull
      rw [coe_insert, Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton hx]
    rw [ite_eq_left hx, eq, outside_card, raised]

theorem masks_two (few : (missing g).card < Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = Module.finrank (ZMod 2) V)
    (zero : (∑ v ∈ missing g, v) = 0) :
    2 * (masks g).card = 2 + (outside (flipHull (missing g))).card *
      (Fintype.card V - 2 ^ (Module.finrank (ZMod 2) (flipHull (missing g)) + 1)) := by
  have e := sum_congr (rfl : (univ : Finset V) = univ)
    (fun x _ => partner_two_card few dim zero x)
  rw [partner_sum, sum_outside] at e
  have ne : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 ≠ Module.finrank (ZMod 2) V :=
    by omega
  rw [mask_split, singles_card few, ite_eq_right ne]
  omega

end
end ThreeWeight.General.IntegralWalsh.Farthest
