/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Repeat every nonzero point of a hyperplane inside a deleted subspace. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- A linear subspace over the binary field. -/
abbrev Plane (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] := Submodule (ZMod 2) V

variable (P L : Plane V)

open Classical in
/-- All vectors of the subspace P. -/
def inner := univ.filter fun x : V => x ∈ P

open Classical in
/-- All vectors outside the subspace P. -/
def outside := (inner P)ᶜ

open Classical in
/-- The nonzero vectors in P. -/
def points := (inner P).erase 0

@[simp] theorem in_inner (x : V) : x ∈ inner P ↔ x ∈ P := by simp [inner]

open Classical in
@[simp] theorem in_outside (x : V) : x ∈ outside P ↔ x ∉ P := by simp [outside]

open Classical in
@[simp] theorem in_points (x : V) : x ∈ points P ↔ x ≠ 0 ∧ x ∈ P := by simp [points]

open Classical in
theorem inner_sum (f : V → ℤ) :
    ∑ v ∈ inner P, f v = ∑ v : P, f v.val :=
  sum_subtype (inner P) (in_inner P) f

open Classical in
theorem inner_count : (inner P).card = Fintype.card P := by
  have h := inner_sum P (fun _ => 1)
  simpa using h

open Classical in
theorem outside_count :
    Fintype.card (outside P) + Fintype.card P = Fintype.card V := by
  rw [Fintype.card_coe, ← inner_count, outside, add_comm, card_add_card_compl]

open Classical in
theorem point_count : Fintype.card (points P) + 1 = Fintype.card P := by
  rw [Fintype.card_coe, ← inner_count, points]
  exact card_erase_add_one (by simp)

/-- An index for the complement of P and two copies of the nonzero points of L. -/
abbrev Columns := (outside P) ⊕ (points L) ⊕ (points L)

/-- The column attached to each index of the repeated-column construction. -/
def repeated : Columns P L → V
  | .inl v => v.val
  | .inr (.inl v) => v.val
  | .inr (.inr v) => v.val

open Classical in
theorem repeated_size (index : Fintype.card P = 2 * Fintype.card L) :
    Fintype.card (Columns P L) + 2 = Fintype.card V := by
  unfold Columns
  rw [Fintype.card_sum, Fintype.card_sum]
  have hout := outside_count P
  have := point_count L
  omega

theorem repeated_full (pr : P ≠ ⊤) : full (repeated P L) := by
  obtain ⟨w, n⟩ : ∃ w : V, w ∉ P := by
    by_contra! h
    exact pr (top_unique fun x _ => h x)
  intro a h
  have row (v : V) (nv : v ∉ P) : a v = 0 := h (.inl ⟨v, (in_outside _ _).mpr nv⟩)
  apply LinearMap.ext
  intro v
  by_cases hv : v ∈ P
  · have u : w + v ∉ P := fun hw =>
      n (by simpa only [add_assoc, add_own, add_zero] using P.add_mem hw hv)
    have b := row (w + v) u
    rwa [map_add, row w n, zero_add] at b
  · exact row v hv

theorem repeated_nz (i : Columns P L) : repeated P L i ≠ 0 := by
  rcases i with x | (x | x)
  · exact fun h => (in_outside _ _).mp x.property
      (show repeated P L (.inl x) ∈ P from h.symm ▸ P.zero_mem)
  · exact ((in_points _ _).mp x.property).1
  · exact ((in_points _ _).mp x.property).1

theorem repeated_single (pr : P ≠ ⊤) (incl : L ≤ P) :
    ∃ j, ∀ i, repeated P L i = repeated P L j → i = j := by
  obtain ⟨w, n⟩ : ∃ w : V, w ∉ P := by
    by_contra! h
    exact pr (top_unique fun x _ => h x)
  refine ⟨.inl ⟨w, (in_outside _ _).mpr n⟩, ?_⟩
  rintro (x | (x | x)) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · change x.val = w at e
    exact absurd (e ▸ incl ((in_points _ _).mp x.property).2) n
  · change x.val = w at e
    exact absurd (e ▸ incl ((in_points _ _).mp x.property).2) n

end
end ThreeWeight.General.IntegralWalsh
