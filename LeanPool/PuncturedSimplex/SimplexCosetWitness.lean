/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetPunctures

/-! All three geometric alternatives occur for every rank at least five. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {S T : Finset V} {r : ℕ}

/-- A nonempty sum of independent vectors is nonzero. -/
private theorem ind_sum_ne (h : LinearIndepOn (ZMod 2) id (↑S : Set V)) (pos : 0 < S.card) :
    (∑ v ∈ S, v) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp pos
  intro zero
  rw [← sum_erase_add S _ hx] at zero
  have e : (∑ y ∈ S.erase x, y) = x := by
    calc
      _ = (∑ y ∈ S.erase x, y) + x + x := by rw [add_assoc, add_own, add_zero]
      _ = _ := by rw [zero, zero_add]
  apply h.notMem_span (show x ∈ (↑S : Set V) from hx)
  change x ∈ _
  conv_rhs => rw [← e]
  apply Submodule.sum_mem
  intro y hy
  have e' := mem_erase.mp hy
  exact Submodule.subset_span ⟨y, ⟨e'.2, e'.1⟩, rfl⟩

/-- A subsum of at least two of the independent points is a new nonzero point. -/
theorem fresh_sum (h : LinearIndepOn (ZMod 2) id (↑T : Set V)) (inc : S ⊆ T)
    (two : 2 ≤ S.card) : (∑ v ∈ S, v) ≠ 0 ∧ (∑ v ∈ S, v) ∉ T := by
  classical
  have hs : LinearIndepOn (ZMod 2) id (↑S : Set V) := h.mono (coe_subset.mpr inc)
  refine ⟨ind_sum_ne hs (by omega), ?_⟩
  let x := ∑ v ∈ S, v
  intro hx
  change x ∈ T at hx
  by_cases mem : x ∈ S
  · have hi : LinearIndepOn (ZMod 2) id (↑(S.erase x) : Set V) :=
      hs.mono (coe_subset.mpr (erase_subset x S))
    have e : (∑ v ∈ S.erase x, v) + x = x := sum_erase_add S (fun v => v) mem
    exact ind_sum_ne hi (by rw [card_erase_of_mem mem]; omega)
      (add_right_cancel (e.trans (zero_add _).symm))
  · have hi : LinearIndepOn (ZMod 2) id (↑(insert x S) : Set V) :=
      h.mono (coe_subset.mpr (insert_subset hx inc))
    apply ind_sum_ne hi (by rw [card_insert_of_notMem mem]; omega)
    rw [sum_insert mem]
    exact add_own x

open Classical in
/-- Extend r−2 independent points by a dependent point without increasing rank. -/
theorem extend_basis (ind : LinearIndependent (ZMod 2) (fun x : T => x.val))
    (size : T.card = r - 2) (inc : S ⊆ T) (two : 2 ≤ S.card) :
    let x := ∑ v ∈ S, v
    let U := insert x T
    0 ∉ U ∧ U.card = r - 1 ∧ Module.finrank (ZMod 2) (flipHull U) = r - 2 ∧
      (∑ v ∈ U, v) = x + ∑ v ∈ T, v := by
  let x := ∑ v ∈ S, v
  have h : LinearIndepOn (ZMod 2) id (↑T : Set V) := ind
  have dim : Module.finrank (ZMod 2) (flipHull T) = r - 2 :=
    (independent_iff (T := T) (r := r - 1) (by omega)).mp ind
  have room := card_le_card inc
  have inside : x ∈ flipHull T := Submodule.sum_mem _ fun _ hv => Submodule.subset_span (inc hv)
  have unchanged : flipHull (insert x T) = flipHull T := by
    unfold flipHull
    rw [coe_insert, Submodule.span_insert_eq_span inside]
  obtain ⟨nz, fresh⟩ := fresh_sum h inc two
  refine ⟨?_, ?_, unchanged.symm ▸ dim, sum_insert fresh⟩
  · intro mem
    rcases mem_insert.mp mem with e | e
    · exact nz e.symm
    · exact h.ne_zero e rfl
  · rw [card_insert_of_notMem fresh]
    omega

/-- Independent punctures. -/
theorem exists_independent (rank : Module.finrank (ZMod 2) V = r) :
    ∃ T : Finset V, 0 ∉ T ∧ T.card = r - 1 ∧
      Module.finrank (ZMod 2) (flipHull T) = r - 1 := by
  obtain ⟨T, size, ind⟩ := exists_finset_linearIndependent_of_le_finrank (R := ZMod 2) (M := V)
    (n := r - 1) (by omega)
  exact ⟨T, fun h => ind.ne_zero ⟨0, h⟩ rfl, size, (independent_iff size).mp ind⟩

/-- In codimension two both zero and nonzero sums are possible. -/
theorem exists_two_kinds (rank : Module.finrank (ZMod 2) V = r) (hr : 5 ≤ r) :
    (∃ T : Finset V, 0 ∉ T ∧ T.card = r - 1 ∧
      Module.finrank (ZMod 2) (flipHull T) = r - 2 ∧ (∑ v ∈ T, v) = 0) ∧
    (∃ T : Finset V, 0 ∉ T ∧ T.card = r - 1 ∧
      Module.finrank (ZMod 2) (flipHull T) = r - 2 ∧ (∑ v ∈ T, v) ≠ 0) := by
  classical
  obtain ⟨Y, size, ind⟩ := exists_finset_linearIndependent_of_le_finrank (R := ZMod 2) (M := V)
    (n := r - 2) (by omega)
  constructor
  · obtain ⟨nz, m, d, s⟩ := extend_basis ind size (Subset.refl Y) (by omega)
    exact ⟨_, nz, m, d, s.trans (add_own _)⟩
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨nz, m, d, s⟩ := extend_basis ind size (erase_subset x Y)
      (by rw [card_erase_of_mem hx]; omega)
    refine ⟨_, nz, m, d, ?_⟩
    rw [s, ← sum_erase_add Y _ hx, ← add_assoc, add_own, zero_add]
    exact ind.ne_zero ⟨x, hx⟩

end
end ThreeWeight.General.IntegralWalsh.Farthest
