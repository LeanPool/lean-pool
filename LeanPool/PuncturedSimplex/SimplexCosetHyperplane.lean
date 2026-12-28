/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetIncidence

/-!
# Punctures spanning a hyperplane

The sum of the punctures is an available, nonzero column. Admissible
pairs form a star at this column together with a matching on the outside.
-/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {T : Finset V}

/-- The sum of two or more independent punctures cannot itself be a puncture. -/
theorem sum_not_hole (few : T.card < Module.finrank (ZMod 2) V)
    (big : 3 ≤ Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull T) + 1 = Module.finrank (ZMod 2) V) :
    (∑ x ∈ T, x) ∉ T := by
  classical
  let s := ∑ x ∈ T, x
  intro hs
  change s ∈ T at hs
  have bound : Module.finrank (ZMod 2) (flipHull T) ≤ T.card := finrank_span_finset_le_card T
  have ez : (∑ y ∈ T.erase s, y) = 0 := by
    have e : (∑ y ∈ T.erase s, y) + s = s := sum_erase_add T (fun y => y) hs
    exact add_right_cancel (e.trans (zero_add _).symm)
  have good : 0 < (T.erase s).card := by rw [card_erase_of_mem hs]; omega
  obtain ⟨x, hx⟩ := card_pos.mp good
  rw [← sum_erase_add _ _ hx] at ez
  have e : (∑ y ∈ (T.erase s).erase x, y) = x := by
    calc
      _ = (∑ y ∈ (T.erase s).erase x, y) + x + x := by rw [add_assoc, add_own, add_zero]
      _ = _ := by rw [ez, zero_add]
  have inside : (∑ y ∈ (T.erase s).erase x, y) ∈ flipHull (T.erase x) := by
    apply Submodule.sum_mem
    intro y hy
    apply Submodule.subset_span
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_erase.mp (mem_erase.mp hy).2).2⟩
  rw [e] at inside
  have same : flipHull (insert x (T.erase x)) = flipHull (T.erase x) := by
    unfold flipHull
    rw [coe_insert, Submodule.span_insert_eq_span inside]
  rw [insert_erase (mem_erase.mp hx).2] at same
  have low : Module.finrank (ZMod 2) (flipHull (T.erase x)) ≤ (T.erase x).card :=
    finrank_span_finset_le_card _
  rw [← same, card_erase_of_mem (mem_erase.mp hx).2] at low
  omega

private theorem other_outside {U : Submodule (ZMod 2) V} {x y : V}
    (hx : x ∉ U) (h : x + y ∈ U) : y ∉ U := by
  intro hy
  apply hx
  simpa only [add_assoc, add_own, add_zero] using U.add_mem h hy

variable [Fintype V] {I : Type*} [Fintype I] {g : I → V}

open Classical in
theorem sum_column (few : (missing g).card < Module.finrank (ZMod 2) V)
    (big : 3 ≤ Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V) :
    (∑ x ∈ missing g, x) ∈ univ.image g := by
  have nz := flip_sum_ne_zero few (by omega) dim
  by_contra no
  exact sum_not_hole few big dim (mem_sdiff.mpr ⟨mem_univ _, by simp [nz, no]⟩)

theorem partner_hyper_iff (few : (missing g).card < Module.finrank (ZMod 2) V)
    (big : 3 ≤ Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V)
    (x y : V) :
    y ∈ partners g x ↔
      let U := flipHull (missing g)
      let s := ∑ v ∈ missing g, v
      (x ∉ U ∨ y ∉ U) ∧ (s = x ∨ s = y ∨ s = x + y) := by
  classical
  let U := flipHull (missing g)
  let s := ∑ v ∈ missing g, v
  have inside : s ∈ U := Submodule.sum_mem _ fun _ hx => Submodule.subset_span hx
  have nz : s ≠ 0 := flip_sum_ne_zero few (by omega) dim
  have hs : s ∈ univ.image g := sum_column few big dim
  rw [partner_test, flip_span_pair_rank few, flip_pair_mem]
  constructor
  · rintro ⟨_, _, ⟨_, out⟩ | ⟨d, _⟩, sum⟩
    · exact ⟨out, sum.resolve_left nz⟩
    · omega
  · rintro ⟨out, sum⟩
    refine ⟨?_, ?_, Or.inl ⟨dim, out⟩, Or.inr sum⟩
    · intro same
      subst y
      have h : x ∉ U := out.elim id id
      rcases sum with e | e | e
      · exact h (e ▸ inside)
      · exact h (e ▸ inside)
      · exact nz (e.trans (add_own _))
    · have columns : x ∈ univ.image g ∧ y ∈ univ.image g := by
        rcases sum with e | e | e
        · have hy := out.resolve_left (not_not.mpr (e ▸ inside))
          exact ⟨e ▸ hs, flip_outside_column hy⟩
        · have hx := out.resolve_right (not_not.mpr (e ▸ inside))
          exact ⟨flip_outside_column hx, e ▸ hs⟩
        · have h : x + y ∈ U := e ▸ inside
          rcases out with hx | hy
          · exact ⟨flip_outside_column hx, flip_outside_column (other_outside hx h)⟩
          · rw [add_comm] at h
            exact ⟨flip_outside_column (other_outside hy h), flip_outside_column hy⟩
      exact insert_subset columns.1 (singleton_subset_iff.mpr columns.2)

open Classical in
/-- Degree two off the puncture hyperplane. Its single nonisolated point
has every outside point as a partner. -/
theorem partner_hyper_card (few : (missing g).card < Module.finrank (ZMod 2) V)
    (big : 3 ≤ Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V)
    (x : V) :
    (partners g x).card =
      (if x ∉ flipHull (missing g) then 2 else 0) +
      (if x = ∑ v ∈ missing g, v then (outside (flipHull (missing g))).card else 0) := by
  let U := flipHull (missing g)
  let s := ∑ v ∈ missing g, v
  have inside : s ∈ U := Submodule.sum_mem _ fun _ hx => Submodule.subset_span hx
  have hyp : ∀ y, y ∈ partners g x ↔ (x ∉ U ∨ y ∉ U) ∧ (s = x ∨ s = y ∨ s = x + y) :=
    partner_hyper_iff few big dim x
  by_cases hx : x ∈ U
  · rw [ite_eq_right (not_not.mpr hx), zero_add]
    by_cases same : x = s
    · rw [ite_eq_left same]
      congr 1
      ext y
      rw [hyp, outside_mem, and_iff_left (Or.inl same.symm), or_iff_right (not_not.mpr hx)]
    · rw [ite_eq_right same, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨out, sum⟩ := (hyp y).mp hy
      have h := out.resolve_left (not_not.mpr hx)
      rcases sum with e | e | e
      · exact same e.symm
      · exact h (e ▸ inside)
      · have he : x + y ∈ U := e ▸ inside
        rw [add_comm] at he
        exact other_outside h he hx
  · have xx : x ≠ s := fun e => hx (e.symm ▸ inside)
    have sm : s ≠ x + s := by
      intro e
      exact hx ((add_right_cancel ((zero_add s).trans e) : 0 = x) ▸ U.zero_mem)
    rw [ite_eq_left hx, ite_eq_right xx, add_zero, ← card_pair sm]
    congr 1
    ext y
    have sy : s = x + y ↔ y = x + s := by
      constructor
      · intro e
        rw [e, ← add_assoc, add_own, zero_add]
      · intro e
        rw [e, ← add_assoc, add_own, zero_add]
    rw [hyp, mem_insert, mem_singleton, and_iff_right (Or.inl hx),
      or_iff_right xx.symm, sy, eq_comm]

/-- Twice the total is convenient before specializing the dimension. -/
theorem masks_hyper (few : (missing g).card < Module.finrank (ZMod 2) V)
    (big : 3 ≤ Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V) :
    2 * (masks g).card = 2 + 5 * (outside (flipHull (missing g))).card := by
  classical
  have e := sum_congr (rfl : (univ : Finset V) = univ)
    (fun x _ => partner_hyper_card few big dim x)
  rw [partner_sum, sum_add_distrib, sum_outside] at e
  simp only [sum_ite_eq', mem_univ, ite_true] at e
  rw [mask_split, singles_card few, ite_eq_left dim]
  omega

end
end ThreeWeight.General.IntegralWalsh.Farthest
