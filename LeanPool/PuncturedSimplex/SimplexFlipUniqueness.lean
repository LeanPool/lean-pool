/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFlipBoundary

/-! Exactly when there is a second boundary coset at rank minus one punctures. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {q : ℕ}

open Classical in
/-- Nonempty changes in at most q positions cannot leave a representative
in the all-one coset. -/
theorem flip_not_opposite (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    {a : Form V} {y : I → ZMod 2} {F : Finset V}
    (inc : F ⊆ univ.image g) (pos : 0 < F.card) (small : F.card ≤ q)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) :
    ¬ opposite g y := by
  rintro ⟨c, opp⟩
  have full : distance g y c = Fintype.card I := by simp [distance, opp]
  have ne : a + c ≠ 0 := by
    intro same
    have e : c = a := by
      calc
        _ = a + (a + c) := by rw [← add_assoc, add_own, zero_add]
        _ = _ := by rw [same, add_zero]
    rw [e] at full
    have d := flip_center pg inc flip
    omega
  have d := flip_distance pg len inc flip ne
  rw [← add_assoc, add_own, zero_add, full] at d
  have t := card_filter_le (missing g) (fun x => (a + c) x ≠ 0)
  have f := card_filter_le F (fun x => (a + c) x ≠ 0)
  omega

theorem boundaryFlips_not_opposite (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (large : 2 ≤ q)
    {y : I → ZMod 2} (extra : boundaryFlips g y) :
    ¬ opposite g y := by
  obtain ⟨a, F, inc, flip, _, h⟩ := extra
  apply flip_not_opposite pg (q := q) (by omega) inc _ _ flip
  · rcases h with one | ⟨two, _⟩ <;> omega
  · rcases h with one | ⟨two, _⟩ <;> omega

omit [Fintype V] in
private theorem flip_outside {U : Submodule (ZMod 2) V} (proper : U ≠ ⊤) :
    ∃ x : V, x ∉ U := by
  by_contra! h
  exact proper (top_unique fun x _ => h x)

open Classical in
theorem flip_outside_column {u : V} (out : u ∉ flipHull (missing g)) :
    u ∈ univ.image g := by
  have nz : u ≠ 0 := fun e => out (e.symm ▸ (flipHull (missing g)).zero_mem)
  by_contra no
  have hole : u ∈ missing g := mem_sdiff.mpr ⟨mem_univ _, by simp [nz, no]⟩
  exact out (Submodule.subset_span hole)

private theorem flip_choose_single
    (few : (missing g).card < Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V) :
    ∃ y, boundaryFlips g y := by
  classical
  have proper : flipHull (missing g) ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at dim
    omega
  obtain ⟨u, hu⟩ := flip_outside proper
  let y : I → ZMod 2 := fun i => if g i = u then 0 else 1
  refine ⟨y, 0, {u}, singleton_subset_iff.mpr (flip_outside_column hu), ?_,
      (flip_span_one_rank few u).mpr ⟨dim, hu⟩, Or.inl (card_singleton u)⟩
  intro i
  by_cases h : g i = u <;> simp [y, h]

private theorem flip_choose_pair
    (few : (missing g).card < Module.finrank (ZMod 2) V)
    (dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = Module.finrank (ZMod 2) V)
    (zero : (∑ x ∈ missing g, x) = 0) :
    ∃ y, boundaryFlips g y := by
  classical
  let U := flipHull (missing g)
  have proper : U ≠ ⊤ := by
    intro h
    unfold U at h
    rw [h, finrank_top] at dim
    omega
  obtain ⟨u, hu⟩ := flip_outside proper
  let W := flipHull (missing g ∪ {u})
  have notFull : W ≠ ⊤ := by
    intro h
    have b := ((flip_span_one_rank few u).mp h).1
    omega
  obtain ⟨v, hv⟩ := flip_outside notFull
  have sub : U ≤ W :=
    Submodule.span_mono fun _ hx => mem_union.mpr (Or.inl hx)
  have huW : u ∈ W := Submodule.subset_span (show u ∈ missing g ∪ {u} by simp)
  have hvU : v ∉ U := fun h => hv (sub h)
  have ne : u ≠ v := fun h => hv (h ▸ huW)
  have hd : u + v ∉ U := by
    intro h
    apply hv
    simpa only [← add_assoc, add_own, zero_add] using W.add_mem huW (sub h)
  have inc : ({u, v} : Finset V) ⊆ univ.image g := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ flip_outside_column hu
    · exact (mem_singleton.mp h).symm ▸ flip_outside_column hvU
  let y : I → ZMod 2 := fun i => if g i ∈ ({u, v} : Finset V) then 0 else 1
  refine ⟨y, 0, {u, v}, inc, ?_,
    (flip_span_pair_rank few u v).mpr (Or.inr ⟨dim, hu, hvU, hd⟩),
    Or.inr ⟨card_pair ne, by rw [zero]; exact Submodule.zero_mem _⟩⟩
  intro i
  by_cases h : g i ∈ ({u, v} : Finset V)
  · rw [show y i = 0 from ite_eq_left h, LinearMap.zero_apply]
    exact iff_of_true rfl h
  · rw [show y i = 1 from ite_eq_right h, LinearMap.zero_apply]
    exact iff_of_false one_ne_zero h

/-- Existence of an admissible nonempty flip set is a criterion on the
punctures alone. -/
theorem boundaryFlips_iff
    (few : (missing g).card < Module.finrank (ZMod 2) V) :
    (∃ y, boundaryFlips g y) ↔
      Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V ∨
      (Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = Module.finrank (ZMod 2) V ∧
        (∑ x ∈ missing g, x) = 0) := by
  classical
  constructor
  · rintro ⟨y, a, F, _, _, cover, short⟩
    rcases short with one | ⟨two, h⟩
    · obtain ⟨x, rfl⟩ := card_eq_one.mp one
      exact Or.inl ((flip_span_one_rank few x).mp cover).1
    · obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp two
      rcases (flip_span_pair_rank few u v).mp cover with one | ⟨dim, hu, hv, hp⟩
      · exact Or.inl one.1
      · have mem : (∑ x ∈ missing g, x) ∈ flipHull (missing g) :=
          Submodule.sum_mem _ fun _ hx => Submodule.subset_span hx
        refine Or.inr ⟨dim, ?_⟩
        rcases (flip_pair_mem u v _).mp h with e | e | e | e
        · exact e
        · exact (hu (e ▸ mem)).elim
        · exact (hv (e ▸ mem)).elim
        · exact (hp (e ▸ mem)).elim
  · rintro (dim | ⟨dim, zero⟩)
    · exact flip_choose_single few dim
    · exact flip_choose_pair few dim zero

/-- At the exact linear threshold, another farthest coset exists precisely
in the hyperplane case or the codimension-two case with zero vector sum. -/
theorem flip_threshold_alternative (pg : projective g) {r : ℕ}
    (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r) (omitted : (missing g).card = r - 1) :
    (∃ y, reaches g (2 ^ (r - 1) - r) y ∧ ¬ opposite g y) ↔
      Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = r ∨
      (Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = r ∧
        (∑ x ∈ missing g, x) = 0) := by
  have rule := (flip_threshold_complete pg rank hr omitted).2
  obtain ⟨len, large⟩ := flip_threshold_len pg rank (by omega) omitted
  have shape := boundaryFlips_iff (g := g) (by omega)
  rw [rank] at shape
  rw [← shape]
  constructor
  · rintro ⟨y, far, no⟩
    exact ⟨y, ((rule y).mp far).resolve_left no⟩
  · rintro ⟨y, extra⟩
    exact ⟨y, (rule y).mpr (Or.inr extra), boundaryFlips_not_opposite pg len large extra⟩

end
end ThreeWeight.General.IntegralWalsh
