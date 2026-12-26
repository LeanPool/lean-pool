/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.Quarter

/-!
# A nonaffine switch moving one quarter of the group

A nonidentity affine map must move at least half the group. This rules out affineness for the
switches obtained here from an index-four subgroup.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- The translate obtained by subtracting the value at zero is additive. -/
def Affine (π : G → G) : Prop := ∀ x y, π (x + y) + π 0 = π x + π y

open scoped Classical in
lemma affine_motion (π : G → G) (aff : Affine π) (live : 0 < (moved π).card) :
    Fintype.card G ≤ 2 * (moved π).card := by
  by_cases tran : ∀ y, π y = y + π 0
  · have nz : π 0 ≠ 0 := by
      intro bad
      obtain ⟨x, hx⟩ := Finset.card_pos.mp live
      exact (Finset.mem_filter.mp hx).2 ((tran x).trans (by rw [bad, add_zero]))
    have all : moved π = Finset.univ := by
      ext x
      simp [moved, tran x, nz]
    rw [all, Finset.card_univ]
    omega
  · obtain ⟨y, hy⟩ := not_forall.mp tran
    let fixed := Finset.univ.filter (fun x => π x = x)
    have le : fixed.card ≤ (moved π).card := by
      apply Finset.card_le_card_of_injOn (fun x => x + y)
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro bad
        have eq := aff x y
        rw [bad, (Finset.mem_filter.mp hx).2, add_assoc] at eq
        exact hy (add_left_cancel eq.symm)
      · intro a _ b _ e
        exact add_right_cancel e
    have count : fixed.card + (moved π).card = Fintype.card G := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (fun x => π x = x)
    omega

open scoped Classical in
/-- A full scaling radical is not required. Any group of enough scaling
directions suffices, for any integer signs on a binary group. -/
theorem quarter_switch (two : ∀ x : G, x + x = 0)
    (g : G → ℤ) (sgn : ∀ x, g x = 1 ∨ g x = -1)
    {u : G} (nz : u ≠ 0) (H : AddSubgroup G)
    (mult : ∀ v ∈ H, ∃ k : ℤ, ∀ x, g (x + v) * g (x + v + u) = (g x * g (x + u)) * k)
    (quarter : Fintype.card G = 4 * Fintype.card H)
    (bias : 2 * corr g u = (Fintype.card G : ℤ))
    (color : ℤ → C) (a : G) :
    let π := flip u (onBlock H a)
    Preserves (color ∘ corr g) π ∧
    4 * (moved π).card = Fintype.card G ∧ ¬Affine π := by
  have size := count_change g sgn u
  have pos : 0 < Fintype.card H := Fintype.card_pos
  have tight : (changes g u).card = Fintype.card H := by omega
  obtain ⟨mem, h⟩ := tight_changes two g sgn nz H mult (by omega) tight
  have eq := block_card two H nz a
  dsimp only
  refine ⟨local_translation two g color u H mem h a, by omega, ?_⟩
  intro aff
  have bound := affine_motion _ aff (by omega)
  omega

end
end DiscreteTheory.Motion
