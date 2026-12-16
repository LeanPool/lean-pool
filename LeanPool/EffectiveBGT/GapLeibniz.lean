/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapCommutators

/-! A commutator product rule, deduced from the three subgroups lemma. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup

variable {G : Type} [Group G] {A B C D : Subgroup G}

theorem three [D.Normal] (a : ⁅⁅B, C⁆, A⁆ ≤ D) (b : ⁅⁅C, A⁆, B⁆ ≤ D) : ⁅⁅A, B⁆, C⁆ ≤ D := by
  let f := QuotientGroup.mk' D
  have eq (X : Subgroup G) : X ≤ D ↔ X.map f = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [eq, map_commutator, map_commutator] at a b ⊢
  exact commutator_commutator_eq_bot_of_rotate a b

theorem leibniz (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    ⁅⁅A, B⁆, C⁆ ≤ ⁅⁅A, C⁆, B⁆ ⊔ ⁅A,⁅B, C⁆⁆ := by
  apply three
  · rw [commutator_comm]
    exact le_sup_right
  rw [commutator_comm C A]
  exact le_sup_left

theorem comm_sup_top (A B : Subgroup G) :
    ⁅A ⊔ B, (⊤ : Subgroup G)⁆ ≤ ⁅A, (⊤ : Subgroup G)⁆ ⊔ ⁅B, (⊤ : Subgroup G)⁆ := by
  rw [sup_eq_closure]
  apply comm_from_closure le_normalizer_of_normal
  intro x hx y hy
  rcases hx with a|b
  · exact (le_sup_left : ⁅A, (⊤ : Subgroup G)⁆ ≤ ⁅A, (⊤ : Subgroup G)⁆ ⊔ ⁅B, (⊤ : Subgroup G)⁆)
      (commutator_mem_commutator a hy)
  exact (le_sup_right : ⁅B, (⊤ : Subgroup G)⁆ ≤ ⁅A, (⊤ : Subgroup G)⁆ ⊔ ⁅B, (⊤ : Subgroup G)⁆)
      (commutator_mem_commutator b hy)

theorem down_sup (A B : Subgroup G) (n : ℕ) :
    down ⊤ (A ⊔ B) n ≤ down ⊤ A n ⊔ down ⊤ B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (commutator_mono ih le_rfl).trans (comm_sup_top _ _)

theorem down_normal (A B : Subgroup G) [A.Normal] [B.Normal] (n : ℕ) :
    (down A B n).Normal := by
  induction n with
  | zero => exact inferInstanceAs B.Normal
  | succ n ih => rw [down]; infer_instance

/-- After i+j commutations, at least one of the two inputs has been
commuted enough times for the corresponding hypothesis to apply. -/
theorem down_bracket [A.Normal] [B.Normal] {i j : ℕ}
    (a : ⁅down ⊤ A i, B⁆ ≤ D) (b : ⁅A, down ⊤ B j⁆ ≤ D) :
    down ⊤ ⁅A, B⁆ (i + j) ≤ D := by
  induction i generalizing A B j with
  | zero =>
    exact (down_le (le_normalizer_of_normal (H := ⁅A, B⁆)) _).trans a
  | succ i ih =>
    induction j generalizing B with
    | zero =>
      exact (down_le (le_normalizer_of_normal (H := ⁅A, B⁆)) _).trans b
    | succ j ih' =>
      have l : down ⊤ ⁅⁅A, (⊤ : Subgroup G)⁆, B⁆ (i + (j + 1)) ≤ D := by
        rw [down_first] at a
        exact ih a ((commutator_mono (commutator_le_left A ⊤) le_rfl).trans b)
      have r : down ⊤ ⁅A,⁅B, (⊤ : Subgroup G)⁆⁆ (i + 1 + j) ≤ D := by
        rw [down_first] at b
        exact ih' ((commutator_mono le_rfl (commutator_le_left B ⊤)).trans a) b
      rw [show i + 1 + (j + 1) = i + (j + 1) + 1 by omega, down_first]
      apply (down_mono le_rfl (leibniz A B ⊤) _).trans
      apply (down_sup _ _ _).trans
      rw [show i + (j + 1) = i + 1 + j by omega] at l ⊢
      exact sup_le l r

end BGT.Gap
