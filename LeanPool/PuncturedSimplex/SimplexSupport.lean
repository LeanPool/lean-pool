/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexPeak
public import LeanPool.PuncturedSimplex.SimplexDistance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Punctures are exactly the nonzero holes in the shifted sign function. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I] {g : I → V}

open Classical in
/-- Nonzero points omitted from the column set. -/
def missing (g : I → V) := univ \ insert 0 (univ.image g)

omit [Module (ZMod 2) V] in
@[simp] theorem missing_iff (v : V) :
    v ∈ missing g ↔ v ≠ 0 ∧ ∀ i, g i ≠ v := by
  simp [missing, not_or]

theorem missing_count (pg : projective g) :
    (missing g).card + Fintype.card I + 1 = Fintype.card V := by
  classical
  have e : (0 : V) ∉ univ.image g := by simp [pg.1.2]
  have h := card_sdiff_add_card_eq_card (subset_univ (insert 0 (univ.image g)))
  rw [card_insert_of_notMem e, card_image_of_injective _ pg.2, card_univ, card_univ] at h
  rw [add_assoc]
  exact h

omit [Fintype V] in
theorem diag_count (pg : projective g) (y : I → ZMod 2) (k : ℤ) :
    padded g y k 0 = k := by
  simp [padded, load_vacant pg.1.2 y]

omit [Fintype V] in
theorem used (pg : projective g) (y : I → ZMod 2) (k : ℤ) (i : I) :
    padded g y k (g i) = -spin (y i) := by
  simp [padded, load_used pg.2 y i, pg.1.2 i]

omit [Fintype V] in
theorem sign_range (pg : projective g) (y : I → ZMod 2) (k : ℤ)
    (v : V) (h : v ≠ 0) :
    padded g y k v = 0 ∨ padded g y k v = 1 ∨ padded g y k v = -1 := by
  by_cases i : ∃ j, g j = v
  · obtain ⟨j, rfl⟩ := i
    rw [used pg]
    exact (by decide : ∀ t, -spin t = 0 ∨ -spin t = 1 ∨ -spin t = -1) _
  · push Not at i
    exact Or.inl (by simp [padded, h, load_vacant i y])

theorem holes_eq (pg : projective g) (y : I → ZMod 2) (k : ℤ) :
    holes (padded g y k) = missing g := by
  ext v
  simp only [holes, mem_filter, mem_univ, true_and, missing_iff]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, fun j hj => ?_⟩
    rw [← hj, used pg] at e
    exact (by decide : ∀ t, -spin t ≠ 0) _ e
  · rintro ⟨h, t⟩
    exact ⟨h, by simp [padded, h, load_vacant t y]⟩

omit [Fintype V] in
theorem opposite_of_character (pg : projective g) (y : I → ZMod 2) (k : ℤ)
    (align : ∃ a : Form V, ∀ v, v ≠ 0 → padded g y k v ≠ 0 →
      padded g y k v = spin (a v)) : opposite g y := by
  obtain ⟨a, e⟩ := align
  refine ⟨a, fun i => ?_⟩
  have h := e (g i) (pg.1.2 i)
  rw [used pg] at h
  exact (by decide : ∀ x z, -spin x = spin z → x ≠ z) _ _
    (h ((by decide : ∀ t, -spin t ≠ 0) _))

end
end ThreeWeight.General.IntegralWalsh
