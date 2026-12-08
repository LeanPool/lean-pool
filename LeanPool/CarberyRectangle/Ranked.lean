/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Transfer of a regular incidence relation to ranked matrix entries -/

@[expose] public section

namespace Carbery.Ranked

variable {A : Type*} {N : ℕ}

/-- Marked entries in the coordinate order given by `e`. -/
noncomputable def entries (e : A ≃ Fin N) (R : A → A → Prop) :
    Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun p ↦ R (e.symm p.1) (e.symm p.2)

@[simp] theorem mem_entries (e : A ≃ Fin N) (R : A → A → Prop) (i j : Fin N) :
    (i, j) ∈ entries e R ↔ R (e.symm i) (e.symm j) := by
  classical
  simp [entries]

/-- Recover the row and marked column of a ranked entry. -/
def rowEquiv (e : A ≃ Fin N) (R : A → A → Prop) :
    ↥(entries e R) ≃ (a : A) × {b // R a b} where
  toFun p := ⟨e.symm p.val.1, e.symm p.val.2, (mem_entries e R _ _).mp p.property⟩
  invFun p := ⟨(e p.1, e p.2.val), (mem_entries e R _ _).mpr (by simpa using p.2.property)⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv := by
    rintro ⟨a, b, hb⟩
    apply Sigma.ext (e.symm_apply_apply a)
    exact Subtype.heq_iff_coe_eq (by simp) |>.mpr (e.symm_apply_apply b)

/-- A matrix with `N` rows and `t` marked entries in each row has `N*t` marks. -/
theorem card_entries (e : A ≃ Fin N) (R : A → A → Prop) (t : ℕ)
    (h : ∀ a, Nat.card {b // R a b} = t) : (entries e R).card = N * t := by
  classical
  let := Fintype.ofEquiv (Fin N) e.symm
  calc
    (entries e R).card = Fintype.card ↥(entries e R) := (Fintype.card_coe _).symm
    _ = Fintype.card ((a : A) × {b // R a b}) := Fintype.card_congr (rowEquiv e R)
    _ = ∑ a : A, Fintype.card {b // R a b} := Fintype.card_sigma
    _ = ∑ _ : A, t := Finset.sum_congr rfl fun a _ ↦ (Nat.card_eq_fintype_card.symm.trans (h a))
    _ = N * t := by simp [Fintype.card_congr e]

end Carbery.Ranked
