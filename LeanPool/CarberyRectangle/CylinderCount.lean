/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring

/-! # Counting independent blocks of ternary coordinates -/

@[expose] public section
noncomputable section
open Function Set
namespace Carbery.CylinderCount

/-- A ternary digit, represented in the field of order three. -/
abbrev Digit := ZMod 3

/-- The values on the specified positions, followed by the remaining positions. -/
def splitAlong {I J : Type*} (e : I ↪ J) :
    (J → Digit) ≃ (I → Digit) × (↥((Set.range e)ᶜ : Set J) → Digit) := by
  classical
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl ((Set.range e)ᶜ : Set J))).trans
    (Equiv.Set.sumCompl (Set.range e))
  exact (p.symm.arrowCongr (Equiv.refl Digit)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem splitAlong_fst {I J : Type*} (e : I ↪ J) (f : J → Digit) (i : I) :
    (splitAlong e f).1 i = f (e i) := rfl

/-- Separate the coordinates tested by `P` from those left unconstrained. -/
def restrictEquiv {I J : Type*} (e : I ↪ J) (P : (I → Digit) → Prop) :
    {f : J → Digit // P (f ∘ e)} ≃
      {u : I → Digit // P u} × (↥((Set.range e)ᶜ : Set J) → Digit) where
  toFun f := (⟨(splitAlong e f.val).1, f.property⟩, (splitAlong e f.val).2)
  invFun p := ⟨(splitAlong e).symm (p.1.val, p.2), by
    rw [show (splitAlong e).symm (p.1.val, p.2) ∘ e = p.1.val from
      congrArg Prod.fst ((splitAlong e).apply_symm_apply _)]
    exact p.1.property⟩
  left_inv f := Subtype.ext ((splitAlong e).symm_apply_apply _)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst ((splitAlong e).apply_symm_apply _))
    · change ((splitAlong e) ((splitAlong e).symm (p.1.val, p.2))).2 = p.2
      exact congrArg Prod.snd ((splitAlong e).apply_symm_apply (p.1.val, p.2))

/-- The proportion of words meeting a test on distinct coordinates is
the proportion meeting the same test in the shorter coordinate space. -/
theorem count_pullback {I J : Type*}
    (e : I ↪ J) (P : (I → Digit) → Prop) :
    Nat.card {f : J → Digit // P (f ∘ e)} * Nat.card (I → Digit) =
    Nat.card {u : I → Digit // P u} * Nat.card (J → Digit) := by
  rw [Nat.card_congr (restrictEquiv e P), Nat.card_congr (splitAlong e)]
  simp only [Nat.card_prod]
  ring

/-- The reserved word, current block, and all earlier blocks, in that order. -/
abbrev Positions (r s : ℕ) := (Fin (r + 1) ⊕ Fin s) ⊕ (Fin r × Fin s)

/-- The reserved word and current top block are fixed. Every earlier top
block in the list is allowed to take all values except the marker. -/
def Admissible {r s : ℕ} (word : Fin (r + 1) → Digit) (v : Fin s → Digit)
    (u : Positions r s → Digit) : Prop :=
  (∀ i, u (.inl (.inl i)) = word i) ∧ (∀ j, u (.inl (.inr j)) = v j) ∧
    ∀ i, (fun j ↦ u (.inr (i, j))) ≠ v

/-- An admissible assignment is determined by the allowed words in the earlier blocks. -/
def admissibleEquiv {r s : ℕ} (w : Fin (r + 1) → Digit) (v : Fin s → Digit) :
    {u // Admissible w v u} ≃ (Fin r → {z : Fin s → Digit // z ≠ v}) where
  toFun u i := ⟨fun j ↦ u.val (.inr (i, j)), u.property.2.2 i⟩
  invFun z := ⟨Sum.elim (Sum.elim w v) (fun ij ↦ (z ij.1).val ij.2),
    fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ (z i).property⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    rcases j with (i | j) | ⟨i, j⟩
    · exact (u.property.1 i).symm
    · exact (u.property.2.1 j).symm
    · rfl
  right_inv _ := rfl

theorem card_admissible {r s : ℕ} (w : Fin (r + 1) → Digit) (v : Fin s → Digit) :
    Nat.card {u // Admissible w v u} = (3 ^ s - 1) ^ r := by
  classical
  rw [Nat.card_congr (admissibleEquiv w v), Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl (· = v), ZMod.card]

theorem card_positions (r s : ℕ) :
    Nat.card (Positions r s → Digit) = 3 ^ (r + 1) * (3 ^ s) * (3 ^ s) ^ r := by
  classical
  simp [Positions, Nat.card_eq_fintype_card, ZMod.card, pow_add, pow_mul, Nat.mul_comm r s]

end Carbery.CylinderCount
