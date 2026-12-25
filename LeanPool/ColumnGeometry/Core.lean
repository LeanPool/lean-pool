/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Binary words and characters at length 48

Coordinate positions remain distinct when two columns agree. Only the code definitions
and character identities used by the two bounds are included here.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry

open Finset

/-- A coordinate index in a word of length 48. -/
abbrev Position := Fin 48

/-- A binary vector with one entry at each position. -/
abbrev Word := Position → ZMod 2

/-- A binary linear subspace of the word space. -/
abbrev Code := Submodule (ZMod 2) Word

open scoped Classical in
/-- The number of nonzero coordinates of a word. -/
def weight (x : Word) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

open scoped Classical in
/-- Every coordinate is nonzero on at least one codeword. -/
def FullSupport (C : Code) : Prop := ∀ i : Position, ∃ x : C, x.val i ≠ 0

open scoped Classical in
/-- Each nonzero word has weight 20, 24 or 28. -/
def AllowedWeights (C : Code) : Prop :=
  ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28

open scoped Classical in
/-- The binary character with values in the integers. -/
private def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

open scoped Classical in
private theorem sign_add : ∀ u v : ZMod 2, sign (u + v) = sign u * sign v := by decide

open scoped Classical in
private theorem orthogonal {G : Type*} [AddCommGroup G] [Fintype G] (f : G →+ ZMod 2) :
    ∑ x, sign (f x) = if ∀ x, f x = 0 then (Fintype.card G : ℤ) else 0 := by
  classical
  split_ifs with h
  · simp [h, sign]
  · obtain ⟨u, hu⟩ := Classical.not_forall.mp h
    have perm := Equiv.sum_comp (Equiv.addRight u) (fun x => sign (f x))
    have neg (x : G) : sign (f (x + u)) = -sign (f x) := by
      rw [map_add, sign_add, show sign (f u) = -1 by simp [sign, hu]]
      ring
    change (∑ x, sign (f (x + u))) = ∑ x, sign (f x) at perm
    simp only [neg, Finset.sum_neg_distrib] at perm
    omega

open scoped Classical in
/-- Sum of the binary character over the coordinates. -/
private def signedWeight (w : Word) : ℤ := ∑ i, sign (w i)

open scoped Classical in
private theorem signed_eq (w : Word) : signedWeight w = 48 - 2 * (weight w : ℤ) := by
  have bit (i : Position) : sign (w i) = 1 - (if w i ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : w i = 0 <;> simp [sign, h]
  simp only [signedWeight, bit, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, weight]
  ring

end LeanPool.ColumnGeometry
