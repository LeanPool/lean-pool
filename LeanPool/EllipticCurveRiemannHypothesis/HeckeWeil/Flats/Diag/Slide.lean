/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Diag.Clauses

/-!
# SIMD primitives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale

variable {c : Scale}

open scoped Classical in
/-- Group element as bit. -/
def zbit : ZMod 2 ≃ Bool where
  toFun x := decide (x ≠ 0)
  invFun x := if x then 1 else 0
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

open scoped Classical in
lemma zbit_add (x y : ZMod 2) : zbit (x + y) = xor (zbit x) (zbit y) := by
  revert x y; decide

open scoped Classical in
/-- Lanes as binary numbers. -/
def laneCode (c : Scale) : c.Lane ≃ Fin c.H :=
  ((Equiv.arrowCongr (.refl _) zbit).trans (bitsEquiv c.dH).symm).trans
    (finCongr c.H_eq.symm)

open scoped Classical in
lemma laneBit (l : c.Lane) (i : Fin c.dH) :
    (laneCode c l).val.testBit i.val = zbit (l i) := by
  have := (bitsEquiv c.dH).apply_symm_apply (fun i => zbit (l i))
  exact congrFun this i

open scoped Classical in
lemma laneAdd (l d : c.Lane) :
    (laneCode c (l + d)).val = (laneCode c l).val ^^^ (laneCode c d).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases h : i < c.dH
  · let j : Fin c.dH := ⟨i, h⟩
    rw [show i = j.val from rfl, laneBit, laneBit, laneBit]
    exact zbit_add _ _
  · have hi : Nat.clog 2 c.H ≤ i := by rw [c.H_eq, Nat.clog_pow] <;> omega
    simp [high_fin _ _ hi]

variable {σ α : Type}

open scoped Classical in
/-- Lane ID readout. -/
def pid (s : σ × c.Lane) : Fin c.H := laneCode c s.2

open scoped Classical in
/-- Has SIMD shifts and lane ID. -/
class Slides (D : Deck (σ × c.Lane)) : Prop where
  moves : slideMoves σ c.Lane ⊆ D.moves
  pid_cost : Cost D pid 0

open scoped Classical in
attribute [wire_rule] Slides.pid_cost

variable [Bus α] {D : Deck (σ × c.Lane)} [Slides D]

open scoped Classical in
instance (x : σ × c.Lane → α) : Slides (D.add x) where
  moves := Slides.moves (D := D)
  pid_cost := Slides.pid_cost.weaken _

open scoped Classical in
/-- Read a signal from shifted lane. -/
def slide (d : c.Lane) (x : σ × c.Lane → α) (s : σ × c.Lane) : α :=
  x (s.1, s.2 + d)

open scoped Classical in
@[wire_rule]
lemma slide_cost [Finite (Pin α)] (d : c.Lane) {x : σ × c.Lane → α} {k : ℕ}
    (h : Cost D x k) : Cost D (slide d x) (k + width α) := by
  exact h.shift (Slides.moves (D := D) ⟨d, rfl⟩)

end OAI.NumberTheory.HeckeWeil.Flats.Diag
