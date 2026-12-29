/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Grading
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Lattice
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Lattice.Consequences

/-!
# Basic operations on the emitter lattice

Operations are total; their intended values as states are established
by the lemmas in GradeAPI.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

variable {s : Scale} {G : Geo s} {A B : Reg s} [ProjLaw G]

namespace Em

/-- Package a state as emitter, returning zero if not in the emitter lattice. -/
def ofState (x : G A) : Em G A := by
  classical
  exact if h : x ∈ closure {y | IsEmitter y} then ⟨x, h⟩ else 0

@[simp] lemma ofState_val (x : Em G A) : ofState x.val = x := by
  unfold ofState
  rw [dite_eq_left x.mem]

lemma val_ofState {x : G A} (h : x ∈ closure {y | IsEmitter y}) :
    (ofState x).val = x := by
  unfold ofState
  rw [dite_eq_left h]

/-- Tensor product. -/
def box (x : Em G A) (y : Em G B) : Em G (A ×ₑ B) :=
  ofState (x.val ⊗ₑ y.val)

/-- Quotient grade. -/
def port (x : Em G (A ×ₑ B)) : Em G A := ofState (grade x.val).1

/-- Kernel grade. -/
def ker (x : Em G (A ×ₑ B)) : Em G B := ofState (grade x.val).2

end Em

/-- Tensor product on the emitter completion. -/
scoped infixr:70 " ⊞ₑ " => Em.box

/-- Action of an additive gate. -/
def RIso.act (g : RIso A B) (x : Em G A) : Em G B := Em.ofState (g.gate.act x.val)

end OAI.NumberTheory.HeckeWeil.Ent
