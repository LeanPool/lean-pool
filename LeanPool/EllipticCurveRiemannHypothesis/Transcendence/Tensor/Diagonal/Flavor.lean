/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

inductive Flavor
| dyadic
| residue (m : ℕ) (hm : 2 ≤ m)

class Working (f : outParam Flavor) : Prop

instance (priority := low) : Working .dyadic := ⟨⟩

variable {flavor : Flavor}

noncomputable def cash [Working flavor] (e : ℤ) : ℝ :=
  match flavor with
  | .dyadic => 2 ^ e
  | .residue .. => if e = 0 then 1 else 0

@[simp]
lemma cash_zero [Working flavor] : cash 0 = 1 := by
  cases flavor <;> simp [cash]

def modulus [Working flavor] : ℕ :=
  match flavor with
  | .dyadic => 2
  | .residue m _ => m

lemma two_le_modulus [Working flavor] : 2 ≤ modulus := by
  cases flavor with
  | dyadic => exact le_rfl
  | residue _ h => exact h

def Expands [Working flavor] {I : Type} [Fintype I] (x : ℤ) (e v : I → ℤ) : Prop :=
  match flavor with
  | .dyadic => (x : ℝ) = ∑ i, (2 : ℝ) ^ e i * v i
  | .residue m _ => (∀ i, e i = 0) ∧ (x : ZMod m) = ∑ i, (v i : ZMod m)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
