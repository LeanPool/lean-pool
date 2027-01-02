/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Tensor product of slices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} [C.Tensor]

/-- The tensor product of two slices, taken componentwise on objects and arrows. -/
def mul (s t : C.Slice) : C.Slice :=
  ⟨s.host * t.host, s.mid * t.mid, s.obj * t.obj, s.i * t.i, s.p * t.p⟩

instance : Monoid C.Slice where
  mul := mul
  one := ⟨1, 1, 1, 1, 1⟩
  mul_assoc s t u := by apply Slice.ext <;> exact mul_assoc _ _ _
  one_mul s := by apply Slice.ext <;> exact one_mul _
  mul_one s := by apply Slice.ext <;> exact mul_one _

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
