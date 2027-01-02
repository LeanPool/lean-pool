/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Canon

/-!
# Finite direct sums of slices: definitions

`Slice.Bundle` says a diagram of slices represents a direct sum. It does not
constrain the middle object; this makes the notion stable under `Same`.

`Slice.bundle` constructs such a direct sum; defaults the middle object to the
canonical stack. Use `bundleWith` to specify the middle stack too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice

variable {C : Sheet} {ι : Type*} [Finite ι]

/-- Slice `t` presents a biproduct of slices `s i`, with compatible biproduct
structures `a` on hosts and `b` on objects. -/
structure Bundle (s : ι → C.Slice) (t : C.Slice) (a b : C.Stack ι) : Prop where
  valid (i) : (s i).Valid
  total : t.Valid
  host : a.total = t.host
  obj : b.total = t.obj
  host_part (i) : a.part i = (s i).host
  obj_part (i) : b.part i = (s i).obj
  inc (i) : (s i).Over t (a.inc i) (b.inc i)
  pr (i) : t.Over (s i) (a.pr i) (b.pr i)

/-- The direct sum of a finite family of slices, using the given stacks for hosts, objects and
middle objects. -/
def bundleWith (s : ι → C.Slice) (a b m : C.Stack ι) : C.Slice :=
  ⟨a.total, m.total, b.total, m.diag a (fun j => (s j).i), m.diag b (fun j => (s j).p)⟩

/-- The direct sum of a family of slices with the canonical stack on the middle objects. -/
def bundle (s : ι → C.Slice) (a b : C.Stack ι) : C.Slice :=
  bundleWith s a b (stack fun i => (s i).mid)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
