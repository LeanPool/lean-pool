/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.StackFlag

/-!
# Sector masks and grading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

open scoped Classical in
/-- Direct sum over a subset. -/
def mask (A : Set ι) : C.Cut :=
  s.box fun i => if i ∈ A then (s.part i).full else ⊥

variable [LinearOrder ι]

open scoped Classical in
/-- Graded pieces on summands. -/
def gradeCut (U : C.Cut) (i : ι) : C.Cut :=
  (s.pr i).map (U ⊓ s.mask (Set.Iic i))

open scoped Classical in
/-- The cut obtained by grading `U` and boxing the pieces again. -/
def gradedCut (U : C.Cut) : C.Cut := s.box (s.gradeCut U)

variable [C.Length] [C.Complete]

open scoped Classical in
/-- Grade a flag; one result per summand. -/
def gradeFlag (x : s.total.Flag) (i : ι) : (s.part i).Flag :=
  (s.part i).ofCuts fun t => s.gradeCut (x.atCut t) i

open scoped Classical in
/-- Graded flags recombined on the original object. -/
def gradedFlag (x : s.total.Flag) : s.total.Flag := s.boxFlag (s.gradeFlag x)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
