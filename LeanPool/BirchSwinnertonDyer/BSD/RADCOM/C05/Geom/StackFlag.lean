/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.SheetFlag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Stack flags and charge widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

open scoped Classical in
/-- Diagonal sign given by bits (1 = negate). -/
def diagSign (a : ι → ZMod 2) : C.Arr :=
  s.diag s fun i => if a i = 0 then (s.part i).id else -(s.part i).id

open scoped Classical in
/-- Diagonal projector onto a subset of summands. -/
def diagInd (U : Set ι) : C.Arr :=
  s.diag s fun i => if i ∈ U then (s.part i).id else (s.part i).zero (s.part i)

variable [C.Length] [C.Complete]

open scoped Classical in
/-- Direct sum of flags. -/
def boxFlag (x : ∀ i, (s.part i).Flag) : s.total.Flag :=
  s.total.ofCuts fun t => s.box fun i => (x i).atCut t

open scoped Classical in
/-- Split charge given by real labels of summands. -/
def chargeFlag (c : ι → ℝ) : s.total.Flag :=
  s.boxFlag fun i => anchor (c i)

open scoped Classical in
/-- Width against the charge (unnormalized). -/
def width (x : s.total.Flag) (c : ι → ℝ) : ℝ :=
  -pair x (s.chargeFlag c) - pair x (s.chargeFlag (-c))

open scoped Classical in
/-- Sign displacement (unnormalized). -/
def dispSign (x : s.total.Flag) (a : ι → ZMod 2) : ℝ :=
  dist x ((s.diagSign a).pushFlag s.total x)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
