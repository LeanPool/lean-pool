/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Padded

/-!
# Empty-face system of a padded grid
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

variable {T : Tower} {C : Sheet} (Y : PadGrid T C)

/-- Tensor wall data on the empty face. -/
def empty : TensorWalls C where
  wall s := (Y.grid s).wall ∅
  mul s t := Y.mul s t ∅ ∅

/-- Padded data on the empty face (including marker). -/
def base : Padded T C where
  toTensorWalls := Y.empty
  mark s := (Y.grid s).mark ∅

theorem wall_empty (s) : Y.empty.wall s = (Y.grid s).wall ∅ := rfl

theorem mul_empty (s t) : Y.empty.mul s t = Y.mul s t ∅ ∅ := rfl

@[simp] theorem toTensorWalls_base : Y.base.toTensorWalls = Y.empty := rfl

theorem mark_base (s) : Y.base.mark s = (Y.grid s).mark ∅ := rfl

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
