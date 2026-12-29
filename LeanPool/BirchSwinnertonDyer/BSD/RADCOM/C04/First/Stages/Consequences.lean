/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Seed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Stages
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.CanvasProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.DigitProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.DrawingProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.SlotProof

/-! # Consequences of `CanvasStage`, `DigitStage`, `DrawingStage`, `SlotStage` -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

instance seed_thm :
    SeedThm where
  valid T _ :=
    have := SlotStage.slots T
    have := DrawingStage.drawing T
    { CanvasStage.canvas T, SlotStage.localData T, DigitStage.digit T with
      toSlots := inferInstance
      toAct := inferInstance }
  price T _ _ hc hf :=
    have := SlotStage.slots T
    have := DrawingStage.drawing T
    CanvasStage.price T hc hf

end OAI.NumberTheory.BSD.RADCOM.First
