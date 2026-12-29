/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.EngineThm
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.MaxRank
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Triple
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.PNT
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.EngineProof

/-!
# Provider of slot theory
-/

namespace OAI.NumberTheory.BSD.RADCOM

public instance provideSlotTheory : SlotTheory where
  maxEval h := Sheet.Table.MaxRank.maxEval h logDensity_pWeight
  upgrade := C04.Overlap.upgrade
  pairOverlap := C04.Overlap.pairOverlap
  threeCollision := C04.Overlap.threeCollision

end OAI.NumberTheory.BSD.RADCOM
