/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Exact
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.VenueTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Saturation.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Saturation upgrades
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Task interface upgrading saturation to tails, epimorphism lifting and exact commutation. -/
class UpgradeTask : Prop where
  upgrade (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [C.FullScale] [C.Sat] (char : ℚ →+* (1 : C.Ob).End) :
    Tail C ∧ EpiLift C ∧ ExactComm C

end OAI.NumberTheory.BSD.RADCOM.Split
