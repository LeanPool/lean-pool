/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Thermal.Purity.Collision

/-! # The thermal packing theorem -/

public section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

universe u

/-- Thermal packing rigorously, as used by the edge argument. -/
instance packing : Packing.{u} where
  collision D h := (D.frame h).some.collision

end OAI.NumberTheory.ShaFiniteness.Thermal
