/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Frame

/-! # Full enlargement -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G

/-- All label permutations allowed as gates. -/
class Full (F : Frame) : Prop where
  realize (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω) :
    ∃ g : A ⟶ᵍ B, ∀ ω, F.eval g ω = f ω

end OAI.NumberTheory.BSD.RADCOM.Enlarge
