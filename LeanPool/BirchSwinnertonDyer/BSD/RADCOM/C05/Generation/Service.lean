/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Generation.Empty
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Grid generation service -/

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Simultaneous face restrictions. -/
public class WorldGeneration : Prop where
  generate {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Ranked]
      [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
      [C.Linear KB] [C.Compatible KB]
      {P : Padded T C} {k : Kinds} {pool : Set ℕ}
      (hP : P.IsTwo k pool true) (hinf : ∀ b : Bool, {i ∈ pool | k i = b}.Infinite) :
    ∃ Y : PadGrid T C, Y.base = P ∧ (World.mk Y k pool).Good

end OAI.NumberTheory.BSD.RADCOM.C05
