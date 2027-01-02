/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.ResTest
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Spec

/-!
# Balanced scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {k : Kinds}

/-- A valid rational score test normalized to vanish when all faces are full. -/
structure ScoreTest.Balanced (S : ScoreTest) (s : Shape k) : Prop where
  valid : S.test.Valid s.Node
  width : s.Valid false S.A
  nonneg : 0 ≤ S.scale
  zero {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets]
      [C.Ab] [C.Linear KB] {W : Grid T C} :
    W.IsGrid s false 1 →
    (∀ ⦃F⦄, s.IsFace F → W.Full s false 1 F) →
    S.eval W 1 = 0

end OAI.NumberTheory.BSD.RADCOM.C05
