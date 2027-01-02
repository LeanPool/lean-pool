/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepMetric
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Power
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral

/-!
# The casting stage transports separation to neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G C03.Casting

/-- The statement that stage separation and a supply give categorical separation of the neutral
category. -/
class Casting : Prop where
  catSep {P : Type} {ν : P → ℝ} {W : Coh} [W.Strict] [W.C.Linear ℚ] [W.G.Linear ℚ]
    {S : Stage ν} {sh : P → ℝ → W.C.Ob → W.C.Ob} {d : ℕ → ℕ} :
    StageSep d S → Supply S sh → CatSep d W.N

end OAI.NumberTheory.BSD.RADCOM.Sep
