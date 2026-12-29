/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.FlagCone

/-!
Bounded representative for a flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, OAI.NumberTheory.ShaFiniteness.FTh (L i)]
variable {M : Type*} [RankLat M] [OAI.NumberTheory.ShaFiniteness.FTh M]

namespace RankCone

/-- Uniformly bounded representative of a flag. -/
structure BRep (c : RankCone l L M r) (xs : ∀ i, F (L i)) (x : F M) : Prop where
  uniform : Uniform l xs
  limF : c.limF xs = x

end RankCone

end OAI.NumberTheory.BSD.RADCOM
