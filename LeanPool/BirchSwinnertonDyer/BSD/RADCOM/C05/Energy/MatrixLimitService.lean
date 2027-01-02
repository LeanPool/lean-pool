/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.EILimitDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl

/-! # Matrix limit service interface -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Energy

/-- The service statement that every EI net over a rank cone along a free ultrafilter has a relaxed
limit degree. -/
class MatrixLimitService : Prop where
  vRelax {ι : Type*} {u : Ultrafilter ι} [FreeUl u]
      {B : Blocks} {v : Dims B}
      {L : ι → Type 1} [∀ i, RankLat (L i)]
      {M : Type 1} [RankLat M] (C : RankCone u L M)
      {d : ∀ i, Deg (L i) (Form v)} {e E} :
    EINet u d e E → ∃ D, VRelax u C.Rep d D

end OAI.NumberTheory.BSD.RADCOM.Deg
