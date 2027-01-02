/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Rankin.Service
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Modularity
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Rankin.Atlas
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Atlas

/-! # Instance of the Rankin service -/

namespace OAI.NumberTheory.BSD.RADCOM.ST

public theorem provideRankinService (modularity : OAI.NumberTheory.RankCircuits.XL.Modularity) :
    RankinService where
  bound E := by
    obtain ⟨A,h,he⟩ := OAI.NumberTheory.BSD.RADCOM.C09.exists_atlas modularity E
    exact Rankin.rankinBound_of_atlas A h _ he

end OAI.NumberTheory.BSD.RADCOM.ST
