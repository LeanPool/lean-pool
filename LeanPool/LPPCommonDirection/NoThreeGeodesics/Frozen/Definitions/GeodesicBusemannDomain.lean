/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SemiInfiniteGeodesics

/-!
# Geodesic Busemann domain

The domain of rays for `A_π` in `eq:Api`: semi-infinite geodesics whose two coordinates tend to
infinity.
-/

@[expose] public section

open LPPDifferentiability Filter

namespace LPP.NoThreeGeodesics

/-- The domain of rays for `A_π` in `eq:Api`: semi-infinite geodesics
whose two coordinates tend to infinity. Existence of the limit is proved separately. -/
def geodesicBusemannDomain (ω : WeightEnvironment) : Set (ℕ → Lattice) :=
  {π | π ∈ 𝒢[ω,π 0] ∧
    Tendsto (fun n : ℕ => (π n).1) atTop atTop ∧
    Tendsto (fun n : ℕ => (π n).2) atTop atTop}

end LPP.NoThreeGeodesics
