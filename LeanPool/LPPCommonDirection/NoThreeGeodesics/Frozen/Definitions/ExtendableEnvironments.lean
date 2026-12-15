/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ExtendablePrefix

/-!
# Extendable environments

`{ω : σ is extendable}`, Lemma 6.2(b): the domain of `π^{u,σ}`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `{ω : σ is extendable}`, Lemma 6.2(b): the domain of `π^{u,σ}`. -/
def extendableEnvironments {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) : Set WeightEnvironment :=
  {ω | IsExtendablePrefix ω σ}

end LPP.NoThreeGeodesics
