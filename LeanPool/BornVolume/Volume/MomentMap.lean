/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.CPN
public import LeanPool.BornVolume.LinearAlgebra.Projectivization.MomentMap

/-!
# The moment map in the `BornVolume` namespace

Re-exports `Projectivization.momentMap` and its lemmas into the `BornVolume` namespace.
`export` creates aliases, not new constants.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace BornVolume

export Projectivization (momentMap momentMap_sum_eq_one momentRatio_smul momentMap_mk
  momentMap_mk_eq_inner_sq)

/-- `‖v‖² = ∑ᵢ ‖vᵢ‖²` on Euclidean space. An alias for `EuclideanSpace.norm_sq_eq`. -/
lemma euclidean_norm_sq_eq_sum {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq v

end BornVolume
