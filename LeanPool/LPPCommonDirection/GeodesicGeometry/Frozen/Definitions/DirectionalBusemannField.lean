/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.StrongField
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection

/-!
# Directional Busemann field

The field `B^{ξ,±}(x,y,ω)` of Theorem A.1 of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The field `B^{ξ,±}(x,y,ω)` of Theorem A.1 of arXiv:1908.09040v3.
Here it is realized by evaluating the strong process at the direction's
negative one-sided gradient. The value `false`
means the minus branch and `true` means the plus branch. The index `ι ξ right`
represents that gradient in the tilt set `H`. -/
def directionalBusemannField
    {μ : Measure ℝ}
    (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (ξ : InteriorDirection) (right : Bool) (x y : Lattice) (ω : Environment) : ℝ :=
  if right then Bp (ι ξ right) x y ω else Bm (ι ξ right) x y ω

end LPP.GeodesicGeometry
