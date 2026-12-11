/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedCocyclePath

/-!
# Selected geodesic

The selected ray `γ^{x,ξ±}` defined by (2.12) in Section 2.3 of arXiv:1908.09040v3, whose
geometry is stated in Theorem A.4.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The selected ray `γ^{x,ξ±}` defined by (2.12) in Section 2.3 of arXiv:1908.09040v3,
whose geometry is stated in Theorem A.4.
At a tie it takes a north step for the minus sign and an east step for the
plus sign. Its parameter counts steps from the root. -/
noncomputable def selectedGeodesic
    {μ : Measure ℝ}
    (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (ω : Environment) (ξ : InteriorDirection) (right : Bool) (x : Lattice) :
    ℕ → Lattice :=
  signedCocyclePath (fun a b => directionalBusemannField Bm Bp ι ξ right a b ω) right x

end LPP.GeodesicGeometry
