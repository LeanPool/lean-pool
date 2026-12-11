/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.GeodesicSegments
public import LeanPool.LPPCommonDirection.Busemann.Geometry.LocallyRightmostGeodesic

/-! Maximizing segments underlying locally rightmost geodesics. -/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- A locally rightmost geodesic has maximizing segments, using the same
finite displacement and path that witness its rightmost segment property. -/
theorem IsLocallyRightmostGeodesic.hasMaximizingSegments
    {ω : Environment} {u : Lattice} {γ : ℕ → Lattice}
    (hγ : IsLocallyRightmostGeodesic ω u γ) :
    hasMaximizingSegments ω γ := by
  intro m N hN
  rcases hγ.2.2 m N hN with ⟨d, p, hlength, hvertices, hweight, _hrightmost⟩
  exact ⟨d, p, hlength, hvertices, hweight⟩

end LPP.Busemann
