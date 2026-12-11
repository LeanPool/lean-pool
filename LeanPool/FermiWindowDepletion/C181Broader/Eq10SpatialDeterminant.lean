/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ActionComparison
public import LeanPool.C182DirectionalRank.Fredholm.HilbertCompression
import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant

/-! # Eq10 Spatial Determinant -/

@[expose] public section
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace C181Broader

variable {H Y I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- For one actual aperture map, the band-side action is the real logarithm
of the spatial determinant, including z=0. The same nonzero modes are used
on both sides, so eigenvalue ties retain their full multiplicity. -/
theorem eq10_spatial_determinant_action (G : H →L[ℂ] Y)
    (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i)
    {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hn : ∀ i, 0 ≤ ls i) (hfloor : ∀ i, δ ≤ 1 - ls i) (ht : Summable ls)
    [DecidableEq J] (u : HilbertBasis J ℂ Y) :
    Tendsto (fun s : Finset J =>
      -Real.log ((C182Fredholm.compression (eq10SpatialDiscount G z) u s).det.re))
      atTop (𝓝 (∑' i, eq10ModeAction z (ls i))) :=
  PhysicalKernelDeterminant.eq10_spatial_determinant_action G b ls eig hδ hz hz' hn hfloor ht u

end C181Broader
