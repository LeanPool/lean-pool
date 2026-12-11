/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ActionComparison
public import LeanPool.C182DirectionalRank.Fredholm.HilbertCompression
import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq10 Spatial Determinant -/

@[expose] public section
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace C181Broader

variable {H Y I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The physical aperture compression, on aperture space rather than band space. -/
def eq10SpatialDiscount (G : H →L[ℂ] Y) (z : ℝ) : Y →L[ℂ] Y :=
  ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • (G ∘L G.adjoint)

/-- The left Gram of the actual aperture map is the spatial restriction of the
orthogonal Fourier-band projection, with adjoint aperture extension. -/
theorem eq10SpatialDiscount_eq_compression {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (P : Submodule ℂ E) [CompleteSpace P]
    (R : E →L[ℂ] Y) (z : ℝ) :
    eq10SpatialDiscount (R ∘L P.subtypeL) z =
      ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • (R ∘L P.starProjection ∘L R.adjoint) := by
  simp only [eq10SpatialDiscount, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.starProjection, ContinuousLinearMap.comp_assoc]

private theorem eq10_aperture_energy (G : H →L[ℂ] Y) (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i) (i : I) :
    ‖G (b i)‖ ^ 2 = ls i := by
  have h := G.apply_norm_sq_eq_inner_adjoint_right (b i)
  change _ = (inner ℂ (b i) ((G.adjoint ∘L G) (b i))).re at h
  rw [eig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
  simpa using h

-- Use the default heartbeat budget.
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
