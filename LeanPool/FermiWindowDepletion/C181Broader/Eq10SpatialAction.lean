/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.Fredholm.HilbertCompression
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Aperture discounts and finite-section limits -/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

namespace C181Broader

/-- The fixed-body discounted action contribution at aperture concentration `ell`. -/
def eq10ModeAction (z ell : ℝ) : ℝ :=
  -Real.log (z + (1 - z) * (1 - ell))

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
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

/-- The aperture discount is unchanged by an isometric change of domain. -/
theorem eq10SpatialDiscount_comp_isometry {X E Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (G : E →L[ℂ] Y) (e : X ≃ₗᵢ[ℂ] E) (z : ℝ) :
    eq10SpatialDiscount (G.comp e.toLinearIsometry.toContinuousLinearMap) z = eq10SpatialDiscount
      G z := by
  have h : (G ∘L (e : X →L[ℂ] E)) ∘L (G ∘L (e : X →L[ℂ] E)).adjoint = G ∘L G.adjoint := by
    rw [adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
    apply ContinuousLinearMap.ext
    intro y
    change G (e (e.symm (G.adjoint y))) = G (G.adjoint y)
    rw [e.apply_symm_apply]
  exact congrArg (fun Q : Y →L[ℂ] Y => ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • Q) h

/-- The finite-section limit for a particular basis of the physical aperture. -/
abbrev eq10SpatialActionLimit (G : H →L[ℂ] Y) (z a : ℝ) {I : Type*} [DecidableEq I]
    (u : HilbertBasis I ℂ Y) : Prop :=
  Tendsto (fun s : Finset I =>
    -Real.log ((C182Fredholm.compression (eq10SpatialDiscount G z) u s).det.re)) atTop (𝓝 a)

/-- The basis-independent aperture determinant limit, with an implicit basis index type. -/
abbrev IsEq10SpatialAction {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : E →L[ℂ] Y) (z a : ℝ) : Prop :=
  ∀ {J : Type} [DecidableEq J] (b : HilbertBasis J ℂ Y), eq10SpatialActionLimit G z a b

/-- The same aperture determinant limit, with an explicit basis index type. -/
abbrev IsPhysicalWindowAction {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (z J : ℝ) : Prop :=
  ∀ (K : Type) [DecidableEq K] (u : HilbertBasis K ℂ Y), eq10SpatialActionLimit G z J u

namespace PhysicalKernelDeterminant

export C181Broader (eq10ModeAction eq10SpatialDiscount eq10SpatialDiscount_eq_compression)

end PhysicalKernelDeterminant
end C181Broader
