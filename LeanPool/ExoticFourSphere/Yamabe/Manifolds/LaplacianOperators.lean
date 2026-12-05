/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Christoffel
public import Mathlib.LinearAlgebra.Trace

/-!
# Laplacian and divergence: definitions

These operators on vector bundles use:

* `covariantDerivativeWithin`, given a connection on the vector bundle;
* the Levi-Civita connection of a Riemannian metric;
* metric trace and musical isomorphisms.

`laplacian` has the sign convention of the *nonpositive* Laplacian.
`covariantDivergence` (one-forms to sections) similarly has sign such that
it is the *negative* formal adjoint of covariant differentiation (in
the metric-compatible case).
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X E V : Type*}
  [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : VectorBundle X V) (g : Riemannian X) (A : VectorConnection X V)

namespace Bundle

/-- Covariant derivative of a vector-bundle-valued one-form. -/
protected def derivativeOneFormWithin (α : X → E →L[ℝ] V) (s : Set X) : X → E →L[ℝ] E →L[ℝ] V :=
  ((tangentBundle X).hom P).covariantDerivativeWithin (VectorConnection.hom (g.leviCivitaWithin
    s) A) α s

/-- Covariant Hessian of a section. `H i j = ∇ᵢ ∇ⱼ`. -/
protected def hessianWithin (v : X → V) (s : Set X) : X → E →L[ℝ] E →L[ℝ] V :=
  P.derivativeOneFormWithin g A (P.covariantDerivativeWithin A v s) s

/-- Covariant divergence of a vector-bundle-valued one-form. -/
protected def covariantDivergenceWithin (α : X → E →L[ℝ] V) (s : Set X) (x : X) : V :=
  Gram.trace (g x) (P.derivativeOneFormWithin g A α s x)

/-- Connection Laplacian of a section. -/
protected def laplacianWithin (v : X → V) (s : Set X) : X → V :=
  P.covariantDivergenceWithin g A (P.covariantDerivativeWithin A v s) s

/-- Abbreviation for `P.derivativeOneFormWithin g A α Set.univ`. -/
protected abbrev derivativeOneForm (α : X → E →L[ℝ] V) := P.derivativeOneFormWithin g A α Set.univ
/-- Abbreviation for `P.hessianWithin g A v Set.univ`. -/
protected abbrev hessian (v : X → V) := P.hessianWithin g A v Set.univ
/-- Abbreviation for `P.covariantDivergenceWithin g A α`. -/
protected abbrev covariantDivergence (α : X → E →L[ℝ] V) := P.covariantDivergenceWithin g A α
  Set.univ
/-- Abbreviation for `P.laplacianWithin g A v Set.univ`. -/
protected abbrev laplacian (v : X → V) := P.laplacianWithin g A v Set.univ

end Bundle

/-- Divergence of a vector field. -/
def divergenceWithin (Y : X → E) (s : Set X) (x : X) : ℝ :=
  LinearMap.trace ℝ E ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) Y s
    x).toLinearMap

/-- Gradient vector field of a scalar. -/
def gradientWithin (f : X → ℝ) (s : Set X) (x : X) : E :=
  (g x).inverse (diffWithin f s x)

/-- Hessian of a scalar. -/
abbrev hessianWithin (f : X → ℝ) := Bundle.hessianWithin 1 g 0 f

/-- Divergence of a scalar one-form. -/
abbrev covariantDivergenceWithin (α : X → E →L[ℝ] ℝ) := Bundle.covariantDivergenceWithin 1 g 0 α

/-- Laplacian of a scalar. -/
abbrev laplacianWithin (f : X → ℝ) := Bundle.laplacianWithin 1 g 0 f

/-- Abbreviation for `divergenceWithin g Y Set.univ`. -/
abbrev divergence (Y : X → E) := divergenceWithin g Y Set.univ
/-- Abbreviation for `gradientWithin g f Set.univ`. -/
abbrev gradient (f : X → ℝ) := gradientWithin g f Set.univ
/-- Abbreviation for `hessianWithin g f Set.univ`. -/
abbrev hessian (f : X → ℝ) := hessianWithin g f Set.univ
/-- Abbreviation for `covariantDivergenceWithin g α Set.univ`. -/
abbrev covariantDivergence (α : X → E →L[ℝ] ℝ) := covariantDivergenceWithin g α Set.univ
/-- Abbreviation for `laplacianWithin g f Set.univ`. -/
abbrev laplacian (f : X → ℝ) := laplacianWithin g f Set.univ

end Yamabe.Manifolds

end

end

end ExoticFourSphere
