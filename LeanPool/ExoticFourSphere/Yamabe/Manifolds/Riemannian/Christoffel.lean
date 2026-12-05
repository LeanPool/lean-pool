/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.SmoothMetric
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Connection

/-!
# Levi-Civita connection and scalar curvature

We define the LC connection using the Koszul formula in the tangentBundle-centered frame
(which comes from coordinates). This lets us specify it from pointwise data
without choosing an auxiliary smooth connection.

Sign: R(u,v) = [∇_u,∇_v] - ∇_[u,v], scalar is
∑ᵢⱼ g(R(eᵢ,eⱼ) eⱼ, eᵢ) in an orthonormal basis.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

section MetricCovariant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Induced connection on metrics. -/
abbrev VectorConnection.gram (A : VectorConnection X V) : VectorConnection X (Gram V) :=
  A.hom (A.hom 0)

end MetricCovariant

namespace Riemannian

open ContinuousLinearMap in
/-- Christoffel symbols, given the metric derivative h in coordinates.
`2g(Γ(u,v),w) = h(u)(v,w) + h(v)(u,w) - h(w)(u,v)`. -/
@[irreducible]
def christoffel (g : Gram E) (h : E →L[ℝ] Gram E) : E →L[ℝ] E →L[ℝ] E :=
  (compL ℝ E (E →L[ℝ] ℝ) E g.inverse) ∘L
    ((2 : ℝ)⁻¹ • (h + h.flip -
      ((flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L h.flip)))

/-- The Levi-Civita connection. -/
@[irreducible]
def leviCivitaWithin (g : Riemannian X) (s : Set X) : VectorConnection X E :=
  fun x => christoffel (g x) ((tangentBundle X).gram.covariantDerivativeWithin 0 g s x)

/-- Abbreviation for `g.leviCivitaWithin univ`. -/
abbrev leviCivita (g : Riemannian X) := g.leviCivitaWithin univ

variable [FiniteDimensional ℝ E]

/-- Riemann curvature tensor. -/
@[irreducible]
def curvatureWithin (g : Riemannian X) (s : Set X) (x : X) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  let R : Alternating E (E →L[ℝ] E) 2 := (tangentBundle X).curvatureWithin (g.leviCivitaWithin
    s) s x
  Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L R.curryLeft

/-- Abbreviation for `g.curvatureWithin univ`. -/
abbrev curvature (g : Riemannian X) := g.curvatureWithin univ

/-- Ricci curvature (our argument order: `Ric(u,v) = ∑ᵢ g(R(u,eᵢ)eᵢ,v)`). -/
@[irreducible]
def ricciWithin (g : Riemannian X) (s : Set X) (x : X) : Gram E :=
  g x ∘L (g x).trace ∘L g.curvatureWithin s x

/-- Abbreviation for `g.ricciWithin univ`. -/
abbrev ricci (g : Riemannian X) := g.ricciWithin univ

/-- The scalar within is `(g x).trace (g.ricciWithin s x)`. -/
@[irreducible]
def scalarWithin (g : Riemannian X) (s : Set X) (x : X) : ℝ :=
  (g x).trace (g.ricciWithin s x)

/-- Abbreviation for `g.scalarWithin univ`. -/
abbrev scalar (g : Riemannian X) := g.scalarWithin univ

end Riemannian
end Yamabe.Manifolds

end

end

end ExoticFourSphere
