/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Index.BundleEquivalence
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.CliffordIndexDef

/-! What it means for a model to have a given index. -/

namespace ExoticFourSphere

open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Index.SymbolModel

open Monopole Manifolds RoundSphere

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {P : Manifolds.Bundle X SO4}

/-- Vector bundle with local frames realizing a clutch. -/
structure ClutchedBundle (sp : RoundGeometry P) (f : Sp1 → E ≃L[ℝ] E) where
  /-- Bundle of `ClutchedBundle`, of type `VectorBundle X E`. -/
  bundle : VectorBundle X E
  /-- North frame of `ClutchedBundle`, of type `X → E ≃L[ℝ] E`. -/
  northFrame : X → E ≃L[ℝ] E
  /-- South frame of `ClutchedBundle`, of type `X → E ≃L[ℝ] E`. -/
  southFrame : X → E ≃L[ℝ] E
  smooth_north : bundle.SmoothFrameOn ⊤ northFrame sp.positiveChart.region
  smooth_south : bundle.SmoothFrameOn ⊤ southFrame sp.negativeChart.region
  clutch : ∀ x ∈ sp.positiveChart.region ∩ sp.negativeChart.region, ∀ v, northFrame x v
    = southFrame x (f (sp.eqQuat x) v)

/-- Covector written in the orthonormal frame set by spinor `t`. -/
def coeff (sp : RoundGeometry P) (t : Spin4) (x : X) (ξ : Rn 4 →L[ℝ] ℝ) : Rn 4 :=
  (SO4.gl (Spin4.rot t)).symm <|
    (Gram.std (Rn 4)).inverse (ξ.comp (sp.solderForm x).inverse)

/-- Realization of a model over a spherical manifold. -/
structure Realization (m : SymbolModel E F) (sp : RoundGeometry P) where
  /-- P of `Realization`, of type `ClutchedBundle sp m.sourceAction`. -/
  p : ClutchedBundle sp m.sourceAction
  /-- Q of `Realization`, of type `ClutchedBundle sp m.targetAction`. -/
  q : ClutchedBundle sp m.targetAction
  /-- The `σ` component of `Realization`, with type `X → (Rn 4 →L[ℝ] ℝ) → E → F`. -/
  σ : X → (Rn 4 →L[ℝ] ℝ) → E → F
  ell : EllipticSymbol p.bundle q.bundle σ
  pos : ∀ x ∈ sp.positiveChart.region, ∀ ξ v, σ x ξ (p.northFrame x v) =
    q.northFrame x (m.symbol (coeff sp (sp.positiveFrame x) x ξ) v)
  neg : ∀ x ∈ sp.negativeChart.region, ∀ ξ v, σ x ξ (p.southFrame x v) =
    q.southFrame x (m.symbol (coeff sp (sp.negativeFrame x) x ξ) v)

/-- The model can be realized, with index `z`, on `sp`. -/
def HasIndex (m : SymbolModel E F) (sp : RoundGeometry P) (z : ℤ) : Prop :=
  ∃ r : Realization m sp, symbolIndex r.p.bundle r.q.bundle r.σ = z

end Yamabe.Index.SymbolModel

end

end ExoticFourSphere
