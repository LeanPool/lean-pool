/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SphereCotangentCoordinates

/-!
# Round musical transport in the actual pole coordinates

Public module ID: M1436.

The conformal pullback formula is upgraded to equality of full native
covectors. This is the metric comparison required before the common-open
analytic excision argument of ASI I Proposition (4.4), pp.504--505.
The real Riesz convention and original normalized chart are retained.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator

private theorem flat_eq_comp_of_conformal {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (p : V →L[ℝ] W) (q : W →L[ℝ] V) (g : W → W →L[ℝ] ℝ) (scale : ℝ)
    (hcancel : ∀ w, p (q w) = w) (hmetric : ∀ v w, g (p v) (p w) = scale * inner ℝ v w)
    (v : V) : g (p v) = scale • (innerSL ℝ v).comp q := by
  apply ContinuousLinearMap.ext
  intro w
  exact (congrArg (g (p v)) (hcancel w)).symm.trans (hmetric v (q w))

private theorem inverse_derivative_comp_apply {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    (e : OpenPartialHomeomorph X V) (he : e.MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V))
    {u : V} (hu : u ∈ e.target) (w : TangentSpace 𝓘(ℝ, V) (e.symm u)) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm u (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (e.symm u) w) = w := by
  have h := congrArg (fun L ↦ L w) (he.symm_comp_deriv (e.map_target hu))
  rw [e.right_inv hu] at h
  exact h

private theorem orthogonalSphereNormalizedChart_mdifferentiable (r : ℕ) (atInfinity : Bool) :
    (orthogonalSphereNormalizedChart r atInfinity).MDifferentiable (𝓡 r) (𝓡 r) := by
  have hs := orthogonalSphereNormalizedChart_smooth r atInfinity
  exact ⟨hs.1.mdifferentiableOn (by simp), (hs.2.mdifferentiable (by simp)).mdifferentiableOn⟩

/-- Round musical transport in the prescribed pole chart is the inverse-dual lift
of the Euclidean covector, multiplied by the positive conformal factor. -/
theorem orthogonalSphereNormalizedChart_roundFlat (r : ℕ) (atInfinity : Bool)
    (u v : EuclideanSpace ℝ (Fin r)) :
    (orthogonalSphereRoundMetric r).inner
        ((orthogonalSphereNormalizedChart r atInfinity).symm u)
        (mfderiv (𝓡 r) (𝓡 r) (orthogonalSphereNormalizedChart r atInfinity).symm u v) =
      (4 / (1 + ‖u‖ ^ 2) ^ 2) •
        ((innerSL ℝ v).comp (mfderiv (𝓡 r) (𝓡 r)
          (orthogonalSphereNormalizedChart r atInfinity)
          ((orthogonalSphereNormalizedChart r atInfinity).symm u))) := by
  let e := orthogonalSphereNormalizedChart r atInfinity
  have ht : u ∈ e.target :=
    (orthogonalSphereNormalizedChart_properties r atInfinity).2.1.symm ▸ Set.mem_univ u
  let inverse : EuclideanSpace ℝ (Fin r) →L[ℝ] TangentSpace (𝓡 r) (e.symm u) :=
    mfderiv (𝓡 r) (𝓡 r) e.symm u
  let forward : TangentSpace (𝓡 r) (e.symm u) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    mfderiv (𝓡 r) (𝓡 r) e (e.symm u)
  let metric := (orthogonalSphereRoundMetric r).inner (e.symm u)
  have hmetric (v w : EuclideanSpace ℝ (Fin r)) :
      metric (inverse v) (inverse w) = 4 / (1 + ‖u‖ ^ 2) ^ 2 * inner ℝ v w :=
    orthogonalSphereNormalizedChart_roundMetric r atInfinity u v w
  exact flat_eq_comp_of_conformal (V := EuclideanSpace ℝ (Fin r))
    (W := TangentSpace (𝓡 r) (e.symm u)) inverse forward metric
    (4 / (1 + ‖u‖ ^ 2) ^ 2)
    (inverse_derivative_comp_apply e
      (orthogonalSphereNormalizedChart_mdifferentiable r atInfinity) ht) hmetric v

end AtiyahSinger
