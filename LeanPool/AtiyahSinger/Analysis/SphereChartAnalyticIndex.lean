/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.OrthogonalPointIndex
public import LeanPool.AtiyahSinger.Analysis.SphereTangentIndexDimension
public import LeanPool.AtiyahSinger.Topology.ExteriorBottComparison

/-!
# The ordinary index of classes extended through a sphere tangent chart

Public module ID: M1005.

The normalized pole chart sends the original positive exterior Bott class to
the actual pole pushforward. The full equivariant point normalization therefore
evaluates every class extended from this chart by its specified Bott integer.
The statement concerns this open-chart image, not the whole sphere K group.

Source: SG III.13, the embedding proof of Theorem 13.2, with the orthogonal
fixed-point normalization in place of Euler-class cancellation.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator


attribute [local instance] continuousSMul_orthogonalSphereTangent
  tangentBundleFullChartedSpace tangentBundle_full_isManifold

private theorem addMonoidHom_eq_coordinate {K : Type*} [AddCommGroup K]
    (index : K →+ ℤ) (coordinate : K ≃+ ℤ) (b : K)
    (hb : coordinate b = 1) (hi : index b = 1) (u : K) :
    index u = coordinate u := by
  have hu : u = coordinate u • b := by
    apply coordinate.injective
    rw [map_zsmul, hb]
    simp
  conv_lhs => rw [hu]
  rw [map_zsmul, hi]
  simp

private theorem sphereTangentChart_bott_forget (r : ℕ) (atInfinity : Bool) :
    letI : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      ChartedSpace.locallyCompactSpace
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
    letI := compactSpace_orthogonalGroup r
    supportTripleKZeroToCompactSupport
      (equivariantSupportTripleKZeroForget (orthogonalSpherePolePushforward r atInfinity 1)) =
      compactSupportKZeroOpenPushforward (orthogonalSphereTangentChart r atInfinity)
        (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity)
        (exteriorBottClass (EuclideanSpace ℂ (Fin r))) := by
  classical
  let : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
  let : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    ChartedSpace.locallyCompactSpace
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
  let := compactSpace_orthogonalGroup r
  change supportTripleKZeroToCompactSupport
    (equivariantSupportTripleKZeroForget
      (equivariantSupportTripleKZeroOpenPushforward (orthogonalSphereTangentChart r atInfinity)
        (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity)
        (orthogonalSphereTangentChart_equivariant r atInfinity)
        ((1 : RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ)) •
          equivariantExteriorBottClass (orthogonalComplexification_unitary r)))) = _
  rw [one_smul, equivariantSupportTripleKZeroOpenPushforward_forget,
    equivariantExteriorBottClass_forget]

private theorem sphereTangentChart_index_bott (r : ℕ) (atInfinity : Bool)
    (μ : Measure (OrthogonalSphere r)) [IsSmoothPositiveMeasure (n := r) μ] :
    letI : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      ChartedSpace.locallyCompactSpace
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
    tangentAnalyticIndex μ
      (compactSupportKZeroOpenPushforward (orthogonalSphereTangentChart r atInfinity)
        (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity)
        (exteriorBottClass (EuclideanSpace ℂ (Fin r)))) = 1 := by
  classical
  let : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
  let : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    ChartedSpace.locallyCompactSpace
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
  let := compactSpace_orthogonalGroup r
  have hunit := representationDimension_orthogonalSphereTangentAnalyticIndex r μ
    (orthogonalSpherePolePushforward r atInfinity 1)
  rw [orthogonalSphereTangentAnalyticIndex_polePushforward,
    (representationDimension_multiplicative _).2,
    sphereTangentChart_bott_forget r atInfinity] at hunit
  exact hunit.symm

-- Keep the original pole quotient, forgetful map and positive exterior Bott coordinates.
-- Human-verified.
-- - Rank at a point and normalization of the analytic pushforward. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- The index on the actual sphere-chart image is the specified positive Bott coordinate. -/
theorem tangentAnalyticIndex_sphereTangentChart (r : ℕ) (atInfinity : Bool)
    (μ : Measure (OrthogonalSphere r)) [IsSmoothPositiveMeasure (n := r) μ]
    (u : CompactSupportKZero (EuclideanSpace ℂ (Fin r))) :
    letI : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      ChartedSpace.locallyCompactSpace
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
    tangentAnalyticIndex μ
        (compactSupportKZeroOpenPushforward (orthogonalSphereTangentChart r atInfinity)
          (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity) u) =
      bottEuclideanClassEquivInt r
        (compactSupportKZeroHomeomorph (PiLp.homeomorph 2 (fun _ : Fin r ↦ ℂ)) u) := by
  classical
  let : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
  let : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    ChartedSpace.locallyCompactSpace
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
  let b := exteriorBottClass (EuclideanSpace ℂ (Fin r))
  let e := PiLp.homeomorph 2 (fun _ : Fin r ↦ ℂ)
  let κ := (compactSupportKZeroHomeomorphEquiv e).trans (bottEuclideanClassEquivInt r)
  let index := (tangentAnalyticIndex μ).comp
    (compactSupportKZeroOpenPushforward (orthogonalSphereTangentChart r atInfinity)
      (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity))
  exact addMonoidHom_eq_coordinate index κ b
    (bottEuclideanClassEquivInt_exteriorBottEuclideanClass r)
    (sphereTangentChart_index_bott r atInfinity μ) u

end AtiyahSinger
