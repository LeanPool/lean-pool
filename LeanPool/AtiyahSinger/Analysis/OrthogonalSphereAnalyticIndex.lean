/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantAnalyticIndex
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction
public import LeanPool.AtiyahSinger.Geometry.OrthogonalSmoothAction

/-!
# The orthogonal-sphere analytic index
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

section OrthogonalIndex

open scoped Matrix.Norms.L2Operator

/-- The equivariant index for the orthogonal action on the sphere cotangent bundle. -/
def orthogonalSphereAnalyticIndex (r : ℕ) :
    EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) →+
      RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ) := by
  letI := orthogonalGroupChartedSpace r
  letI := lieGroup_orthogonalGroup r
  letI := compactSpace_orthogonalGroup r
  letI : MeasurableSpace (Matrix.orthogonalGroup (Fin r) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin r) ℝ)
  letI : BorelSpace (Matrix.orthogonalGroup (Fin r) ℝ) := ⟨rfl⟩
  letI : MeasurableSpace (OrthogonalSphere r) := borel (OrthogonalSphere r)
  letI : BorelSpace (OrthogonalSphere r) := ⟨rfl⟩
  -- The base transformations agree before their inverse differentials are taken.
  have hLift : smoothCotangentMulAction (n := r)
      (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
      𝓘(ℝ, OrthogonalGroupModel r) = orthogonalSphereCotangentMulAction r := by
    apply MulAction.ext
    funext A z
    have he : Diffeomorph.smul (M := OrthogonalSphere r)
        𝓘(ℝ, OrthogonalGroupModel r) (𝓡 r) ∞ A = orthogonalSphereDiffeomorph r A := by
      apply Diffeomorph.ext
      intro x
      rfl
    exact congrArg (fun e ↦ cotangentDiffeomorphMap e z) he
  -- Transport only the dependent action parameter, never the original quotient presentation.
  have transport
      (a b : MulAction (Matrix.orthogonalGroup (Fin r) ℝ)
        (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)))
      (ha : letI := a
        letI := a.toSMul
        ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
          (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)))
      (hb : letI := b
        letI := b.toSMul
        ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
          (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)))
      (hab : a = b) :
      (letI := a
       letI := a.toSMul
       letI := ha
       EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
           (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) →+
         RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ)) →
      (letI := b
       letI := b.toSMul
       letI := hb
       EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
           (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) →+
         RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ)) := by
    cases hab
    exact id
  letI := smoothCotangentMulAction (n := r)
    (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
    𝓘(ℝ, OrthogonalGroupModel r)
  letI := contMDiffSMul_smoothCotangent (n := r)
    (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
    𝓘(ℝ, OrthogonalGroupModel r)
  letI : ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
      (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
      (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞
  exact transport
    (smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r))
    (orthogonalSphereCotangentMulAction r)
    (ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
      (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞)
    (continuousSMul_orthogonalSphereCotangent r) hLift
    (equivariantAnalyticIndexMap (VG := OrthogonalGroupModel r)
      (G := Matrix.orthogonalGroup (Fin r) ℝ) (n := r) (M := OrthogonalSphere r))

end OrthogonalIndex

end AtiyahSinger
