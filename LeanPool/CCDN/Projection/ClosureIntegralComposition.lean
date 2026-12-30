/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

/- Modified for Lean Pool: module paths, toolchain compatibility, and quality repairs.
Upstream: jasondavies/ccdn-dimension-growth @ bb025e7207f3a35a21b898629f5678b72aa7e44f. -/

public import LeanPool.CCDN.Projection.ProjectiveClosureProjection
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Closure-preserving integral affine projections compose. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private lemma aeval_closureProjectionCoordinates_rename {K : Type*} [Field K] {m n : ℕ}
    (a : Fin m → MvPolynomial (Fin n) K) (f : MvPolynomial (Fin m) K) :
    aeval (closureProjectionCoordinates a) (rename Fin.succ f) =
      rename Fin.succ (aeval a f) := by
  have h : (aeval (R := K) (closureProjectionCoordinates a)).comp (rename Fin.succ) =
      (rename Fin.succ).comp (aeval a) := by
    ext i
    simp [closureProjectionCoordinates]
  exact AlgHom.congr_fun h f

private lemma closureProjectionCoordinates_comp {K : Type*} [Field K] {l m n : ℕ}
    (a : Fin l → MvPolynomial (Fin m) K)
    (b : Fin m → MvPolynomial (Fin n) K) (i : Fin (l + 1)) :
    aeval (closureProjectionCoordinates b) (closureProjectionCoordinates a i) =
      closureProjectionCoordinates (fun j => aeval b (a j)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [closureProjectionCoordinates]
  · exact aeval_closureProjectionCoordinates_rename b (a j)

/-- Integrality of projective closure projections is stable under composition: if the closure
projection of `I` by homogeneous linear forms `b` is integral, and the closure projection of the
kernel of `b` by `a` is integral, then the closure projection of `I` by the composite forms
`aeval b (a j)` is integral. -/
theorem closure_projection_integral_comp
    {K : Type*} [Field K] {l m n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (b : Fin m → MvPolynomial (Fin n) K) (hb : ∀ i, (b i).IsHomogeneous 1)
    (a : Fin l → MvPolynomial (Fin m) K)
    (hbintegral : (projectionCoordinateMap (projectiveClosureIdeal I)
      (closureProjectionCoordinates b)).IsIntegral)
    (haintegral : (projectionCoordinateMap
      (projectiveClosureIdeal (RingHom.ker (projectionCoordinateMap I b).toRingHom))
      (closureProjectionCoordinates a)).IsIntegral) :
    (projectionCoordinateMap (projectiveClosureIdeal I)
      (closureProjectionCoordinates (fun j => aeval b (a j)))).IsIntegral := by
  rw [projectiveClosureIdeal_projection_kernel I b hb] at haintegral
  let ψ := projectionCoordinateMap (projectiveClosureIdeal I) (closureProjectionCoordinates b)
  let J : Ideal (MvPolynomial (Fin (m + 1)) K) :=
    (↑ψ : MvPolynomial (Fin (m + 1)) K →+*
      (MvPolynomial (Fin (n + 1)) K ⧸ projectiveClosureIdeal I)).ker
  let φ : (MvPolynomial (Fin (m + 1)) K ⧸ J) →ₐ[K]
      (MvPolynomial (Fin (n + 1)) K ⧸ projectiveClosureIdeal I) := Ideal.kerLiftAlg ψ
  have hφ : φ.IsIntegral := hbintegral.kerLift
  let χ := projectionCoordinateMap J (closureProjectionCoordinates a)
  have hcomp := RingHom.IsIntegral.trans χ.toRingHom φ.toRingHom haintegral hφ
  have heq : φ.comp χ = projectionCoordinateMap (projectiveClosureIdeal I)
      (closureProjectionCoordinates (fun j => aeval b (a j))) := by
    ext i
    change φ (χ (X i)) = _
    change φ ((Ideal.Quotient.mk J)
      (aeval (closureProjectionCoordinates a) (X i))) = _
    rw [Ideal.kerLiftAlg_mk]
    simp only [ψ, projectionCoordinateMap, AlgHom.comp_apply, aeval_X,
      Ideal.Quotient.mkₐ_eq_mk]
    change (Ideal.Quotient.mk (projectiveClosureIdeal I))
        (aeval (closureProjectionCoordinates b) (closureProjectionCoordinates a i)) =
      (Ideal.Quotient.mk (projectiveClosureIdeal I))
        (closureProjectionCoordinates (fun j => aeval b (a j)) i)
    exact congrArg (Ideal.Quotient.mk (projectiveClosureIdeal I))
      (closureProjectionCoordinates_comp a b i)
  change (φ.comp χ).IsIntegral at hcomp
  rwa [heq] at hcomp

end
end CCDN
