/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.FiniteRepresentationCoefficients
public import LeanPool.AtiyahSinger.Geometry.SphereFormCoefficients

/-!
# Finite representation of the round sphere Hodge cokernel

The actual smooth range is invariant under the round orthogonal action.
Odd harmonic forms give continuous finite coordinates for the quotient.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped DirectSum Manifold ContDiff

attribute [local instance] orthogonalSphereOddFormsAddCommGroup
  orthogonalSphereEvenFormsAddCommGroup

private theorem roundSphereHodgeLaplacian_equivariant (r : ℕ)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) :
    (totalFormHodgeLaplacian (orthogonalSphereRoundMetric r)).comp
        (orthogonalSphereTotalFormAction r A) =
      (orthogonalSphereTotalFormAction r A).comp
        (totalFormHodgeLaplacian (orthogonalSphereRoundMetric r)) := by
  let g := orthogonalSphereRoundMetric r
  let F := SmoothDifferentialForm (n := r) (OrthogonalSphere r)
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro u
  simp only [LinearMap.comp_apply, orthogonalSphereTotalFormAction, DirectSum.lmap_lof,
    totalFormHodgeLaplacian, DirectSum.toModule_lof]
  exact congrArg (DirectSum.lof ℂ ℕ F p)
    (LinearMap.congr_fun (smoothFormHodgeLaplacian_pullback g g
      (orthogonalSphereDiffeomorph r A⁻¹)
      (orthogonalSphereRoundMetric_invariant r A⁻¹) p) u)

/-- Finite coordinates intertwine the orthogonal action on the original cokernel. -/
theorem exists_orthogonalSphereHodgeCokernelRepresentation (r : ℕ) :
    ∃ τ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ),
      ∃ f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ]
          PositiveHodgeCokernel (orthogonalSphereRoundMetric r),
        ∀ (A : Matrix.orthogonalGroup (Fin r) ℝ)
          (v : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r)),
          f (τ.representation A
              (f.symm ((positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ v))) =
            (positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ
              (orthogonalSphereOddFormRepresentation r A v) := by
  classical
  let g := orthogonalSphereRoundMetric r
  let D := positiveHodgeDirac g
  let RE := orthogonalSphereEvenFormRepresentation r
  let RF := orthogonalSphereOddFormRepresentation r
  let H := oddHarmonicForms g
  have hRange : ∀ A, D.range ≤ D.range.comap (RF A) := by
    intro A u hu
    obtain ⟨v, rfl⟩ := hu
    refine ⟨RE A v, ?_⟩
    exact LinearMap.congr_fun (positiveHodgeDirac_orthogonalSphere_equivariant r A) v
  have hH : ∀ A, H ≤ H.comap (RF A) := by
    intro A u hu
    change totalFormHodgeLaplacian g
      (orthogonalSphereTotalFormAction r A u.val) = 0
    have heq := LinearMap.congr_fun (roundSphereHodgeLaplacian_equivariant r A) u.val
    change totalFormHodgeLaplacian g (orthogonalSphereTotalFormAction r A u.val) =
      orthogonalSphereTotalFormAction r A (totalFormHodgeLaplacian g u.val) at heq
    exact heq.trans ((congrArg (orthogonalSphereTotalFormAction r A) hu).trans (map_zero _))
  let RC := RF.quotient D.range hRange
  let RH := RF.subrepresentation H hH
  let JH := (sphereFormEvaluation r).comp ((oddSmoothDifferentialForms (n := r)
    (M := OrthogonalSphere r)).subtype.comp H.subtype)
  have hJH : Function.Injective JH := (sphereFormEvaluation_injective r).comp
    (Subtype.val_injective.comp Subtype.val_injective)
  let c : H ≃ₗ[ℂ] PositiveHodgeCokernel g := oddHarmonicCokernelEquiv g
  let : FiniteDimensional ℂ (PositiveHodgeCokernel g) :=
    finiteDimensional_positiveHodgeDirac_coker g
  let : FiniteDimensional ℂ H := c.symm.finiteDimensional
  have hOrbit (i : SphereFormEvaluationIndex r) (u : H) :
      Continuous (fun A : Matrix.orthogonalGroup (Fin r) ℝ ↦ JH (RH A u) i) :=
    continuous_sphereFormEvaluation r i u.val.val
  let coordinates := exists_finiteContinuousRepresentation_of_coefficients
    (W := H) RH JH hJH hOrbit
  let τ := coordinates.choose
  let fH := coordinates.choose_spec.choose
  have hfH := coordinates.choose_spec.choose_spec
  -- The harmonic equivalence uses precisely the original quotient map on each form.
  have hc (A : Matrix.orthogonalGroup (Fin r) ℝ) (u : H) :
      c (RH A u) = RC A (c u) := rfl
  let f := fH.trans c
  have hf (A : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin τ.dimension → ℂ) :
      f (τ.representation A v) = RC A (f v) :=
    (congrArg c (hfH A v)).trans (hc A (fH v))
  refine ⟨τ, f, ?_⟩
  intro A v
  exact (hf A (f.symm (D.range.mkQ v))).trans
    (congrArg (RC A) (f.apply_symm_apply (D.range.mkQ v)))

end AtiyahSinger
