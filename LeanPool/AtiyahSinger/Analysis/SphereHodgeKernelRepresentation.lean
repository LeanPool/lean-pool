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
# Finite representation of the round sphere Hodge kernel

The actual smooth kernel is invariant under the round orthogonal action.
Separating tensor evaluations give continuous finite coordinates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped DirectSum Manifold ContDiff

attribute [local instance] orthogonalSphereOddFormsAddCommGroup
  orthogonalSphereEvenFormsAddCommGroup

/-- Finite coordinates intertwine the orthogonal action on the original kernel. -/
theorem exists_orthogonalSphereHodgeKernelRepresentation (r : ℕ) :
    ∃ ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ),
      ∃ e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ]
          (positiveHodgeDirac (orthogonalSphereRoundMetric r)).ker,
        ∀ (A : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ),
          (e (ρ.representation A v)).val =
            orthogonalSphereEvenFormRepresentation r A (e v).val := by
  classical
  let g := orthogonalSphereRoundMetric r
  let D := positiveHodgeDirac g
  let RE := orthogonalSphereEvenFormRepresentation r
  let RF := orthogonalSphereOddFormRepresentation r
  let K := D.ker
  have hK : ∀ A, K ≤ K.comap (RE A) := by
    intro A u hu
    change D (RE A u) = 0
    have heq := LinearMap.congr_fun (positiveHodgeDirac_orthogonalSphere_equivariant r A) u
    change D (RE A u) = RF A (D u) at heq
    exact heq.trans ((congrArg (RF A) hu).trans (map_zero (RF A)))
  let RK := RE.subrepresentation K hK
  let JK := (sphereFormEvaluation r).comp ((evenSmoothDifferentialForms (n := r)
    (M := OrthogonalSphere r)).subtype.comp K.subtype)
  have hJK : Function.Injective JK := (sphereFormEvaluation_injective r).comp
    (Subtype.val_injective.comp Subtype.val_injective)
  let : FiniteDimensional ℂ K := finiteDimensional_positiveHodgeDirac_ker g
  have hOrbit (i : SphereFormEvaluationIndex r) (u : K) :
      Continuous (fun A : Matrix.orthogonalGroup (Fin r) ℝ ↦ JK (RK A u) i) :=
    continuous_sphereFormEvaluation r i u.val.val
  let coordinates := exists_finiteContinuousRepresentation_of_coefficients
    (W := K) RK JK hJK hOrbit
  exact ⟨coordinates.choose, coordinates.choose_spec.choose,
    fun A v ↦ congrArg Subtype.val (coordinates.choose_spec.choose_spec A v)⟩

end AtiyahSinger
