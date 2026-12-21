/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.RepresentationRing
public import LeanPool.AtiyahSinger.Analysis.SphereHarmonicCoordinates
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeCokernelRepresentation
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeKernelRepresentation
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Finite representations for the round sphere Hodge operator

The smooth kernel and the algebraic cokernel of the positive Hodge operator
carry the original orthogonal actions. Finite coordinates give their continuous
representations. The resulting class in the representation ring is independent
of the chosen coordinates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped DirectSum Manifold ContDiff

attribute [local instance] orthogonalSphereOddFormsAddCommGroup
  orthogonalSphereEvenFormsAddCommGroup


/-- The determinant character, as an actual jointly continuous one-dimensional representation. -/
def orthogonalDeterminantRepresentation (r : ℕ) :
    FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ) where
  dimension := 1
  representation := ContRepresentation.ofMonoidHom
    { toFun A := (A.val.det : ℂ) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)
      map_one' := by
        ext v i
        simp
      map_mul' A B := by
        ext v i
        simp [Matrix.det_mul, mul_assoc, mul_left_comm] }
  continuous_action := by
    apply continuous_pi
    intro i
    change Continuous (fun p : Matrix.orthogonalGroup (Fin r) ℝ × (Fin 1 → ℂ) ↦
      (p.1.val.det : ℂ) * p.2 i)
    exact (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst).matrix_det).mul
        ((continuous_apply i).comp continuous_snd)

/-- Finite coordinates represent the actual positive de Rham kernel and smooth quotient-cokernel. -/
theorem exists_orthogonalSphereHodgeRepresentations (r : ℕ) :
    ∃ ρ τ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ),
      ∃ e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ]
          LinearMap.ker (positiveHodgeDirac (orthogonalSphereRoundMetric r)),
        ∃ f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ]
            PositiveHodgeCokernel (orthogonalSphereRoundMetric r),
          (∀ (A : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ),
            (e (ρ.representation A v)).val =
              orthogonalSphereEvenFormRepresentation r A (e v).val) ∧
          (∀ (A : Matrix.orthogonalGroup (Fin r) ℝ)
              (v : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r)),
            f (τ.representation A
                (f.symm ((positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ v))) =
              (positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ
                (orthogonalSphereOddFormRepresentation r A v)) := by
  let kernel := exists_orthogonalSphereHodgeKernelRepresentation r
  let cokernel := exists_orthogonalSphereHodgeCokernelRepresentation r
  exact ⟨kernel.choose, cokernel.choose, kernel.choose_spec.choose, cokernel.choose_spec.choose,
    kernel.choose_spec.choose_spec, cokernel.choose_spec.choose_spec⟩

/-- The intrinsic analytic index of the actual round even-to-odd de Rham operator. -/
def orthogonalSphereDeRhamIndex (r : ℕ) :
    RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ) :=
  finiteRepresentationClass (exists_orthogonalSphereHodgeKernelRepresentation r).choose -
    finiteRepresentationClass (exists_orthogonalSphereHodgeCokernelRepresentation r).choose

/-- Two finite coordinates compatible with one injective realization give equivalent actions. -/
theorem FiniteContinuousRepresentation.isEquivalent_of_embedded_coordinates {G W Y : Type*}
    [Group G] [TopologicalSpace G] [AddCommGroup W] [Module ℂ W]
    (ρ τ : FiniteContinuousRepresentation G)
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] W) (f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ] W)
    (i : W → Y) (hi : Function.Injective i) (action : G → Y → Y)
    (he : ∀ g v, i (e (ρ.representation g v)) = action g (i (e v)))
    (hf : ∀ g v, i (f (τ.representation g v)) = action g (i (f v))) : ρ.IsEquivalent τ := by
  refine ⟨ContRepresentation.Equiv.mk (e.trans f.symm).toContinuousLinearEquiv ?_⟩
  intro g
  apply ContinuousLinearMap.ext
  intro v
  apply f.injective
  apply hi
  change i (f (f.symm (e (ρ.representation g v)))) = i (f (τ.representation g (f.symm (e v))))
  exact (congrArg i (f.apply_symm_apply _)).trans ((he g v).trans
    (((hf g (f.symm (e v))).trans (congrArg (action g ∘ i) (f.apply_symm_apply (e v)))).symm))

/-- Two finite coordinates compatible with one surjective quotient give equivalent actions. -/
theorem FiniteContinuousRepresentation.isEquivalent_of_quotient_coordinates {G W Y : Type*}
    [Group G] [TopologicalSpace G] [AddCommGroup W] [Module ℂ W]
    (ρ τ : FiniteContinuousRepresentation G)
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] W) (f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ] W)
    (q : Y → W) (hq : Function.Surjective q) (action : G → Y → Y)
    (he : ∀ g v, e (ρ.representation g (e.symm (q v))) = q (action g v))
    (hf : ∀ g v, f (τ.representation g (f.symm (q v))) = q (action g v)) : ρ.IsEquivalent τ := by
  refine ⟨ContRepresentation.Equiv.mk (e.trans f.symm).toContinuousLinearEquiv ?_⟩
  intro g
  apply ContinuousLinearMap.ext
  intro v
  apply f.injective
  change f (f.symm (e (ρ.representation g v))) = f (τ.representation g (f.symm (e v)))
  refine (f.apply_symm_apply _).trans ?_
  obtain ⟨w, hw⟩ := hq (e v)
  have hc : e.symm (q w) = v := (congrArg e.symm hw).trans (e.symm_apply_apply v)
  have h₀ := (congrArg (fun z ↦ e (ρ.representation g z)) hc).symm.trans (he g w)
  have h₁ := (congrArg (fun z ↦ f (τ.representation g (f.symm z))) hw).symm.trans (hf g w)
  exact h₀.trans h₁.symm

/-- Any equivariant finite coordinates on the same kernel and range quotient compute the index. -/
theorem orthogonalSphereDeRhamIndex_eq (r : ℕ)
    (ρ τ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (positiveHodgeDirac (orthogonalSphereRoundMetric r)))
    (f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ]
      PositiveHodgeCokernel (orthogonalSphereRoundMetric r))
    (he : ∀ (A : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ),
      (e (ρ.representation A v)).val =
        orthogonalSphereEvenFormRepresentation r A (e v).val)
    (hf : ∀ (A : Matrix.orthogonalGroup (Fin r) ℝ)
        (v : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r)),
      f (τ.representation A
          (f.symm ((positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ v))) =
        (positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ
          (orthogonalSphereOddFormRepresentation r A v)) :
    orthogonalSphereDeRhamIndex r = finiteRepresentationClass ρ - finiteRepresentationClass τ := by
  classical
  let kernel := exists_orthogonalSphereHodgeKernelRepresentation r
  let cokernel := exists_orthogonalSphereHodgeCokernelRepresentation r
  let ρ₀ := kernel.choose
  let τ₀ := cokernel.choose
  let e₀ := kernel.choose_spec.choose
  let f₀ := cokernel.choose_spec.choose
  have he₀ := kernel.choose_spec.choose_spec
  have hf₀ := cokernel.choose_spec.choose_spec
  have hρ := ρ₀.isEquivalent_of_embedded_coordinates ρ e₀ e Subtype.val Subtype.val_injective
    (fun A u ↦ orthogonalSphereEvenFormRepresentation r A u) he₀ he
  let range := (positiveHodgeDirac (orthogonalSphereRoundMetric r)).range
  have hτ := τ₀.isEquivalent_of_quotient_coordinates τ f₀ f range.mkQ range.mkQ_surjective
    (fun A u ↦ orthogonalSphereOddFormRepresentation r A u) hf₀ hf
  exact congrArg₂ (· - ·) (finiteRepresentationClass_eq_of_isEquivalent ρ₀ ρ hρ)
    (finiteRepresentationClass_eq_of_isEquivalent τ₀ τ hτ)

end AtiyahSinger
