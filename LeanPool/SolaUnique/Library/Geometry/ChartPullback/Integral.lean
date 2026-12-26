/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables through a bi-Lipschitz chart

For a bi-Lipschitz chart `Ψ` (`LipPair Ψ L₁ L₂`) and `f` integrable on `Ψ.target`, the function
`|det DΨ| · f ∘ Ψ` is integrable on `Ψ.source` and has the same integral
`PLaplace.integral_chart`. The proof takes, from `PLaplace.jacobian_inverse_ae`, a measurable
set `S ⊆ Ψ.source` of full measure on which `Ψ` is differentiable; its image has full measure in
`Ψ.target` by the null-image clause. Mathlib's injective change of variables applies on `S`, and
the coordinate Jacobian determinant is the determinant of `fderiv ℝ Ψ y`.

The helper `PLaplace.X2_lintegral_chart` gives the same change of variables for nonnegative
extended-real functions and lower Lebesgue integrals, with no integrability hypothesis.
-/

public section

open MeasureTheory
open scoped NNReal Matrix

namespace PLaplace

section X2Helpers

open scoped ENNReal

/-- A property holding a.e. on a measurable set `s` holds everywhere on a measurable subset
`G ⊆ s` that is a.e. equal to `s`. -/
theorem X2_exists_measurable_subset_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {P : α → Prop} (hs : MeasurableSet s) (hP : ∀ᵐ y ∂(μ.restrict s), P y) :
    ∃ G ⊆ s, MeasurableSet G ∧ s =ᵐ[μ] G ∧ ∀ y ∈ G, P y := by
  rw [ae_restrict_iff' hs] at hP
  obtain ⟨T, hBT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  refine ⟨s \ T, Set.sdiff_subset, hs.diff hTm, ?_, ?_⟩
  · refine ae_eq_set.2 ⟨?_, ?_⟩
    · exact measure_mono_null (fun y hy => by_contra fun hyT => hy.2 ⟨hy.1, hyT⟩) hT0
    · rw [Set.sdiff_eq_empty.2 Set.sdiff_subset, measure_empty]
  · intro y hy
    by_contra hPy
    exact hy.2 (hBT fun h => hPy (h hy.1))

/-- The determinant of the coordinate Jacobian matrix of `f` at `y` is the determinant of
`fderiv ℝ f y`. -/
theorem X2_jacobian_det_eq {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) :
    (Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i : Matrix (Fin n) (Fin n) ℝ).det =
      (fderiv ℝ f y).det := by
  have hM : (Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix' ((fderiv ℝ f y : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    ext i j
    rfl
  rw [hM, LinearMap.det_toMatrix']

/-- For a bi-Lipschitz chart there is a measurable set `S ⊆ Ψ.source`, a.e. equal to the source,
on which `Ψ` is differentiable and whose image is a.e. equal to the target. -/
theorem X2_exists_good_set {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) :
    ∃ S ⊆ Ψ.source, MeasurableSet S ∧ (∀ y ∈ S, DifferentiableAt ℝ Ψ y) ∧
      Ψ.source =ᵐ[volume] S ∧ Ψ.target =ᵐ[volume] (Ψ '' S) := by
  obtain ⟨hN, -, -, hae⟩ := jacobian_inverse_ae h
  obtain ⟨S, hSs, hSm, hSae, hSP⟩ :=
    X2_exists_measurable_subset_ae Ψ.open_source.measurableSet hae
  refine ⟨S, hSs, hSm, fun y hy => (hSP y hy).1, hSae, ae_eq_set.2 ⟨?_, ?_⟩⟩
  · have h0 : volume (Ψ.source \ S) = 0 := (ae_eq_set.1 hSae).1
    refine measure_mono_null (fun x hx => ?_) (hN _ Set.sdiff_subset h0)
    refine ⟨Ψ.symm x, ⟨Ψ.map_target hx.1, fun hS => hx.2 ⟨Ψ.symm x, hS, ?_⟩⟩, ?_⟩
    · exact Ψ.right_inv hx.1
    · exact Ψ.right_inv hx.1
  · have hsub : Ψ '' S ⊆ Ψ.target := (Set.image_mono hSs).trans Ψ.image_source_subset
    rw [Set.sdiff_eq_empty.2 hsub, measure_empty]

/-- Change of variables through a bi-Lipschitz chart for nonnegative functions: the lower
Lebesgue integral of `g` over the target equals that of `|det DΨ| · g ∘ Ψ` over the source. -/
theorem X2_lintegral_chart {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) (g : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ x in Ψ.target, g x) = ∫⁻ y in Ψ.source,
      ENNReal.ofReal
        |(Matrix.of fun i j => fderiv ℝ Ψ y (Pi.single j 1) i : Matrix (Fin n) (Fin n) ℝ).det| *
        g (Ψ y) := by
  obtain ⟨S, hSs, hSm, hSd, hSae, hTae⟩ := X2_exists_good_set h
  simp_rw [X2_jacobian_det_eq]
  rw [setLIntegral_congr hTae, setLIntegral_congr hSae,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
      (fun y hy => (hSd y hy).hasFDerivAt.hasFDerivWithinAt) (Ψ.injOn.mono hSs)]

end X2Helpers

/-- Change of variables through a bi-Lipschitz chart: for `f` integrable on the target,
`|det DΨ| · f ∘ Ψ` is integrable on the source with the same integral. -/
theorem integral_chart {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) (f : (Fin n → ℝ) → ℝ)
    (hf : IntegrableOn f Ψ.target volume) :
    let J : ((Fin n → ℝ) → (Fin n → ℝ)) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun f y => Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i
    IntegrableOn (fun y => |(J Ψ y).det| * f (Ψ y)) Ψ.source volume ∧
      (∫ x in Ψ.target, f x) = ∫ y in Ψ.source, |(J Ψ y).det| * f (Ψ y) := by
  intro J
  obtain ⟨S, hSs, hSm, hSd, hSae, hTae⟩ := X2_exists_good_set h
  have hd : ∀ y, (J Ψ y).det = (fderiv ℝ Ψ y).det := X2_jacobian_det_eq Ψ
  have hf' : ∀ y ∈ S, HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) S y :=
    fun y hy => (hSd y hy).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn Ψ S := Ψ.injOn.mono hSs
  simp_rw [hd]
  refine ⟨?_, ?_⟩
  · have hfS : IntegrableOn f (Ψ '' S) volume := hf.congr_set_ae hTae.symm
    have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSm hf' hinj f).1 hfS
    simp only [smul_eq_mul] at this
    exact this.congr_set_ae hSae
  · rw [setIntegral_congr_set hTae, setIntegral_congr_set hSae,
      integral_image_eq_integral_abs_det_fderiv_smul volume hSm hf' hinj f]
    simp only [smul_eq_mul]

end PLaplace

end
