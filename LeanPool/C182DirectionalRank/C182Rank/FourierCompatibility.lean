/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-! In the intersection L¹∩L² the classical inverse integral and the unitary
inverse give the same field when the classical representative is square-integrable.
Proved by Schwartz testing and density, not an assumed compatibility axiom. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory FourierTransform SchwartzMap
open scoped FourierTransform Real ComplexInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

theorem classical_unitary_inverse {f : X → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2)
    (hF : MemLp (𝓕⁻ f) 2) : 𝓕⁻ (h₂.toLp f) = hF.toLp (𝓕⁻ f) := by
  apply ext_inner_left ℂ
  intro z
  refine DenseRange.induction_on
    (p := fun z : Lp ℂ 2 (volume : Measure X) => inner ℂ z (𝓕⁻ (h₂.toLp f)) = inner ℂ z (hF.toLp
        (𝓕⁻ f)))
    (SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) z ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  intro s
  change inner ℂ (s.toLp 2 (volume : Measure X)) (𝓕⁻ (h₂.toLp f)) = inner ℂ (s.toLp 2 (volume :
      Measure X)) (hF.toLp (𝓕⁻ f))
  calc
    _ = inner ℂ ((𝓕 s).toLp 2 (volume : Measure X)) (h₂.toLp f) := by
      rw [← Lp.inner_fourier_eq (s.toLp 2 (volume : Measure X)) (𝓕⁻ (h₂.toLp f)),
          fourier_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    _ = ∫ y, inner ℂ (𝓕 s y) (f y) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(𝓕 s).coeFn_toLp (p := 2) (by norm_num), h₂.coeFn_toLp] with y hy hz
      rw [hy,hz]
    _ = ∫ y, inner ℂ (s y) (𝓕⁻ f y) := by
      simpa [SchwartzMap.fourier_coe] using!
        VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ) (L := innerₗ X) (μ :=
            volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner s.integrable h₁
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [s.coeFn_toLp (p := 2) (by norm_num), hF.coeFn_toLp] with y hy hz
      rw [hy,hz]

end C182Rank
