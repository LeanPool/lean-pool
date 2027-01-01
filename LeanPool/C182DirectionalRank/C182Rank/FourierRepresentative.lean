/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.FourierCompatibility

/-! Full L¹∩L² agreement of the unitary inverse and the classical Fourier
integral. Uniqueness against compact smooth real tests proves square
integrability of the inverse instead of assuming it. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory FourierTransform SchwartzMap
open scoped FourierTransform Real ComplexInnerProductSpace ContDiff
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

private theorem test_pair {f : X → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) (s : 𝓢(X, ℂ)) :
    inner ℂ (s.toLp 2 volume) (𝓕⁻ (h₂.toLp f)) = ∫ y, inner ℂ (s y) (𝓕⁻ f y) := by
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

theorem unitary_eq_classical_inverse_ae {f : X → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕⁻ (h₂.toLp f) : Lp ℂ 2 (volume : Measure X)) =ᵐ[volume] (𝓕⁻ f : X → ℂ) := by
  let F : Lp ℂ 2 (volume : Measure X) := 𝓕⁻ (h₂.toLp f)
  have hc : Continuous (𝓕⁻ f : X → ℂ) := by
    apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar _ h₁
    change Continuous (fun p : X × X => -inner ℝ p.1 p.2)
    exact continuous_inner.neg
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp F).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hgc
  have hgs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hgc' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let s := hgs.toSchwartzMap hgc'
  have hs (x : X) : s x = (g x : ℂ) := rfl
  have hh := test_pair h₁ h₂ s
  rw [L2.inner_def] at hh
  calc
    _ = ∫ x, inner ℂ ((s.toLp 2 volume) x) (F x) := by
      apply integral_congr_ae
      filter_upwards [s.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
      rw [hx,hs]
      simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
    _ = _ := hh
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hs]
      simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

theorem inverse_memLp_of_L1_L2 {f : X → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕⁻ f) 2 := (memLp_congr_ae (unitary_eq_classical_inverse_ae h₁ h₂)).mp
      (Lp.memLp (𝓕⁻ (h₂.toLp f) : Lp ℂ 2 (volume : Measure X)))

end C182Rank
