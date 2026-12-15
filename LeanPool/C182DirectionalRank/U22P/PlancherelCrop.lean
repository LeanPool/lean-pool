/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Fourier.LpSpace

/-! The full-line Hilbert-space crop, not an abstract approximation premise:
classical integral Fourier values of an L1∩L2 function which are themselves
L2 represent mathlib's Plancherel transform. Inverse-transforming an exact
frequency restriction loses exactly the discarded Fourier energy. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory FourierTransform SchwartzMap Real Set
open scoped FourierTransform SchwartzMap
theorem classicalLpFourier {f : ℝ → ℂ} (h1 : Integrable f)
    (h2 : MemLp f 2 (volume : Measure ℝ)) (hF : MemLp (𝓕 f) 2 (volume : Measure ℝ)) :
    𝓕 (h2.toLp f) = hF.toLp (𝓕 f) := by
  apply (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F:=ℂ) (μ:=volume
      (α:=ℝ)) (p:=2)))
  change Lp.toTemperedDistribution (𝓕 (h2.toLp f)) = Lp.toTemperedDistribution (hF.toLp _)
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext1 g
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x : ℝ, (𝓕 g) x • f x := by
      apply integral_congr_ae; filter_upwards [h2.coeFn_toLp] with x hx; rw [hx]
    _ = ∫ x : ℝ, g x • (𝓕 f) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
        continuous_fourierChar continuous_inner g.integrable h1
    _ = _ := by apply integral_congr_ae; filter_upwards [hF.coeFn_toLp] with x hx; rw [hx]

/-- The inverse Fourier transform of the Fourier amplitude restricted to `S`. -/
def inverseClip {f : ℝ → ℂ} (hF : MemLp (𝓕 f) 2 (volume : Measure ℝ)) (S : Set ℝ) (hS :
    MeasurableSet S) : Lp ℂ 2 (volume (α:=ℝ)) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((hF.indicator hS.nullMeasurableSet).toLp _)

theorem inverseClip_fourier {f : ℝ → ℂ} (hF : MemLp (𝓕 f) 2 (volume : Measure ℝ)) (S : Set ℝ) (hS
    : MeasurableSet S) :
    ⇑(𝓕 (inverseClip hF S hS) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] S.indicator (𝓕 f) := by
  change ⇑((Lp.fourierTransformₗᵢ ℝ ℂ) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (hF.indicator hS.nullMeasurableSet).coeFn_toLp

theorem inverseClip_loss {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 (volume : Measure ℝ))
    (hF : MemLp (𝓕 f) 2 (volume : Measure ℝ)) (S : Set ℝ) (hS : MeasurableSet S) :
    ‖inverseClip hF S hS - h2.toLp f‖^2 = ∫ k in Sᶜ, ‖𝓕 f k‖^2 := by
  let U := Lp.fourierTransformₗᵢ ℝ ℂ
  let v := inverseClip hF S hS
  have hnorm : ‖v-h2.toLp f‖ = ‖U v-U (h2.toLp _)‖ := by rw [←map_sub,U.norm_map]
  rw [hnorm]
  let d := U v-U (h2.toLp _)
  change ‖d‖^2=_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
      ←integral_re (L2.integrable_inner (𝕜:=ℂ) d d),
      ← integral_indicator hS.compl]
  apply integral_congr_ae
  have hf : ⇑(U (h2.toLp f)) =ᵐ[volume] 𝓕 f := by
    change ⇑(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] _
    rw [classicalLpFourier h1 h2 hF]; exact hF.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (U v) (U (h2.toLp f)),inverseClip_fourier hF S hS,hf] with x hd hv hg
  change RCLike.re (inner ℂ ((U v-U (h2.toLp f)) x) ((U v-U (h2.toLp f)) x)) = _
  rw [←InnerProductSpace.norm_sq_eq_re_inner,hd]
  change ‖(𝓕 (inverseClip hF S hS) : Lp ℂ 2 (volume : Measure ℝ)) x - (U (h2.toLp f)) x‖^2=_
  rw [hv,hg]
  by_cases m : x∈S <;> simp [m]

end U22P
