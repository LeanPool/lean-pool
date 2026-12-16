/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.SumEstimate
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Localize
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import Mathlib.Tactic.Linarith

/-! Integrating the localized comparison for a fixed layer problem. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Average the retained-site comparison, with a square-root probability loss for the layer
summands and a linear probability loss for the bounded retained mass. -/
theorem mass_sample_response_difference
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL T e M B : ℝ) (hbL : 0 ≤ bL) (hT : 0 ≤ T) (he : 0 ≤ e) (hM : 0 ≤ M)
    (I : Finset ℕ) (S : Finset ℤ) (O : Finset Site) (hOsub : O ⊆ I ×ˢ S)
    (Φ : ℝ → ℝ) (hΦm : Measurable Φ) (hΦ₁ : ∀ b, |Φ b| ≤ 1)
    (Φ₀ : ℝ → ℝ) (hΦ₀m : Measurable Φ₀) (hΦ₀₁ : ∀ b, |Φ₀ b| ≤ 1)
    (G : Set RSample) (hG : MeasurableSet G)
    (hwindow : ∀ ω ∈ G, |levelGap μ t L pr (primaryField ω)| + bL ≤ T)
    (hweight : ∀ ω, ∀ v ∈ Icc (-bL) bL,
      |Φ (levelGap μ t L pr (primaryField ω) + v) - Φ₀ (levelGap μ t L pr (primaryField ω))| ≤ e)
    (hcover : ∀ ω ∈ G, ∀ i ∈ I, ∀ᵐ b : ℝ ∂volume, dStar μ t L d n pr ω i b ≠ 0 →
      |b - levelGap μ t L pr (primaryField ω)| ≤ bL ∧ ∃ j ∈ S, ContribOK μ t L d n pr bL ω (i, j) b)
    (hfI : ∀ i ∈ I, Integrable (fun ω => ∫ b in (-T)..T, Φ b * dStar μ t L d n pr ω i b) (sampleLaw
    F))
    (hΛI : ∀ o ∈ O, Integrable (fun ω => siteLambda μ t L d n pr bL ω o) (sampleLaw F))
    (hΛO : ∀ o ∈ (I ×ˢ S) \ O, Integrable (fun ω => siteLambda μ t L d n pr bL ω o) (sampleLaw F))
    (hdet : ∀ᵐ ω ∂sampleLaw F, ∑ o ∈ O, siteLambda μ t L d n pr bL ω o ≤ B)
    (hM₂ : ∀ i ∈ I, ∀ b ∈ Ioc (-T) T,
      eLpNorm (fun ω => dStar μ t L d n pr ω i b) 2 (sampleLaw F) ≤ ENNReal.ofReal M) :
    |(1 / (d : ℝ)) * (∑ i ∈ I, ∫ ω, (∫ b in (-T)..T, Φ b * dStar μ t L d n pr ω i b) ∂sampleLaw F) -
        ∑ o ∈ O, ∫ ω, siteX μ t L d n pr bL ω o * Φ₀ (levelGap μ t L pr (primaryField ω)) ∂sampleLaw
        F| ≤
      (e * (∑ o ∈ O, ∫ ω, siteLambda μ t L d n pr bL ω o ∂sampleLaw F) +
        ∑ o ∈ (I ×ˢ S) \ O, ∫ ω, siteLambda μ t L d n pr bL ω o ∂sampleLaw F) +
      ((d : ℝ)⁻¹ * I.card * ((2 * T) * (M * Real.sqrt ((sampleLaw F).real Gᶜ))) +
        B * (sampleLaw F).real Gᶜ) := by
  classical
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let P' := sampleLaw F
  let A (ω : RSample) := levelGap μ t L pr (primaryField ω)
  let Λ (o : Site) (ω : RSample) := siteLambda μ t L d n pr bL ω o
  let X (o : Site) (ω : RSample) := siteX μ t L d n pr bL ω o * Φ₀ (A ω)
  let f (i : ℕ) (q : RSample × ℝ) := Φ q.2 * dStar μ t L d n pr q.1 i q.2
  let Fsum (ω : RSample) := (d : ℝ)⁻¹ * ∑ i ∈ I, ∫ b in (-T)..T, f i (ω, b)
  let Xsum (ω : RSample) := ∑ o ∈ O, X o ω
  let Hsum (ω : RSample) := e * (∑ o ∈ O, Λ o ω) + ∑ o ∈ (I ×ˢ S) \ O, Λ o ω
  have hgood (ω : RSample) (hω : ω ∈ G) : |Fsum ω - Xsum ω| ≤ Hsum ω := by
    simpa only [Fsum, Xsum, Hsum, Λ, X, f, A, mul_comm (Φ₀ (levelGap μ t L pr (primaryField ω)))]
    using
      mass_sumX_on_sample μ t L d n pr hbL hT ω I S O hOsub Φ hΦm hΦ₁ _ e he
        (hwindow ω hω) (hweight ω) (hcover ω hω)
  have hXm (o : Site) : Measurable (X o) := by
    have hAm : Measurable A :=
      ((measurable_levelMin μ t L pr .A).ereal_toReal.sub
        (measurable_levelMin μ t L pr .B).ereal_toReal).comp measurable_primaryField
    exact (measurable_siteX μ t L d n pr bL o).1.mul (hΦ₀m.comp hAm)
  have hXbound (o : Site) (ω : RSample) : |X o ω| ≤ Λ o ω := by
    dsimp only [X]
    rw [abs_mul]
    exact (mul_le_mul (mass_abs_siteX_le_siteLambda μ t L d n pr hbL ω o) (hΦ₀₁ _)
      (abs_nonneg _) (late_siteLambda_nonneg μ t L d n pr bL hbL ω o)).trans_eq (mul_one _)
  have hXI (o : Site) (ho : o ∈ O) : Integrable (X o) P' :=
    (hΛI o ho).mono' (hXm o).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hXbound o ω)
  have hFX : Integrable Fsum P' := (integrable_finsetSum _ hfI).const_mul _
  have hXX : Integrable Xsum P' := integrable_finsetSum _ hXI
  have hHI : Integrable Hsum P' :=
    ((integrable_finsetSum _ hΛI).const_mul e).add (integrable_finsetSum _ hΛO)
  have hH₀ (ω : RSample) : 0 ≤ Hsum ω := add_nonneg
    (mul_nonneg he (Finset.sum_nonneg fun o _ => late_siteLambda_nonneg μ t L d n pr bL hbL ω o))
    (Finset.sum_nonneg fun o _ => late_siteLambda_nonneg μ t L d n pr bL hbL ω o)
  have hXbad : ∫ ω in Gᶜ, |Xsum ω| ∂P' ≤ B * P'.real Gᶜ := by
    have hh := hdet.mono fun ω hω => ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun o _ => hXbound o ω)).trans hω
    exact (integral_mono_ae hXX.abs.integrableOn (integrable_const B)
      (ae_restrict_of_ae hh)).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hLL (i : ℕ) (hi : i ∈ I) (b : ℝ) (hb : b ∈ Ioc (-T) T) :
      eLpNorm (fun ω => f i (ω, b)) 2 P' ≤ ENNReal.ofReal M := by
    have hmeas : Measurable (fun ω => f i (ω, b)) :=
      (hΦm.comp measurable_snd |>.mul (measurable_dStar_uncurry μ t L d n pr i)).comp
        (measurable_id.prodMk measurable_const)
    refine (eLpNorm_mono hmeas.aestronglyMeasurable (g := fun ω => dStar μ t L d n pr ω i b)
      fun ω => ?_).trans (hM₂ i hi b hb)
    change ‖Φ b * dStar μ t L d n pr ω i b‖ ≤ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hΦ₁ b)
  have hfm (i : ℕ) (_hi : i ∈ I) : Measurable (f i) :=
    (hΦm.comp measurable_snd).mul (measurable_dStar_uncurry μ t L d n pr i)
  have hFbad := mass_lag_sum_error I G hG hfm hT hM (inv_nonneg.mpr (Nat.cast_nonneg d)) hfI hLL
  have hh := mass_integrate_comparison hG hFX hXX hHI hH₀ hgood hFbad hXbad
  have hFs : ∫ ω, Fsum ω ∂P' = (1 / (d : ℝ)) * ∑ i ∈ I, ∫ ω, (∫ b in (-T)..T, f i (ω, b)) ∂P' := by
    dsimp only [Fsum]
    rw [integral_const_mul, integral_finsetSum _ hfI, one_div]
  have hXs : ∫ ω, Xsum ω ∂P' = ∑ o ∈ O, ∫ ω, X o ω ∂P' := integral_finsetSum _ hXI
  rw [hFs, hXs, integral_add ((integrable_finsetSum _ hΛI).const_mul e) (integrable_finsetSum _
  hΛO),
    integral_const_mul, integral_finsetSum _ hΛI, integral_finsetSum _ hΛO] at hh
  exact hh

end FPPCurvature
