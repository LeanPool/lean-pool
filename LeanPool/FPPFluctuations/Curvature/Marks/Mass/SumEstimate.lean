/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Localize
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.LagError
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! The retained-site estimate and integration over the sample event (pl:4371–4380). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- On a localized sample only the oscillation of the weight and the discarded sites contribute
to the error. -/
theorem mass_sumX_on_sample (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    {bL T : ℝ} (hbL : 0 ≤ bL) (hT : 0 ≤ T) (ω : RSample)
    (I : Finset ℕ) (S : Finset ℤ) (O : Finset Site) (hO : O ⊆ I ×ˢ S)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ₁ : ∀ b, |φ b| ≤ 1) (a E : ℝ) (hE : 0 ≤ E)
    (hwindow : |levelGap μ t L pr (primaryField ω)| + bL ≤ T)
    (hweight : ∀ v ∈ Icc (-bL) bL, |φ (levelGap μ t L pr (primaryField ω) + v) - a| ≤ E)
    (hcover : ∀ i ∈ I, ∀ᵐ b : ℝ ∂volume, dStar μ t L d n pr ω i b ≠ 0 →
      |b - levelGap μ t L pr (primaryField ω)| ≤ bL ∧
        ∃ j ∈ S, ContribOK μ t L d n pr bL ω (i, j) b) :
    |(d : ℝ)⁻¹ * (∑ i ∈ I, ∫ b in (-T)..T, φ b * dStar μ t L d n pr ω i b) -
      ∑ o ∈ O, a * siteX μ t L d n pr bL ω o| ≤
      E * (∑ o ∈ O, siteLambda μ t L d n pr bL ω o) +
        ∑ o ∈ (I ×ˢ S) \ O, siteLambda μ t L d n pr bL ω o := by
  classical
  let ψ v := φ (levelGap μ t L pr (primaryField ω) + v)
  let W (o : Site) := (d : ℝ)⁻¹ * ∫ v in (-bL)..bL, ψ v * siteR μ t L d n pr bL ω o v
  let X (o : Site) := a * siteX μ t L d n pr bL ω o
  let Λ (o : Site) := siteLambda μ t L d n pr bL ω o
  have hm : Measurable ψ := hφ.comp (measurable_const.add measurable_id)
  have heq : (d : ℝ)⁻¹ * (∑ i ∈ I, ∫ b in (-T)..T, φ b * dStar μ t L d n pr ω i b) =
      ∑ o ∈ I ×ˢ S, W o := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mass_layer_integral_localized μ t L d n pr hbL hT ω i S φ hφ hφ₁ hwindow (hcover i hi),
      Finset.mul_sum]
  have hW (o : Site) : |W o - X o| ≤ E * Λ o :=
    mass_site_weight_error μ t L d n pr hbL ω o ψ hm hE hweight
  have hW' (o : Site) : |W o| ≤ Λ o := by
    simpa only [zero_mul, sub_zero, one_mul, W, Λ] using
      mass_site_weight_error μ t L d n pr hbL ω o ψ hm (a := 0) (E := 1) (by norm_num)
        (fun v _ => by simpa only [sub_zero] using hφ₁ _)
  rw [heq, ← Finset.sum_sdiff hO]
  change |((∑ o ∈ (I ×ˢ S) \ O, W o) + ∑ o ∈ O, W o) - ∑ o ∈ O, X o| ≤ _
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  calc
    _ ≤ |∑ o ∈ (I ×ˢ S) \ O, W o| + |∑ o ∈ O, (W o - X o)| := abs_add_le _ _
    _ ≤ (∑ o ∈ (I ×ˢ S) \ O, Λ o) + ∑ o ∈ O, E * Λ o := add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => hW' o))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => hW o))
    _ = _ := by rw [← Finset.mul_sum, add_comm]

/-- Integrating a good-event comparison and its exceptional majorants. -/
theorem mass_integrate_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Set Ω} (hG : MeasurableSet G) {f g H : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hH : Integrable H P)
    (hH₀ : ∀ ω, 0 ≤ H ω)
    (hgood : ∀ ω ∈ G, |f ω - g ω| ≤ H ω)
    {A B : ℝ} (hA : ∫ ω in Gᶜ, |f ω| ∂P ≤ A) (hB : ∫ ω in Gᶜ, |g ω| ∂P ≤ B) :
    |(∫ ω, f ω ∂P) - ∫ ω, g ω ∂P| ≤ (∫ ω, H ω ∂P) + (A + B) := by
  rw [← integral_sub hf hg]
  have hi : Integrable (fun ω => |f ω - g ω|) P := (hf.sub hg).abs
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_add_compl hG hi]
  apply add_le_add
  · exact (setIntegral_mono_on hi.integrableOn hH.integrableOn hG hgood).trans
      (setIntegral_le_integral hH (ae_of_all _ hH₀))
  · calc
      _ ≤ ∫ ω in Gᶜ, |f ω| + |g ω| ∂P :=
        integral_mono hi.integrableOn (hf.abs.add hg.abs).integrableOn (fun ω => abs_sub _ _)
      _ = (∫ ω in Gᶜ, |f ω| ∂P) + ∫ ω in Gᶜ, |g ω| ∂P :=
        integral_add hf.abs.integrableOn hg.abs.integrableOn
      _ ≤ _ := add_le_add hA hB

/-- The expected absolute lag sum restricted to the exceptional samples. -/
theorem mass_lag_sum_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {J : Type*} (I : Finset J) (G : Set Ω) (hG : MeasurableSet G)
    {f : J → Ω × ℝ → ℝ} (hf : ∀ i ∈ I, Measurable (f i))
    {T M a : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hi : ∀ i ∈ I, Integrable (fun ω => ∫ b in (-T)..T, f i (ω, b)) P)
    (h : ∀ i ∈ I, ∀ b ∈ Ioc (-T) T, eLpNorm (fun ω => f i (ω, b)) 2 P ≤ ENNReal.ofReal M) :
    ∫ ω in Gᶜ, |a * ∑ i ∈ I, ∫ b in (-T)..T, f i (ω, b)| ∂P ≤
      a * I.card * ((2 * T) * (M * Real.sqrt (P.real Gᶜ))) := by
  have hm (i : J) (hi' : i ∈ I) := mass_lag_setIntegral_abs_le hG.compl (hf i hi') hT hM (h i hi')
  have hI : Integrable (fun ω => ∑ i ∈ I, ∫ b in (-T)..T, f i (ω, b)) P := integrable_finsetSum _ hi
  simp_rw [abs_mul, abs_of_nonneg ha]
  rw [integral_const_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    _ ≤ ∫ ω in Gᶜ, ∑ i ∈ I, |∫ b in (-T)..T, f i (ω, b)| ∂P :=
      integral_mono hI.abs.integrableOn (integrable_finsetSum _ (fun i hi' => (hi i
      hi').abs.integrableOn))
        (fun ω => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ I, ∫ ω in Gᶜ, |∫ b in (-T)..T, f i (ω, b)| ∂P :=
      integral_finsetSum _ (fun i hi' => (hi i hi').abs.integrableOn)
    _ ≤ _ := (Finset.sum_le_sum hm).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul])

end FPPCurvature
