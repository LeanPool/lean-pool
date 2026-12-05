/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerSmoothResponse
public import LeanPool.C187.C187PassBMehlerTestInverse

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Exact smooth Pass B response inversion by absolute time-space Fubini. -/

@[expose] public section

namespace C187.PassB.ResponseTimeWeight

open Filter MeasureTheory Set
open Mehler
open scoped ContDiff Distributions Topology

noncomputable section

/-- The literal signed differentiated Gaussian response in Eq. (19). -/
def translatedResponse (ωx ωy δ : ℝ) (k : ℕ) (f : KatoPlane → ℝ) (a : KatoPlane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), weight ωx δ k t *
    ∫ p, mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t)
      (mehlerCenter ωx ωy t a - p) * f p

/-- Integrate the positive-time Mehler orbit against the exact response weight. -/
def weightedSpatialOrbit (ωx ωy δ : ℝ) (k : ℕ) (g : KatoPlane → ℝ) (a : KatoPlane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), weight ωx δ k t * spatialOrbit ωx ωy g t a

theorem translatedResponse_eq_weightedSpatialOrbit_of_smooth {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (k : ℕ) {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j l, ∃ M : ℝ, ∀ p, ‖endpointJet j l f p‖ ≤ M) :
    translatedResponse ωx ωy δ k f = weightedSpatialOrbit ωx ωy δ k (endpointJet k 2 f) := by
  funext a
  unfold translatedResponse weightedSpatialOrbit
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change weight ωx δ k t * (∫ p, mehlerMixedGaussianDerivative k
    (scale ωx t) (scale ωy t) (mehlerCenter ωx ωy t a - p) * f p) =
    weight ωx δ k t * spatialOrbit ωx ωy (endpointJet k 2 f) t a
  rw [integral_mixedGaussian_eq_applyKernel_endpointJet hx hy ht hf hb,
    spatialOrbit, ite_eq_left (show 0 < t from ht)]

private theorem integrable_weight_of_positive_damping {ωx δ : ℝ}
    (hx : 0 < ωx) (hδ : 0 < δ) (k : ℕ) :
    IntegrableOn (weight ωx δ k) (Ioi (0 : ℝ)) := by
  have hm : Continuous (weight ωx δ k) := by
    unfold weight scale
    fun_prop
  refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul ((2 * ωx)⁻¹ ^ k))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have hs := scale_pos hx ht
  have hscale : scale ωx t ≤ (2 * ωx)⁻¹ := by
    unfold scale
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)
  change ‖weight ωx δ k t‖ ≤ (2 * ωx)⁻¹ ^ k * Real.exp (-δ * t)
  rw [weight, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hs.le _))]
  calc
    _ ≤ Real.exp (-δ * t) * (2 * ωx)⁻¹ ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hscale k) (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

private theorem measurable_spatialOrbit_joint (ωx ωy : ℝ)
    {g : KatoPlane → ℝ} (hg : Measurable g) :
    Measurable (fun q : ℝ × KatoPlane => spatialOrbit ωx ωy g q.1 q.2) := by
  have hm : Measurable (fun p : (ℝ × KatoPlane) × KatoPlane =>
      kernel ωx ωy p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 * g p.2) := by
    unfold kernel axis density drift scale
    fun_prop
  have hk : Measurable (fun q : ℝ × KatoPlane =>
      applyKernel ωx ωy g q.1 q.2.1 q.2.2) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hs : MeasurableSet {q : ℝ × KatoPlane | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  have H := @Measurable.ite (ℝ × KatoPlane) ℝ _ _ _ _ (fun q => 0 < q.1)
    (fun q => inferInstanceAs (Decidable (0 < q.1))) hs hk (hg.comp measurable_snd)
  simpa only [spatialOrbit, ite_apply, Function.comp_apply] using H

private theorem norm_spatialOrbit_le {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {g : KatoPlane → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ a, ‖g a‖ ≤ M)
    (t : ℝ) (a : KatoPlane) : ‖spatialOrbit ωx ωy g t a‖ ≤ M := by
  by_cases ht : 0 < t
  · rw [spatialOrbit, ite_eq_left ht]
    exact norm_applyKernel_le hx hy ht hg hb a
  · rw [spatialOrbit, ite_eq_right ht]
    exact hb a

/-- Absolute integrability against the product of positive time and Lebesgue
displacement measure for every compact smooth test of a bounded datum. -/
theorem integrable_weightedOrbit_mul_test {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) {g : KatoPlane → ℝ}
    (hg : Measurable g) {M : ℝ} (hb : ∀ a, ‖g a‖ ≤ M) (φ : SpatialTest) :
    Integrable (fun q : ℝ × KatoPlane => weight ωx δ k q.1 *
      (spatialOrbit ωx ωy g q.1 q.2 * φ q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hw : Continuous (weight ωx δ k) := by unfold weight scale; fun_prop
  have hφ : Integrable (φ : KatoPlane → ℝ) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hprod := ((integrable_weight_of_positive_damping hx hδ k).norm.const_mul M).mul_prod hφ.norm
  have hm : Measurable (fun q : ℝ × KatoPlane => weight ωx δ k q.1 *
      (spatialOrbit ωx ωy g q.1 q.2 * φ q.2)) :=
    (hw.measurable.comp measurable_fst).mul
      ((measurable_spatialOrbit_joint ωx ωy hg).mul (φ.continuous.measurable.comp measurable_snd))
  refine hprod.mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro q
  change ‖weight ωx δ k q.1 * (spatialOrbit ωx ωy g q.1 q.2 * φ q.2)‖ ≤
    (M * ‖weight ωx δ k q.1‖) * ‖φ q.2‖
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖weight ωx δ k q.1‖ * (M * ‖φ q.2‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_spatialOrbit_le hx hy hg hb q.1 q.2) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

private theorem locallyIntegrable_weightedSpatialOrbit {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) {g : KatoPlane → ℝ}
    (hg : Measurable g) {M : ℝ} (hb : ∀ a, ‖g a‖ ≤ M) :
    LocallyIntegrable (weightedSpatialOrbit ωx ωy δ k g) volume := by
  have hw : Continuous (weight ωx δ k) := by unfold weight scale; fun_prop
  have hF : Measurable (fun q : KatoPlane × ℝ =>
      weight ωx δ k q.2 * spatialOrbit ωx ωy g q.2 q.1) :=
    (hw.measurable.comp measurable_snd).mul
      ((measurable_spatialOrbit_joint ωx ωy hg).comp (measurable_snd.prodMk measurable_fst))
  have hm : Measurable (weightedSpatialOrbit ωx ωy δ k g) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  let B : ℝ := ∫ t in Ioi (0 : ℝ), M * ‖weight ωx δ k t‖
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hb 0)
  have hB : 0 ≤ B := integral_nonneg (fun _ => mul_nonneg hM0 (norm_nonneg _))
  refine (locallyIntegrable_const B).mono hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro a
  rw [Real.norm_of_nonneg hB]
  refine norm_integral_le_of_norm_le ((integrable_weight_of_positive_damping hx hδ
      k).norm.const_mul M)
    (ae_of_all _ ?_)
  intro t
  change ‖weight ωx δ k t * spatialOrbit ωx ωy g t a‖ ≤ M * ‖weight ωx δ k t‖
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (norm_spatialOrbit_le hx hy hg hb t a) (norm_nonneg _)

/-- Absolute time-space Fubini on a compact smooth test with bounded endpoint
data. The right side uses the exact tested orbit from the time inversion. -/
theorem weightedSpatialOrbit_pairing {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) {g : KatoPlane → ℝ}
    (hg : Measurable g) {M : ℝ} (hb : ∀ a, ‖g a‖ ≤ M) (φ : SpatialTest) :
    (∫ a, weightedSpatialOrbit ωx ωy δ k g a * φ a) =
      weightedResponse ωx δ k (spatialOrbitPairing ωx ωy g φ) := by
  let F (t : ℝ) (a : KatoPlane) := weight ωx δ k t * (spatialOrbit ωx ωy g t a * φ a)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_weightedOrbit_mul_test hx hy hδ k hg hb φ
  have hKato := tendsto_planarKato_of_bounded hb
  calc
    _ = ∫ a, ∫ t in Ioi (0 : ℝ), F t a := by
      apply integral_congr_ae
      apply ae_of_all
      intro a
      change (∫ t in Ioi (0 : ℝ), weight ωx δ k t * spatialOrbit ωx ωy g t a) * φ a = _
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by unfold F; ring
    _ = ∫ t in Ioi (0 : ℝ), ∫ a, F t a := (integral_integral_swap hi).symm
    _ = _ := by
      unfold weightedResponse
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _ht
      change (∫ a, F t a) = weight ωx δ k t * spatialOrbitPairing ωx ωy g φ t
      rw [spatialOrbitPairing_eval hx hy hg hKato φ t]
      exact integral_const_mul _ _

/-- Proposition 6's finite adjoint polynomial and factorial for the literal
Eq. (19) response of smooth data with bounded derivatives. The equality is
tested in the canonical Lebesgue distribution pairing. -/
theorem translatedResponse_smooth_inverse_distribution {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) {f : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ j l, ∃ M : ℝ, ∀ p, ‖endpointJet j l f p‖ ≤ M)
    (φ : SpatialTest) :
    Distribution.ofFun ⊤ (translatedResponse ωx ωy δ k f) volume ⊤
      (dualFactors ωx δ (spatialTestAdjoint ωx ωy) (k + 1) φ) =
      (k.factorial : ℝ) * Distribution.ofFun ⊤ (endpointJet k 2 f) volume ⊤ φ := by
  let g := endpointJet k 2 f
  let ψ := dualFactors ωx δ (spatialTestAdjoint ωx ωy) (k + 1) φ
  have hg : Measurable g := (smooth_endpointJet hf k 2).continuous.measurable
  obtain ⟨M, hM⟩ := hb k 2
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hlocal : LocallyIntegrable g volume := (locallyIntegrable_const M).mono
    hg.aestronglyMeasurable (ae_of_all _ fun a => by rw [Real.norm_of_nonneg hM0]; exact hM a)
  have hOrb := locallyIntegrable_weightedSpatialOrbit hx hy hδ k hg hM
  change Distribution.ofFun ⊤ (translatedResponse ωx ωy δ k f) volume ⊤ ψ =
    (k.factorial : ℝ) * Distribution.ofFun ⊤ g volume ⊤ φ
  rw [translatedResponse_eq_weightedSpatialOrbit_of_smooth hx hy k hf hb,
    Distribution.ofFun_apply (hOrb.locallyIntegrableOn _),
    Distribution.ofFun_apply (hlocal.locallyIntegrableOn _)]
  have hleft : (∫ a, ψ a • weightedSpatialOrbit ωx ωy δ k g a) =
      ∫ a, weightedSpatialOrbit ωx ωy δ k g a * ψ a :=
    integral_congr_ae (ae_of_all _ fun a => by
      change ψ a • weightedSpatialOrbit ωx ωy δ k g a =
        weightedSpatialOrbit ωx ωy δ k g a * ψ a
      rw [smul_eq_mul, mul_comm])
  have hright : (∫ a, φ a • g a) = ∫ a, g a * φ a :=
    integral_congr_ae (ae_of_all _ fun a => by
      change φ a • g a = g a * φ a
      rw [smul_eq_mul, mul_comm])
  rw [hleft, hright, weightedSpatialOrbit_pairing hx hy hδ k hg hM ψ]
  exact weightedResponse_inverse_spatialOrbit hx hy hδ k hg (tendsto_planarKato_of_bounded hM) φ

end
end C187.PassB.ResponseTimeWeight
