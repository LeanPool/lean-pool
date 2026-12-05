/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

import all LeanPool.C187.C187WeakAdditive
public import LeanPool.C187.C187MehlerRoughResponseContinuous
public import LeanPool.C187.C187MehlerRoughSignedLimit
public import LeanPool.C187.C187KatoMollificationJets
public import LeanPool.C187.C187KatoAdditive
public import LeanPool.C187.C187PassBMehlerSmoothInverse

/-! Pass the exact smooth inverse identity to the canonical rough Kato
distribution by compact response convergence and local L¹ convergence. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Distributions Topology

namespace C187.PassB

open Mehler ResponseTimeWeight

/-- The smooth compactly supported real test functions on the plane. -/
abbrev RoughMehlerPlaneTest := 𝓓((⊤ : TopologicalSpace.Opens KatoPlane), ℝ)
/-- The real distributions on the planar test-function space. -/
abbrev RoughMehlerPlaneDistribution := 𝓓'((⊤ : TopologicalSpace.Opens KatoPlane), ℝ)

/-- The distribution pairing a planar function with test functions against volume. -/
noncomputable def ofPlaneFun (f : KatoPlane → ℝ) : RoughMehlerPlaneDistribution :=
  Distribution.ofFun ⊤ f volume ⊤

theorem roughMehlerResponse_eq_translatedResponse (ωx ωy δ : ℝ) (k : ℕ)
    (w : KatoPlane → ℝ) :
    roughMehlerResponse ωx ωy δ k w = translatedResponse ωx ωy δ k w := by
  funext a
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0 < t := ht
  simp only [roughMehlerTimeIntegrand, signedMehlerJetPositive, ite_eq_left ht₀, signedMehlerJet]

private theorem tendsto_distribution_eval_of_local_L1
    {f : ℕ → KatoPlane → ℝ} {g : KatoPlane → ℝ}
    (hf : ∀ n, LocallyIntegrable (f n) volume) (hg : LocallyIntegrable g volume)
    (hL : ∀ R, Tendsto (fun n => ∫⁻ x in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |f n x - g x|) atTop (𝓝 0)) (φ : RoughMehlerPlaneTest) :
    Tendsto (fun n => ofPlaneFun (f n) φ) atTop (𝓝 (ofPlaneFun g φ)) := by
  obtain ⟨R, hφ⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : KatoPlane)
  obtain ⟨C, hC⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hbound (n : ℕ) :
      ‖ofPlaneFun (f n) φ - ofPlaneFun g φ‖ₑ ≤
        ENNReal.ofReal C * (∫⁻ x in closedBall (0 : KatoPlane) R, ENNReal.ofReal |f n x - g
            x|) := by
    unfold ofPlaneFun
    rw [Distribution.ofFun_apply ((hf n).locallyIntegrableOn _), Distribution.ofFun_apply
        (hg.locallyIntegrableOn _),
      ← integral_sub (φ.integrable_smul ((hf n).locallyIntegrableOn _)) (φ.integrable_smul
          (hg.locallyIntegrableOn _))]
    have hZero (x : KatoPlane) (hx : x ∉ closedBall (0 : KatoPlane) R) :
        φ x • f n x - φ x • g x = 0 := by
      have hz : φ x = 0 := by
        by_contra h
        exact hx (hφ (subset_tsupport _ h))
      rw [hz, zero_smul, zero_smul, sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm : AEMeasurable (fun x => ENNReal.ofReal |f n x - g x|)
        (volume.restrict (closedBall (0 : KatoPlane) R)) := by
      have hm₀ := ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).aemeasurable
      exact (ENNReal.continuous_ofReal.measurable.comp continuous_abs.measurable)
        |>.comp_aemeasurable (hm₀.mono_measure Measure.restrict_le_self)
    rw [← lintegral_const_mul'' _ hm]
    refine lintegral_mono (fun x => ?_)
    rw [← smul_sub, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul
        (abs_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hC x)) _
  have hc : Tendsto (fun n => ENNReal.ofReal C * (∫⁻ x in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |f n x - g x|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hL R) (Or.inr ENNReal.ofReal_ne_top)
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => bot_le) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).tendsto.comp h
  simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using hh

private theorem local_L1_of_compact_uniform {f : ℕ → KatoPlane → ℝ} {g : KatoPlane → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : ∀ K : Set KatoPlane, IsCompact K → TendstoUniformlyOn f g atTop K) (R : ℝ) :
    Tendsto (fun n => ∫⁻ x in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |f n x - g x|) atTop (𝓝 0) := by
  let K := closedBall (0 : KatoPlane) R
  have hu := h K (isCompact_closedBall _ _)
  have hDom := Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict K)
    (l := (atTop : Filter ℕ)) (F := fun n x => ENNReal.ofReal |f n x - g x|) (f := fun _ => 0)
    (fun _ => 1) (Eventually.of_forall (fun n => by fun_prop)) ?_ ?_ ?_
  · simpa only [lintegral_zero] using h
  · filter_upwards [hDom] with n hn
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_comm, Real.dist_eq] using (hn x hx).le)
  · rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact measure_closedBall_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have hh := (hu.tendsto_at hx).sub (tendsto_const_nhds (x := g x))
    have hA := (continuous_abs.tendsto (g x - g x)).comp hh
    have hE := (ENNReal.continuous_ofReal.tendsto |g x-g x|).comp hA
    simpa only [Function.comp_def, sub_self, abs_zero, ENNReal.ofReal_zero] using hE

private noncomputable def testDirectional (e : KatoPlane) (φ : RoughMehlerPlaneTest) :
    RoughMehlerPlaneTest :=
  TestFunction.lineDerivCLM ℝ e φ

private noncomputable def distDirectional (e : KatoPlane) (T : RoughMehlerPlaneDistribution) :
    RoughMehlerPlaneDistribution := Distribution.lineDerivCLM e T

private theorem distDirectional_iterate_eval (e : KatoPlane) (n : ℕ)
    (T : RoughMehlerPlaneDistribution)
    (φ : RoughMehlerPlaneTest) :
    ((distDirectional e)^[n]) T φ = (-1 : ℝ)^n * T (((testDirectional e)^[n]) φ) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Distribution.lineDerivCLM e (((distDirectional e)^[n]) T) φ = _
    rw [Distribution.lineDerivCLM_apply]
    change -((distDirectional e)^[n]) T (testDirectional e φ) = _
    rw [ih, Function.iterate_succ_apply (f := testDirectional e), pow_succ]
    ring

theorem tendsto_passBDistributionDerivative_katoMollification
    {w : KatoPlane → ℝ} (hw : Measurable w) (hLocal : LocallyIntegrable w volume)
    (k : ℕ) (φ : RoughMehlerPlaneTest) :
    Tendsto (fun n => passBDistributionDerivative k (ofPlaneFun (katoMollification w n)) φ) atTop
      (𝓝 (passBDistributionDerivative k (ofPlaneFun w) φ)) := by
  let F := fun n => katoMollification w n
  let ψ := ((testDirectional (0,1))^[2]) (((testDirectional (1,0))^[k]) φ)
  have hC (n : ℕ) : LocallyIntegrable (F n) volume :=
    (smooth_katoMollification hLocal n).continuous.locallyIntegrable
  have hEval (T : RoughMehlerPlaneDistribution) : passBDistributionDerivative k T φ =
      (-1 : ℝ)^k * T ψ := by
    change ((distDirectional (1,0))^[k]) (((distDirectional (0,1))^[2]) T) φ = _
    rw [distDirectional_iterate_eval, distDirectional_iterate_eval]
    norm_num only [neg_one_sq, one_mul]
    rfl
  simp only [hEval]
  exact (tendsto_distribution_eval_of_local_L1 hC hLocal (katoMollification_local_L1 hw hLocal)
      ψ).const_mul _

theorem roughMehlerResponse_inverse_distribution {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : RoughMehlerPlaneTest) :
    ofPlaneFun (roughMehlerResponse ωx ωy δ k w)
      (dualFactors ωx δ (spatialTestAdjoint ωx ωy) (k+1) φ) =
      (k.factorial : ℝ) * passBDistributionDerivative k (ofPlaneFun w) φ := by
  let F := fun n => katoMollification w n
  let R := fun w' => roughMehlerResponse ωx ωy δ k w'
  let ψ := dualFactors ωx δ (spatialTestAdjoint ωx ωy) (k+1) φ
  have hLocal := (locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato).1
  have hn (n : ℕ) : Continuous (R (F n)) :=
    continuous_roughMehlerResponse hx hy hδ k hk
      (measurable_probabilityTranslateAverage (katoBumpMeasure n) hw)
      (probabilityTranslateAverage_mem_planarKato (katoBumpMeasure n) hw hKato)
  have hC : Continuous (R w) := continuous_roughMehlerResponse hx hy hδ k hk hw hKato
  have hLeft := tendsto_distribution_eval_of_local_L1
    (fun n => (hn n).locallyIntegrable) hC.locallyIntegrable
    (local_L1_of_compact_uniform hn hC (fun _ hK =>
      katoMollification_tendstoUniformlyOn_roughMehlerResponse hw hKato k hk hx hy hδ hK)) ψ
  have hRight := (tendsto_passBDistributionDerivative_katoMollification hw hLocal k
      φ).const_mul (k.factorial : ℝ)
  have hEq (n : ℕ) : ofPlaneFun (R (F n)) ψ = (k.factorial : ℝ) * passBDistributionDerivative k
      (ofPlaneFun (F n)) φ := by
    dsimp only [F, R, ψ, ofPlaneFun]
    rw [roughMehlerResponse_eq_translatedResponse, passBDistributionDerivative_ofFun_smooth k
      (smooth_katoMollification hLocal n)]
    exact translatedResponse_smooth_inverse_distribution hx hy hδ k (smooth_katoMollification
        hLocal n)
      (bounded_endpointJet_katoMollification hw hKato n) φ
  exact tendsto_nhds_unique (hLeft.congr hEq) hRight

theorem exists_nonzero_roughMehlerResponse_of_not_ae_additive
    {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ)
    (k : ℕ) (hk : 2 ≤ k) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hNon : ¬ ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    ∃ a : KatoPlane, roughMehlerResponse ωx ωy δ k w a ≠ 0 := by
  by_contra! h
  have hR : roughMehlerResponse ωx ωy δ k w = 0 := funext h
  have hz : passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) = 0 := by
    ext φ
    have hEq := roughMehlerResponse_inverse_distribution hx hy hδ k hk hw hKato φ
    rw [hR] at hEq
    have hEq' : 0 = (k.factorial : ℝ) * passBDistributionDerivative k (ofPlaneFun w) φ := by
      simpa [ofPlaneFun] using hEq
    have hFac : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr k.factorial_pos).ne'
    exact (mul_eq_zero.mp hEq'.symm).resolve_left hFac
  exact hNon ((planarKato_distributionDerivative_eq_zero_iff_ae_additive k (by omega) hw
      hKato).mp hz)

end C187.PassB
