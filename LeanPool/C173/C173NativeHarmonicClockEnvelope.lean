/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeHarmonicModeLaw
public import LeanPool.C173.C173NativeHomogeneousLikelihood
public import LeanPool.C173.C173HarmonicGraphReadout
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Exponential-square bounds under the actual fixed-window harmonic law -/
@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace C173.Call47
open Pathwise RootDensity

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

private theorem continuous_radiusSq : Continuous (radiusSq : (ι → ℝ) → ℝ) := by
  unfold radiusSq
  fun_prop

private theorem radiusSq_nonneg (x : ι → ℝ) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Exponential-square integrability follows directly from the true Gibbs
density, with the coercivity margin left explicit. -/
theorem integrable_exp_radiusSq_harmonic_gibbs (K : ι → ι → ℝ) {T m β : ℝ}
    (hT : 0 < T) (hβ : β < m / T)
    (hco : ∀ x, m * radiusSq x ≤ quarticPotential 0 0 K x) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (β * radiusSq x)) (gibbsMeasure 0 0 K T) := by
  let Z := gibbsNormalizer 0 0 K T
  let ρ (x : ι → ℝ) := gibbsWeight 0 0 K T x / Z
  have hρ : Measurable ρ := ((continuous_gibbsWeight 0 0 K T).div_const Z).measurable
  have hZ : 0 ≤ Z := integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hρ₀ (x : ι → ℝ) : 0 ≤ ρ x := div_nonneg (Real.exp_nonneg _) hZ
  have hδ : 0 < m/T - β := sub_pos.mpr hβ
  have hGauss : Integrable (fun x : ι → ℝ ↦ Real.exp (-(m/T - β) * radiusSq x)) := by
    rw [volume_pi]
    simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
      Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
        (fun _ ↦ integrable_exp_neg_mul_sq hδ)
  have hInt : Integrable (fun x : ι → ℝ ↦
      Real.exp (-(quarticPotential 0 0 K x / T) + β * radiusSq x) / Z) := by
    apply (hGauss.div_const Z).mono'
    · have hPot : Continuous (quarticPotential 0 0 K) := by unfold quarticPotential; fun_prop
      exact ((Real.continuous_exp.comp
        (((hPot.div_const T).neg).add (continuous_radiusSq.const_mul β))).div_const
          Z).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hZ)]
      apply div_le_div_of_nonneg_right _ hZ
      apply Real.exp_le_exp.mpr
      have hh : (m/T) * radiusSq x ≤ quarticPotential 0 0 K x / T := by
        calc
          _ = (m * radiusSq x)/T := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (hco x) hT.le
      calc
        -(quarticPotential 0 0 K x / T) + β * radiusSq x ≤
            -((m/T) * radiusSq x) + β * radiusSq x :=
          add_le_add (neg_le_neg hh) le_rfl
        _ = -(m/T - β) * radiusSq x := by ring
  change Integrable _ (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
  rw [integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul]
  convert hInt using 1
  funext x
  simp only [ρ, gibbsWeight, div_mul_eq_mul_div, ← Real.exp_add, neg_div]

/-- All fixed-time evaluations of the actual harmonic state segment
have its initial Gibbs law. Compare the exact one-date Gaussian vectors
in a complete orthonormal eigenbasis, then invert that basis map. -/
theorem native_harmonic_eval_stationary [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (t : Horizon H) :
    HasLaw (fun p : StatePath ι H ↦ p t) (gibbsMeasure 0 0 K T)
      (P.map (path.stateSegment H)) := by
  classical
  let B := hK.isHermitian.eigenvectorBasis
  let v (i : ι) : ι → ℝ := ⇑(B i)
  let rate (i : ι) : ℝ := hK.isHermitian.eigenvalues i
  let S := harmonicModeCovariance T v rate (fun _ ↦ 0)
  let U (y : EuclideanSpace ℝ ι) : ι → ℝ := WithLp.ofLp (B.repr.symm y)
  have hU : Measurable U :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).continuous.comp
      B.repr.symm.continuous).measurable
  have hL (x : ι → ℝ) : WithLp.toLp 2 (fun i ↦ Call27.linearMode (v i) x) =
      B.repr (WithLp.toLp 2 x) := by
    ext i
    change Call27.linearMode (v i) x = B.repr (WithLp.toLp 2 x) i
    rw [B.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Call27.linearMode, v, star_trivial, dotProduct]
    exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
  have hMode (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
      HasLaw (fun w ↦ WithLp.toLp 2 (fun i ↦ Call27.linearMode (v i) (path.state s w)))
        (multivariateGaussian 0 S) P := by
    have h := native_harmonic_mode_law K hK hT path hind hH v rate (fun _ ↦ s)
      (fun i ↦ hK.isHermitian.mulVec_eigenvectorBasis i) (fun i ↦ hK.eigenvalues_pos i)
      (fun _ ↦ hs)
    have hCov : harmonicModeCovariance T v rate (fun _ ↦ s) = S := by
      ext i j
      simp only [S, harmonicModeCovariance, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
    rw [← hCov]
    exact h
  have hMap (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
      P.map (path.state s) = (multivariateGaussian 0 S).map U := by
    have hu := (hasLaw_map hU.aemeasurable).fun_comp (hMode s hs)
    apply (hu.congr ?_).map_eq
    exact Eventually.of_forall fun w ↦ by
      change path.state s w =
        U (WithLp.toLp 2 (fun i ↦ Call27.linearMode (v i) (path.state s w)))
      exact ((congrArg U (hL (path.state s w))).trans (by
        simp only [U, LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp])).symm
  have hH' : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hs0 : (0 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨le_rfl, H.coe_nonneg⟩
  have hLaw : HasLaw (path.state t) (gibbsMeasure 0 0 K T) P :=
    ⟨(path.state_measurable t t.property.1).aemeasurable,
      (hMap t t.property).trans ((hMap 0 hs0).symm.trans path.state_initial.map_eq)⟩
  have hE : Measurable (fun p : StatePath ι H ↦ p t) := (continuous_eval_const t).measurable
  refine ⟨hE.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hE.aemeasurable (path.stateSegment_aemeasurable hH')]
  apply (hLaw.congr ?_).map_eq
  filter_upwards [path.stateSegment_ae_extend hH'] with w hw
  simpa only [Function.comp_apply, extendPath, projIcc_val] using hw t t.property

/-- A deterministic probability clock on the actual harmonic path admits
an exponential-square average at the same one-time Gibbs threshold. In
particular the clock may put atoms on both physical endpoints. -/
theorem integrable_exp_native_clock_energy [DecidableEq ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T β : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hβ : β < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (clock : Measure (Horizon H)) [IsProbabilityMeasure clock] :
    Integrable (fun p : StatePath ι H ↦
      Real.exp (β * ∫ t, radiusSq (p t) ∂clock)) (P.map (path.stateSegment H)) := by
  let K := harmonicGraphMatrix G α κ
  let Q := P.map (path.stateSegment H)
  let F (p : StatePath ι H) (t : Horizon H) := Real.exp (β * radiusSq (p t))
  have hEval (t : Horizon H) : HasLaw (fun p : StatePath ι H ↦ p t) (gibbsMeasure 0 0 K T) Q :=
    native_harmonic_eval_stationary K (harmonicGraphMatrix_posDef G hα hκ) hT path hind hH t
  have hβ' : β < (α/2)/T := by simpa only [div_div] using hβ
  have hGibbs := integrable_exp_radiusSq_harmonic_gibbs K hT hβ'
    (harmonicGraphMatrix_coercive G α hκ)
  have hExp : Continuous (fun x : ι → ℝ ↦ Real.exp (β * radiusSq x)) :=
    Real.continuous_exp.comp (continuous_radiusSq.const_mul β)
  have hF : Continuous (Function.uncurry F) := hExp.comp continuous_eval
  have hJoint : Integrable (Function.uncurry F) (Q.prod clock) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun t ↦ (hEval t).integrable_comp hGibbs), ?_⟩
    have he (t : Horizon H) : (∫ p, ‖F p t‖ ∂Q) =
        ∫ x, Real.exp (β * radiusSq x) ∂gibbsMeasure 0 0 K T := by
      simp_rw [F, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact (hEval t).integral_comp hExp.aestronglyMeasurable
    rw [show (fun t : Horizon H ↦ ∫ p, ‖Function.uncurry F (p, t)‖ ∂Q) =
      (fun _ ↦ ∫ x, Real.exp (β * radiusSq x) ∂gibbsMeasure 0 0 K T) from funext he]
    exact integrable_const _
  have hm : AEStronglyMeasurable (fun p : StatePath ι H ↦
      Real.exp (β * ∫ t, radiusSq (p t) ∂clock)) Q := by
    have hc : Continuous (fun pt : StatePath ι H × Horizon H ↦ radiusSq (pt.1 pt.2)) :=
      continuous_radiusSq.comp continuous_eval
    have h := hc.aestronglyMeasurable.integral_prod_right' (μ := Q) (ν := clock)
    exact Real.continuous_exp.comp_aestronglyMeasurable (h.const_mul β)
  refine hJoint.integral_prod_left.mono' hm (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hc : Continuous (fun t : Horizon H ↦ β * radiusSq (p t)) :=
    (continuous_radiusSq.comp (map_continuous p)).const_mul β
  have hfi : Integrable (fun t : Horizon H ↦ β * radiusSq (p t)) clock :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun t : Horizon H ↦ Real.exp (β * radiusSq (p t))) clock :=
    (hExp.comp (map_continuous p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ ↦ mem_univ _)) hfi hgi

end C173.Call47
