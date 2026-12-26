/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.NativeBins
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact extension of the original exponential kernel to compactified
rate and duration, with Rate 0→δ∞ and Rate ∞→δ0. The interior kernel
is the CP49 positive exponential, not a new surrogate. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory U12B203
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section




/-- Unit-rate positive exponential measure used as the common source of scaled waiting times. -/
def expSeed : Measure ℝ := positiveExp 1

instance expSeed_probability : IsProbabilityMeasure expSeed := positive_exp_probability 1 one_pos

theorem positiveExp_pos_ae (lam : ℝ) : ∀ᵐ s ∂positiveExp lam,0<s := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioi

theorem expSeed_rescale (lam : ℝ) (hlam : 0 < lam) :
    expSeed.map (fun s=>s/lam)=positiveExp lam := by
  let P := expSeed.map (fun s=>s/lam)
  let Q := positiveExp lam
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.div_const lam).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure Q := positive_exp_probability lam hlam
  apply Measure.ext_of_Iic P Q
  intro a
  have comp (M : Measure ℝ) [IsProbabilityMeasure M] : M (Iic a)=1-M (Ioi a) := by
    rw [←compl_Ioi,measure_compl measurableSet_Ioi,measure_univ]
    exact measure_ne_top _ _
  rw [comp P,comp Q]
  congr 1
  have setEq : (fun s : ℝ=>s/lam) ⁻¹' Ioi a=Ioi (lam*a) := by
    ext s
    simp [lt_div_iff₀ hlam,mul_comm]
  change (expSeed.map (fun s=>s/lam)) (Ioi a)=positiveExp lam (Ioi a)
  have m : Measurable (fun s : ℝ=>s/lam) := measurable_id.div_const lam
  rw [Measure.map_apply m measurableSet_Ioi,setEq]
  by_cases a0 : 0≤a
  · unfold expSeed
    rw [positive_exp_tail 1 one_pos _ (mul_nonneg hlam.le a0),positive_exp_tail lam hlam a a0]
    ring_nf
  · have a' : a<0 := lt_of_not_ge a0
    have v : lam*a<0 := mul_neg_of_pos_of_neg hlam a'
    have p : ∀ᵐ s ∂expSeed,s∈Ioi (lam*a) :=
      (positiveExp_pos_ae 1).mono (fun _ z=>v.trans z)
    have q : ∀ᵐ s ∂Q,s∈Ioi a :=
      (positiveExp_pos_ae lam).mono (fun _ z=>a'.trans z)
    exact ((mem_ae_iff_prob_eq_one measurableSet_Ioi).mp p).trans
      ((mem_ae_iff_prob_eq_one measurableSet_Ioi).mp q).symm

/-- Convert the seed time to an extended nonnegative real and divide by the rate coordinate. -/
def scaledTime (p : ℝ≥0∞ × ℝ) : ℝ≥0∞ := ENNReal.ofReal p.2 / p.1

theorem scaledTime_measurable : Measurable scaledTime := by
  unfold scaledTime
  exact measurable_snd.ennreal_ofReal.div measurable_fst

theorem scaledTime_continuous_rate (s : ℝ) : Continuous (fun r=>scaledTime (r,s)) := by
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp continuous_inv

/-- Distribution of a unit exponential seed divided by a fixed compactified rate. -/
def compactExp (r : ℝ≥0∞) : Measure ℝ≥0∞ := expSeed.map (fun s=>scaledTime (r,s))

theorem compactExp_probability (r : ℝ≥0∞) : IsProbabilityMeasure (compactExp r) :=
  (Measure.isProbabilityMeasure_map_iff
    (scaledTime_measurable.comp (measurable_const.prodMk
      measurable_id)).aemeasurable).mpr inferInstance

theorem compactExp_zero : compactExp 0=Measure.dirac ∞ := by
  have eq : (fun s=>scaledTime (0,s))=ᵐ[expSeed] fun _=>∞ := by
    filter_upwards [positiveExp_pos_ae 1] with s hs
    simp [scaledTime,ENNReal.div_zero,ENNReal.ofReal_ne_zero_iff.mpr hs]
  rw [compactExp,Measure.map_congr eq,Measure.map_const,measure_univ,one_smul]

theorem compactExp_top : compactExp ∞=Measure.dirac 0 := by
  have eq : (fun s=>scaledTime (∞,s))=fun _=>0 := by
    funext s
    simp [scaledTime]
  rw [compactExp,eq,Measure.map_const,measure_univ,one_smul]

theorem compactExp_interior (r : ℝ) (rp : 0 < r) :
    compactExp (ENNReal.ofReal r)=(positiveExp r).map ENNReal.ofReal := by
  have m : Measurable (fun s : ℝ=>s/r) := measurable_id.div_const r
  rw [←expSeed_rescale r rp,Measure.map_map ENNReal.measurable_ofReal m]
  unfold compactExp
  congr 1
  funext s
  exact (ENNReal.ofReal_div_of_pos rp).symm

/-- Bounded continuous test against the compact exponential kernel.
Pointwise scaling continuity and the literal seed dominate the integral. -/
theorem compactExp_test_continuous (g : ℝ≥0∞ →ᵇ ℝ) :
    Continuous (fun r=>∫ s,g (scaledTime (r,s)) ∂expSeed) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>‖g‖)
  · exact Eventually.of_forall (fun u=>(g.continuous.measurable.comp
      (scaledTime_measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun u=>Eventually.of_forall fun s=>g.norm_coe_le_norm _)
  · exact integrable_const _
  · exact Eventually.of_forall (fun s=>(g.continuous.comp
      (scaledTime_continuous_rate s)).continuousAt.tendsto)

/-- Average a bounded continuous test against the scaled exponential law as a function of its
rate. -/
def expTest (g : ℝ≥0∞ →ᵇ ℝ) : ℝ≥0∞ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨_,compactExp_test_continuous g⟩

/-- Mix the scaled exponential times by sampling a rate from the finite mixing measure. -/
def compactMixture (η : FiniteMeasure ℝ≥0∞) : FiniteMeasure ℝ≥0∞ :=
  ⟨((η : Measure ℝ≥0∞).prod expSeed).map scaledTime,inferInstance⟩

theorem compactMixture_apply (η : FiniteMeasure ℝ≥0∞) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    (compactMixture η : Measure ℝ≥0∞) D=∫⁻ r,compactExp r D ∂(η : Measure ℝ≥0∞) := by
  change (((η : Measure ℝ≥0∞).prod expSeed).map scaledTime) D=_
  rw [Measure.map_apply scaledTime_measurable mD,Measure.prod_apply
    (mD.preimage scaledTime_measurable)]
  congr 1
  funext r
  have h : Measurable (fun s : ℝ=>scaledTime (r,s)) :=
    scaledTime_measurable.comp (measurable_const.prodMk measurable_id)
  rw [compactExp,Measure.map_apply h mD]
  rfl

theorem compactMixture_test (η : FiniteMeasure ℝ≥0∞) (g : ℝ≥0∞ →ᵇ ℝ) :
    (∫ t,g t ∂(compactMixture η : Measure ℝ≥0∞))=∫ r,expTest g r ∂(η : Measure ℝ≥0∞) := by
  let μ : Measure ℝ≥0∞ := η
  change (∫ t,g t ∂(μ.prod expSeed).map scaledTime)=_
  rw [integral_map scaledTime_measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  have M : Measurable (fun p=>g (scaledTime
    p)) := g.continuous.measurable.comp scaledTime_measurable
  have I : Integrable (fun p=>g (scaledTime p)) (μ.prod expSeed) := by
    apply (integrable_const ‖g‖).mono' M.aestronglyMeasurable
    exact Eventually.of_forall (fun p=>g.norm_coe_le_norm _)
  exact integral_prod _ I

theorem compactMixture_continuous : Continuous compactMixture := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  simp_rw [compactMixture_test]
  exact FiniteMeasure.continuous_iff_forall_continuous_integral.mp
    (continuous_id : Continuous (id : FiniteMeasure ℝ≥0∞→FiniteMeasure ℝ≥0∞)) (expTest g)

theorem compactMixture_mass (η : FiniteMeasure ℝ≥0∞) :
    (compactMixture η : Measure ℝ≥0∞) Set.univ=(η : Measure ℝ≥0∞) Set.univ := by
  rw [compactMixture_apply η MeasurableSet.univ]
  simp only [(compactExp_probability _).measure_univ,lintegral_one]

end
end U12B223
