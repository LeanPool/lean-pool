/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.MeasurableTests

/-! Exact joint D0 finite-budget lower semicontinuity on the cone
H≤F needed by the selected spectral overlap. Bounded measurable
tests recover the genuine logarithm even on singular candidate
limits; a finite bound forces absolute continuity and integrability. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory U12B197
noncomputable section




open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Real Radon–Nikodym derivative of the second measure relative to the first, capped at one. -/
def subdensity (A B : Measure ℝ≥0∞) (x : ℝ≥0∞) : ℝ := min 1 ((B.rnDeriv A x).toReal)

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem subdensity_measurable (A B : Measure ℝ≥0∞) : Measurable (subdensity A B) :=
  measurable_const.min (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem subdensity_unit (A B : Measure ℝ≥0∞) (x : ℝ≥0∞) : subdensity A B x∈Icc 0 1 :=
  ⟨le_min zero_le_one ENNReal.toReal_nonneg,min_le_left _ _⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem subdensity_native {A B : Measure ℝ≥0∞} [IsFiniteMeasure A] (dom : B ≤ A) :
    subdensity A B=ᵐ[A] fun x=>(B.rnDeriv A x).toReal := by
  filter_upwards [Measure.rnDeriv_le_one_of_le dom] with x hx
  change B.rnDeriv A x≤1 at hx
  have z := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠∞) hx
  exact min_eq_right (by simpa using z)

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Negative log clipped above by the natural cutoff, taking the cutoff itself at zero. -/
def truncLog (n : ℕ) (q : ℝ) : ℝ := if q=0 then n else min n (-Real.log q)

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Variational payoff evaluated at the clipped negative-log test. -/
def truncPay (n : ℕ) (q : ℝ) : ℝ := 1+truncLog n q-q*Real.exp (truncLog n q)

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Nonnegative extended-real negative log, with infinite cost at zero. -/
def logPriceInv (q : ℝ) : ℝ≥0∞ := if q=0 then ∞ else ENNReal.ofReal (-Real.log q)

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem truncLog_bounds (n : ℕ) {q : ℝ} (qu : q ∈ Icc 0 1) : truncLog n q∈Icc 0 (n:ℝ) := by
  by_cases hz : q=0
  · simp [truncLog,hz]
  · simp only [truncLog,hz,ite_false,mem_Icc]
    exact ⟨le_min (Nat.cast_nonneg _) (neg_nonneg.mpr (Real.log_nonpos qu.1 qu.2)),min_le_left _ _⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem truncLog_measurable (n : ℕ) : Measurable (truncLog n) := by
  unfold truncLog
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (measurable_const.min Real.measurable_log.neg)

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem logPriceInv_measurable : Measurable logPriceInv := by
  unfold logPriceInv
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    Real.measurable_log.neg.ennreal_ofReal

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem truncPay_nonneg (n : ℕ) {q : ℝ} (qu : q ∈ Icc 0 1) : 0≤truncPay n q := by
  have U := truncLog_bounds n qu
  have cap : q*Real.exp (truncLog n q)≤1 := by
    by_cases hz : q=0
    · simp [hz]
    · have qp := qu.1.lt_of_ne (fun h=>hz h.symm)
      have e := Real.exp_le_exp.mpr (show truncLog n q≤-Real.log q by simp [truncLog,hz])
      have p := mul_le_mul_of_nonneg_left e qp.le
      rwa [Real.exp_neg,Real.exp_log qp,mul_inv_cancel₀ hz] at p
  unfold truncPay
  linarith [U.1]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem truncPay_tendsto {q : ℝ} (qu : q ∈ Icc 0 1) :
    Tendsto (fun n : ℕ=>ENNReal.ofReal (truncPay n q)) atTop (𝓝 (logPriceInv q)) := by
  by_cases hz : q=0
  · subst q
    simp only [truncPay,truncLog,logPriceInv,ite_true,zero_mul,sub_zero]
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  · have qp := qu.1.lt_of_ne (fun h=>hz h.symm)
    have e : ∀ᶠ n : ℕ in atTop, -Real.log q≤(n:ℝ) :=
      (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) _
    simp only [logPriceInv,hz,ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [e] with n hn
    simp [truncPay,truncLog,hz,min_eq_right hn,Real.exp_neg,Real.exp_log qp]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- A finite inherited continuous-test bound recovers the actual D0,
not merely a lower proxy. Domination is the physically proved
overlap order in the original S2 problem. -/
theorem d0Tests_recover_native (A B : FiniteMeasure ℝ≥0∞)
    (dom : (B : Measure ℝ≥0∞) ≤ (A : Measure ℝ≥0∞)) {z : ℝ} (z0 : 0 ≤ z)
    (bt : ∀ g : ℝ≥0∞→ᵇℝ,d0Test A B g≤z) :
    finiteLLR (A:Measure ℝ≥0∞) (B:Measure ℝ≥0∞) ∧
      logEntropy (A:Measure ℝ≥0∞) (B:Measure ℝ≥0∞)≤z := by
  let μ : Measure ℝ≥0∞ := A
  let ν : Measure ℝ≥0∞ := B
  let p := subdensity μ ν
  let U (n : ℕ) (x : ℝ≥0∞) := truncLog n (p x)
  let F (n : ℕ) (x : ℝ≥0∞) := 1+U n x
  let T (n : ℕ) (x : ℝ≥0∞) := truncPay n (p x)
  have punit (x : ℝ≥0∞) := subdensity_unit μ ν x
  have pm := subdensity_measurable μ ν
  have mU (n : ℕ) : Measurable (U n) := (truncLog_measurable n).comp pm
  have mF (n : ℕ) : Measurable (F n) := measurable_const.add (mU n)
  have fn (n : ℕ) (x : ℝ≥0∞) : F n x∈Icc 1 (1+(n:ℝ)) := by
    have hh := truncLog_bounds n (punit x)
    exact ⟨by dsimp [F];linarith [hh.1],by dsimp [F];linarith [hh.2]⟩
  have mn (n : ℕ) : Measurable (T n) :=
    (mF n).sub (pm.mul (Real.continuous_exp.measurable.comp (mU n)))
  have bnd (n : ℕ) : (∫⁻ x,ENNReal.ofReal (T n x) ∂μ)≤ENNReal.ofReal z := by
    let Y (x : ℝ≥0∞) := Real.exp (F n x-1)
    have my : Measurable Y := Real.continuous_exp.measurable.comp ((mF n).sub measurable_const)
    have iF : Integrable (F n) μ := by
      apply (integrable_const (1+(n:ℝ))).mono' (mF n).aestronglyMeasurable
      exact Eventually.of_forall (fun
        x=>by rw [Real.norm_of_nonneg (zero_le_one.trans (fn n x).1)];exact (fn n x).2)
    have iY : Integrable Y ν := by
      apply (integrable_const (Real.exp (n:ℝ))).mono' my.aestronglyMeasurable
      refine Eventually.of_forall (fun x=>?_ )
      have B := (fn n x).2
      change ‖Real.exp (F n x-1)‖≤Real.exp (n:ℝ)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith)
    have nat := subdensity_native dom
    have dy : Integrable (fun x=>p x*Y x) μ := by
      apply Integrable.congr ((integrable_rnDeriv_smul_iff dom.absolutelyContinuous).mpr iY)
      exact nat.symm.mono (fun _ h=>congrArg (fun t=>t*Y _) h)
    have hp : (∫ x,p x*Y x ∂μ)=∫ x,Y x ∂ν := by
      calc
        _=∫ x,(ν.rnDeriv μ x).toReal*Y x ∂μ := integral_congr_ae
          (nat.mono fun _ h=>congrArg (fun t=>t*Y _) h)
        _=_ := integral_toReal_rnDeriv_mul dom.absolutelyContinuous
    have e : T n = fun x=>F n x-p x*Y x := by
      funext x
      have v : F n x-1=U n x := by unfold F;ring
      unfold Y
      rw [v]
      rfl
    have nen : 0≤ᵐ[μ] T n := Eventually.of_forall (fun x=>truncPay_nonneg n (punit x))
    have IT : Integrable (T n) μ := e.symm ▸ iF.sub dy
    rw [←ofReal_integral_eq_lintegral_ofReal IT nen,e,integral_sub iF dy,hp]
    exact ENNReal.ofReal_le_ofReal (d0Tests_give_bounded_measurable A B dom (le_add_of_nonneg_right
      (Nat.cast_nonneg n)) bt (F n) (mF n) (fn n))
  let U0 (x : ℝ≥0∞) := logPriceInv (p x)
  have m0 : Measurable U0 := logPriceInv_measurable.comp pm
  have fatou : (∫⁻ x,U0 x ∂μ)≤ENNReal.ofReal z := by
    have eq (x : ℝ≥0∞) : liminf (fun n : ℕ=>ENNReal.ofReal (T n x)) atTop=U0 x :=
      (truncPay_tendsto (punit x)).liminf_eq
    calc
      _=(∫⁻ x,liminf (fun n : ℕ=>ENNReal.ofReal (T n x)) atTop ∂μ) := by simp_rw [eq]
      _≤liminf (fun n : ℕ=>∫⁻ x,ENNReal.ofReal (T n x) ∂μ) atTop :=
        lintegral_liminf_le (fun n=>(mn n).ennreal_ofReal)
      _≤limsup (fun n : ℕ=>∫⁻ x,ENNReal.ofReal (T n x) ∂μ) atTop := liminf_le_limsup
      _≤_ := limsup_le_of_le (h:=Eventually.of_forall bnd)
  have aeQ : ∀ᵐ x ∂μ,p x≠0 := by
    filter_upwards [ae_lt_top m0 (fatou.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
    intro xx
    simp [U0,logPriceInv,xx] at hx
  have rnQ : ∀ᵐ x ∂μ,ν.rnDeriv μ x≠0 := by
    filter_upwards [aeQ,subdensity_native dom] with x n e z'
    change p x=(ν.rnDeriv μ x).toReal at e
    exact n (by rw [e,z',ENNReal.toReal_zero])
  have AC : μ≪ν := by
    rw [←Measure.withDensity_rnDeriv_eq ν μ dom.absolutelyContinuous]
    exact withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable rnQ
  have LL : (fun x=>llr μ ν x)=ᵐ[μ] fun x=> -Real.log (p x) := by
    filter_upwards [Measure.inv_rnDeriv' AC,subdensity_native dom] with x v e
    change (ν.rnDeriv μ x)⁻¹=μ.rnDeriv ν x at v
    change Real.log ((μ.rnDeriv ν x).toReal)=-Real.log (p x)
    change p x=(ν.rnDeriv μ x).toReal at e
    rw [←v,ENNReal.toReal_inv,Real.log_inv,e]
  have NN : 0≤ᵐ[μ] llr μ ν := by
    filter_upwards [LL] with x h
    change llr μ ν x=-Real.log (p x) at h
    change 0≤llr μ ν x
    rw [h]
    exact neg_nonneg.mpr (Real.log_nonpos (punit x).1 (punit x).2)
  have eqU : (fun x=>ENNReal.ofReal (llr μ ν x))=ᵐ[μ] U0 := by
    filter_upwards [LL,aeQ] with x l nz
    simp [U0,logPriceInv,nz,l]
  have INT : Integrable (llr μ ν) μ := by
    refine ⟨(measurable_llr μ ν).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal NN,lintegral_congr_ae eqU]
    exact fatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨AC,INT⟩,?_⟩
  change (∫ x,llr μ ν x ∂μ)≤z
  apply (ENNReal.ofReal_le_ofReal_iff z0).mp
  rw [ofReal_integral_eq_lintegral_ofReal INT NN,lintegral_congr_ae eqU]
  exact fatou

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Finite-budget form of joint D0 lower semicontinuity in precisely
the dominated setting used by the original compact mixture theorem. -/
theorem dominated_D0_joint_limit {A B : ℕ → FiniteMeasure ℝ≥0∞} {Al Bl : FiniteMeasure ℝ≥0∞}
    {S : ℕ → ℝ} {b : ℝ} (b0 : 0 ≤ b)
    (aa : Tendsto A atTop (𝓝 Al)) (bb : Tendsto B atTop (𝓝 Bl)) (bud : Tendsto S atTop (𝓝 b))
    (dom : ∀ᶠ n in atTop, (B n : Measure ℝ≥0∞) ≤ (A n : Measure ℝ≥0∞))
    (ent : ∀ᶠ n in atTop, finiteLLR (A n : Measure ℝ≥0∞) (B n : Measure ℝ≥0∞) ∧
      logEntropy (A n : Measure ℝ≥0∞) (B n : Measure ℝ≥0∞) ≤ S n) :
    (Bl:Measure ℝ≥0∞)≤(Al:Measure ℝ≥0∞) ∧
      finiteLLR (Al:Measure ℝ≥0∞) (Bl:Measure ℝ≥0∞) ∧ logEntropy (Al:Measure ℝ≥0∞) (Bl:Measure
        ℝ≥0∞)≤b := by
  have h := weak_domination_pass bb aa dom
  exact ⟨h,d0Tests_recover_native Al Bl h b0 (d0Tests_pass_budget aa bb bud ent)⟩

end
end U12B223
