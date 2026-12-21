/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.SwapBound

/-! State-free clock-tail averaging. Stationarity is applied after
conditioning on the independent literal Poisson clock; no hidden
activity cap or second-moment premise is needed. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143
open A62U12.Ideal (Epochs epochLaw ticks ticks_end index_meas)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Real value of the supremum deviation of the random clock from the grid. -/
def clockDev (T h : ℝ) (ω : Epochs) := (clockSup T h ω).toReal
open scoped Classical in
/-- Total number of epochs in the clock sample, expressed as a real number. -/
def clockNumber (ω : Epochs) : ℝ := ω.1

open scoped Classical in
theorem clockDev_measurable (T h : ℝ) : Measurable (clockDev T h) :=
  (clockSup_meas T h).ennreal_toReal

open scoped Classical in
theorem clockBad_measurable (T h δ : ℝ) : MeasurableSet (clockBad T h δ) :=
  measurableSet_lt measurable_const (clockDev_measurable T h)

open scoped Classical in
theorem clockNumber_measurable : Measurable clockNumber :=
  (measurable_of_countable (fun j : ℕ=>(j:ℝ))).comp measurable_fst

open scoped Classical in
theorem finite_clockDev {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) :
    Integrable (clockDev T h) (epochLaw (T/h).toNNReal) ∧
      (∫ ω,clockDev T h ω ∂epochLaw (T/h).toNNReal)≤2*Real.sqrt (T*h) := by
  let μ := epochLaw (T/h).toNNReal
  have F (ω : Epochs) : ENNReal.ofReal (clockDev T h ω)=clockSup T h ω :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (clockSup_finite T0.le h0.le ω))
  have ae : 0≤ᵐ[μ] clockDev T h := Eventually.of_forall fun _=>ENNReal.toReal_nonneg
  have hfi : HasFiniteIntegral (clockDev T h) μ := by
    rw [hasFiniteIntegral_iff_ofReal ae]
    simp_rw [F]
    exact (clockSup_mean T0 h0).trans_lt ENNReal.ofReal_lt_top
  have fi : Integrable (clockDev T h) μ := ⟨(clockDev_measurable T h).aestronglyMeasurable,hfi⟩
  refine ⟨fi,?_⟩
  have mean := clockSup_mean T0 h0
  simp_rw [←F] at mean
  rw [←ofReal_integral_eq_lintegral_ofReal fi ae] at mean
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp mean

open scoped Classical in
theorem finite_clockNumber {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) :
    Integrable clockNumber (epochLaw (T/h).toNNReal) := by
  have p := (finite_clockDev T0 h0).1
  have d := ((integrable_const T).add p).div_const h
  apply d.mono' clockNumber_measurable.aestronglyMeasurable
  exact Eventually.of_forall fun ω=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (le_div_iff₀ h0).mpr
    exact clock_count_upper T0.le h0.le

open scoped Classical in
theorem tilted_count_bound {T h δ : ℝ} (T0 : 0 < T) (h0 : 0 < h) (dp : 0 < δ) :
    h*(∫ ω,(clockBad T h δ).indicator clockNumber ω ∂epochLaw (T/h).toNNReal)≤
      T*(T*h/δ^2)+2*Real.sqrt (T*h) := by
  let μ := epochLaw (T/h).toNNReal
  let B := clockBad T h δ
  have mB : MeasurableSet B := clockBad_measurable _ _ _
  have hfg := (finite_clockDev T0 h0).1
  have rate : μ.real B≤T*h/δ^2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (clockSup_tail T0 h0 dp)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg T0.le h0.le) (sq_nonneg _)))
  calc
    _=(∫ ω,h*B.indicator clockNumber ω ∂μ) := (integral_const_mul ..).symm
    _≤∫ ω,B.indicator (fun _=>T) ω+clockDev T h ω ∂μ := by
      apply integral_mono (((finite_clockNumber T0 h0).indicator mB).const_mul h)
        (((integrable_const _).indicator mB).add hfg)
      intro ω
      change h*B.indicator clockNumber ω≤B.indicator (fun _=>T) ω+clockDev T h ω
      by_cases k : ω∈B
      · rw [Set.indicator_of_mem k,Set.indicator_of_mem k,mul_comm h]
        exact clock_count_upper T0.le h0.le
      · rw [Set.indicator_of_notMem k,Set.indicator_of_notMem k,mul_zero,zero_add]
        exact ENNReal.toReal_nonneg
    _=T*μ.real B+∫ ω,clockDev T h ω ∂μ := by
      rw [integral_add ((integrable_const _).indicator mB) hfg,integral_indicator_const _
        mB,smul_eq_mul,mul_comm]
    _≤_ := add_le_add (mul_le_mul_of_nonneg_left rate T0.le) (finite_clockDev T0 h0).2

open scoped Classical in
/-- Count all candidate changes through the last clock rank on the bad-clock event, and zero
otherwise. -/
def tailCandidate (T h δ : ℝ) (p : GridWord × Epochs) : ℝ :=
  (clockBad T h δ).indicator (fun ω=>candidate p.1 (Finset.Ioc 0 (ω.1:ℤ))) p.2

open scoped Classical in
theorem tailCandidate_measurable (T h δ : ℝ) : Measurable (tailCandidate T h δ) := by
  have C : Measurable (fun p : GridWord×Epochs=>candidate p.1 (Finset.Ioc 0 (p.2.1:ℤ))) :=
    index_meas (g:=fun (n : ℕ) (p : GridWord×Epochs)=>candidate p.1 (Finset.Ioc 0 (n:ℤ)))
      (measurable_fst.comp measurable_snd) (fun n=>(candidate_measurable _).comp measurable_fst)
  have E : Measurable (fun p : GridWord×Epochs=>
      if p.2∈clockBad T h δ then candidate p.1 (Finset.Ioc 0 (p.2.1:ℤ)) else 0) :=
    Measurable.ite ((clockBad_measurable _ _ _).preimage measurable_snd) C measurable_const
  have eq : tailCandidate T h δ=(fun p : GridWord×Epochs=>
      if p.2∈clockBad T h δ then candidate p.1 (Finset.Ioc 0 (p.2.1:ℤ)) else 0) := by
    funext p
    unfold tailCandidate
    rw [Set.indicator_apply]
  rw [eq]
  exact E

open scoped Classical in
theorem tailCandidate_integrable (P : Measure GridWord) [IsProbabilityMeasure P]
    {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) (δ : ℝ) :
    Integrable (tailCandidate T h δ) (P.prod (epochLaw (T/h).toNNReal)) := by
  let μ := epochLaw (T/h).toNNReal
  have i : Integrable clockNumber ((P.prod μ).map Prod.snd) := by
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact finite_clockNumber T0 h0
  apply (i.comp_measurable measurable_snd).mono' (tailCandidate_measurable T h
    δ).aestronglyMeasurable
  exact Eventually.of_forall fun p=>by
    have k : candidate p.1 (Finset.Ioc 0 (p.2.1:ℤ))≤clockNumber p.2 := by
      have c := Finset.card_le_card (Finset.filter_subset (changes p.1) (s:=Finset.Ioc 0 (p.2.1:ℤ)))
      unfold candidate clockNumber
      have v : (Finset.Ioc (0:ℤ) (p.2.1:ℤ)).card=p.2.1 := by simp [Int.card_Ioc]
      exact_mod_cast (c.trans v.le)
    by_cases e : p.2∈clockBad T h δ
    · rw [tailCandidate,Set.indicator_of_mem e,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact k
    · rw [tailCandidate,Set.indicator_of_notMem e,norm_zero]
      exact Nat.cast_nonneg _

open scoped Classical in
theorem expected_tailCandidate (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) (δ : ℝ) :
    ∫ p,tailCandidate T h δ p ∂P.prod (epochLaw (T/h).toNNReal)=
      (2*P.real ingress)*(∫ ω,(clockBad T h δ).indicator clockNumber ω ∂epochLaw
        (T/h).toNNReal) := by
  rw [integral_prod_symm _ (tailCandidate_integrable P T0 h0 δ),←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω=>by
    by_cases e : ω∈clockBad T h δ
    · simp_rw [tailCandidate,Set.indicator_of_mem e]
      rw [expected_candidates P st,Int.card_Ioc]
      simp [clockNumber,mul_comm]
    · simp [tailCandidate,Set.indicator_of_notMem e]

end
end U12B213
