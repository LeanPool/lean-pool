/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.GapRoutes

/-! All record lengths, and arbitrary measurable restrictions on total
duration; equality, not an approximation to the stopped race. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory Function Filter A62U12.Path
open scoped ENNReal
noncomputable section




variable {W : Type*} [MeasurableSpace W] [Fintype W] [MeasurableSingletonClass W]

open scoped Classical in
/-- Evaluate a route payoff from the chart’s state-duration coordinates and its terminal
duration. -/
def chartPay (F : List (ℝ × W) → ℝ → ℝ≥0∞) (n : ℕ) (z : Prior W n × ℝ) :=
  F (records z.1) z.2

open scoped Classical in
omit [MeasurableSpace W] [Fintype W] [MeasurableSingletonClass W] in
theorem records_addHead {n : ℕ} (e : W) (d : ℝ) (z : Prior W n) :
    records (addHead (e,d) z)=(d,e)::records z := by
  simp [records,addHead,List.ofFn_succ]

open scoped Classical in
omit [Fintype W] in
omit [MeasurableSingletonClass W] in
omit [MeasurableSpace W] in
theorem prefix_pay [Finite W] {n : ℕ} (F : List (ℝ × W) → ℝ → ℝ≥0∞) (e : W) (d : ℝ) :
    chartPay (fun ls r=>F ((d,e)::ls) r) n=
      fun p=>chartPay F (n+1) (addHead (e,d) p.1,p.2) := by
  let : Fintype W := Fintype.ofFinite W
  funext p
  simp [chartPay,records_addHead]

open scoped Classical in
omit [Fintype W] [MeasurableSingletonClass W] in
theorem fixed_prefix_meas {n : ℕ} (e : W) (d : ℝ) :
    Measurable (fun p : Prior W n×ℝ=>(addHead (e,d) p.1,p.2)) :=
  (cons_measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd

open scoped Classical in
theorem simplex_sum (N : ℕ) (F : List (ℝ × W) → ℝ → ℝ≥0∞)
    (mF : ∀ n, Measurable (chartPay F n)) {t : ℝ} (ht : 0 < t) :
    positiveSimplex N t F=∑ n ∈ Finset.range (N+1),slice (chartPay F n) t := by
  induction N generalizing F t with
  | zero => simp [positiveSimplex,slice_zero ht,chartPay,records]
  | succ N ih =>
    rw [positiveSimplex,Finset.sum_range_succ',slice_zero ht]
    simp only [chartPay,records,List.ofFn_zero]
    have term (n : ℕ) : slice (chartPay F (n+1)) t=
        ∫⁻ d in Ioc 0 t,∑ e : W,slice (chartPay (fun ls r=>F ((d,e)::ls) r) n) (t-d) := by
      rw [slice_step (mF (n+1))]
      simp_rw [prefix_pay]
    simp_rw [term]
    have mm (n : ℕ) : Measurable (fun d=>∑ e : W,slice (chartPay (fun ls r=>F ((d,e)::ls) r) n)
      (t-d)) := by
      apply Finset.measurable_sum
      intro e _
      simp_rw [prefix_pay]
      exact prefix_slice_measurable (mF (n+1)) t e
    rw [←lintegral_finsetSum _ (fun n _=>mm n)]
    rw [add_comm (F [] t)]
    congr 1
    rw [←Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Ioc (a:=0) (b:=t))]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro d hd
    dsimp only
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact ih _ (fun n=>by
      rw [prefix_pay]
      exact (mF (n+1)).comp (fixed_prefix_meas e d)) (sub_pos.mpr hd.2)

open scoped Classical in
theorem simplex_exhaust_eq (F : List (ℝ × W) → ℝ → ℝ≥0∞)
    (mF : ∀ n, Measurable (chartPay F n)) {t : ℝ} (ht : 0 < t) :
    (⨆ N,positiveSimplex N t F)=∑' n,slice (chartPay F n) t := by
  simp_rw [simplex_sum _ _ mF ht]
  exact (ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)).symm

open scoped Classical in
/-- Restrict the chart payoff to total elapsed times belonging to the specified set. -/
def timed {n : ℕ} (f : Prior W n × ℝ → ℝ≥0∞) (E : Set ℝ) (z : Prior W n × ℝ) :=
  if spent z.1+z.2∈E then f z else 0

open scoped Classical in
omit [Fintype W] [MeasurableSingletonClass W] in
theorem timed_measurable {n : ℕ} {f : Prior W n × ℝ → ℝ≥0∞} (mf : Measurable f) {E : Set ℝ}
    (mE : MeasurableSet E) : Measurable (timed f E) :=
  Measurable.ite (mE.preimage ((spent_measurable.comp measurable_fst).add
    measurable_snd)) mf measurable_const

open scoped Classical in
omit [Fintype W] [MeasurableSingletonClass W] in
theorem timed_slice {n : ℕ} (f : Prior W n × ℝ → ℝ≥0∞) (E : Set ℝ) (t : ℝ) :
    slice (timed f E) t=E.indicator (slice f) t := by
  unfold slice
  by_cases h : t∈E
  · rw [Set.indicator_of_mem h]
    apply lintegral_congr
    intro z
    simp [timed,show spent z+(t-spent z)=t by ring,h]
  · rw [Set.indicator_of_notMem h]
    have e (z : Prior W n) : (if spent z<t then timed f E (z,t-spent z) else 0)=0 := by
      simp [timed,show spent z+(t-spent z)=t by ring,h]
    simp [e]

open scoped Classical in
/-- Complete positive-gap integration through any measurable elapsed
time selector equals the native exhausted ordered simplexes. -/
theorem exact_all_strata (F : List (ℝ × W) → ℝ → ℝ≥0∞) (mF : ∀ n, Measurable (chartPay F n))
    {E : Set ℝ} (mE : MeasurableSet E) :
    (∑' n,∫⁻ z,timed (chartPay F n) E z ∂(priorRef n).prod positiveTime)=
      ∫⁻ t in E∩Ioi (0:ℝ), (⨆ N,positiveSimplex N t F) := by
  simp_rw [←slice_integrates (timed_measurable (mF _) mE)]
  rw [←lintegral_tsum (fun n=>(slice_measurable (timed_measurable (mF n) mE)).aemeasurable)]
  simp_rw [timed_slice]
  have eq (t : ℝ) : (∑' n,E.indicator (slice (chartPay F n)) t)=
      E.indicator (fun t=>∑' n,slice (chartPay F n) t) t := by
    by_cases h : t∈E <;> simp [h]
  simp_rw [eq]
  rw [lintegral_indicator mE,Measure.restrict_restrict mE]
  exact setLIntegral_congr_fun (mE.inter measurableSet_Ioi) (fun t ht=>(simplex_exhaust_eq F mF
    ht.2).symm)

end
end U12B172
