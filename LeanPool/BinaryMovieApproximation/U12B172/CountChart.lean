/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.CompletedPalm

/-! The true expected directed microscopic visit count is an integral
on the completed positive-gap reference itself. The chart conversion
leaves actual repeats, terminal exits, and silent waits intact. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory Filter A62U12.Ideal U12B164 U12B167
open A62U12.Path hiding flux
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool)

omit [Fintype X] in
theorem count_joint_meas (a b : Inside d) (n : ℕ) :
    Measurable (fun p : Inside d×Prior (Inside d) n=>edgeCount d a b p.1 (records p.2)) := by
  induction n with
  | zero => simp [records,edgeCount]
  | succ n ih =>
    let B := Inside d×Prior (Inside d) (n+1)
    have first : Measurable (fun p : B=>(p.2 0).1) :=
      ((measurable_pi_apply 0).comp measurable_snd).fst
    have tail : Measurable (fun p : B=>(fun i : Fin n=>p.2 i.succ)) :=
      Measurable.of_eval (fun i=>(measurable_pi_apply i.succ).comp measurable_snd)
    have bit : Measurable (fun p : B=>if p.1=a ∧ (p.2 0).1=b then (1:ℕ) else 0) :=
      Measurable.ite
        ((measurable_fst.eq_const a).setOf.inter
          (first.eq_const b).setOf) measurable_const measurable_const
    have h : Measurable (fun p : B=>(if p.1=a ∧ (p.2 0).1=b then (1:ℕ) else 0)+
        edgeCount d a b (p.2 0).1 (records (fun i : Fin n=>p.2 i.succ))) :=
      bit.add (ih.comp (first.prodMk tail))
    simpa only [records,List.ofFn_succ,edgeCount] using h

/-- Silent-route weight multiplied by the number of uses of one specified internal edge. -/
def countedPay (a b x : Inside d) (ls : List (ℝ × Inside d)) (r : ℝ) :=
  ENNReal.ofReal (silentRoute C d (fun _=>1) r x ls*(edgeCount d a b x ls:ℝ))

theorem countedPay_meas (a b x : Inside d) (n : ℕ) :
    Measurable (chartPay (countedPay C d a b x) n) := by
  have route := (silent_joint_meas C d (fun _=>1) n).comp (measurable_const.prodMk measurable_id :
    Measurable (fun p : Prior (Inside d) n×ℝ=>(x,p)))
  have co := (count_joint_meas d a b n).comp (measurable_const.prodMk measurable_fst :
    Measurable (fun p : Prior (Inside d) n×ℝ=>(x,p.1)))
  exact (route.mul ((measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp co)).ennreal_ofReal

/-- The CP37 exact compensated expectation on the actual positive-gap
product, with the same initial crossing flux and every microscopic
length. This independently identifies the chart integral of the count
over one full visit, not a finite-horizon or expected-rate proxy. -/
theorem chart_counted_compensator (a b : Inside d) :
    (∑ x : Inside d,ENNReal.ofReal (entering C d x)*
      (∑' n,∫⁻ z, chartPay (countedPay C d a b x) n z ∂(priorRef n).prod positiveTime))=
      ENNReal.ofReal (occ C d a*C.rate a b) := by
  have q (x : Inside d) :
      (∑' n,∫⁻ z,chartPay (countedPay C d a b x) n z ∂(priorRef n).prod positiveTime)=
        ∫⁻ t in Ioi (0:ℝ),⨆ N,positiveSimplex N t (countedPay C d a b x) := by
    simpa [timed] using exact_all_strata (countedPay C d a b x) (countedPay_meas C d a b x)
      (E:=univ) MeasurableSet.univ
  simp_rw [q,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have measurable (x : Inside d) : AEMeasurable
      (fun t=>⨆ N,positiveSimplex N t (countedPay C d a b x)) positiveTime := by
    let F := countedPay C d a b x
    have mF : ∀ n,Measurable (chartPay F n) := countedPay_meas C d a b x
    have hm : Measurable (fun t=>∑' n,slice (chartPay F n) t) := by
      simp only [ENNReal.tsum_eq_iSup_nat]
      exact Measurable.iSup (fun k=>Finset.measurable_sum _ (fun n _=>slice_measurable (mF n)))
    apply hm.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (simplex_exhaust_eq F mF ht).symm
  have swap := (lintegral_finsetSum'
    (μ:=volume.restrict (Ioi (0:ℝ)))
    (f:=fun (x : Inside d) t=>ENNReal.ofReal (entering C d x)*
      (⨆ N,positiveSimplex N t (countedPay C d a b x)))
    Finset.univ (fun x _=>aemeasurable_const.mul (measurable x))).symm
  exact swap.trans (exact_counted_compensator C d a b)

end
end U12B172
