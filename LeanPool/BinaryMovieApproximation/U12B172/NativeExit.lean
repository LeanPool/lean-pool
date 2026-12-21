/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.AllStrata

/-! Exact completed native visit law in the positive-gap chart, with
a retained true successor. The final time coordinate is an actual
exit time, not a censored inter-jump hold. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory A62U12.Ideal A62U12.Flow
open A62U12.Path hiding flux
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool)

omit [DecidableEq X] in
theorem silent_joint_meas (w : X → ℝ) (n : ℕ) :
    Measurable (fun p : Inside d×(Prior (Inside d) n×ℝ)=>
      silentRoute C d w p.2.2 p.1 (records p.2.1)) := by
  induction n with
  | zero =>
    simp only [records,List.ofFn_zero,silentRoute]
    exact (((measurable_of_countable (fun x : Inside d=> -exits C x)).comp measurable_fst).mul
      (measurable_snd.comp measurable_snd)).exp.mul
      ((measurable_of_countable (outPay C d w)).comp measurable_fst)
  | succ n ih =>
    let B := Inside d×(Prior (Inside d) (n+1)×ℝ)
    have f : Measurable (fun p : B=>(p.2.1 0).1) :=
      ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).fst
    have g : Measurable (fun p : B=>(p.2.1 0).2) :=
      ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).snd
    have h : Measurable (fun p : B=>(fun i : Fin n=>p.2.1 i.succ)) :=
      Measurable.of_eval (fun i=>(measurable_pi_apply i.succ).comp
        (measurable_fst.comp measurable_snd))
    have hw : Measurable (fun p : B=>silentRoute C d w p.2.2 (p.2.1 0).1
        (records (fun i : Fin n=>p.2.1 i.succ))) :=
      ih.comp (f.prodMk (h.prodMk (measurable_snd.comp measurable_snd)))
    have rate : Measurable (fun p : B=>C.rate p.1 (p.2.1 0).1) :=
      (measurable_of_countable (fun q : Inside d×Inside d=>C.rate q.1 q.2)).comp
        (measurable_fst.prodMk f)
    have exp : Measurable (fun p : B=>Real.exp (-exits C p.1*(p.2.1 0).2)) :=
      (((measurable_of_countable (fun x : Inside d=> -exits C x)).comp measurable_fst).mul g).exp
    simpa only [records,List.ofFn_succ,silentRoute] using (show Measurable (fun p : B=>Real.exp
      (-exits C p.1*(p.2.1 0).2)*C.rate p.1 (p.2.1 0).1*silentRoute C d w p.2.2 (p.2.1 0).1 (records
      (fun i : Fin n=>p.2.1 i.succ))) from (exp.mul rate).mul hw)

/-- Silent-route weight selecting precisely the exit destination `e`. -/
def exitPay (x : Inside d) (e : X) (ls : List (ℝ × Inside d)) (r : ℝ) :=
  ENNReal.ofReal (silentRoute C d (fun j=>if j=e then 1 else 0) r x ls)

theorem exitPay_meas (x : Inside d) (e : X) (n : ℕ) :
    Measurable (chartPay (exitPay C d x e) n) :=
  ((silent_joint_meas C d (fun j=>if j=e then 1 else 0) n).comp
    (measurable_const.prodMk measurable_id)).ennreal_ofReal

/-- Exit measure in a time set, summed over all finite internal route lengths. -/
def gapExit (x : Inside d) (e : X) (E : Set ℝ) : ℝ≥0∞ :=
  ∑' n,∫⁻ z,timed (chartPay (exitPay C d x e) n) E z ∂(priorRef n).prod positiveTime

/-- The completed gap-coordinate law has exactly the native
stopped-exit measure, jointly with the true destination mark. -/
theorem gap_exit_eq (x : Inside d) (e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    gapExit C d x e E= ∫⁻ t in E∩Ioi (0:ℝ),ENNReal.ofReal (escapeK C d t x e) := by
  unfold gapExit
  rw [exact_all_strata _ (exitPay_meas C d x e) mE]
  apply setLIntegral_congr_fun (mE.inter measurableSet_Ioi)
  intro t ht
  exact stopped_race_density C d x e ht.2.le

/-- A completed excursion sampled in the microscopic product chart
has the same measured stopped time and successor as the actual pinned
path, under every finite rendering horizon and arbitrary time selector. -/
theorem actual_chart_stop (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (T : ℝ) (hT : 0 ≤ T) (x : Inside d) (e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    gapExit C d x e (E∩Ioo 0 T)=
      ((pinned C P 0 (x:X)).map (emitted d T x)) (caught T x e E) := by
  rw [gap_exit_eq C d x e (mE.inter measurableSet_Ioo),stopped_clock C d P law T hT x e mE]
  have sub : E ∩ Ioo 0 T ⊆ Ioi 0 := fun _ h => h.2.1
  rw [inter_eq_left.mpr sub]

theorem gap_exit_total_mark (x : Inside d) (e : X) :
    gapExit C d x e univ=ENNReal.ofReal (U12B167.jumpKernel C d x e) := by
  rw [gap_exit_eq C d x e MeasurableSet.univ,univ_inter,U12B167.native_kernel_eq]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (U12B167.escape_integrable C d x e)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  exact escape_nn C d ht.le x e

theorem gap_exit_normalized (x : Inside d) (h : U12B164.Active C d x) :
    (∑ e,gapExit C d x e univ)=1 := by
  simp_rw [gap_exit_total_mark C d x]
  have p (e : X) : 0≤U12B167.jumpKernel C d x e := by
    rw [U12B167.native_kernel_eq]
    exact setIntegral_nonneg measurableSet_Ioi (fun t ht=>escape_nn C d ht.le x e)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun e _=>p e),U12B167.native_kernel_active_mass C d x h,
    ENNReal.ofReal_one]

/-- Total time, adding the terminal holding interval to the sum spent in the prefix. -/
def elapsed {W : Type*} {n : ℕ} (z : Prior W n × ℝ) : ℝ := spent z.1+z.2

theorem elapsed_measurable {W : Type*} [MeasurableSpace W] {n : ℕ} :
    Measurable (elapsed (W := W) (n := n)) :=
  (spent_measurable.comp measurable_fst).add measurable_snd

/-- Genuine pushforward measure on the elapsed duration, before
summing the discrete true arrival mark. -/
def chartTimeLaw (x : Inside d) (e : X) : Measure ℝ :=
  Measure.sum (fun n=>(((priorRef n).prod positiveTime).withDensity
    (chartPay (exitPay C d x e) n)).map elapsed)

omit [MeasurableSingletonClass X] in
theorem chartTimeLaw_apply (x : Inside d) (e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    chartTimeLaw C d x e E=gapExit C d x e E := by
  unfold chartTimeLaw gapExit
  rw [Measure.sum_apply _ mE]
  apply tsum_congr
  intro n
  have m : MeasurableSet ((elapsed (W:=Inside d) (n:=n)) ⁻¹' E) := elapsed_measurable mE
  rw [Measure.map_apply elapsed_measurable mE,withDensity_apply _ m,←lintegral_indicator m]
  rfl

theorem chartTimeLaw_native (x : Inside d) (e : X) :
    chartTimeLaw C d x e=positiveTime.withDensity (fun t=>ENNReal.ofReal (escapeK C d t x e)) := by
  apply Measure.ext
  intro E mE
  rw [chartTimeLaw_apply C d x e mE,gap_exit_eq C d x e mE,withDensity_apply _ mE,positiveTime,
    Measure.restrict_restrict mE]

theorem chart_exit_isProbabilityMeasure (x : Inside d) (h : U12B164.Active C d x) :
    IsProbabilityMeasure (∑ e,chartTimeLaw C d x e) := by
  constructor
  rw [_root_.sum_apply]
  simp_rw [chartTimeLaw_apply C d x _ MeasurableSet.univ]
  exact gap_exit_normalized C d x h

end
end U12B172
