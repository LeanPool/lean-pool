/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B167.CountedRoute
public import LeanPool.BinaryMovieApproximation.U12B164.LogTrace
public import Mathlib.Analysis.Convolution

/-! All-time compensator of the actual stopped directed microjump count.
No activity cap or uniformly proper exit is imposed on single-color
classes. Such classes have zero crossing entrance mass. -/

@[expose] public section
namespace U12B167
open A62U12.Ideal A62U12.Flow MeasureTheory Set Filter U12B164 U12B161
open A62U12.Path hiding flux
open scoped Topology ENNReal Matrix.Norms.Operator
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
local notation "Y" => Inside d

theorem palm_killed_eq : killedQ (palm C d)=killedQ (priorPass C d) := by
  ext i j
  have h₁ : loss (palm C d) i=exits C i := color_loss C d _ _ i
  have h₂ : loss (priorPass C d) i=exits C i := color_loss C d _ _ i
  simp only [killedQ,h₁,h₂]
  rfl

theorem palm_row (i : Y) (t : ℝ) :
    ageRow (palm C d) t i=∑ j : Y,entering C d j*liveK C d t j i := by
  simp only [ageRow,palm_initial,palm_killed_eq,liveK]

theorem prior_residual (i : Y) (t : ℝ) :
    ageRow (priorPass C d) t i=C.π i-(∫ s in 0..t,ageRow (palm C d) s i) := by
  let g (a b : X) : ℝ := 1
  let hg : ∀ a b,g a b∈Icc 0 1 := fun _ _=>⟨zero_le_one,le_rfl⟩
  have eq (s : ℝ) : residualPalm C d g hg s i=ageRow (priorPass C d) s i := by
    simp only [residualPalm,ageRow,priorPass]
    change (∑ j : Y,C.π j*propM (killedQ (palm C d)) s j i)=_
    rw [palm_killed_eq]
    rfl
  have hd (s : ℝ) : HasDerivAt (fun u=>residualPalm C d g hg u i) (-ageRow (palm C d) s i) s := by
    have ha : killedQ (palmPass C d g hg)=killedQ (palm C d) := rfl
    rw [palm_row]
    simpa only [liveK,←palm_killed_eq,ha] using residualPalm_deriv C d g hg s i
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _=>hd s) ((palm_age_cont C d i).neg.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_neg,eq,age_initial] at h
  change -(∫ s in 0..t,ageRow (palm C d) s i)=ageRow (priorPass C d) t i-C.π i at h
  linarith only [h]

omit [DecidableEq X] in
theorem reverse_active {i : Y} (h : Active C d i) : Active (reversedRival C) d i := by
  classical
  induction h with
  | boundary i pos =>
    apply Active.boundary
    have e := reverse_exit_weight C d i
    exact pos_of_mul_pos_right (e.symm ▸ ((endpoint_support C d i).mpr pos)) (C.positive i).le
  | @internal i j hi hj ih =>
    apply Active.internal ih
    exact div_pos (mul_pos (C.positive j) (C.reciprocal _ _ hj)) (C.positive i)

/-- A crossing-active seed exits its color almost surely, even when
the full stationary process contains disconnected single-color classes. -/
theorem active_survival_zero (i : Y) (h : Active C d i) :
    Tendsto (fun t=>∑ j,liveK C d t i j) atTop (𝓝 0) := by
  let R := reversedRival C
  have rev (t : ℝ) : (∑ j,liveK C d t i j)=ageRow (priorPass R d) t i/C.π i := by
    apply (eq_div_iff (C.positive i).ne').mpr
    unfold ageRow
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change liveK C d t i j*C.π i=C.π j*liveK R d t j i
    rw [mul_comm]
    exact reverse_propagator C d t i j
  have lim := intervalIntegral_tendsto_integral_Ioi 0 (palm_age_integrable R d i) tendsto_id
  change Tendsto _ _ (𝓝 (occ R d i)) at lim
  rw [complete_occupation R d i, ite_eq_left (reverse_active C d h)] at lim
  simp_rw [rev,prior_residual R d]
  have a : Tendsto (fun _ : ℝ=>R.π i) atTop (𝓝 (R.π i)) := tendsto_const_nhds
  simpa only [sub_self,zero_div,id_eq] using (a.sub lim).div_const (C.π i)

theorem exit_density_integrable (i : Y) :
    IntegrableOn (fun t=>exitD C d (fun _=>1) t i) (Ioi 0) := by
  exact gate_integrable (pointPass C d i) (fun _ _=>1) (fun _ _=>⟨zero_le_one,le_rfl⟩) |>.congr
    (Filter.Eventually.of_forall (fun t=>(exitD_point C d (fun _=>1) t i).symm))

theorem active_exit_mass (i : Y) (h : Active C d i) :
    (∫ t in Ioi (0:ℝ),exitD C d (fun _=>1) t i)=1 := by
  have q := intervalIntegral_tendsto_integral_Ioi 0 (exit_density_integrable C d i) tendsto_id
  have at0 : (∑ j,liveK C d 0 i j)=1 := by simp [liveK,propM,Matrix.one_apply]
  simp_rw [exitD_mass C d i,at0] at q
  exact tendsto_nhds_unique q (by simpa using tendsto_const_nhds.sub (active_survival_zero C d i h))

/-- Palm-entrance-weighted density of traversals of one internal edge at the stated age. -/
def palmCount (a b : Y) (t : ℝ) :=
  ∑ x : Y,entering C d x*countDensity C d a b x t

theorem palm_count_convolution (a b : Y) (t : ℝ) :
    palmCount C d a b t=
      ∫ s in 0..t,(ageRow (palm C d) s a*C.rate a b)*exitD C d (fun _=>1) (t-s) b := by
  have h (x : Y) : Continuous (fun s=>entering C d x*((liveK C d s x a*C.rate a b)*
      exitD C d (fun _=>1) (t-s) b)) :=
    continuous_const.mul (((live_cont C d x a).mul continuous_const).mul
      ((exitD_cont C d (fun _=>1) b).comp (continuous_const.sub continuous_id)))
  unfold palmCount
  simp_rw [count_density_convolution,←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_finsetSum (fun x _=>(h x).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [palm_row,Finset.sum_mul,mul_assoc]

theorem palm_count_nn (a b : Y) {t : ℝ} (ht : 0 ≤ t) : 0≤palmCount C d a b t := by
  rw [palm_count_convolution]
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  have h:= (success_le_exit (pointPass C d b) (fun _ _=>1)
    (fun _ _=>⟨zero_le_one,le_rfl⟩) (t-s) (sub_nonneg.mpr hs.2)).1
  rw [←exitD_point] at h
  exact mul_nonneg (mul_nonneg (age_nonneg _ _ hs.1 a) (C.nonneg ..)) h

theorem palm_count_integrable (a b : Y) :
    IntegrableOn (palmCount C d a b) (Ioi 0) := by
  have h := (integrable_posConvolution ((palm_age_integrable C d a).mul_const (C.rate a b))
    (exit_density_integrable C d b) (ContinuousLinearMap.mul ℝ ℝ)).integrableOn (s:=Ioi (0:ℝ))
  apply h.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  rw [posConvolution,Set.indicator_of_mem ht]
  exact (palm_count_convolution C d a b t).symm

theorem palm_count_integral (a b : Y) :
    (∫ t in Ioi (0:ℝ),palmCount C d a b t)=occ C d a*C.rate a b := by
  simp_rw [palm_count_convolution]
  have h := integral_posConvolution ((palm_age_integrable C d a).mul_const (C.rate a b))
    (exit_density_integrable C d b) (ContinuousLinearMap.mul ℝ ℝ)
  change (∫ t in Ioi (0:ℝ),∫ s in 0..t,(ageRow (palm C d) s a*C.rate a b)*
      exitD C d (fun _=>1) (t-s) b) =
    (∫ s in Ioi (0:ℝ),ageRow (palm C d) s a*C.rate a b)*
      (∫ s in Ioi (0:ℝ),exitD C d (fun _=>1) s b) at h
  rw [h,integral_mul_const]
  change occ C d a*C.rate a b*_ = _
  by_cases act : Active C d b
  · rw [active_exit_mass C d b act,mul_one]
  · by_cases ac : Active C d a
    · simp [no_active_edge C d ac act]
    · simp [complete_occupation C d a,ac]

/-- Exact expected number of occurrences of one genuine directed
internal jump under the original complete microscopic stopped race,
in unnormalized stationary crossing intensity units. -/
theorem exact_counted_compensator (a b : Y) :
    (∫⁻ t in Ioi (0:ℝ),∑ x : Y,ENNReal.ofReal (entering C d x)*
      (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal
        (silentRoute C d (fun _=>1) r x ls*(edgeCount d a b x ls:ℝ)))))=
      ENNReal.ofReal (occ C d a*C.rate a b) := by
  rw [←palm_count_integral,ofReal_integral_eq_lintegral_ofReal (palm_count_integrable C d a b)]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp_rw [exhausted_count_density C d a b _ ht.le,←ENNReal.ofReal_mul (entering_nonneg C d _)]
    rw [palmCount,ENNReal.ofReal_sum_of_nonneg (fun x _=>mul_nonneg (entering_nonneg C d x)
      (count_density_nn C d a b x ht.le))]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact palm_count_nn C d a b ht.le

end
end U12B167
