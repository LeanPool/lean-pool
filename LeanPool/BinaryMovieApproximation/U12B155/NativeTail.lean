/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzziIntegratedBudget

/-! The terminal cash cannot contribute an extra constant: selected live
mass goes to zero by the actual stationary occupation budget, and all
selected entrances are recovered as actual exits. -/

@[expose] public section
namespace U12B155
open Set Filter MeasureTheory A62U12.Ideal A62U12.Path A62U12.Flow
open scoped Topology
noncomputable section


variable {X : Type*} [Fintype X] [DecidableEq X]
variable (C : Rival X) (b : X → Bool) (g : X → X → ℝ) (hg : ∀ i j, g i j ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
local notation "rho" => pastIntensity C b g hg
local notation "Z" => successDensity P (fun _ _=>1)

theorem native_density_cont (a : Inside b → X → ℝ) : Continuous (successDensity P a) :=
  continuous_iff_continuousAt.mpr fun t => (success_derivative P a t).continuousAt

theorem native_exit_through (T : ℝ) :
    (∫ t in 0..T,Z t)=rho-ageMass P T := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _=>(mass_balance P t).neg) (by
      simpa only [neg_neg,Pi.neg_apply] using (native_density_cont C b g hg
        (fun _ _=>1)).intervalIntegrable 0 T)
  simpa [neg_neg,Pi.neg_apply,ageMass,age_initial,pastIntensity,sub_eq_add_neg,add_comm] using eq

theorem native_mass_tendsto : Tendsto (ageMass P) atTop (𝓝 0) := by
  have cont : Continuous (ageMass P) := continuous_iff_continuousAt.mpr fun t=>
    (mass_balance P t).continuousAt
  have mass0 {t : ℝ} (ht : 0≤t) : 0≤ageMass P t := Finset.sum_nonneg fun i _=>age_nonneg P _ ht i
  have ant : AntitoneOn (ageMass P) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) cont.continuousOn
      (fun t _=>(mass_balance P t).hasDerivWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    exact neg_nonpos.mpr (success_le_exit P _ (fun _ _=>⟨zero_le_one,le_rfl⟩) t ht.le).1
  apply squeeze_zero' (eventually_ge_atTop
    (0:ℝ) |>.mono fun _ ht=>mass0 ht) _ tendsto_inv_atTop_zero
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have t0 : 0<t := zero_lt_one.trans_le ht
  have bound := intervalIntegral.integral_mono_on (μ:=volume) t0.le
    (continuous_const.intervalIntegrable 0 t) (cont.intervalIntegrable 0 t)
    (fun x hx=>ant hx.1 t0.le hx.2)
  rw [intervalIntegral.integral_const] at bound
  have q : t*ageMass P t≤1 := by simpa using bound.trans (total_live_time C b g hg t t0.le)
  rw [←one_div]
  exact (le_div_iff₀ t0).mpr (by simpa [mul_comm] using q)

theorem native_exit_mass : (∫ t in Ioi (0:ℝ),Z t)=rho := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    (gate_integrable P (fun _ _=>1) (fun _ _=>⟨zero_le_one,le_rfl⟩)) tendsto_id
  simp_rw [native_exit_through C b g hg] at h
  exact (tendsto_nhds_unique h (tendsto_const_nhds.sub
    (native_mass_tendsto C b g hg))).trans (sub_zero _)

theorem native_age_tendsto (i : Inside b) : Tendsto (fun t=>ageRow P t i) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (native_mass_tendsto C b g hg)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using age_nonneg P t ht i
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact Finset.single_le_sum (f:=fun j=>ageRow P t j) (fun j _=>age_nonneg P t ht
      j) (Finset.mem_univ i)

theorem mul_log_ratio_cont (p : ℝ) (hp : p ≠ 0) :
    Continuous (fun x : ℝ=>x*Real.log (x/p)) := by
  have eq (x : ℝ) : x*Real.log (x/p)=x*Real.log x-x*Real.log p := by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.log_div hx hp,mul_sub]
  simp_rw [eq]
  exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)

theorem terminal_potential_zero : Tendsto (potential C b g hg) atTop (𝓝 0) := by
  have k (i : Inside b) : Tendsto (fun t=>ageRow P t i*Real.log
    (ageRow P t i/C.π i)) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      ((mul_log_ratio_cont _ (C.positive i).ne').continuousAt.tendsto.comp
        (native_age_tendsto C b g hg i))
  have q := tendsto_finsetSum (s:=Finset.univ) (fun i _=>k i)
  have z : (∑ _ : Inside b,(0:ℝ))=0 := by simp
  rw [z] at q
  change Tendsto (fun t=>∑ i : Inside b,ageRow P t i*Real.log (ageRow P t i/C.π i)) atTop (𝓝 0)
  exact q

theorem potential_le_cash (t : ℝ) (ht : 0 ≤ t) :
    potential C b g hg t≤cash C b g hg t := by
  have h : 0≤liveInfo P t := Finset.sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (age_nonneg P t ht
    i)
  unfold cash
  linarith only [h]

end
end U12B155
