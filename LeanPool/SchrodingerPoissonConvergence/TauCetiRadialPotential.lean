/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardLiveConvergence
public import LeanPool.SchrodingerPoissonConvergence.ChoquardWeightedProfile
public import LeanPool.SchrodingerPoissonConvergence.RadialCartesian
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.RadialPotential
public import TauCeti.MeasureTheory.Measure.OpenPos

/-! # Independent Newtonian kernel representation for the actual radial profile -/

@[expose] public section
namespace C19SchrodingerPoisson

open Asymptotics Finset Filter MeasureTheory Set LeanDirac C19Core.CoarseGraining
  Stage1Native.SharedAction
open scoped Topology ContDiff
noncomputable section


private def virialRadial (F : MacroPoint → ℝ) (r : ℝ) : ℝ :=
  F (Pi.single 0 r)

private theorem radial_smooth {F : MacroPoint → ℝ} (hF : ContDiff ℝ 4 F) :
    ContDiff ℝ 4 (virialRadial F) := by
  unfold virialRadial
  have h : ContDiff ℝ 4 (fun r : ℝ => (Pi.single 0 r : MacroPoint)) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [Pi.single_eq_same]
      exact contDiff_id
    · simpa [Pi.single_apply, hj] using (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (0 : ℝ)))
  exact hF.comp h

private theorem axis_line {r t : ℝ} :
    (Pi.single 0 r : MacroPoint) + t • (Pi.single 0 1 : MacroPoint) =
      Pi.single 0 (r + t) := by
  ext j
  by_cases h : j = 0 <;> simp [h]

private theorem radius_axis (r : ℝ) : radiusSq (Pi.single 0 r : MacroPoint) = r ^ 2 := by
  simp [radiusSq, Pi.single_apply, ite_pow]

private theorem radius_transverse (r t : ℝ) {j : Fin 3} (hj : j ≠ 0) :
    radiusSq ((Pi.single 0 r : MacroPoint) + t • (Pi.single j 1 : MacroPoint)) =
      r ^ 2 + t ^ 2 := by
  unfold radiusSq
  fin_cases j
  · simp at hj
  · simp [Fin.sum_univ_three, Pi.single_apply]
  · simp [Fin.sum_univ_three, Pi.single_apply]

private theorem second_axis_shift {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (r : ℝ) :
    iteratedDeriv 2 (fun t => u (r + t)) 0 = deriv (deriv u) r := by
  have h : ContDiff ℝ 2 (fun t : ℝ => r + t) := contDiff_const.add contDiff_id
  have hD : deriv (fun t : ℝ => r + t) = fun _ => 1 :=
    funext fun t => ((hasDerivAt_id t).const_add r).deriv
  change iteratedDeriv 2 (u ∘ (fun t : ℝ => r + t)) 0 = _
  rw [iteratedDeriv_comp_two (hu.contDiffAt) h.contDiffAt, hD]
  simp [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ]

private theorem second_axis_transverse {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (r : ℝ) (hr : 0 < r) :
    iteratedDeriv 2 (fun t => u (Real.sqrt (r ^ 2 + t ^ 2))) 0 = deriv u r / r := by
  let p := fun t : ℝ => r ^ 2 + t ^ 2
  have hp₀ : p 0 = r ^ 2 := by simp [p]
  have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
  have hpD : deriv p = fun t => 2 * t := funext fun t => by simp [p]
  have hpDD : iteratedDeriv 2 p 0 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hpD]
    simp
  have hs : ContDiffAt ℝ 2 Real.sqrt (p 0) := by
    rw [hp₀]
    exact Real.contDiffAt_sqrt (by positivity)
  have hg : ContDiffAt ℝ 2 (Real.sqrt ∘ p) 0 := hs.comp _ hp.contDiffAt
  have hgD : deriv (Real.sqrt ∘ p) 0 = 0 := by
    have hd := (Real.hasDerivAt_sqrt (show p 0 ≠ 0 by rw [hp₀]; positivity)).comp 0
      (hp.differentiable (by decide) (0 : ℝ)).hasDerivAt
    rw [hd.deriv, hpD]
    ring
  have hgDD : iteratedDeriv 2 (Real.sqrt ∘ p) 0 = 1 / r := by
    have hsD := (Real.hasDerivAt_sqrt (show r ^ 2 ≠ 0 by positivity)).deriv
    rw [iteratedDeriv_comp_two hs hp.contDiffAt, hpD, hpDD, hp₀, hsD]
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq hr.le]
    field_simp
  change iteratedDeriv 2 (u ∘ (Real.sqrt ∘ p)) 0 = _
  rw [iteratedDeriv_comp_two hu.contDiffAt hg, hgD, hgDD]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, Function.comp_apply,
    hp₀, Real.sqrt_sq hr.le, mul_one_div]

private theorem laplacian_radial_axis (f : ℝ → ℝ)
    (hF : ContDiff ℝ 4 (radialCartesian f)) (r : ℝ) (hr : 0 < r) :
    continuumLap (radialCartesian f) (Pi.single 0 r) =
      deriv (deriv (virialRadial (radialCartesian f))) r +
        2 * deriv (virialRadial (radialCartesian f)) r / r := by
  let u := virialRadial (radialCartesian f)
  have hu : ContDiff ℝ 2 u := (radial_smooth hF).of_le (by decide)
  have hdiag (j : Fin 3) :
      macroHessian (radialCartesian f) (Pi.single 0 r) j j =
        if j = 0 then deriv (deriv u) r else deriv u r / r := by
    change fderiv ℝ (fderiv ℝ (radialCartesian f)) (Pi.single 0 r) (Pi.single j 1)
      (Pi.single j 1) = _
    rw [← affine_diagonal _ _ _ (hF.of_le (by decide))]
    by_cases hj : j = 0
    · subst j
      simp_rw [axis_line]
      exact second_axis_shift hu r
    · simp only [ite_eq_right hj]
      have heq :
          (fun t => radialCartesian f (Pi.single 0 r + t • Pi.single j 1)) =
            fun t => u (Real.sqrt (r ^ 2 + t ^ 2)) := by
        funext t
        rw [show u (Real.sqrt (r ^ 2 + t ^ 2)) = f (r ^ 2 + t ^ 2) by
          unfold u virialRadial radialCartesian
          rw [radius_axis, Real.sq_sqrt (by positivity)]]
        exact congrArg f (radius_transverse r t hj)
      rw [heq]
      exact second_axis_transverse hu r hr
  simp only [continuumLap, C19Core.CoarseGraining.trace, hdiag, Fin.sum_univ_three]
  norm_num
  change deriv (deriv u) r + deriv u r / r + deriv u r / r = _
  ring

private theorem axis_taxicab (r : ℝ) :
    macroTaxicab (Pi.single 0 r : MacroPoint) = |r| := by
  simp [macroTaxicab, Pi.single_apply, apply_ite abs]

private theorem axis_deriv (F : MacroPoint → ℝ) (r : ℝ) :
    deriv (virialRadial F) r =
      deriv (spatialLine F (Pi.single 0 r) (0 : C19Neighbor)) 0 := by
  have e : (fun j : Fin 3 => (c19Coord j (0 : C19Neighbor) : ℝ)) = Pi.single 0 1 := by
    funext j
    fin_cases j <;> norm_num [c19Coord, Pi.single_apply]
  unfold spatialLine
  rw [e]
  simp_rw [axis_line, add_comm r]
  simpa only [zero_add, virialRadial] using (deriv_comp_add_const (virialRadial F) r 0).symm

private abbrev RadialOrder (f : ℝ → ℝ) (p : ℝ) : Prop :=
  f =O[atTop] (fun r : ℝ => r ^ p)

private theorem order_of_decay {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (h : ∀ r, |f r| ≤ C / (1 + |r|) ^ n) :
    RadialOrder f (-(n : ℝ)) := by
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg hr₀.le, Real.rpow_natCast,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr₀.le _)), ← div_eq_mul_inv]
  refine (h r).trans (div_le_div_of_nonneg_left hC (pow_pos hr₀ _) ?_)
  rw [abs_of_pos hr₀]
  exact pow_le_pow_left₀ hr₀.le (le_add_of_nonneg_left zero_le_one) _

private theorem order_mul {f g : ℝ → ℝ} {p q : ℝ}
    (hf : RadialOrder f p) (hg : RadialOrder g q) :
    RadialOrder (fun r => f r * g r) (p + q) :=
  (hf.mul hg).congr' EventuallyEq.rfl (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (Real.rpow_add hr p q).symm)

private theorem order_sq {f : ℝ → ℝ} {p : ℝ} (hf : RadialOrder f p) :
    RadialOrder (fun r => (f r) ^ 2) (p + p) := by
  simpa only [pow_two] using order_mul hf hf

private theorem order_pow (n : ℕ) : RadialOrder (fun r : ℝ => r ^ n) n :=
  (isBigO_refl (fun r : ℝ => r ^ n) atTop).congr_right fun r => (Real.rpow_natCast r n).symm

private theorem order_tendsto_zero {f : ℝ → ℝ} {p : ℝ} (hf : RadialOrder f p) (hp : p < 0) :
    Tendsto f atTop (𝓝 0) :=
  hf.trans_tendsto (by simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp))

private theorem order_integrable {f : ℝ → ℝ} {p : ℝ} (hf : RadialOrder f p) (hp : p < -1)
    (hc : Continuous f) : IntegrableOn f (Ioi 0) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨s, hs⟩ := eventually_atTop.1 hC
  let R := max s 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hTail : IntegrableOn f (Ioi R) := by
    have hG := (integrableOn_Ioi_rpow_of_lt hp hR).norm.const_mul C
    refine hG.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa using hs r ((le_max_left s 1).trans hr.le)
  have hHead : IntegrableOn f (Ioc 0 R) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  exact hHead.union hTail

private theorem radial_shell_haar (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let E := EuclideanSpace ℝ (Fin 3)
    let D : ℝ := 3 * (volume : Measure E).real (Metric.ball (0 : E) 1)
    (∫ y : E, D⁻¹ * (max ‖x‖ ‖y‖)⁻¹ * (u ‖y‖) ^ 2) =
      ∫ t in Ioi 0, t ^ 2 * (max ‖x‖ t)⁻¹ * (u t) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let D : ℝ := 3 * (volume : Measure E).real (Metric.ball (0 : E) 1)
  change (∫ y : E, D⁻¹ * (max ‖x‖ ‖y‖)⁻¹ * (u ‖y‖) ^ 2) =
    ∫ t in Ioi 0, t ^ 2 * (max ‖x‖ t)⁻¹ * (u t) ^ 2
  have hDpos : 0 < D := by
    exact mul_pos (by norm_num)
      (Metric.measureReal_ball_pos (volume : Measure E) (0 : E) zero_lt_one)
  have hp := integral_fun_norm_addHaar (volume : Measure E)
    (fun t : ℝ => D⁻¹ * (max ‖x‖ t)⁻¹ * (u t) ^ 2)
  simp only [E, finrank_euclideanSpace_fin, Nat.reduceSubDiff, smul_eq_mul, nsmul_eq_mul] at hp
  calc
    _ = (3 : ℝ) * ((volume : Measure E).real (Metric.ball 0 1) *
        ∫ t in Ioi 0, t ^ 2 * (D⁻¹ * (max ‖x‖ t)⁻¹ * (u t) ^ 2)) := by
      have hcast : ((3 : ℕ) : ℝ) = 3 := by norm_num
      simpa only [mul_assoc, hcast] using hp
    _ = D * (∫ t in Ioi 0, t ^ 2 * (D⁻¹ * (max ‖x‖ t)⁻¹ * (u t) ^ 2)) := by
      dsimp [D]
      ring
    _ = D * (D⁻¹ * ∫ t in Ioi 0, t ^ 2 * (max ‖x‖ t)⁻¹ * (u t) ^ 2) := by
      rw [show (fun t => t ^ 2 * (D⁻¹ * (max ‖x‖ t)⁻¹ * (u t) ^ 2)) =
        (fun t => D⁻¹ * (t ^ 2 * (max ‖x‖ t)⁻¹ * (u t) ^ 2)) from funext (fun t => by ring),
        integral_const_mul]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]

private theorem radial_newtonian_shell (u : ℝ → ℝ)
    (hSource : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => (u ‖y‖) ^ 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∫ y : EuclideanSpace ℝ (Fin 3), TauCeti.newtonianKernel 3 (x-y) * (u ‖y‖) ^ 2) =
      ∫ t in Ioi 0, t ^ 2 * (max ‖x‖ t)⁻¹ * (u t) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let D : ℝ := 3 * (volume : Measure E).real (Metric.ball (0 : E) 1)
  have ht := TauCeti.integral_newtonianKernel_mul_radial (n := 3)
    (g := fun t => (u t) ^ 2) (by norm_num) hSource x
  rw [ht]
  have he : (fun y : E =>
      (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2) * (volume : Measure E).real (Metric.ball 0 1))⁻¹ *
        (max ‖x‖ ‖y‖) ^ (2 - ((3 : ℕ) : ℝ)) * (u ‖y‖) ^ 2) =
      fun y : E => D⁻¹ * (max ‖x‖ ‖y‖)⁻¹ * (u ‖y‖) ^ 2 := by
    funext y
    norm_num [D, Real.rpow_neg_one]
  trans ∫ y : E, D⁻¹ * (max ‖x‖ ‖y‖)⁻¹ * (u ‖y‖) ^ 2
  · apply integral_congr_ae
    filter_upwards with y
    exact congrFun he y
  exact radial_shell_haar u x

private theorem standing_radial_orders (f g : ℝ → ℝ) (freq C : ℝ) (hC : 0 ≤ C)
    (H : StandingWeightedProfile (radialCartesian f) (radialCartesian g) freq C) :
    RadialOrder (virialRadial (radialCartesian f)) (-3) ∧
    RadialOrder (virialRadial (radialCartesian g)) (-1) ∧
    RadialOrder (deriv (virialRadial (radialCartesian g))) (-2) := by
  let u := virialRadial (radialCartesian f)
  let v := virialRadial (radialCartesian g)
  have hU : RadialOrder u (-3) := by
    simpa using order_of_decay hC 3 (f := u) (fun r => by
      simpa only [u, virialRadial, axis_taxicab] using H.matterDecay (Pi.single 0 r))
  have hV : RadialOrder v (-1) := by
    simpa using order_of_decay hC 1 (f := v) (fun r => by
      simpa only [v, virialRadial, axis_taxicab, pow_one] using H.regulatorDecay (Pi.single 0 r))
  have hD : RadialOrder (deriv v) (-2) := by
    simpa using order_of_decay hC 2 (f := deriv v) (fun r => by
      simpa only [v, axis_deriv, axis_taxicab] using H.firstRegulator (Pi.single 0 r) 0 0 (by simp))
  exact ⟨hU, hV, hD⟩

private theorem radial_density_integrals (u : ℝ → ℝ) (hu : Continuous u)
    (hU : RadialOrder u (-3)) :
    IntegrableOn (fun t => t * (u t) ^ 2) (Ioi 0) ∧
    IntegrableOn (fun t => t ^ 2 * (u t) ^ 2) (Ioi 0) := by
  let d₁ : ℝ → ℝ := fun t => t * (u t) ^ 2
  let d₂ : ℝ → ℝ := fun t => t ^ 2 * (u t) ^ 2
  have hd₁ : IntegrableOn d₁ (Ioi 0) := by
    have h := order_integrable (order_mul (order_pow 1) (order_sq hU)) (by norm_num)
      ((continuous_id.pow 1).mul (hu.pow 2))
    simpa only [pow_one, d₁] using h
  have hd₂ : IntegrableOn d₂ (Ioi 0) :=
    order_integrable (order_mul (order_pow 2) (order_sq hU)) (by norm_num)
      ((continuous_id.pow 2).mul (hu.pow 2))
  exact ⟨hd₁, hd₂⟩

private theorem standing_radial_second_deriv (f g : ℝ → ℝ) (freq C : ℝ)
    (H : StandingWeightedProfile (radialCartesian f) (radialCartesian g) freq C)
    (r : ℝ) (hr : 0 < r) :
    deriv (deriv (virialRadial (radialCartesian g))) r =
      (19 / 12 : ℝ) * (virialRadial (radialCartesian f) r) ^ 2 -
        2 * deriv (virialRadial (radialCartesian g)) r / r := by
  let u := virialRadial (radialCartesian f)
  let v := virialRadial (radialCartesian g)
  let κ : ℝ := 19 / 12
  have h := H.regulatorEq (Pi.single 0 r)
  rw [laplacian_radial_axis g H.regulatorSmooth r hr] at h
  change 12 * (deriv (deriv v) r + 2 * deriv v r / r) - 19 * (u r) ^ 2 = 0 at h
  change deriv (deriv v) r = κ * (u r) ^ 2 - 2 * deriv v r / r
  dsimp [κ]
  linarith only [h]

private theorem radial_flux_derivatives (u v : ℝ → ℝ) (κ : ℝ)
    (hv : ContDiff ℝ 2 v)
    (hLap : ∀ r > 0, deriv (deriv v) r = κ * (u r) ^ 2 - 2 * deriv v r / r) :
    (∀ r > 0, HasDerivAt (fun s => s ^ 2 * deriv v s) (κ * (r ^ 2 * (u r) ^ 2)) r) ∧
    (∀ r > 0, HasDerivAt (fun s => v s + s * deriv v s) (κ * (r * (u r) ^ 2)) r) := by
  let q : ℝ → ℝ := fun r => r ^ 2 * deriv v r
  let F : ℝ → ℝ := fun r => v r + r * deriv v r
  let d₁ : ℝ → ℝ := fun r => r * (u r) ^ 2
  let d₂ : ℝ → ℝ := fun r => r ^ 2 * (u r) ^ 2
  have hq (r : ℝ) (hr : 0 < r) : HasDerivAt q (κ * d₂ r) r := by
    have h := ((hasDerivAt_id r).pow 2).mul (hv.differentiable_deriv_two r).hasDerivAt
    convert h using 1
    · funext s
      rfl
    · simp only [d₂, id_eq, Pi.pow_apply]
      have hl := hLap r hr
      rw [hl]
      field_simp [hr.ne']
      ring
  have hF (r : ℝ) (hr : 0 < r) : HasDerivAt F (κ * d₁ r) r := by
    have h := (hv.differentiable (by decide) r).hasDerivAt.add
      ((hasDerivAt_id r).mul (hv.differentiable_deriv_two r).hasDerivAt)
    convert h using 1
    · funext s
      rfl
    · simp only [d₁, id_eq]
      have hl := hLap r hr
      rw [hl]
      field_simp [hr.ne']
      ring
  exact ⟨hq, hF⟩

private theorem radial_integrated_flux (u v : ℝ → ℝ) (κ : ℝ)
    (hu : Continuous u) (hv : ContDiff ℝ 2 v)
    (hV : RadialOrder v (-1)) (hD : RadialOrder (deriv v) (-2))
    (hd₁ : IntegrableOn (fun t => t * (u t) ^ 2) (Ioi 0))
    (hLap : ∀ r > 0, deriv (deriv v) r = κ * (u r) ^ 2 - 2 * deriv v r / r) :
    (∀ r ≥ 0, r ^ 2 * deriv v r = κ * ∫ t in 0..r, t ^ 2 * (u t) ^ 2) ∧
    (∀ r ≥ 0, κ * (∫ t in Ioi r, t * (u t) ^ 2) = -(v r + r * deriv v r)) := by
  let q : ℝ → ℝ := fun r => r ^ 2 * deriv v r
  let F : ℝ → ℝ := fun r => v r + r * deriv v r
  let d₁ : ℝ → ℝ := fun r => r * (u r) ^ 2
  let d₂ : ℝ → ℝ := fun r => r ^ 2 * (u r) ^ 2
  have hdv := hv.continuous_deriv (by decide : 1 ≤ (2 : ℕ∞ω))
  obtain ⟨hqRaw, hFRaw⟩ := radial_flux_derivatives u v κ hv hLap
  have hq (r : ℝ) (hr : 0 < r) : HasDerivAt q (κ * d₂ r) r := hqRaw r hr
  have hF (r : ℝ) (hr : 0 < r) : HasDerivAt F (κ * d₁ r) r := hFRaw r hr
  have hqCont : Continuous q := (continuous_id.pow 2).mul hdv
  have hFCont : Continuous F := hv.continuous.add (continuous_id.mul hdv)
  have hq0 : q 0 = 0 := by simp [q]
  have hFzero : Tendsto F atTop (𝓝 0) := by
    have hh := order_tendsto_zero (order_mul (order_pow 1) hD) (by norm_num)
    simpa only [F, pow_one, add_zero] using (order_tendsto_zero hV (by norm_num)).add hh
  have hFlux (r : ℝ) (hr : 0 ≤ r) : q r = κ * ∫ t in 0..r, d₂ t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hqCont.continuousOn
      (fun s hs => hq s hs.1)
      ((continuous_const.mul ((continuous_id.pow 2).mul (hu.pow 2))).intervalIntegrable 0 r)
    rw [intervalIntegral.integral_const_mul, hq0, sub_zero] at h
    exact h.symm
  have hTail (r : ℝ) (hr : 0 ≤ r) : κ * (∫ t in Ioi r, d₁ t) = -F r := by
    have hi : IntegrableOn (fun t => κ * d₁ t) (Ioi r) :=
      (hd₁.mono_set (Ioi_subset_Ioi hr)).const_mul κ
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hFCont.continuousWithinAt
      (fun s hs => hF s (hr.trans_lt hs)) hi hFzero
    rw [integral_const_mul, zero_sub] at h
    exact h
  exact ⟨hFlux, hTail⟩

private theorem radial_shell_split (u : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hd₁ : IntegrableOn (fun t => t * (u t) ^ 2) (Ioi 0))
    (hd₂ : IntegrableOn (fun t => t ^ 2 * (u t) ^ 2) (Ioi 0)) :
    (∫ t in Ioi 0, t ^ 2 * (max r t)⁻¹ * (u t) ^ 2) =
      r⁻¹ * (∫ t in 0..r, t ^ 2 * (u t) ^ 2) + ∫ t in Ioi r, t * (u t) ^ 2 := by
  let d₁ : ℝ → ℝ := fun r => r * (u r) ^ 2
  let d₂ : ℝ → ℝ := fun r => r ^ 2 * (u r) ^ 2
  let shell : ℝ → ℝ := fun t => t ^ 2 * (max r t)⁻¹ * (u t) ^ 2
  have hShell : ∫ t in Ioi 0, shell t =
      r⁻¹ * (∫ t in 0..r, d₂ t) + ∫ t in Ioi r, d₁ t := by
    have he₁ : EqOn (fun t => r⁻¹ * d₂ t) shell (Ioc 0 r) := by
      intro t ht
      simp only [shell, max_eq_left ht.2, d₂]
      ring
    have he₂ : EqOn d₁ shell (Ioi r) := by
      intro t ht
      have ht0 : 0 < t := hr.trans_lt ht
      dsimp [shell, d₁]
      rw [max_eq_right ht.le]
      field_simp [ht0.ne']
    have hi₁' : IntegrableOn (fun t => r⁻¹ * d₂ t) (Ioc 0 r) :=
      (hd₂.mono_set (show Ioc 0 r ⊆ Ioi 0 from fun _ h => h.1)).const_mul r⁻¹
    have hi₁ := hi₁'.congr_fun he₁ measurableSet_Ioc
    have hi₂ := (hd₁.mono_set (Ioi_subset_Ioi hr)).congr_fun he₂ measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hr,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi₁ hi₂,
      ← setIntegral_congr_fun measurableSet_Ioc he₁,
      ← setIntegral_congr_fun measurableSet_Ioi he₂,
      integral_const_mul, intervalIntegral.integral_of_le hr]
  exact hShell

private theorem radial_shell_eval (u v : ℝ → ℝ) (κ r : ℝ) (hr : 0 ≤ r)
    (hd₁ : IntegrableOn (fun t => t * (u t) ^ 2) (Ioi 0))
    (hd₂ : IntegrableOn (fun t => t ^ 2 * (u t) ^ 2) (Ioi 0))
    (hFlux : ∀ r ≥ 0, r ^ 2 * deriv v r = κ * ∫ t in 0..r, t ^ 2 * (u t) ^ 2)
    (hTail : ∀ r ≥ 0, κ * (∫ t in Ioi r, t * (u t) ^ 2) = -(v r + r * deriv v r)) :
    κ * (∫ t in Ioi 0, t ^ 2 * (max r t)⁻¹ * (u t) ^ 2) = -v r := by
  let q : ℝ → ℝ := fun r => r ^ 2 * deriv v r
  let F : ℝ → ℝ := fun r => v r + r * deriv v r
  let d₁ : ℝ → ℝ := fun r => r * (u r) ^ 2
  let d₂ : ℝ → ℝ := fun r => r ^ 2 * (u r) ^ 2
  let shell : ℝ → ℝ := fun t => t ^ 2 * (max r t)⁻¹ * (u t) ^ 2
  have hShell : ∫ t in Ioi 0, shell t =
      r⁻¹ * (∫ t in 0..r, d₂ t) + ∫ t in Ioi r, d₁ t :=
    radial_shell_split u r hr hd₁ hd₂
  have hShellV : κ * (∫ t in Ioi 0, shell t) = -v r := by
    rw [hShell]
    have h₁ : q r = κ * ∫ t in 0..r, d₂ t := hFlux r hr
    have h₂ : κ * (∫ t in Ioi r, d₁ t) = -F r := hTail r hr
    by_cases h0 : r = 0
    · rw [h0] at h₂ ⊢
      simpa [F] using h₂
    · have hEq : κ * (r⁻¹ * (∫ t in 0..r, d₂ t)) = r * deriv v r := by
        rw [← mul_assoc, mul_comm κ, mul_assoc, ← h₁]
        dsimp [q]
        field_simp [h0]
      rw [mul_add, hEq, h₂]
      dsimp [F]
      ring
  exact hShellV

private theorem radial_cartesian_norm (F₀ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    radialCartesian F₀ (fun i => y i) = virialRadial (radialCartesian F₀) ‖y‖ := by
  change F₀ (radiusSq (fun i => y i)) = F₀ (radiusSq (Pi.single 0 ‖y‖))
  rw [radius_axis, EuclideanSpace.real_norm_sq_eq, radiusSq]

private theorem radial_density_integrable (u : ℝ → ℝ)
    (hd₂ : IntegrableOn (fun t => t ^ 2 * (u t) ^ 2) (Ioi 0)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) => (u ‖y‖) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin 3)
  apply (integrable_fun_norm_addHaar (volume : Measure E) (f := fun t => (u t) ^ 2)).2
  simpa [E, smul_eq_mul] using hd₂

/-- The native weighted radial Poisson row fixes the actual Newtonian potential, with the
normalization fixed by decay at infinity. The imported shell identity applies to the
noncompact integrable radial matter density. -/
theorem standing_radial_newtonian_kernel (f g : ℝ → ℝ) (freq C : ℝ) (hC : 0 ≤ C)
    (H : StandingWeightedProfile (radialCartesian f) (radialCartesian g) freq C)
    (x : EuclideanSpace ℝ (Fin 3)) :
    radialCartesian g (fun i => x i) =
      -(19 / 12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
        TauCeti.newtonianKernel 3 (x - y) * (radialCartesian f (fun i => y i)) ^ 2 := by
  let u := virialRadial (radialCartesian f)
  let v := virialRadial (radialCartesian g)
  let κ : ℝ := 19 / 12
  have hu := (radial_smooth H.matterSmooth).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)
  have hv := (radial_smooth H.regulatorSmooth).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)
  obtain ⟨hU, hV, hD⟩ := standing_radial_orders f g freq C hC H
  obtain ⟨hd₁, hd₂⟩ := radial_density_integrals u hu.continuous hU
  have hLap := standing_radial_second_deriv f g freq C H
  obtain ⟨hFlux, hTail⟩ := radial_integrated_flux u v κ hu.continuous hv hV hD hd₁ hLap
  let E := EuclideanSpace ℝ (Fin 3)
  have hSource := radial_density_integrable u hd₂
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  let shell : ℝ → ℝ := fun t => t ^ 2 * (max r t)⁻¹ * (u t) ^ 2
  have hShellV : κ * (∫ t in Ioi 0, shell t) = -v r :=
    radial_shell_eval u v κ r hr hd₁ hd₂ hFlux hTail
  have hKernel : (∫ y : E, TauCeti.newtonianKernel 3 (x-y) * (u ‖y‖) ^ 2) =
      ∫ t in Ioi 0, shell t := by
    simpa only [E, shell, r] using radial_newtonian_shell u hSource x
  simp_rw [radial_cartesian_norm]
  rw [hKernel]
  dsimp [κ] at hShellV
  linarith only [hShellV]

/-- The same verified standing live-convergence profile has a nonzero central
matter amplitude and its regulator is the independent Coulomb integral. -/
theorem choquard_native_newtonian_kernel :
    ∃ a > 0, ∃ t₀ L : ℝ, 1 < L ∧
      ∃ C ≥ 0,
      StandingWeightedProfile (choquardMatterProfile a t₀) (choquardRegulatorProfile a t₀ L)
        (choquardFrequency L) C ∧
      choquardMatterProfile a t₀ 0 ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        choquardRegulatorProfile a t₀ L (fun i => x i) =
          -(19 / 12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
            TauCeti.newtonianKernel 3 (x - y) *
              (choquardMatterProfile a t₀ (fun i => y i)) ^ 2 := by
  obtain ⟨a, ha, t₀, L, hL, C, hC, H, _⟩ := choquard_live_slow_time_convergence
  have hA : choquardMatterProfile a t₀ 0 = (6 * Real.sqrt 2 / 19) * a := by
    simp [choquardMatterProfile, radialCartesian, radiusSq, choquardSquaredPath, choquardRadialPath]
  refine ⟨a, ha, t₀, L, hL, C, hC, H, ?_, ?_⟩
  · rw [hA]
    exact (show 0 < (6 * Real.sqrt 2 / 19) * a by positivity).ne'
  · intro x
    exact standing_radial_newtonian_kernel _ _ _ C hC H x

end
end C19SchrodingerPoisson
