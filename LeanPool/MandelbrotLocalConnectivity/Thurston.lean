/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.SmoothApprox
public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot
public import Aesop

/-! # Sections 7.1 and 7.2 of the primitive-copies paper: Lemma 7.3 and Lemma 7.1

* `lemma_7_3`, `lemma_7_3_compact`: a lift contracts the dual quadratic-differential norm,
  uniformly on
  compact sets, and paths of bounded length from a fixed point stay in a compact subset of `𝒴`.
* `lemma_7_1`: the component of `𝒞_p` containing the constant class at a center contains no
  constant class
  at another parameter. `𝒞_p` is an actual topological space here (`Cp`), and components are
  connected
  components. `lemma_7_1_path` is the statement for a path `c_s` with a continuous family `γ_s`.

No hypotheses are taken from the literature: everything is proved from Mathlib.

Differences from the paper's text:
* `p = n + 3`; marks are indexed cyclically by `Fin p`, so `y_p = y 0 = 0`, `y_1 = 1`, and the
  lift equations
  are `T_y(X_i) = y_{i+1}` for all `i`.
* Norms and lengths take values in `[0, ∞]`; finiteness is proved (`qnorm_ne_top`, `dnorm_le`,
  `exists_smooth`).
* `𝒞_p` is the quotient, by homotopy with fixed endpoints in `Y_c`, of the space of pairs `(c, γ)`
  with the
  topology of uniform convergence. The paper describes the topology by moving the punctures; that
  the two
  agree, and that `𝒞_p → X_p` is a covering, is neither used nor proved. The paper's description
  of paths
  in `𝒞_p` by families `(c_s, γ_s)` is proved for this topology: `mem_component_iff`.
* The paper smooths the parameter path. Here the path of tuples is smoothed inside `𝒴` instead,
  which keeps the
  homotopy class and needs no lifting to `𝒞_p`.
* Continuity of the norms in the configuration is replaced by Fatou's lemma (`fatou_pos`). Möbius
  invariance of
  the norm is replaced by one estimate for three arbitrary marks (`cross_deriv`).
* Strictness: the open mapping theorem for `q(-z)/q(z)` at a pole replaces "constant ratio, equal
  to `1`
  by integrability". -/

@[expose] public section

open Set Filter Topology MeasureTheory Complex
open scoped Real ENNReal

namespace MLC.Thurston

/-! ## Integral estimates in the plane -/

lemma lintegral_radial (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z : ℂ, g ‖z‖ = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod]
  · have : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r, θ).1 •
        g ‖Complex.polarCoord.symm (r, θ)‖ = ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * g r) := by
      intro r hr
      have hr' : |r| = r := abs_of_pos hr
      simp only [Complex.norm_polarCoord_symm, hr', smul_eq_mul, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [mul_comm, show π - -π = 2 * π by ring]
    rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_const_mul _ (by fun_prop)]
  · simp only [Complex.norm_polarCoord_symm]
    exact Measurable.aemeasurable (by fun_prop)

/-- the radial majorant of `1/(|z||z-w|)` -/
noncomputable def maj (ρ R t : ℝ) : ℝ≥0∞ :=
  (Iio ρ).indicator (fun t => ENNReal.ofReal (1 / (ρ * t))) t +
    (Ico ρ R).indicator (fun t => ENNReal.ofReal (1 / t ^ 2)) t

lemma measurable_maj (ρ R : ℝ) : Measurable (maj ρ R) := by
  unfold maj
  exact ((by fun_prop : Measurable _).indicator measurableSet_Iio).add
    ((by fun_prop : Measurable _).indicator measurableSet_Ico)

lemma lintegral_maj {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    ∫⁻ z : ℂ, maj ρ R ‖z‖ ≤ ENNReal.ofReal (2 * π * (1 + Real.log (R / ρ))) := by
  rw [lintegral_radial _ (measurable_maj ρ R), ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
  gcongr
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * maj ρ R r =
      (Iio ρ).indicator (fun _ => ENNReal.ofReal (1 / ρ)) r +
        (Ico ρ R).indicator (fun t => ENNReal.ofReal (t⁻¹)) r := by
    intro r hr
    have hr' : 0 < r := hr
    unfold maj
    rw [mul_add]
    congr 1
    · by_cases h : r ∈ Iio ρ
      · simp only [indicator_of_mem h]
        rw [← ENNReal.ofReal_mul hr'.le]; congr 1; field_simp
      · simp only [indicator_of_notMem h, mul_zero]
    · by_cases h : r ∈ Ico ρ R
      · simp only [indicator_of_mem h]
        rw [← ENNReal.ofReal_mul hr'.le]; congr 1; field_simp
      · simp only [indicator_of_notMem h, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_add_left
    (measurable_const.indicator measurableSet_Iio), ENNReal.ofReal_add zero_le_one
    (Real.log_nonneg (by rwa [one_le_div hρ]))]
  gcongr
  · rw [lintegral_indicator measurableSet_Iio, lintegral_const,
      Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [sub_zero, one_div, inv_mul_cancel₀ hρ.ne']
  · rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
    have h2 : Ico ρ R ∩ Ioi 0 = Ico ρ R :=
      inter_eq_left.2 fun x hx => hρ.trans_le hx.1
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal]
    · apply ENNReal.ofReal_le_ofReal
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
        integral_inv_of_pos hρ (hρ.trans_le hR)]
    · have : ContinuousOn (fun x : ℝ => x⁻¹) (Icc ρ R) :=
        continuousOn_inv₀.mono fun x hx => (hρ.trans_le hx.1).ne'
      exact (this.integrableOn_Icc).mono_set Ico_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact inv_nonneg.2 (hρ.trans_le hx.1).le

lemma lintegral_tail {R : ℝ} (hR : 0 < R) :
    ∫⁻ z : ℂ, (Ici R).indicator (fun t => ENNReal.ofReal (1 / t ^ 3)) ‖z‖ ≤
      ENNReal.ofReal (2 * π / R) := by
  rw [lintegral_radial _ ((by fun_prop : Measurable _).indicator measurableSet_Ici),
    div_eq_mul_inv, ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
  gcongr
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r *
      (Ici R).indicator (fun t => ENNReal.ofReal (1 / t ^ 3)) r =
        (Ici R).indicator (fun t => ENNReal.ofReal (t ^ (-2 : ℝ))) r := by
    intro r hr
    have hr' : 0 < r := hr
    by_cases h : r ∈ Ici R
    · simp only [indicator_of_mem h]
      rw [← ENNReal.ofReal_mul hr'.le]; congr 1
      rw [Real.rpow_neg hr'.le]; norm_cast; field_simp
    · simp only [indicator_of_notMem h, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.2 fun x hx => mem_Ioi.2 (hR.trans_le hx), setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_Ioi_rpow_of_lt (by norm_num) hR]
    norm_num
    rw [Real.rpow_neg_one]
  · exact integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (hR.trans hx).le _

lemma maj_bound {w z : ℂ} {R : ℝ} (hw : w ≠ 0) (hz : ‖z‖ < R) (hwR : ‖w‖ ≤ R) (hz0 : z ≠ 0)
    (hzw : z ≠ w) :
    ENNReal.ofReal (1 / (‖z‖ * ‖z - w‖)) ≤
      maj (‖w‖ / 2) (2 * R) ‖z‖ + maj (‖w‖ / 2) (2 * R) ‖z - w‖ :=
  by
  have ht : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hu : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    calc
      ‖w‖ = ‖z - (z - w)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have h2 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
  set t := ‖z‖
  set u := ‖z - w‖
  set r := ‖w‖
  by_cases hA : t < r / 2
  · have hle : ENNReal.ofReal (1 / (t * u)) ≤ maj (r / 2) (2 * R) t :=
      by
      unfold maj
      rw [indicator_of_mem (mem_Iio.2 hA)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (self_le_add_right _ _)
      rw [mul_comm t u]
      gcongr
      linarith
    exact hle.trans (self_le_add_right _ _)
  by_cases hB : u < r / 2
  · have hle : ENNReal.ofReal (1 / (t * u)) ≤ maj (r / 2) (2 * R) u :=
      by
      unfold maj
      rw [indicator_of_mem (mem_Iio.2 hB)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (self_le_add_right _ _)
      gcongr
      linarith
    exact hle.trans (self_le_add_left _ _)
  push Not at hA hB
  have e1 : maj (r / 2) (2 * R) t = ENNReal.ofReal (1 / t ^ 2) :=
    by
    unfold maj
    rw [indicator_of_notMem (by simpa using hA),
      indicator_of_mem (mem_Ico.2 ⟨hA, by linarith⟩), zero_add]
  have e2 : maj (r / 2) (2 * R) u = ENNReal.ofReal (1 / u ^ 2) :=
    by
    unfold maj
    rw [indicator_of_notMem (by simpa using hB),
      indicator_of_mem (mem_Ico.2 ⟨hB, by linarith⟩), zero_add]
  rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : 1 / (t * u) = (1 / t) * (1 / u) := by field_simp
  have h3 : 1 / t ^ 2 = (1 / t) ^ 2 := by field_simp
  have h4 : 1 / u ^ 2 = (1 / u) ^ 2 := by field_simp
  rw [this, h3, h4]
  nlinarith [sq_nonneg (1 / t - 1 / u), sq_nonneg (1 / t), sq_nonneg (1 / u)]

/-- The growth function: comparable to `log (1/|w|)` near `0`. -/
noncomputable def Phi (w : ℂ) : ℝ := (1 + ‖w‖ ^ 2) * (1 + Real.log (1 + 1 / ‖w‖ ^ 2))

lemma log_aux {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ 1 + Real.log (1 + x ^ 2) := by
  have h1 : (1 + x) ≤ Real.exp 1 * (1 + x ^ 2) := by
    have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  calc Real.log (1 + x) ≤ Real.log (Real.exp 1 * (1 + x ^ 2)) := Real.log_le_log (by linarith) h1
    _ = _ := by rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

/-- Three simple poles: the estimate `‖q‖ ≤ C |x| log (1/|x|)` of the paper, in a form valid for
all positions of three distinct points `a, b, c`, with `w = (b - a) / (c - a)`. -/
lemma three_pole_bound : ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℂ, a ≠ b → b ≠ c → a ≠ c →
    ∫⁻ z : ℂ, ENNReal.ofReal (‖b - c‖ / (‖z - a‖ * ‖z - b‖ * ‖z - c‖)) ≤
      ENNReal.ofReal (C * Phi ((b - a) / (c - a))) := by
  refine ⟨200 * π, by positivity, fun a b c hab hbc hac => ?_⟩
  set u := b - a with hu
  set v := c - a with hv
  have hu0 : u ≠ 0 := sub_ne_zero.2 hab.symm
  have hv0 : v ≠ 0 := sub_ne_zero.2 hac.symm
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set R := 2 * (‖u‖ + ‖v‖) with hR
  have hR0 : 0 < R := by positivity
  have hbd : ∀ z : ℂ, z ≠ a → z ≠ b → z ≠ c →
      ENNReal.ofReal (‖b - c‖ / (‖z - a‖ * ‖z - b‖ * ‖z - c‖)) ≤
      ((maj (‖u‖ / 2) (2 * R) ‖z - a‖ + maj (‖u‖ / 2) (2 * R) ‖z - b‖) +
       (maj (‖v‖ / 2) (2 * R) ‖z - a‖ + maj (‖v‖ / 2) (2 * R) ‖z - c‖)) +
       ENNReal.ofReal (2 * R) *
        (Ici R).indicator (fun t => ENNReal.ofReal (1 / t ^ 3)) ‖z - a‖ := by
    intro z hza hzb hzc
    have pa : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
    have pb : 0 < ‖z - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hzb)
    have pc : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    have eb : z - b = (z - a) - u := by rw [hu]; ring
    have ec : z - c = (z - a) - v := by rw [hv]; ring
    have tri : ‖b - c‖ ≤ ‖z - b‖ + ‖z - c‖ := by
      calc ‖b - c‖ = ‖(z - c) - (z - b)‖ := by ring_nf
        _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
    by_cases hz : ‖z - a‖ < R
    · refine le_trans ?_ (self_le_add_right _ _)
      have h1 := maj_bound (R := R) hu0 hz (by linarith) (sub_ne_zero.2 hza)
        (by rw [← sub_ne_zero, ← eb]; exact sub_ne_zero.2 hzb)
      have h2 := maj_bound (R := R) hv0 hz (by linarith) (sub_ne_zero.2 hza)
        (by rw [← sub_ne_zero, ← ec]; exact sub_ne_zero.2 hzc)
      rw [← eb] at h1
      rw [← ec] at h2
      refine le_trans ?_ (add_le_add h1 h2)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show 1 / (‖z - a‖ * ‖z - b‖) + 1 / (‖z - a‖ * ‖z - c‖) =
        (‖z - b‖ + ‖z - c‖) / (‖z - a‖ * ‖z - b‖ * ‖z - c‖) by field_simp; ring]
      gcongr
    · push Not at hz
      refine le_trans ?_ (self_le_add_left _ _)
      rw [indicator_of_mem (mem_Ici.2 hz), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖z - a‖ / 2 ≤ ‖z - b‖ := by
        have := norm_sub_norm_le (z - a) u
        rw [← eb] at this; linarith
      have h2 : ‖z - a‖ / 2 ≤ ‖z - c‖ := by
        have := norm_sub_norm_le (z - a) v
        rw [← ec] at this; linarith
      have h3 : ‖b - c‖ ≤ R / 2 := by
        calc ‖b - c‖ = ‖u - v‖ := by rw [hu, hv]; ring_nf
          _ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
          _ = R / 2 := by rw [hR]; ring
      calc ‖b - c‖ / (‖z - a‖ * ‖z - b‖ * ‖z - c‖)
          ≤ (R / 2) / (‖z - a‖ * (‖z - a‖ / 2) * (‖z - a‖ / 2)) := by gcongr
        _ = 2 * R * (1 / ‖z - a‖ ^ 3) := by field_simp
  have hae : ∀ᵐ z : ℂ, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
    have := (Set.toFinite ({a, b, c} : Set ℂ)).countable.ae_notMem (volume : Measure ℂ)
    filter_upwards [this] with z hz
    simpa using hz
  have hmaj : ∀ (x : ℂ) (ρ R : ℝ), ∫⁻ z : ℂ, maj ρ R ‖z - x‖ = ∫⁻ z : ℂ, maj ρ R ‖z‖ :=
    fun x ρ R => lintegral_sub_right_eq_self (fun z : ℂ => maj ρ R ‖z‖) x
  have hm : ∀ (x : ℂ) (ρ R : ℝ), Measurable fun z : ℂ => maj ρ R ‖z - x‖ := fun x ρ R =>
    (measurable_maj ρ R).comp (by fun_prop)
  refine (lintegral_mono_ae (hae.mono fun z hz => hbd z hz.1 hz.2.1 hz.2.2)).trans ?_
  rw [lintegral_add_left (((hm _ _ _).fun_add (hm _ _ _)).fun_add ((hm _ _ _).fun_add (hm _ _ _))),
    lintegral_add_left ((hm _ _ _).fun_add (hm _ _ _)), lintegral_add_left (hm _ _ _),
    lintegral_add_left (hm _ _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self
      (fun z : ℂ => (Ici R).indicator (fun t => ENNReal.ofReal (1 / t ^ 3)) ‖z‖) a]
  simp only [hmaj]
  have hRu : ‖u‖ / 2 ≤ 2 * R := by rw [hR]; linarith
  have hRv : ‖v‖ / 2 ≤ 2 * R := by rw [hR]; linarith
  have I1 := lintegral_maj (half_pos hu') hRu
  have I2 := lintegral_maj (half_pos hv') hRv
  have I3 := lintegral_tail hR0
  set w := u / v with hw
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 (div_ne_zero hu0 hv0)
  have hwn : ‖w‖ = ‖u‖ / ‖v‖ := norm_div _ _
  have L1 : Real.log (2 * R / (‖u‖ / 2)) ≤ 8 + Real.log (1 + 1 / ‖w‖ ^ 2) := by
    have e : 2 * R / (‖u‖ / 2) = 8 * (1 + 1 / ‖w‖) := by rw [hwn, hR]; field_simp; ring
    have h8 : Real.log 8 ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
    have := log_aux (x := 1 / ‖w‖) (by positivity)
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    rw [one_div_pow] at this
    linarith
  have L2 : Real.log (2 * R / (‖v‖ / 2)) ≤ 8 + ‖w‖ ^ 2 := by
    have e : 2 * R / (‖v‖ / 2) = 8 * (1 + ‖w‖) := by rw [hwn, hR]; field_simp; ring
    have h8 : Real.log 8 ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
    have := log_aux (x := ‖w‖) (by positivity)
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ‖w‖ ^ 2 by positivity)
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hl0 : 0 ≤ Real.log (1 + 1 / ‖w‖ ^ 2) :=
    Real.log_nonneg (by have : 0 < 1 / ‖w‖ ^ 2 := by positivity
                        linarith)
  have hlu : 0 ≤ Real.log (2 * R / (‖u‖ / 2)) := Real.log_nonneg (by rwa [one_le_div (half_pos
      hu')])
  have hlv : 0 ≤ Real.log (2 * R / (‖v‖ / 2)) := Real.log_nonneg (by rwa [one_le_div (half_pos
      hv')])
  calc _ ≤ (ENNReal.ofReal (2 * π * (1 + Real.log (2 * R / (‖u‖ / 2)))) +
          ENNReal.ofReal (2 * π * (1 + Real.log (2 * R / (‖u‖ / 2)))) +
          (ENNReal.ofReal (2 * π * (1 + Real.log (2 * R / (‖v‖ / 2)))) +
          ENNReal.ofReal (2 * π * (1 + Real.log (2 * R / (‖v‖ / 2)))))) +
          ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * π / R) := by gcongr
    _ = ENNReal.ofReal (4 * π * (1 + Real.log (2 * R / (‖u‖ / 2))) +
          4 * π * (1 + Real.log (2 * R / (‖v‖ / 2))) + 4 * π) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        unfold Phi
        set l := Real.log (1 + 1 / ‖w‖ ^ 2)
        have hpi := Real.pi_pos
        have : 4 * (1 + Real.log (2 * R / (‖u‖ / 2))) + 4 * (1 + Real.log (2 * R / (‖v‖ / 2))) + 4
            ≤ 200 * ((1 + ‖w‖ ^ 2) * (1 + l)) := by
          nlinarith [mul_nonneg (sq_nonneg ‖w‖) hl0, sq_nonneg ‖w‖]
        nlinarith

/-! ## Quadratic differentials with simple poles at marked points -/

section QD
variable {ι : Type*} [Fintype ι]

/-- The function `q(z) = ∑ s_k / (z - y_k)`, coefficient of `dz²`. -/
noncomputable def qd (y s : ι → ℂ) (z : ℂ) : ℂ := ∑ k, s k / (z - y k)

lemma qd_apply (y s : ι → ℂ) (z : ℂ) : qd y s z = ∑ k, s k / (z - y k) := rfl

/-- Coefficient vectors of the space `QD(y)`: at most simple poles, all at the marks `y k` and `∞`;
a simple pole at `∞` means `q = O(z⁻³)`, i.e. `∑ s_k = 0` and `∑ y_k s_k = 0`. -/
def QD (y : ι → ℂ) : Set (ι → ℂ) := {s | ∑ k, s k = 0 ∧ ∑ k, y k * s k = 0}

/-- The norm `‖q‖ = ∫_ℂ |q|`, in `[0, ∞]`; finite by `qnorm_ne_top`. -/
noncomputable def qnorm (y s : ι → ℂ) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖qd y s z‖ₑ

/-- The dual norm `|v| = sup {|⟨q, v⟩| : q ∈ QD(y), ‖q‖ ≤ 1}`, with `⟨q, v⟩ = ∑ s_k v_k`. -/
noncomputable def dnorm (y v : ι → ℂ) : ℝ≥0∞ :=
  ⨆ s ∈ {s | s ∈ QD y ∧ qnorm y s ≤ 1}, ‖∑ k, s k * v k‖ₑ

@[fun_prop] lemma measurable_qd (y s : ι → ℂ) : Measurable (qd y s) := by
  unfold qd; fun_prop

lemma qd_smul (y s : ι → ℂ) (c z : ℂ) : qd y (c • s) z = c * qd y s z := by
  simp only [qd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_div_assoc]

lemma qnorm_smul (y s : ι → ℂ) (c : ℂ) : qnorm y (c • s) = ‖c‖ₑ * qnorm y s := by
  unfold qnorm
  simp only [qd_smul, eNorm_mul]
  exact lintegral_const_mul _ (by fun_prop)

lemma QD_smul {y s : ι → ℂ} (hs : s ∈ QD y) (c : ℂ) : c • s ∈ QD y := by
  obtain ⟨h1, h2⟩ := hs
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]
  · have : ∀ k, y k * (c • s) k = c * (y k * s k) := fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, ← Finset.mul_sum, h2, mul_zero]

omit [Fintype ι] in
lemma ae_ne_marks [Countable ι] (y : ι → ℂ) : ∀ᵐ z : ℂ, ∀ k, z ≠ y k := by
  have := (Set.countable_range y).ae_notMem (volume : Measure ℂ)
  filter_upwards [this] with z hz k h
  exact hz ⟨k, h.symm⟩

/-- the coefficient vector of `1 / ((z - y a)(z - y b)(z - y c))` -/
noncomputable def tri [DecidableEq ι] (y : ι → ℂ) (a b c : ι) : ι → ℂ :=
  Pi.single a (1 / ((y a - y b) * (y a - y c))) + Pi.single b (1 / ((y b - y a) * (y b - y c))) +
    Pi.single c (1 / ((y c - y a) * (y c - y b)))

lemma sum_tri [DecidableEq ι] (y : ι → ℂ) (a b c : ι) (f : ι → ℂ) : ∑ k, tri y a b c k * f k =
    1 / ((y a - y b) * (y a - y c)) * f a + 1 / ((y b - y a) * (y b - y c)) * f b +
    1 / ((y c - y a) * (y c - y b)) * f c := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp [Pi.single_apply]

lemma tri_mem [DecidableEq ι] {y : ι → ℂ} {a b c : ι} (hab : y a ≠ y b) (hbc : y b ≠ y c)
    (hac : y a ≠ y c) : tri y a b c ∈ QD y := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hbc
  have h3 := sub_ne_zero.2 hac
  have h1' := sub_ne_zero.2 hab.symm
  have h2' := sub_ne_zero.2 hbc.symm
  have h3' := sub_ne_zero.2 hac.symm
  constructor
  · have := sum_tri y a b c (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    rw [← neg_sub (y a) (y b), ← neg_sub (y a) (y c), ← neg_sub (y b) (y c)]
    field_simp
    ring
  · have := sum_tri y a b c y
    simp only [mul_comm (y _) (tri y a b c _)]
    rw [this]
    rw [← neg_sub (y a) (y b), ← neg_sub (y a) (y c), ← neg_sub (y b) (y c)]
    field_simp
    ring

lemma qd_tri [DecidableEq ι] {y : ι → ℂ} {a b c : ι} (hab : y a ≠ y b) (hbc : y b ≠ y c)
    (hac : y a ≠ y c) {z : ℂ} (hz : ∀ k, z ≠ y k) :
    qd y (tri y a b c) z = 1 / ((z - y a) * (z - y b) * (z - y c)) := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hbc
  have h3 := sub_ne_zero.2 hac
  have za := sub_ne_zero.2 (hz a)
  have zb := sub_ne_zero.2 (hz b)
  have zc := sub_ne_zero.2 (hz c)
  unfold qd
  simp only [div_eq_mul_inv (tri y a b c _)]
  rw [sum_tri]
  rw [← neg_sub (y a) (y b), ← neg_sub (y a) (y c), ← neg_sub (y b) (y c)]
  field_simp
  ring

/-- Bound for the three-pole differential. -/
lemma qnorm_tri : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → ℂ) (a b c : ι),
    y a ≠ y b → y b ≠ y c → y a ≠ y c →
    ‖y b - y c‖ₑ * qnorm y (tri y a b c) ≤
      ENNReal.ofReal (C * Phi ((y b - y a) / (y c - y a))) := by
  obtain ⟨C, hC, h⟩ := three_pole_bound
  refine ⟨C, hC, fun ι _ _ y a b c hab hbc hac => ?_⟩
  refine le_trans (le_of_eq ?_) (h (y a) (y b) (y c) hab hbc hac)
  unfold qnorm
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae ((ae_ne_marks y).mono fun z hz => ?_)
  simp only
  rw [qd_tri hab hbc hac hz, ← eNorm_mul, ← ofReal_norm]
  congr 1
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_one, mul_one_div]

lemma qd_eq_zero_coeff {y s : ι → ℂ} (hy : Function.Injective y) {U : Set ℂ} (hU : U.Infinite)
    (h : ∀ z ∈ U, (∀ k, z ≠ y k) ∧ qd y s z = 0) : s = 0 := by
  classical
  let P : Polynomial ℂ := ∑ k, Polynomial.C (s k) *
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (y j))
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hU.mono fun z hz => ?_)
    obtain ⟨h1, h2⟩ := h z hz
    change P.eval z = 0
    have : P.eval z = (∏ j, (z - y j)) * qd y s z := by
      simp only [P, qd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have := sub_ne_zero.2 (h1 k)
      field_simp
    rw [this, h2, mul_zero]
  funext k
  have h1 : P.eval (y k) = s k * ∏ j ∈ Finset.univ.erase k, (y k - y j) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ k⟩) (sub_self _),
      mul_zero]
  rw [hP, Polynomial.eval_zero] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_right (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
  exact sub_ne_zero.2 (hy.ne (Finset.ne_of_mem_erase hj).symm)

lemma continuousAt_qd {y s : ι → ℂ} {z : ℂ} (hz : ∀ k, z ≠ y k) : ContinuousAt (qd y s) z := by
  have h : ∀ k, ContinuousAt (fun z => s k / (z - y k)) z := fun k =>
    ContinuousAt.div₀ continuousAt_const (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 (hz k))
  have h2 : ContinuousAt (fun z => ∑ k, s k / (z - y k)) z :=
    tendsto_finsetSum Finset.univ fun k _ => h k
  exact h2

/-- `‖q‖ = 0` only for `q = 0`. -/
lemma eq_zero_of_ae {y s : ι → ℂ} (hy : Function.Injective y) (h : ∀ᵐ z : ℂ, qd y s z = 0) :
    s = 0 := by
  have h1 : ∀ᵐ z : ℂ, (∀ k, z ≠ y k) ∧ qd y s z = 0 := (ae_ne_marks y).and h
  refine qd_eq_zero_coeff hy (U := {z | (∀ k, z ≠ y k) ∧ qd y s z = 0}) (fun hf => ?_)
    fun z hz => hz
  have h2 := hf.countable.ae_notMem (volume : Measure ℂ)
  obtain ⟨z, hz⟩ := (h1.and h2).exists
  exact hz.2 hz.1

/-- Fatou's lemma and compactness: a family of nonnegative integrals, continuous in the parameter
for almost every `z` and never zero, is bounded below on compact sets. -/
lemma fatou_pos {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] {K : Set Z}
    (hK : IsCompact K) (G : Z → ℂ → ℝ≥0∞) (hm : ∀ p, Measurable (G p))
    (hc : ∀ p ∈ K, ∀ᵐ z : ℂ, ContinuousAt (fun p => G p z) p)
    (h0 : ∀ p ∈ K, ∫⁻ z : ℂ, G p z ≠ 0) : ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ∀ p ∈ K, ε ≤ ∫⁻ z : ℂ, G p z := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, ∃ p ∈ K, ∫⁻ z : ℂ, G p z < (n + 1 : ℝ≥0∞)⁻¹ := fun n =>
    hcon _ (by simp)
  choose u huK hu using this
  obtain ⟨p, hpK, φ, hφ, hlim⟩ := hK.tendsto_subseq huK
  refine h0 p hpK (le_antisymm ?_ zero_le)
  have h1 : ∫⁻ z : ℂ, G p z = ∫⁻ z : ℂ, liminf (fun n => G (u (φ n)) z) atTop := by
    refine lintegral_congr_ae ((hc p hpK).mono fun z hz => ?_)
    exact (Tendsto.liminf_eq (hz.tendsto.comp hlim)).symm
  rw [h1]
  refine (lintegral_liminf_le fun n => hm _).trans ?_
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  have h3 : Tendsto (fun n => ∫⁻ z : ℂ, G (u (φ n)) z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2.comp hφ.tendsto_atTop)
      (fun _ => zero_le) (fun n => (hu (φ n)).le)
  exact h3.liminf_eq.le

/-- `|⟨q, v⟩| ≤ ‖q‖ |v|`. -/
lemma pairing_le {y : ι → ℂ} (hy : Function.Injective y) {s : ι → ℂ} (hs : s ∈ QD y)
    (hfin : qnorm y s ≠ ∞) (v : ι → ℂ) : ‖∑ k, s k * v k‖ₑ ≤ qnorm y s * dnorm y v := by
  by_cases h0 : qnorm y s = 0
  · have : s = 0 := by
      refine eq_zero_of_ae hy ?_
      have := (lintegral_eq_zero_iff (by fun_prop)).1 h0
      filter_upwards [this] with z hz
      simpa using hz
    simp [this]
  set r : ℝ := (qnorm y s).toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos h0 hfin
  have hrq : ENNReal.ofReal r = qnorm y s := ENNReal.ofReal_toReal hfin
  have hen : ‖((r : ℂ))‖ₑ = qnorm y s := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0.le, hrq]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h1 : qnorm y ((r : ℂ)⁻¹ • s) ≤ 1 := by
    rw [qnorm_smul, eNorm_inv hrc, hen, ENNReal.inv_mul_cancel h0 hfin]
  have h2 : ‖∑ k, ((r : ℂ)⁻¹ • s) k * v k‖ₑ ≤ dnorm y v :=
    le_iSup₂ (f := fun (s : ι → ℂ) (_ : s ∈ {s | s ∈ QD y ∧ qnorm y s ≤ 1}) => ‖∑ k, s k * v k‖ₑ)
      ((r : ℂ)⁻¹ • s) ⟨QD_smul hs _, h1⟩
  have h3 : ∑ k, s k * v k = (r : ℂ) * ∑ k, ((r : ℂ)⁻¹ • s) k * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h3, eNorm_mul, hen]
  gcongr

end QD

/-! ## Change of variables under `z ↦ 1 + a z²` -/

lemma abs_det_mul (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
  have : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.sq_norm, Complex.normSq_apply]
  rw [this, abs_of_nonneg (by positivity)]

lemma volume_re_eq_zero : volume {z : ℂ | z.re = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.reLm) (by
    intro h
    have : (1 : ℂ) ∈ LinearMap.ker Complex.reLm := h ▸ Submodule.mem_top
    simp at this)
  convert h using 2
  ext z
  simp

/-- `T(z) = 1 + a z²` is two-to-one off a null set. -/
lemma lintegral_comp_T {a : ℂ} (ha : a ≠ 0) (G : ℂ → ℝ≥0∞) :
    ∫⁻ z : ℂ, ‖2 * a * z‖ₑ ^ 2 * G (1 + a * z ^ 2) = 2 * ∫⁻ w : ℂ, G w :=
  by
  set T : ℂ → ℂ := fun z => 1 + a * z ^ 2 with hT
  have hd : ∀ z, HasDerivAt T (2 * a * z) z := fun z =>
    by
    have := ((hasDerivAt_pow 2 z).const_mul a).const_add 1
    refine this.congr_deriv ?_
    simp; ring
  have key :
    ∀ S : Set ℂ,
      MeasurableSet S →
        InjOn T S →
          volume (T '' S)ᶜ = 0 → ∫⁻ z in S, ‖2 * a * z‖ₑ ^ 2 * G (T z) = ∫⁻ w : ℂ, G w :=
    by
    intro S hS hinj h0
    have :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
        (fun z _ => ((hd z).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj G
    rw [← setLIntegral_univ G, ← setLIntegral_congr (ae_eq_univ.2 h0), this]
    refine lintegral_congr fun z => ?_
    congr 1
    erw [abs_det_mul]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsq : ∀ z w, T z = T w → z = w ∨ z = -w := fun z w h =>
    by
    have : a * z ^ 2 = a * w ^ 2 := add_left_cancel h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ ha this)
  have hsurj : ∀ w, ∃ z, T z = w := fun w =>
    by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((w - 1) / a) (n := 2) (by norm_num)
    exact ⟨z, by simp only [hT, hz]; field_simp; ring⟩
  have heven : ∀ z, T (-z) = T z := fun z => by simp [hT]
  have hnull : volume (T '' {z | z.re = 0}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z _ =>
        ((hd z).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      volume_re_eq_zero
  have mp : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  have mn : MeasurableSet {z : ℂ | z.re < 0} :=
    measurableSet_lt Complex.measurable_re measurable_const
  have e1 :=
    key {z | 0 < z.re} mp
      (fun z hz w hw h => by
        rcases hsq z w h with h | h
        · exact h
        · have h1 : 0 < z.re := hz
          have h2 : 0 < w.re := hw
          rw [h, neg_re] at h1; linarith)
      (measure_mono_null
        (fun w hw => by
          obtain ⟨z, rfl⟩ := hsurj w
          rcases lt_trichotomy z.re 0 with h | h | h
          · exact absurd ⟨-z, show 0 < (-z).re by rw [neg_re]; linarith, heven z⟩ hw
          · exact ⟨z, h, rfl⟩
          · exact absurd ⟨z, h, rfl⟩ hw)
        hnull)
  have e2 :=
    key {z | z.re < 0} mn
      (fun z hz w hw h => by
        rcases hsq z w h with h | h
        · exact h
        · have h1 : z.re < 0 := hz
          have h2 : w.re < 0 := hw
          rw [h, neg_re] at h1; linarith)
      (measure_mono_null
        (fun w hw => by
          obtain ⟨z, rfl⟩ := hsurj w
          rcases lt_trichotomy z.re 0 with h | h | h
          · exact absurd ⟨z, h, rfl⟩ hw
          · exact ⟨z, h, rfl⟩
          · exact absurd ⟨-z, show (-z).re < 0 by rw [neg_re]; linarith, heven z⟩ hw)
        hnull)
  rw [two_mul (∫⁻ w : ℂ, G w)]
  nth_rw 1 [← e1]
  rw [← e2, ←
    lintegral_union mn
      (Set.disjoint_left.2 fun z hz hz' =>
        by
        have h1 : 0 < z.re := hz
        have h2 : z.re < 0 := hz'
        linarith),
    ← setLIntegral_univ (fun z : ℂ => ‖2 * a * z‖ₑ ^ 2 * G (1 + a * z ^ 2))]
  have h : ({z : ℂ | 0 < z.re} ∪ {z : ℂ | z.re < 0} : Set ℂ) =ᵐ[volume] univ :=
    by
    refine ae_eq_univ.2 (measure_mono_null ?_ volume_re_eq_zero)
    intro z hz
    by_contra h
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from h) with h | h
    · exact hz (Or.inr h)
    · exact hz (Or.inl h)
  exact (setLIntegral_congr h).symm

attribute [local irreducible] qd

/-! ## The space `𝒴`, lifts, push-forward and pairing

The period is `p = n + 3`. A configuration is indexed by `Fin p`, with cyclic successor, so that
`y 0 = y_p = 0` and `y 1 = 1` are the two fixed marks and `y 2, …, y (p-1)` are the moving ones. -/

/-- Tuples of `p = n + 3` points. -/
abbrev Cfg (n : ℕ) := Fin (n + 3) → ℂ

/-- The space `𝒴` of the paper: pairwise distinct marks, the first two being `0` and `1`. -/
def Y (n : ℕ) : Set (Cfg n) := {y | y 0 = 0 ∧ y 1 = 1 ∧ Function.Injective y}

/-- Tangent vectors to `𝒴`: the fixed marks do not move. -/
def IsTangent {n : ℕ} (v : Cfg n) : Prop := v 0 = 0 ∧ v 1 = 0

/-- `X` is a lift of `y`: `X_1 = 1` and `T_y(X_i) = y_{i+1}` for all `i` (cyclically), with
`T_y(z) = 1 + (y_2 - 1) z²`. For `i = 0` the equation says `X_0 = 0`, see `IsLift.zero`. -/
def IsLift {n : ℕ} (y X : Cfg n) : Prop := X 1 = 1 ∧ ∀ i, 1 + (y 2 - 1) * X i ^ 2 = y (i + 1)

variable {n : ℕ}

lemma Y.ne {y : Cfg n} (hy : y ∈ Y n) : y 2 - 1 ≠ 0 := by
  have h : (2 : Fin (n + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h
    rw [Fin.val_two, Fin.val_one] at this
    omega
  have := hy.2.2.ne h
  rw [hy.2.1] at this
  exact sub_ne_zero.2 this

lemma fin_one_ne_zero : (1 : Fin (n + 3)) ≠ 0 := by
  intro h; have := congrArg Fin.val h
  simp at this

lemma IsLift.zero {y X : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) : X 0 = 0 := by
  have h0 := h.2 0
  rw [zero_add, hy.2.1] at h0
  have : (y 2 - 1) * X 0 ^ 2 = 0 := by linear_combination h0
  exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 this).resolve_left (Y.ne hy))

lemma IsLift.sq_inj {y X : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) {i j : Fin (n + 3)}
    (hij : X i ^ 2 = X j ^ 2) : i = j := by
  have h1 := h.2 i
  have h2 := h.2 j
  rw [hij, h2] at h1
  exact add_right_cancel (hy.2.2 h1).symm

/-- "Every lift lies in `𝒴`." -/
lemma IsLift.mem {y X : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) : X ∈ Y n :=
  ⟨h.zero hy, h.1, fun i j hij => h.sq_inj hy (by rw [hij])⟩

/-- "No two of them are opposite." -/
lemma IsLift.ne_neg {y X : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) {i : Fin (n + 3)} (hi : i ≠ 0)
    (j : Fin (n + 3)) : X i ≠ -X j := by
  intro hij
  have h1 : i = j := h.sq_inj hy (by rw [hij, neg_sq])
  subst h1
  have h2 : X i = X 0 := by
    rw [h.zero hy]
    linear_combination (1 / 2 : ℂ) * hij
  exact hi ((h.mem hy).2.2 h2)

/-- Coefficients of the push-forward `T_* q`, `T(z) = 1 + a z²`. -/
noncomputable def push (a : ℂ) (X s : Cfg n) : Cfg n := fun k =>
  s (k - 1) / (2 * a * X (k - 1)) - if k = 1 then ∑ i, s i / (2 * a * X i) else 0

lemma sum_push (a : ℂ) (X s f : Cfg n) : ∑ k, push a X s k * f k =
    ∑ i, s i / (2 * a * X i) * (f (i + 1) - f 1) := by
  have h0 : ∑ k, push a X s k * f k = ∑ i, push a X s (i + 1) * f (i + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 3))) _).symm
  rw [h0]
  simp only [push, add_sub_cancel_right, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : i + 1 ≠ 1 := fun h => hi (by simpa using h)
    simp [this]
  · simp

/-- "Hence `T_* q ∈ QD(y)`." -/
lemma push_mem {y X s : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) (hs : s ∈ QD X) :
    push (y 2 - 1) X s ∈ QD y := by
  have ha := Y.ne hy
  constructor
  · have := sum_push (y 2 - 1) X s (fun _ => 1)
    simpa using this
  · have h1 := sum_push (y 2 - 1) X s y
    simp only [mul_comm (y _) (push _ _ _ _)]
    rw [h1]
    have : ∀ i, s i / (2 * (y 2 - 1) * X i) * (y (i + 1) - y 1) = 1 / 2 * (X i * s i) := by
      intro i
      rw [← h.2 i, hy.2.1]
      by_cases hX : X i = 0
      · simp [hX]
      · field_simp; ring
    simp only [this, ← Finset.mul_sum, hs.2, mul_zero]

/-- `q(z) + q(-z) = T'(z)² (T_* q)(T z)`: the push-forward is the one of the paper. -/
lemma qd_push {y X s : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) {z : ℂ}
    (hz : ∀ k, z ≠ X k) (hz' : ∀ k, -z ≠ X k) :
    qd X s z + qd X s (-z) =
      (2 * (y 2 - 1) * z) ^ 2 * qd y (push (y 2 - 1) X s) (1 + (y 2 - 1) * z ^ 2) := by
  have ha := Y.ne hy
  set a := y 2 - 1
  have hz0 : z ≠ 0 := by have := hz 0; rwa [h.zero hy] at this
  simp only [qd_apply, div_eq_mul_inv (push a X s _)]
  rw [sum_push, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h.2 i, hy.2.1]
  have h1 : z - X i ≠ 0 := sub_ne_zero.2 (hz i)
  have h2 : z + X i ≠ 0 := fun h0 => hz' i (by linear_combination -h0)
  have e1 : (1 + a * z ^ 2 - (1 + a * X i ^ 2)) = a * ((z - X i) * (z + X i)) := by ring
  have e2 : 1 + a * z ^ 2 - 1 = a * z ^ 2 := by ring
  have e3 : -z - X i = -(z + X i) := by ring
  rw [e1, e2, e3]
  by_cases hX : X i = 0
  · rw [hX]; simp [div_neg]
  · field_simp
    ring

/--
`V` is the velocity of a lift `X` of `y` when `y` has velocity `v`: the derivative of the equations
`X_i² (y_2 - 1) = y_{i+1} - 1`. For `X_i ≠ 0` this is the paper's formula for `XDeriv_i`. -/
def IsLiftVel (y X v V : Cfg n) : Prop :=
  V 0 = 0 ∧ ∀ i, 2 * (y 2 - 1) * X i * V i = v (i + 1) - X i ^ 2 * v 2

/-- `⟨q, XDeriv⟩ = ⟨T_* q, yDeriv⟩`. -/
lemma pairing_push {y X v V s : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) (hv : IsTangent v)
    (hV : IsLiftVel y X v V) (hs : s ∈ QD X) :
    ∑ k, s k * V k = ∑ k, push (y 2 - 1) X s k * v k := by
  have ha := Y.ne hy
  rw [sum_push, hv.2]
  have h1 : ∀ i, s i * V i = s i / (2 * (y 2 - 1) * X i) * (v (i + 1) - 0) -
      v 2 / (2 * (y 2 - 1)) * (X i * s i) := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [hV.1, h.zero hy]
    · have hX : X i ≠ 0 := fun h0 => hi ((h.mem hy).2.2 (by rw [h0, h.zero hy]))
      have := hV.2 i
      have e : v (i + 1) = 2 * (y 2 - 1) * X i * V i + X i ^ 2 * v 2 := by
        linear_combination -this
      rw [e]; field_simp; ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hs.2, mul_zero, sub_zero]

/-- `∫ |q(z) + q(-z)| = 2 ‖T_* q‖`. -/
lemma lintegral_sym {y X s : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) :
    ∫⁻ z : ℂ, ‖qd X s z + qd X s (-z)‖ₑ = 2 * qnorm y (push (y 2 - 1) X s) := by
  unfold qnorm
  rw [← lintegral_comp_T (Y.ne hy)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_marks X, ae_ne_marks (fun k => -X k)] with z h1 h2
  rw [qd_push hy h h1 (fun k hk => h2 k (by rw [← hk, neg_neg])), eNorm_mul, eNorm_pow]

lemma qnorm_neg (X s : Cfg n) : ∫⁻ z : ℂ, ‖qd X s (-z)‖ₑ = qnorm X s :=
  lintegral_neg_eq_self (μ := (volume : Measure ℂ)) (fun z => ‖qd X s z‖ₑ)

/-- the defect in the triangle inequality for `q(z) + q(-z)` -/
noncomputable def defect (X s : Cfg n) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖qd X s z‖ + ‖qd X s (-z)‖ - ‖qd X s z + qd X s (-z)‖)

lemma measurable_defect (X s : Cfg n) : Measurable (defect X s) := by
  unfold defect; fun_prop

/-- `∫ defect + 2 ‖T_* q‖ = 2 ‖q‖`; in particular `‖T_* q‖ ≤ ‖q‖`. -/
lemma defect_add {y X s : Cfg n} (hy : y ∈ Y n) (h : IsLift y X) :
    (∫⁻ z, defect X s z) + 2 * qnorm y (push (y 2 - 1) X s) = 2 * qnorm X s := by
  rw [← lintegral_sym hy h, ← lintegral_add_left (measurable_defect X s), two_mul]
  nth_rw 2 [← qnorm_neg X s]
  unfold qnorm
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun z => ?_
  unfold defect
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add
    (sub_nonneg.2 (norm_add_le _ _)) (norm_nonneg _), ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _), sub_add_cancel]

lemma defect_zero {X s : Cfg n} (h : ∀ᵐ z : ℂ, defect X s z = 0) {z : ℂ}
    (hz : ∀ k, z ≠ X k) (hz' : ∀ k, -z ≠ X k) :
    ‖qd X s z + qd X s (-z)‖ = ‖qd X s z‖ + ‖qd X s (-z)‖ := by
  have hcont : ContinuousAt (fun z => ‖qd X s z‖ + ‖qd X s (-z)‖ -
      ‖qd X s z + qd X s (-z)‖) z := by
    have h1 := continuousAt_qd (s := s) hz
    have h2 : ContinuousAt (fun z => qd X s (-z)) z :=
      ContinuousAt.comp (g := qd X s) (continuousAt_qd hz') continuousAt_neg
    exact (h1.norm.add h2.norm).sub (h1.add h2).norm
  by_contra hcon
  have hpos : 0 < ‖qd X s z‖ + ‖qd X s (-z)‖ - ‖qd X s z + qd X s (-z)‖ :=
    sub_pos.2 (lt_of_le_of_ne (norm_add_le _ _) hcon)
  have hev := hcont.eventually (lt_mem_nhds hpos)
  have h0 : volume {z | ¬ defect X s z = 0} = 0 := h
  have h1 : {z | ¬ defect X s z = 0} ∈ 𝓝 z := by
    filter_upwards [hev] with w hw
    simpa [defect] using hw
  exact (Measure.measure_pos_of_mem_nhds volume h1).ne' h0

/-- An analytic function with real values near a zero vanishes near it (open mapping). -/
lemma eventually_zero_of_real {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (hr : ∀ᶠ z in 𝓝 x, (f z).im = 0) : ∀ᶠ z in 𝓝 x, f z = 0 := by
  rcases hf.eventually_constant_or_nhds_le_map_nhds with hc | hc
  · simpa only [h0] using hc
  · rw [h0] at hc
    have h1 : {w : ℂ | w.im = 0} ∈ 𝓝 (0 : ℂ) := hc hr
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
    have h2 : ((ε / 2 : ℝ) : ℂ) * I ∈ Metric.ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have h3 : ε / 2 = 0 := by
      simpa only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero] using hb h2
    exact (hε.ne' (by linarith only [h3])).elim

/-- the regular part of `q` at the mark `X i` -/
noncomputable def reg (X s : Cfg n) (i : Fin (n + 3)) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.univ.erase i, s k / (z - X k)

lemma analyticAt_reg {X s : Cfg n} (hinj : Function.Injective X) (i : Fin (n + 3)) :
    AnalyticAt ℂ (reg X s i) (X i) := by
  have : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.univ.erase i, s k / (z - X k)) (X i) := by
    refine Finset.analyticAt_fun_sum _ fun k hk => ?_
    refine AnalyticAt.fun_div analyticAt_const (analyticAt_id.fun_sub analyticAt_const) ?_
    exact sub_ne_zero.2 (hinj.ne (Finset.ne_of_mem_erase hk).symm)
  exact this

lemma analyticAt_opp {X s : Cfg n} {x : ℂ} (hx : ∀ k, x ≠ -X k) :
    AnalyticAt ℂ (fun z => qd X s (-z)) x := by
  have : AnalyticAt ℂ (fun z => ∑ k, s k / (-z - X k)) x := by
    refine Finset.analyticAt_fun_sum _ fun k _ => ?_
    refine AnalyticAt.fun_div analyticAt_const (analyticAt_id.fun_neg.fun_sub analyticAt_const) ?_
    intro h0
    exact hx k (by linear_combination -h0)
  simpa only [qd_apply] using this

lemma qd_eq_reg {X s : Cfg n} (i : Fin (n + 3)) {z : ℂ} (hz : z ≠ X i) :
    qd X s z = (s i + (z - X i) * reg X s i z) / (z - X i) := by
  have hzi := sub_ne_zero.2 hz
  have : qd X s z = s i / (z - X i) + reg X s i z := by
    rw [reg, qd_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [this]; field_simp

/-- Strictness: if `‖T_* q‖ = ‖q‖`, i.e. the defect vanishes a.e., then `q = 0`. The paper argues
that
`q(z)/q(-z)` is a positive constant, equal to `1` by integrability. Here: `q(-z)/q(z)` is real
where it
is defined and vanishes at a mark `X_i ≠ 0` with `s_i ≠ 0`, against the open mapping theorem. -/
lemma strict {X s : Cfg n} (hinj : Function.Injective X)
    (hne : ∀ i, i ≠ 0 → ∀ j, X i ≠ -X j) (hs : s ∈ QD X) (h : ∀ᵐ z : ℂ, defect X s z = 0) :
    s = 0 := by
  -- the defect vanishes everywhere off the marks and their opposites
  set F : Set ℂ := range X ∪ range (fun k => -X k) with hF
  have hFf : F.Finite := (finite_range _).union (finite_range _)
  have hFm : ∀ z ∉ F, (∀ k, z ≠ X k) ∧ ∀ k, -z ≠ X k := fun z hz =>
    ⟨fun k hk => hz (Or.inl ⟨k, hk.symm⟩), fun k hk => hz (Or.inr ⟨k, by simp [← hk]⟩)⟩
  have hzero : ∀ z ∉ F, ‖qd X s z + qd X s (-z)‖ = ‖qd X s z‖ + ‖qd X s (-z)‖ := fun z hz =>
    defect_zero h (hFm z hz).1 (hFm z hz).2
  have key : ∀ i, i ≠ 0 → s i = 0 := by
    intro i hi
    by_contra hsi
    -- g is `(z - X i) q(z)` near `X i`
    set g : ℂ → ℂ := fun z => s i + (z - X i) * reg X s i z with hg
    set m : ℂ → ℂ := fun z => qd X s (-z) with hm
    have hma : AnalyticAt ℂ m (X i) := analyticAt_opp (hne i hi)
    have hgan : AnalyticAt ℂ g (X i) :=
      analyticAt_const.fun_add ((analyticAt_id.fun_sub analyticAt_const).fun_mul
        (analyticAt_reg hinj i))
    have hg0 : g (X i) ≠ 0 := by simpa [hg] using hsi
    set f : ℂ → ℂ := fun z => (z - X i) * m z / g z with hf
    have hfa : AnalyticAt ℂ f (X i) :=
      ((analyticAt_id.fun_sub analyticAt_const).fun_mul hma).fun_div hgan hg0
    have hf0 : f (X i) = 0 := by simp [hf]
    have hqg : ∀ z ∉ F, qd X s z = g z / (z - X i) := fun z hz => qd_eq_reg i ((hFm z hz).1 i)
    have hFev : ∀ᶠ z in 𝓝 (X i), z ∉ F ∨ z = X i := by
      have : (F \ {X i})ᶜ ∈ 𝓝 (X i) :=
        (hFf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
      filter_upwards [this] with z hz
      by_cases h1 : z = X i
      · exact Or.inr h1
      · exact Or.inl fun h2 => hz ⟨h2, h1⟩
    have hgne : ∀ᶠ z in 𝓝 (X i), g z ≠ 0 := hgan.continuousAt.eventually_ne hg0
    have hreal : ∀ᶠ z in 𝓝 (X i), (f z).im = 0 := by
      filter_upwards [hFev, hgne] with z hz hgz
      rcases hz with hz | hz
      · have hray := sameRay_iff_norm_add.2 (hzero z hz)
        have hq0 : qd X s z ≠ 0 := by
          rw [hqg z hz]; exact div_ne_zero hgz (sub_ne_zero.2 ((hFm z hz).1 i))
        obtain ⟨t, -, ht⟩ := hray.exists_nonneg_left hq0
        have : f z = (t : ℂ) := by
          have h1 : m z = t * (g z / (z - X i)) := by
            rw [← hqg z hz, hm]; simp only [← ht, Complex.real_smul]
          have hzi := sub_ne_zero.2 ((hFm z hz).1 i)
          rw [hf]; simp only [h1]; field_simp
        rw [this, Complex.ofReal_im]
      · rw [hz, hf0, Complex.zero_im]
    -- then `q(-z)` vanishes near `X i`
    have hc := eventually_zero_of_real hfa hf0 hreal
    have h1 : ∀ᶠ z in 𝓝 (X i), z = X i ∨ ((∀ k, -z ≠ X k) ∧ qd X s (-z) = 0) := by
      filter_upwards [hc, hgne, hFev] with z h1 h2 h3
      rcases h3 with h3 | h3
      · refine Or.inr ⟨(hFm z h3).2, ?_⟩
        have hzi := sub_ne_zero.2 ((hFm z h3).1 i)
        rcases div_eq_zero_iff.1 h1 with h4 | h4
        · exact (mul_eq_zero.1 h4).resolve_left hzi
        · exact absurd h4 h2
      · exact Or.inl h3
    have h2 : {z | z ≠ X i ∧ (∀ k, -z ≠ X k) ∧ qd X s (-z) = 0}.Infinite := by
      have : {z | z ≠ X i ∧ (∀ k, -z ≠ X k) ∧ qd X s (-z) = 0} ∈ 𝓝[≠] (X i) := by
        filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds] with z hz hz'
        exact ⟨hz, hz'.resolve_left hz⟩
      exact fun hf => infinite_of_mem_nhds _ (insert_mem_nhds_iff.2 this) (hf.insert _)
    have h3 : s = 0 := qd_eq_zero_coeff hinj (h2.image (neg_injective.injOn)) (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz.2.1, hz.2.2⟩)
    exact hsi (by rw [h3]; rfl)
  funext i
  by_cases hi : i = 0
  · subst hi
    have := hs.1
    rw [Finset.sum_eq_single 0 (fun k _ hk => key k hk) (by simp)] at this
    exact this
  · exact key i hi

/-! ## Uniform bounds on compact sets and the contraction -/

lemma Y.injective {y : Cfg n} (hy : y ∈ Y n) : Function.Injective y := hy.2.2

lemma mul_Phi_le {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) : ‖x‖ * Phi x ≤ (1 + R ^ 2) * (R + 2) := by
  have h0 := norm_nonneg x
  unfold Phi
  rcases h0.eq_or_lt with h | h
  · rw [← h] at hx ⊢; rw [zero_mul]; positivity
  have h1 : Real.log (1 + 1 / ‖x‖ ^ 2) ≤ 2 / ‖x‖ := by
    have h2 : 1 + 1 / ‖x‖ ^ 2 ≤ (1 + 1 / ‖x‖) ^ 2 := by
      have : 0 < 1 / ‖x‖ := by positivity
      rw [add_sq, one_div_pow]; linarith
    calc Real.log (1 + 1 / ‖x‖ ^ 2) ≤ Real.log ((1 + 1 / ‖x‖) ^ 2) :=
          Real.log_le_log (by positivity) h2
      _ = 2 * Real.log (1 + 1 / ‖x‖) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (1 / ‖x‖) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ‖x‖ by positivity)
          linarith
      _ = _ := by ring
  have h3 : ‖x‖ * (1 + Real.log (1 + 1 / ‖x‖ ^ 2)) ≤ R + 2 := by
    have : ‖x‖ * (1 + Real.log (1 + 1 / ‖x‖ ^ 2)) ≤ ‖x‖ * (1 + 2 / ‖x‖) := by gcongr
    have e : ‖x‖ * (1 + 2 / ‖x‖) = ‖x‖ + 2 := by field_simp
    linarith
  have h4 : 0 ≤ Real.log (1 + 1 / ‖x‖ ^ 2) := Real.log_nonneg (by
    have : 0 < 1 / ‖x‖ ^ 2 := by positivity
    linarith)
  calc ‖x‖ * ((1 + ‖x‖ ^ 2) * (1 + Real.log (1 + 1 / ‖x‖ ^ 2)))
      = (1 + ‖x‖ ^ 2) * (‖x‖ * (1 + Real.log (1 + 1 / ‖x‖ ^ 2))) := by ring
    _ ≤ (1 + R ^ 2) * (R + 2) := by gcongr

/-- The paper's `q = x(x-1)/(z(z-1)(z-x))` for a moving mark `x = y_k` of modulus at most `R`. -/
lemma qnorm_basic : ∃ B : ℝ → ℝ, ∀ (n : ℕ) (R : ℝ) (y : Cfg n), y ∈ Y n → ∀ k, k ≠ 0 → k ≠ 1 →
    ‖y k‖ ≤ R → ‖y k * (y k - 1)‖ₑ * qnorm y (tri y 0 k 1) ≤ ENNReal.ofReal (B R) := by
  obtain ⟨C, hC, h⟩ := qnorm_tri
  refine ⟨fun R => C * ((1 + R ^ 2) * (R + 2)), fun n R y hy k h0 h1 hR => ?_⟩
  have := h _ y 0 k 1 ((Y.injective hy).ne h0.symm) ((Y.injective hy).ne h1)
    ((Y.injective hy).ne fin_one_ne_zero.symm)
  rw [hy.1, hy.2.1, sub_zero, sub_zero, div_one] at this
  rw [eNorm_mul, mul_assoc]
  refine (mul_le_mul_right this _).trans ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have := mul_Phi_le hR
  nlinarith

lemma qd_decomp {y s : Cfg n} (hy : y ∈ Y n) (hs : s ∈ QD y) {z : ℂ} (hz : ∀ k, z ≠ y k) :
    qd y s z = ∑ k, s k * (y k * (y k - 1)) * qd y (tri y 0 k 1) z :=
  by
  have z0 : z ≠ 0 := by have := hz 0; rwa [hy.1] at this
  have z1 : z - 1 ≠ 0 := by have := hz 1; rw [hy.2.1] at this; exact sub_ne_zero.2 this
  have h :
    ∀ k,
      s k * (y k * (y k - 1)) * qd y (tri y 0 k 1) z =
        s k / (z - y k) + (1 / z - 1 / (z - 1)) * (y k * s k) - 1 / z * s k :=
    by
    intro k
    have zk := sub_ne_zero.2 (hz k)
    by_cases h0 : k = 0
    · subst h0; rw [hy.1]; field_simp; ring
    by_cases h1 : k = 1
    · subst h1; rw [hy.2.1]; field_simp; ring
    rw [qd_tri ((Y.injective hy).ne (Ne.symm h0)) ((Y.injective hy).ne h1)
        ((Y.injective hy).ne fin_one_ne_zero.symm) hz,
      hy.1, hy.2.1, sub_zero]
    field_simp; ring
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, Finset.sum_add_distrib, ←
    Finset.mul_sum, ← Finset.mul_sum, hs.1, hs.2, mul_zero, mul_zero, add_zero, sub_zero,
    qd_apply]

/-- Upper bound for `‖q‖`, uniform for bounded configurations. -/
lemma qnorm_le : ∃ B : ℝ → ℝ, ∀ (n : ℕ) (R : ℝ) (y : Cfg n), y ∈ Y n → (∀ k, ‖y k‖ ≤ R) →
    ∀ s ∈ QD y, qnorm y s ≤ ENNReal.ofReal (B R) * ∑ k, ‖s k‖ₑ := by
  obtain ⟨B, hB⟩ := qnorm_basic
  refine ⟨B, fun n R y hy hR s hs => ?_⟩
  calc qnorm y s ≤ ∫⁻ z : ℂ, ∑ k, ‖s k‖ₑ * (‖y k * (y k - 1)‖ₑ * ‖qd y (tri y 0 k 1) z‖ₑ) := by
        refine lintegral_mono_ae ((ae_ne_marks y).mono fun z hz => ?_)
        rw [qd_decomp hy hs hz]
        refine (eNorm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [eNorm_mul, eNorm_mul, mul_assoc]
    _ = ∑ k, ‖s k‖ₑ * (‖y k * (y k - 1)‖ₑ * qnorm y (tri y 0 k 1)) := by
        rw [lintegral_finsetSum _ fun k _ => by fun_prop]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        rfl
    _ ≤ ∑ k, ‖s k‖ₑ * ENNReal.ofReal (B R) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_right ?_ _
        by_cases h0 : k = 0
        · rw [h0, hy.1]; simp
        by_cases h1 : k = 1
        · rw [h1, hy.2.1]; simp
        exact hB n R y hy k h0 h1 (hR k)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- Quadratic differentials with simple poles are integrable. -/
lemma qnorm_ne_top {y s : Cfg n} (hy : y ∈ Y n) (hs : s ∈ QD y) : qnorm y s ≠ ∞ := by
  obtain ⟨B, hB⟩ := qnorm_le
  refine ne_top_of_le_ne_top ?_ (hB n ‖y‖ y hy (fun k => norm_le_pi_norm y k) s hs)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun k _ => eNorm_ne_top)

lemma isCompact_unit {K : Set (Cfg n)} (hK : IsCompact K) :
    IsCompact {x : Cfg n × Cfg n | x.1 ∈ K ∧ x.2 ∈ QD x.1 ∧ ‖x.2‖ = 1} := by
  have h1 : IsCompact (K ×ˢ Metric.sphere (0 : Cfg n) 1) := hK.prod (isCompact_sphere _ _)
  have h2 : IsClosed {x : Cfg n × Cfg n | ∑ k, x.2 k = 0 ∧ ∑ k, x.1 k * x.2 k = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  convert h1.inter_right h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_sphere_iff_norm, sub_zero, QD]
  tauto

lemma continuousAt_param {y s : Cfg n} {z : ℂ} (hz : ∀ k, z ≠ y k) :
    ContinuousAt (fun x : Cfg n × Cfg n => qd x.1 x.2 z) (y, s) := by
  have h : ∀ k, ContinuousAt (fun x : Cfg n × Cfg n => x.2 k / (z - x.1 k)) (y, s) := fun k =>
    ContinuousAt.div₀ (by fun_prop) (by fun_prop) (sub_ne_zero.2 (hz k))
  have h2 : ContinuousAt (fun x : Cfg n × Cfg n => ∑ k, x.2 k / (z - x.1 k)) (y, s) :=
    tendsto_finsetSum Finset.univ fun k _ => h k
  simpa only [qd_apply] using h2

/-- From the unit sphere to all vectors, for a homogeneous functional. -/
lemma of_unit {A : Set (Cfg n)} {F : Cfg n → ℝ≥0∞} (hA : ∀ s ∈ A, ∀ c : ℂ, c • s ∈ A)
    (hF : ∀ s ∈ A, ∀ c : ℂ, F (c • s) = ‖c‖ₑ * F s) {ε : ℝ≥0∞}
    (h : ∀ s ∈ A, ‖s‖ = 1 → ε ≤ F s) : ∀ s ∈ A, ε * ‖s‖ₑ ≤ F s := by
  intro s hs
  by_cases h0 : s = 0
  · simp [h0]
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h0
  have hc : ((‖s‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hs0.ne')
  have h1 := h _ (hA s hs (‖s‖ : ℂ)⁻¹) (by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hs0.ne'])
  rw [hF s hs, eNorm_inv (by exact_mod_cast hs0.ne')] at h1
  have e : ‖((‖s‖ : ℝ) : ℂ)‖ₑ = ‖s‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, norm_norm, ofReal_norm]
  rw [e] at h1
  have hs1 : ‖s‖ₑ ≠ 0 := by simpa using h0
  calc ε * ‖s‖ₑ ≤ ‖s‖ₑ⁻¹ * F s * ‖s‖ₑ := by gcongr
    _ = F s * (‖s‖ₑ⁻¹ * ‖s‖ₑ) := by ring
    _ = F s := by rw [ENNReal.inv_mul_cancel hs1 eNorm_ne_top, mul_one]

/-- Lower bound for `‖q‖`, uniform on compact subsets of `𝒴`. -/
lemma le_qnorm {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ∀ y ∈ K, ∀ s ∈ QD y, ε * ‖s‖ₑ ≤ qnorm y s := by
  obtain ⟨ε, h0, h⟩ := fatou_pos (isCompact_unit hK) (fun x z => ‖qd x.1 x.2 z‖ₑ)
    (fun x => by fun_prop) (fun x hx => (ae_ne_marks x.1).mono fun z hz =>
      (continuousAt_param hz).eNorm) (fun x hx h0 => by
        have h1 : x.2 = 0 := by
          refine eq_zero_of_ae (Y.injective (hKY hx.1)) ?_
          filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h0] with z hz
          simpa using hz
        have := hx.2.2
        rw [h1, norm_zero] at this
        exact zero_ne_one this)
  exact ⟨ε, h0, fun y hy => of_unit (fun s hs c => QD_smul hs c) (fun s _ c => qnorm_smul y s c)
    fun s hs h1 => h (y, s) ⟨hy, hs, h1⟩⟩

lemma defect_smul (X s : Cfg n) (c : ℂ) :
    ∫⁻ z, defect X (c • s) z = ‖c‖ₑ * ∫⁻ z, defect X s z := by
  rw [← lintegral_const_mul _ (measurable_defect X s)]
  refine lintegral_congr fun z => ?_
  unfold defect
  rw [← ofReal_norm c, ← ENNReal.ofReal_mul (norm_nonneg _), qd_smul, qd_smul, ← mul_add,
    norm_mul, norm_mul, norm_mul]
  congr 1; ring

/-- "A given `y` has finitely many lifts": the lifts of a compact set form a compact set. -/
lemma isCompact_lifts {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    IsCompact {X : Cfg n | ∃ y ∈ K, IsLift y X} :=
  by
  have hc :
    ∀ i : Fin (n + 3), ContinuousOn (fun y : Cfg n => (y (i + 1) - 1) / (y 2 - 1)) K :=
    fun i => ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun y hy => Y.ne (hKY hy)
  have hb : ∀ i : Fin (n + 3), ∃ M : ℝ, ∀ y ∈ K, ‖(y (i + 1) - 1) / (y 2 - 1)‖ ≤ M :=
    fun i => hK.exists_bound_of_continuousOn (hc i)
  choose M hM using hb
  set R : ℝ := 1 + ∑ i, |M i| with hR
  have hR1 : 1 ≤ R :=
    by
    have : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have h1 : IsCompact (K ×ˢ Metric.closedBall (0 : Cfg n) R) :=
    hK.prod (isCompact_closedBall _ _)
  have h2 : IsClosed {x : Cfg n × Cfg n | IsLift x.1 x.2} :=
    by
    have :
      {x : Cfg n × Cfg n | IsLift x.1 x.2} =
        {x | x.2 1 = 1} ∩
          ⋂ i, {x : Cfg n × Cfg n | 1 + (x.1 2 - 1) * x.2 i ^ 2 = x.1 (i + 1)} :=
      by ext x; simp [IsLift]
    rw [this]
    exact
      (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  convert (h1.inter_right h2).image continuous_snd using 1
  ext X
  constructor
  · rintro ⟨y, hy, hX⟩
    refine ⟨(y, X), ⟨⟨hy, ?_⟩, hX⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    have ha := Y.ne (hKY hy)
    have e : X i ^ 2 = (y (i + 1) - 1) / (y 2 - 1) := by rw [← hX.2 i]; field_simp; ring
    have h3 : ‖X i‖ ^ 2 ≤ R := by
      rw [← norm_pow, e]
      refine (hM i y hy).trans ((le_abs_self _).trans ?_)
      have :=
        Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)
      linarith
    nlinarith [norm_nonneg (X i)]
  · rintro ⟨⟨y, X'⟩, ⟨⟨hy, -⟩, hX⟩, rfl⟩
    exact ⟨y, hy, hX⟩

lemma enorm_le_pi (s : Cfg n) (k : Fin (n + 3)) : ‖s k‖ₑ ≤ ‖s‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm s k)

/-- "By compactness `‖T_* q‖ ≤ λ ‖q‖` with one `λ < 1` for `y` in a compact set." -/
theorem push_contracts {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    ∃ l : NNReal, l < 1 ∧ ∀ y ∈ K, ∀ X, IsLift y X → ∀ s ∈ QD X,
      qnorm y (push (y 2 - 1) X s) ≤ l * qnorm X s := by
  have hK' := isCompact_lifts hK hKY
  set K' := {X : Cfg n | ∃ y ∈ K, IsLift y X} with hK'def
  obtain ⟨ε, h0, h⟩ := fatou_pos (isCompact_unit hK') (fun x z => defect x.1 x.2 z)
    (fun x => measurable_defect _ _) (fun x hx => by
      filter_upwards [ae_ne_marks x.1, ae_ne_marks (fun k => -x.1 k)] with z h1 h2
      have h3 := continuousAt_param (s := x.2) h1
      have h4 : ContinuousAt (fun x : Cfg n × Cfg n => qd x.1 x.2 (-z)) x :=
        continuousAt_param (s := x.2) (fun k hk => h2 k (by rw [← hk, neg_neg]))
      exact ENNReal.continuous_ofReal.continuousAt.comp
        ((h3.norm.add h4.norm).sub (h3.add h4).norm))
    (fun x hx h0 => by
      obtain ⟨y, hy, hX⟩ := hx.1
      have h1 : x.2 = 0 := strict (Y.injective (hX.mem (hKY hy)))
        (fun i hi j => hX.ne_neg (hKY hy) hi j) hx.2.1
        ((lintegral_eq_zero_iff (measurable_defect _ _)).1 h0)
      have := hx.2.2
      rw [h1, norm_zero] at this
      exact zero_ne_one this)
  have hlow : ∀ X ∈ K', ∀ s ∈ QD X, ε * ‖s‖ₑ ≤ ∫⁻ z, defect X s z := fun X hX =>
    of_unit (fun s hs c => QD_smul hs c) (fun s _ c => defect_smul X s c)
      fun s hs h1 => h (X, s) ⟨hX, hs, h1⟩
  obtain ⟨B, hB⟩ := qnorm_le
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  set b : ℝ := |B R| * (n + 3) + 1 with hb
  have hb0 : 0 < b := by positivity
  have hup : ∀ X ∈ K', X ∈ Y n → ∀ s ∈ QD X, qnorm X s ≤ ENNReal.ofReal b * ‖s‖ₑ := by
    intro X hX hXY s hs
    refine (hB n R X hXY (fun k => (norm_le_pi_norm X k).trans (hR X hX)) s hs).trans ?_
    calc ENNReal.ofReal (B R) * ∑ k, ‖s k‖ₑ
        ≤ ENNReal.ofReal |B R| * ∑ k : Fin (n + 3), ‖s‖ₑ := by
          gcongr
          · exact le_abs_self _
          · exact enorm_le_pi s _
      _ = ENNReal.ofReal (|B R| * (n + 3)) * ‖s‖ₑ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
          congr 2
          rw [show ((n : ℝ) + 3) = ((n + 3 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      _ ≤ _ := by gcongr; linarith
  set e : ℝ := (min ε 1).toReal with he
  have he1 : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have he0 : 0 < e := ENNReal.toReal_pos (by simp [h0]) he1
  have hee : ENNReal.ofReal e ≤ ε := by
    rw [ENNReal.ofReal_toReal he1]; exact min_le_left _ _
  refine ⟨Real.toNNReal (1 - e / (2 * b)), ?_, fun y hy X hX s hs => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal', NNReal.coe_one]
    exact max_lt (by have : 0 < e / (2 * b) := by positivity
                     linarith) one_pos
  have hXK : X ∈ K' := ⟨y, hy, hX⟩
  have hXY := hX.mem (hKY hy)
  have hQ := qnorm_ne_top hXY hs
  have hP := qnorm_ne_top (hKY hy) (push_mem (hKY hy) hX hs)
  have hsum := defect_add (s := s) (hKY hy) hX
  have hD : ∫⁻ z, defect X s z ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hQ) (b := 2 * qnorm X s) ?_
    rw [← hsum]; exact self_le_add_right _ _
  have i1 := (mul_le_mul_left hee ‖s‖ₑ).trans (hlow X hXK s hs)
  have i2 := hup X hXK hXY s hs
  rw [← ofReal_norm s] at i1 i2
  rw [← ENNReal.ofReal_toReal hD] at i1 hsum
  rw [← ENNReal.ofReal_toReal hQ] at i2 hsum ⊢
  rw [← ENNReal.ofReal_toReal hP] at hsum ⊢
  set P := (qnorm y (push (y 2 - 1) X s)).toReal
  set Q := (qnorm X s).toReal
  set D := (∫⁻ z, defect X s z).toReal
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul he0.le, ENNReal.ofReal_le_ofReal_iff hD0] at i1
  rw [← ENNReal.ofReal_mul hb0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at i2
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add hD0 (by positivity), ENNReal.ofReal_eq_ofReal_iff (by positivity)
    (by positivity)] at hsum
  have i3 : P ≤ (1 - e / (2 * b)) * Q := by
    have : e / b * Q ≤ D := by
      calc e / b * Q ≤ e / b * (b * ‖s‖) := by gcongr
        _ = e * ‖s‖ := by field_simp
        _ ≤ D := i1
    have e2 : e / (2 * b) = e / b / 2 := by field_simp
    rw [e2]; nlinarith
  calc ENNReal.ofReal P ≤ ENNReal.ofReal ((1 - e / (2 * b)) * Q) := ENNReal.ofReal_le_ofReal i3
    _ = _ := by rw [ENNReal.ofReal_mul' hQ0]; rfl

/-- Lemma 7.3, first assertion, infinitesimal form. -/
theorem dnorm_contracts {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    ∃ l : NNReal, l < 1 ∧ ∀ y ∈ K, ∀ X, IsLift y X → ∀ v V, IsTangent v → IsLiftVel y X v V →
      dnorm X V ≤ l * dnorm y v := by
  obtain ⟨l, hl, h⟩ := push_contracts hK hKY
  refine ⟨l, hl, fun y hy X hX v V hv hV => ?_⟩
  refine iSup₂_le fun s hs => ?_
  have hm := push_mem (hKY hy) hX hs.1
  rw [pairing_push (hKY hy) hX hv hV hs.1]
  refine (pairing_le (Y.injective (hKY hy)) hm (qnorm_ne_top (hKY hy) hm) v).trans ?_
  gcongr
  calc _ ≤ l * qnorm X s := h y hy X hX s hs.1
    _ ≤ l * 1 := by gcongr; exact hs.2
    _ = l := mul_one _

/-- `|v| ≤ C max |v_i|` on compact sets. -/
lemma dnorm_le {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    ∃ C : NNReal, ∀ y ∈ K, ∀ v, dnorm y v ≤ C * ‖v‖ₑ := by
  obtain ⟨ε, h0, h⟩ := le_qnorm hK hKY
  have hinv : ε⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  refine ⟨(ε⁻¹ * (n + 3 : ℕ)).toNNReal, fun y hy v => iSup₂_le fun s hs => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hinv (ENNReal.natCast_ne_top _))]
  have h1 : ‖s‖ₑ ≤ ε⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact (h y hy s hs.1).trans hs.2
  calc ‖∑ k, s k * v k‖ₑ ≤ ∑ k, ‖s k * v k‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ k : Fin (n + 3), ε⁻¹ * ‖v‖ₑ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [eNorm_mul]
        exact mul_le_mul' ((enorm_le_pi s k).trans h1) (enorm_le_pi v k)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `|v_i| ≤ C |v|` on bounded sets: "`|xDeriv| ≤ ‖q‖ |yDeriv|`". -/
lemma le_dnorm {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    ∃ C : NNReal, ∀ y ∈ K, ∀ v, IsTangent v → ∀ i, ‖v i‖ₑ ≤ C * dnorm y v :=
  by
  obtain ⟨B, hB⟩ := qnorm_basic
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨Real.toNNReal (B R), fun y hy v hv i => ?_⟩
  by_cases h0 : i = 0
  · rw [h0, hv.1]; simp
  by_cases h1 : i = 1
  · rw [h1, hv.2]; simp
  have hyY := hKY hy
  have n0 := (Y.injective hyY).ne h0
  have n1 := (Y.injective hyY).ne h1
  have n01 := (Y.injective hyY).ne (fin_one_ne_zero (n := n))
  have hm := QD_smul (tri_mem n0.symm n1 n01.symm) (y i * (y i - 1))
  have hp := pairing_le (Y.injective hyY) hm (qnorm_ne_top hyY hm) v
  have e : ∑ k, ((y i * (y i - 1)) • tri y 0 i 1) k * v k = v i :=
    by
    have h2 :
      ∀ k,
        ((y i * (y i - 1)) • tri y 0 i 1) k * v k =
          (y i * (y i - 1)) * (tri y 0 i 1 k * v k) :=
      fun k => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, sum_tri y 0 i 1 v, hv.1,
      hv.2, hyY.1, hyY.2.1]
    rw [hyY.1] at n0; rw [hyY.2.1] at n1
    have := sub_ne_zero.2 n1
    field_simp; ring
  rw [e, qnorm_smul] at hp
  exact
    hp.trans
      (mul_le_mul_left (hB n R y hyY i h0 h1 ((norm_le_pi_norm y i).trans (hR y hy))) _)

/--
The cross ratio `w = (b - a)/(c - a)` of three marks and `∞`: "`|xDeriv| ≤ ‖q‖ |yDeriv|`" with the
bound on `‖q‖`,
in all normalizations at once. -/
lemma cross_deriv :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (n : ℕ) (y : Cfg n),
          y ∈ Y n →
            ∀ v a b c,
              a ≠ b →
                b ≠ c →
                  a ≠ c →
                    ‖((v b - v a) * (y c - y a) - (y b - y a) * (v c - v a)) /
                          (y c - y a) ^ 2‖ₑ ≤
                      ENNReal.ofReal
                          (‖(y b - y a) / (y c - y a)‖ *
                            (C * Phi ((y b - y a) / (y c - y a)))) *
                        dnorm y v :=
  by
  obtain ⟨C, hC, h⟩ := qnorm_tri
  refine ⟨C, hC, fun n y hy v a b c hab hbc hac => ?_⟩
  have h1 := (Y.injective hy).ne hab
  have h2 := (Y.injective hy).ne hbc
  have h3 := (Y.injective hy).ne hac
  have hm := tri_mem h1 h2 h3
  have hp := pairing_le (Y.injective hy) hm (qnorm_ne_top hy hm) v
  have hq := h _ y a b c h1 h2 h3
  have e :
    ((v b - v a) * (y c - y a) - (y b - y a) * (v c - v a)) / (y c - y a) ^ 2 =
      (y b - y a) / (y c - y a) * ((y b - y c) * ∑ k, tri y a b c k * v k) :=
    by
    rw [sum_tri]
    have d1 := sub_ne_zero.2 h1
    have d2 := sub_ne_zero.2 h2
    have d3 := sub_ne_zero.2 h3
    rw [← neg_sub (y a) (y b), ← neg_sub (y a) (y c), ← neg_sub (y b) (y c)]
    field_simp
    ring
  rw [e, eNorm_mul, eNorm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_assoc]
  refine mul_le_mul_right ?_ _
  calc
    _ ≤ ‖y b - y c‖ₑ * (qnorm y (tri y a b c) * dnorm y v) := mul_le_mul_right hp _
    _ = ‖y b - y c‖ₑ * qnorm y (tri y a b c) * dnorm y v := by ring
    _ ≤ _ := mul_le_mul_left hq _

/-! ## Paths, lengths, compactness -/

/--
Piecewise differentiable paths in `𝒴`, parametrized by `[0,1]`: continuous, and differentiable in
the open interval off a countable set. This contains the piecewise smooth paths of the paper.
-/
structure IsPath (α : ℝ → Cfg n) : Prop where
  cont : ContinuousOn α (Icc 0 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Y n
  diff : ∃ S : Set ℝ, S.Countable ∧ ∀ s ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ α s

/-- The length `∫ |αDeriv|` in the dual norm. -/
noncomputable def length (α : ℝ → Cfg n) : ℝ≥0∞ := ∫⁻ s in Ioo (0 : ℝ) 1, dnorm (α s) (deriv α s)

lemma IsPath.tangent {α : ℝ → Cfg n} (h : IsPath α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ α s) : IsTangent (deriv α s) := by
  have h1 := hasDerivAt_pi.1 hd.hasDerivAt
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  constructor
  · refine (h1 0).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with t ht using (h.mem t ht).1
  · refine (h1 1).unique ((hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with t ht using (h.mem t ht).2.1

/-- A function whose derivative is bounded by `C g` changes by at most `C ∫ g`. -/
lemma enorm_sub_le_lintegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E]
    {φ : ℝ → E} {S : Set ℝ} (hS : S.Countable)
    (hc : ContinuousOn φ (Icc 0 1)) (hd : ∀ s ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ φ s)
    {g : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1 \ S, ‖deriv φ s‖ₑ ≤ C * g s)
    (hfin : ∫⁻ s in Ioo (0 : ℝ) 1, g s ≠ ∞) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖φ t - φ 0‖ₑ ≤ C * ∫⁻ s in Ioo (0 : ℝ) 1, g s := by
  borelize E
  have hae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖deriv φ s‖ₑ ≤ C * g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hS.ae_notMem volume)] with s h1 h2 using h s ⟨h1, h2⟩
  have hle : ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv φ s‖ₑ ≤ C * ∫⁻ s in Ioo (0 : ℝ) 1, g s := by
    rw [← lintegral_const_mul' _ _ hC]
    exact lintegral_mono_ae hae
  have hint : IntegrableOn (deriv φ) (Ioo 0 1) :=
    ⟨(stronglyMeasurable_deriv φ).aestronglyMeasurable,
      (hle.trans_lt (ENNReal.mul_lt_top hC.lt_top hfin.lt_top))⟩
  have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
  have hint2 : IntervalIntegrable (deriv φ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    exact hint.mono_set hsub
  have h1 := integral_eq_of_hasDerivAt_off_countable_of_le φ (deriv φ) ht.1 hS
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => (hd s ⟨hsub hs.1, hs.2⟩).hasDerivAt) hint2
  rw [← h1, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ hle)
  exact lintegral_mono_set hsub

/-- `log log (1/|w|)`, made smooth in all of `w ≠ 0`. -/
noncomputable def psi (w : ℂ) : ℝ := Real.log (1 + Real.log (1 + 1 / ‖w‖ ^ 2))

lemma log_nonneg_aux (w : ℂ) : 0 ≤ Real.log (1 + 1 / ‖w‖ ^ 2) :=
  Real.log_nonneg (by have : 0 ≤ 1 / ‖w‖ ^ 2 := by positivity
                      linarith)

lemma psi_deriv {w : ℝ → ℂ} {w' : ℂ} {s : ℝ} (hw : HasDerivAt w w' s) (h0 : w s ≠ 0) :
    ∃ d : ℝ, HasDerivAt (fun t => psi (w t)) d s ∧ |d| ≤ 2 / (‖w s‖ * Phi (w s)) * ‖w'‖ := by
  have hr : 0 < ‖w s‖ := norm_pos_iff.2 h0
  have hl := log_nonneg_aux (w s)
  have h1 : HasDerivAt (fun t => ‖w t‖ ^ 2) (2 * inner ℝ (w s) w') s := hw.norm_sq
  have hu : ‖w s‖ ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t => 1 + 1 / ‖w t‖ ^ 2)
      (-(2 * inner ℝ (w s) w') / (‖w s‖ ^ 2) ^ 2) s := by
    have := (h1.fun_inv hu).const_add 1
    simpa only [one_div] using this
  have h3 := h2.log (by positivity)
  have h4 := (h3.const_add 1).log (by positivity)
  refine ⟨_, h4, ?_⟩
  have hi : |inner ℝ (w s) w'| ≤ ‖w s‖ * ‖w'‖ := abs_real_inner_le_norm _ _
  unfold Phi
  set r := ‖w s‖
  set l := Real.log (1 + 1 / r ^ 2)
  set j : ℝ := inner ℝ (w s) w'
  have e : -(2 * j) / (r ^ 2) ^ 2 / (1 + 1 / r ^ 2) / (1 + l) =
      -(2 / (r ^ 2 * ((1 + r ^ 2) * (1 + l)))) * j := by
    have : 1 + 1 / r ^ 2 ≠ 0 := by positivity
    have : r ^ 2 + 1 ≠ 0 := by positivity
    have : 1 + r ^ 2 ≠ 0 := by positivity
    have : 1 + l ≠ 0 := by positivity
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 / (r ^ 2 * ((1 + r ^ 2) * (1 + l))) * (r * ‖w'‖) := by gcongr
    _ = _ := by field_simp

/-- The cross ratio of three marks, normalized as in the paper. -/
noncomputable def cr (y : Cfg n) (a b c : Fin (n + 3)) : ℂ := (y b - y a) / (y c - y a)

/--
"The change of `log log (1/|x|)` is bounded by `C` times the length", for all normalizations.
-/
lemma psi_change :
    ∃ C : NNReal,
      ∀ (n : ℕ) (α : ℝ → Cfg n),
        IsPath α →
          length α ≠ ∞ →
            ∀ a b c,
              a ≠ b →
                b ≠ c →
                  a ≠ c →
                    ∀ t ∈ Icc (0 : ℝ) 1,
                      ‖psi (cr (α t) a b c) - psi (cr (α 0) a b c)‖ₑ ≤ C * length α :=
  by
  obtain ⟨C, hC, h⟩ := cross_deriv
  refine ⟨Real.toNNReal (2 * C), fun n α hα hfin a b c hab hbc hac t ht => ?_⟩
  obtain ⟨S, hS, hd⟩ := hα.diff
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, α s c - α s a ≠ 0 ∧ cr (α s) a b c ≠ 0 := fun s hs =>
    by
    have hi := Y.injective (hα.mem s hs)
    have h1 := sub_ne_zero.2 (hi.ne hac.symm)
    exact ⟨h1, div_ne_zero (sub_ne_zero.2 (hi.ne hab.symm)) h1⟩
  have hw :
    ∀ s ∈ Ioo (0 : ℝ) 1 \ S,
      HasDerivAt (fun s => cr (α s) a b c)
        (((deriv α s b - deriv α s a) * (α s c - α s a) -
            (α s b - α s a) * (deriv α s c - deriv α s a)) /
          (α s c - α s a) ^ 2)
        s :=
    fun s hs => by
    have h1 := hasDerivAt_pi.1 (hd s hs).hasDerivAt
    exact
      ((h1 b).fun_sub (h1 a)).fun_div ((h1 c).fun_sub (h1 a))
        (hne s (Ioo_subset_Icc_self hs.1)).1
  refine
    enorm_sub_le_lintegral (φ := fun s => psi (cr (α s) a b c)) hS ?_ ?_ ENNReal.coe_ne_top
      ?_ hfin ht
  · have hcc : ∀ i, ContinuousOn (fun s => α s i) (Icc 0 1) := fun i =>
      (continuous_apply i).comp_continuousOn hα.cont
    have h1 : ContinuousOn (fun s => cr (α s) a b c) (Icc 0 1) :=
      ContinuousOn.div₀ ((hcc b).sub (hcc a)) ((hcc c).sub (hcc a)) fun s hs => (hne s hs).1
    have h2 : ContinuousOn (fun s => 1 + 1 / ‖cr (α s) a b c‖ ^ 2) (Icc 0 1) :=
      continuousOn_const.add
        (ContinuousOn.div₀ continuousOn_const (h1.norm.pow 2) fun s hs =>
          pow_ne_zero 2 (norm_ne_zero_iff.2 (hne s hs).2))
    exact
      (continuousOn_const.add
            (h2.log fun s hs =>
              by
              have : 0 ≤ 1 / ‖cr (α s) a b c‖ ^ 2 := by positivity
              exact (by linarith : (0 : ℝ) < 1 + 1 / ‖cr (α s) a b c‖ ^ 2).ne')).log
        fun s hs => by
        have := log_nonneg_aux (cr (α s) a b c)
        exact (by linarith : (0 : ℝ) < 1 + Real.log (1 + 1 / ‖cr (α s) a b c‖ ^ 2)).ne'
  · intro s hs
    obtain ⟨d, h1, -⟩ := psi_deriv (hw s hs) (hne s (Ioo_subset_Icc_self hs.1)).2
    exact h1.differentiableAt
  · intro s hs
    have hsI := Ioo_subset_Icc_self hs.1
    obtain ⟨d, h1, h2⟩ := psi_deriv (hw s hs) (hne s hsI).2
    rw [h1.deriv]
    have h3 := h n (α s) (hα.mem s hsI) (deriv α s) a b c hab hbc hac
    have hr : 0 < ‖cr (α s) a b c‖ := norm_pos_iff.2 (hne s hsI).2
    have hP : 0 < Phi (cr (α s) a b c) :=
      by
      have := log_nonneg_aux (cr (α s) a b c)
      unfold Phi; positivity
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change _ = ENNReal.ofReal _
    congr 1
    change
      2 / (‖cr (α s) a b c‖ * Phi (cr (α s) a b c)) *
          (‖cr (α s) a b c‖ * (C * Phi (cr (α s) a b c))) =
        _
    field_simp

/-- The explicit compact subsets of `𝒴`: all cross ratios are at least `√η` in modulus. -/
def Kset (n : ℕ) (η : ℝ) : Set (Cfg n) := {y | (y 0 = 0 ∧ y 1 = 1) ∧
  ∀ a b c : Fin (n + 3), a ≠ b → b ≠ c → a ≠ c → η * ‖y c - y a‖ ^ 2 ≤ ‖y b - y a‖ ^ 2}

lemma isCompact_Kset {η : ℝ} (hη : 0 < η) : IsCompact (Kset n η) :=
  by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {y : Cfg n | y 0 = 0} := isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {y : Cfg n | y 1 = 1} := isClosed_eq (by fun_prop) continuous_const
    have h3 :
      Kset n η =
        ({y | y 0 = 0} ∩ {y | y 1 = 1}) ∩
          ⋂ a,
            ⋂ b,
              ⋂ c,
                ⋂ (_ : a ≠ b),
                  ⋂ (_ : b ≠ c),
                    ⋂ (_ : a ≠ c), {y : Cfg n | η * ‖y c - y a‖ ^ 2 ≤ ‖y b - y a‖ ^ 2} :=
      by ext y; simp only [Kset, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [h3]
    refine IsClosed.inter (h1.inter h2) ?_
    refine
      isClosed_iInter fun a =>
        isClosed_iInter fun b =>
          isClosed_iInter fun c =>
            isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  · refine
      (Metric.isBounded_closedBall (x := (0 : Cfg n)) (r := 1 / η + 1)).subset fun y hy =>
        ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    by_cases h0 : i = 0
    · rw [h0, hy.1.1, norm_zero]; positivity
    by_cases h1 : i = 1
    · rw [h1, hy.1.2, norm_one]; have : 0 < 1 / η := by positivity
      linarith
    have h := hy.2 0 1 i fin_one_ne_zero.symm (Ne.symm h1) (Ne.symm h0)
    rw [hy.1.1, hy.1.2, sub_zero, sub_zero, norm_one, one_pow] at h
    have h2 : ‖y i‖ ^ 2 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    nlinarith [norm_nonneg (y i), sq_nonneg (‖y i‖ - 1)]

lemma Kset_subset {η : ℝ} (hη : 0 < η) : Kset n η ⊆ Y n := by
  intro y hy
  have h1 : ∀ i, i ≠ 1 → y i ≠ 1 := by
    intro i hi h
    by_cases h0 : i = 0
    · rw [h0, hy.1.1] at h; exact zero_ne_one h
    have := hy.2 1 i 0 (Ne.symm hi) h0 fin_one_ne_zero
    rw [h, hy.1.1, hy.1.2] at this
    norm_num at this
    linarith
  refine ⟨hy.1.1, hy.1.2, fun i j hij => ?_⟩
  by_contra hne
  by_cases hi : i = 1
  · rw [hi, hy.1.2] at hij
    exact h1 j (fun h => hne (by rw [hi, h])) hij.symm
  by_cases hj : j = 1
  · rw [hj, hy.1.2] at hij
    exact h1 i hi hij
  have := hy.2 i j 1 hne hj hi
  rw [hij, hy.1.2, sub_self, norm_zero] at this
  have h2 : 0 < ‖1 - y j‖ := norm_pos_iff.2 (sub_ne_zero.2 (h1 j hj).symm)
  have : 0 < η * ‖1 - y j‖ ^ 2 := by positivity
  norm_num at *
  linarith

lemma le_of_psi {w : ℂ} (hw : w ≠ 0) {M : ℝ} (h : psi w ≤ M) :
    Real.exp (-Real.exp M) ≤ ‖w‖ ^ 2 :=
  by
  have hr : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw; positivity
  have hl := log_nonneg_aux w
  have h1 : 1 + Real.log (1 + 1 / ‖w‖ ^ 2) ≤ Real.exp M :=
    (Real.log_le_iff_le_exp (by linarith)).1 h
  have h2 : 1 + 1 / ‖w‖ ^ 2 ≤ Real.exp (Real.exp M) :=
    (Real.log_le_iff_le_exp (by positivity)).1 (by linarith)
  have h3 : 1 / ‖w‖ ^ 2 ≤ Real.exp (Real.exp M) := by linarith
  rw [Real.exp_neg]
  rw [one_div] at h3
  exact inv_le_of_inv_le₀ hr h3

/--
**Lemma 7.3, second assertion**: paths of bounded length starting at a fixed point of `𝒴` stay in
a compact subset. -/
theorem lemma_7_3_compact (y₀ : Cfg n) (L : NNReal) :
    ∃ K : Set (Cfg n),
      IsCompact K ∧
        K ⊆ Y n ∧
          ∀ α : ℝ → Cfg n,
            IsPath α → α 0 = y₀ → length α ≤ L → ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ K :=
  by
  obtain ⟨C, hC⟩ := psi_change
  set M : ℝ := (∑ a, ∑ b, ∑ c, |psi (cr y₀ a b c)|) + C * L with hM
  refine
    ⟨Kset n (Real.exp (-Real.exp M)), isCompact_Kset (Real.exp_pos _),
      Kset_subset (Real.exp_pos _), fun α hα h0 hL s hs => ?_⟩
  have hmem := hα.mem s hs
  refine ⟨⟨hmem.1, hmem.2.1⟩, fun a b c hab hbc hac => ?_⟩
  have hi := Y.injective hmem
  have d1 := sub_ne_zero.2 (hi.ne hac.symm)
  have d2 := sub_ne_zero.2 (hi.ne hab.symm)
  have h1 :=
    (hC n α hα (ne_top_of_le_ne_top ENNReal.coe_ne_top hL) a b c hab hbc hac s hs).trans
      (mul_le_mul_right hL _)
  rw [h0, ← ofReal_norm, ← ENNReal.coe_mul, ENNReal.ofReal_le_coe, NNReal.coe_mul] at h1
  have h2 : |psi (cr y₀ a b c)| ≤ ∑ a, ∑ b, ∑ c, |psi (cr y₀ a b c)| :=
    by
    refine
      le_trans ?_
        (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, |psi (cr y₀ a b c)|)
          (fun a _ =>
            Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
          (Finset.mem_univ a))
    refine
      le_trans ?_
        (Finset.single_le_sum (f := fun b => ∑ c, |psi (cr y₀ a b c)|)
          (fun b _ => Finset.sum_nonneg fun c _ => abs_nonneg _) (Finset.mem_univ b))
    exact
      Finset.single_le_sum (f := fun c => |psi (cr y₀ a b c)|) (fun c _ => abs_nonneg _)
        (Finset.mem_univ c)
  have h3 : psi (cr (α s) a b c) ≤ M :=
    by
    have e1 := le_abs_self (psi (cr (α s) a b c) - psi (cr y₀ a b c))
    have e2 := le_abs_self (psi (cr y₀ a b c))
    rw [Real.norm_eq_abs] at h1
    linarith
  have h4 := le_of_psi (div_ne_zero d2 d1 : cr (α s) a b c ≠ 0) h3
  have h5 : 0 < ‖α s c - α s a‖ := norm_pos_iff.2 d1
  rw [norm_div, div_pow, le_div_iff₀ (by positivity)] at h4
  exact h4

/-! ## Lifts of paths -/

lemma hasDerivAt_of_sq {X F : ℝ → ℂ} {F' : ℂ} {s : ℝ} (hX : ContinuousAt X s)
    (h : ∀ᶠ t in 𝓝 s, X t ^ 2 = F t) (hF : HasDerivAt F F' s) (h0 : X s ≠ 0) :
    HasDerivAt X (F' / (2 * X s)) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hF ⊢
  have h1 : Tendsto (fun t => X t + X s) (𝓝[≠] s) (𝓝 (2 * X s)) := by
    have : Tendsto (fun t => X t + X s) (𝓝 s) (𝓝 (X s + X s)) := hX.add tendsto_const_nhds
    rw [two_mul]; exact this.mono_left nhdsWithin_le_nhds
  have h2 : 2 * X s ≠ 0 := mul_ne_zero two_ne_zero h0
  refine (hF.div h1 h2).congr' ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, h1.eventually_ne h2] with t ht ht2
  have hs := h.self_of_nhds
  simp only [Pi.div_apply, slope_def_module, ← ht, ← hs, Complex.real_smul]
  field_simp
  ring

/-- Velocity of a differentiable lift. -/
lemma isLiftVel_of_hasDerivAt {y X : ℝ → Cfg n} {v V : Cfg n} {s : ℝ}
    (hy : HasDerivAt y v s) (hX : HasDerivAt X V s)
    (hl : ∀ᶠ t in 𝓝 s, y t ∈ Y n ∧ IsLift (y t) (X t)) : IsLiftVel (y s) (X s) v V :=
  by
  have hy' := hasDerivAt_pi.1 hy
  have hX' := hasDerivAt_pi.1 hX
  constructor
  · refine (hX' 0).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hl] with t ht using ht.2.zero ht.1
  · intro i
    have h1 := (((hy' 2).sub_const 1).fun_mul ((hX' i).fun_pow 2)).const_add 1
    have h2 :=
      h1.unique
        ((hy' (i + 1)).congr_of_eventuallyEq
          (by filter_upwards [hl] with t ht using ht.2.2 i))
    rw [← h2]; push_cast; ring

/-- Lifts of differentiable curves are differentiable. -/
lemma differentiableAt_lift {y X : ℝ → Cfg n} {s : ℝ} (hy : DifferentiableAt ℝ y s)
    (hX : ContinuousAt X s) (hl : ∀ᶠ t in 𝓝 s, y t ∈ Y n ∧ IsLift (y t) (X t)) :
    DifferentiableAt ℝ X s := by
  rw [differentiableAt_pi]
  intro i
  have hls := hl.self_of_nhds
  by_cases hi : i = 0
  · subst hi
    refine ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [hl] with t ht using ht.2.zero ht.1
  · have h0 : X s i ≠ 0 := fun h => hi (Y.injective (hls.2.mem hls.1) (by rw [h, hls.2.zero hls.1]))
    have hy' := hasDerivAt_pi.1 hy.hasDerivAt
    refine (hasDerivAt_of_sq (F := fun t => (y t (i + 1) - 1) / (y t 2 - 1))
      ((continuous_apply i).continuousAt.comp hX) ?_
      (((hy' (i + 1)).sub_const 1).fun_div ((hy' 2).sub_const 1) (Y.ne hls.1)) h0).differentiableAt
    filter_upwards [hl] with t ht
    have := Y.ne ht.1
    change X t i ^ 2 = _
    rw [← ht.2.2 i]; field_simp; ring

/--
A lift of a path in `𝒴` is a path in `𝒴`, and over a compact set lifting multiplies the length by at
most `λ < 1`. -/
lemma length_lift {K : Set (Cfg n)} {l : NNReal}
    (hl :
      ∀ y ∈ K,
        ∀ X,
          IsLift y X → ∀ v V, IsTangent v → IsLiftVel y X v V → dnorm X V ≤ l * dnorm y v)
    {α A : ℝ → Cfg n} (hα : IsPath α) (hαK : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ K)
    (hA : ContinuousOn A (Icc 0 1)) (hlift : ∀ s ∈ Icc (0 : ℝ) 1, IsLift (α s) (A s)) :
    IsPath A ∧ length A ≤ l * length α :=
  by
  obtain ⟨S, hS, hd⟩ := hα.diff
  have hev : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ t in 𝓝 s, α t ∈ Y n ∧ IsLift (α t) (A t) := fun s hs =>
    by filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht using ⟨hα.mem t ht, hlift t ht⟩
  have hdA : ∀ s ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ A s := fun s hs =>
    differentiableAt_lift (hd s hs) (hA.continuousAt (Icc_mem_nhds hs.1.1 hs.1.2))
      (hev s hs.1)
  refine ⟨⟨hA, fun s hs => (hlift s hs).mem (hα.mem s hs), S, hS, hdA⟩, ?_⟩
  unfold length
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (hS.ae_notMem volume)] with s h1 h2
  have hsI := Ioo_subset_Icc_self h1
  exact
    hl _ (hαK s hsI) _ (hlift s hsI) _ _ (hα.tangent h1 (hd s ⟨h1, h2⟩))
      (isLiftVel_of_hasDerivAt (hd s ⟨h1, h2⟩).hasDerivAt (hdA s ⟨h1, h2⟩).hasDerivAt
        (hev s h1))

lemma Y.eventually_mem {y v : Cfg n} (hy : y ∈ Y n) (hv : IsTangent v) :
    ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ Y n := by
  have h1 : ∀ i j : Fin (n + 3), i ≠ j → ∀ᶠ t : ℝ in 𝓝 0, (y + t • v) i ≠ (y + t • v) j := by
    intro i j hij
    have hc : ContinuousAt (fun t : ℝ => (y + t • v) i - (y + t • v) j) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply]; fun_prop
    have h0 : (fun t : ℝ => (y + t • v) i - (y + t • v) j) 0 ≠ 0 := by
      simpa using sub_ne_zero.2 ((Y.injective hy).ne hij)
    filter_upwards [hc.eventually_ne h0] with t ht using sub_ne_zero.1 ht
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin (n + 3), i ≠ j → (y + t • v) i ≠ (y + t • v) j :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h => h1 i j h
  filter_upwards [h2] with t ht
  refine ⟨by simp [hy.1, hv.1], by simp [hy.2.1, hv.2], fun i j hij => ?_⟩
  by_contra hne
  exact ht i j hne hij

/-- **Lemma 7.3, first assertion.** For a compact `K ⊆ 𝒴` there is one `λ < 1` such that for every
`y ∈ K`, every lift `X` depending holomorphically on `y` near the point and every tangent vector
`yDeriv`,
`|XDeriv| ≤ λ |yDeriv|`. As `𝒴` is an open subset of the slice `y_0 = 0, y_1 = 1`, the derivative
is taken within
`𝒴`. (Differentiability at the point is enough.) -/
theorem lemma_7_3 {K : Set (Cfg n)} (hK : IsCompact K) (hKY : K ⊆ Y n) :
    ∃ l : NNReal, l < 1 ∧ ∀ y ∈ K, ∀ (X : Cfg n → Cfg n) (X' : Cfg n →L[ℂ] Cfg n),
      (∀ᶠ y' in 𝓝[Y n] y, IsLift y' (X y')) → HasFDerivWithinAt X X' (Y n) y →
      ∀ v, IsTangent v → dnorm (X y) (X' v) ≤ l * dnorm y v := by
  obtain ⟨l, hl, h⟩ := dnorm_contracts hK hKY
  refine ⟨l, hl, fun y hy X X' hX hX' v hv => ?_⟩
  have hyY := hKY hy
  have hc : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hev := Y.eventually_mem hyY hv
  have e0 : y + (0 : ℝ) • v = y := by simp
  have hXc : HasDerivAt (fun t : ℝ => X (y + t • v)) (X' v) 0 :=
    (hX'.restrictScalars ℝ).comp_hasDerivAt_of_eq (f := fun t : ℝ => y + t • v) 0 hc hev e0.symm
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝[Y n] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev⟩
    have := hc.continuousAt.tendsto
    rwa [e0] at this
  have hvel := isLiftVel_of_hasDerivAt hc hXc (hev.and (ht.eventually hX))
  simp only [e0] at hvel
  exact h y hy _ (hX.self_of_nhdsWithin hyY) v _ hv hvel

/-! ## Continuous lifts of families, homotopies -/

section Lift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_sqrt {f : E → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (x₀ : E) {w : ℂ}
    (hw : w ^ 2 = f x₀) : ∃ g : E → ℂ, Continuous g ∧ (∀ x, g x ^ 2 = f x) ∧ g x₀ = w := by
  have hsc : IsSimplyConnected (univ : Set E) := by
    have : ContractibleSpace (univ : Set E) := (Homeomorph.Set.univ E).contractibleSpace
    exact (inferInstance : SimplyConnectedSpace (univ : Set E))
  obtain ⟨g, hg, hg2⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ hf.continuousOn
    (by rintro ⟨x, -, hx⟩; exact h0 x hx) (two_ne_zero)
  have hgc : Continuous g := continuousOn_univ.1 hg
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hg2 x₀).trans hw.symm) with h | h
  · exact ⟨g, hgc, hg2, h⟩
  · exact ⟨fun x => -g x, hgc.neg, fun x => by rw [neg_sq, hg2], by simp only [h, neg_neg]⟩

/-- "Along a path in `𝒴` a lift continues uniquely from a given initial lift, and so do homotopies":
existence, over `E = ℝ` and `E = ℝ × ℝ`. -/
lemma exists_lift {H : E → Cfg n} (hH : Continuous H) (hY : ∀ x, H x ∈ Y n) (x₀ : E) {X : Cfg n}
    (hX : IsLift (H x₀) X) :
    ∃ G : E → Cfg n, Continuous G ∧ (∀ x, IsLift (H x) (G x)) ∧ G x₀ = X := by
  have hc : ∀ i, Continuous fun x => H x i := fun i => (continuous_apply i).comp hH
  have key : ∀ i : Fin (n + 3), ∃ g : E → ℂ, Continuous g ∧
      (∀ x, 1 + (H x 2 - 1) * g x ^ 2 = H x (i + 1)) ∧ g x₀ = X i ∧ (i = 1 → ∀ x, g x = 1) := by
    intro i
    by_cases h1 : i = 1
    · subst h1
      refine ⟨fun _ => 1, continuous_const, fun x => ?_, hX.1.symm, fun _ _ => rfl⟩
      have e : (1 : Fin (n + 3)) + 1 = 2 := by
        ext; simp [Fin.val_add]
      simp only [e]; ring
    by_cases h0 : i = 0
    · subst h0
      refine ⟨fun _ => 0, continuous_const, fun x => ?_, (hX.zero (hY x₀)).symm,
        fun h => absurd h fin_one_ne_zero.symm⟩
      rw [zero_add, (hY x).2.1]; ring
    · have hne : ∀ x, (H x (i + 1) - 1) / (H x 2 - 1) ≠ 0 := fun x => by
        refine div_ne_zero (sub_ne_zero.2 fun h => h0 ?_) (Y.ne (hY x))
        rw [← (hY x).2.1] at h
        simpa using Y.injective (hY x) h
      obtain ⟨g, g1, g2, g3⟩ := exists_sqrt (f := fun x => (H x (i + 1) - 1) / (H x 2 - 1))
        (Continuous.div₀ ((hc _).sub continuous_const) ((hc _).sub continuous_const)
          fun x => Y.ne (hY x)) hne x₀ (w := X i) (by
            have := Y.ne (hY x₀)
            rw [← hX.2 i]; field_simp; ring)
      refine ⟨g, g1, fun x => ?_, g3, fun h => absurd h h1⟩
      have := Y.ne (hY x)
      rw [g2]; field_simp; ring
  choose g g1 g2 g3 g4 using key
  exact ⟨fun x i => g i x, continuous_pi g1, fun x => ⟨g4 1 rfl x, fun i => g2 i x⟩, funext g3⟩

/-- Uniqueness of continuous lifts. -/
lemma lift_unique {H G G' : E → Cfg n} (hG : Continuous G) (hG' : Continuous G')
    (hY : ∀ x, H x ∈ Y n) (h : ∀ x, IsLift (H x) (G x)) (h' : ∀ x, IsLift (H x) (G' x)) {x₀ : E}
    (h0 : G x₀ = G' x₀) : G = G' := by
  funext x i
  by_cases hi : i = 0
  · rw [hi, (h x).zero (hY x), (h' x).zero (hY x)]
  have := isPreconnected_univ.eq_of_sq_eq (f := fun x => G x i) (g := fun x => G' x i)
    ((continuous_apply i).comp hG).continuousOn ((continuous_apply i).comp hG').continuousOn
    (fun x _ => by
      have h1 := (h x).2 i
      rw [← (h' x).2 i] at h1
      exact mul_left_cancel₀ (Y.ne (hY x)) (add_left_cancel h1))
    (fun {x} _ h1 => hi (Y.injective ((h' x).mem (hY x)) (by
      rw [(h' x).zero (hY x)]; exact h1))) (mem_univ x₀) (congrFun h0 i)
  exact this (mem_univ x)

end Lift

/--
Homotopy in `𝒴` with fixed endpoints. (All paths here are defined on `ℝ`; only `[0,1]` matters.)
-/
def Hom (α β : ℝ → Cfg n) : Prop :=
  ∃ H : ℝ × ℝ → Cfg n,
    Continuous H ∧
      (∀ x, H x ∈ Y n) ∧
        (∀ s, H (s, 0) = α s) ∧
          (∀ s, H (s, 1) = β s) ∧ (∀ t, H (0, t) = α 0) ∧ ∀ t, H (1, t) = α 1

lemma Hom.zero {α β : ℝ → Cfg n} (h : Hom α β) : β 0 = α 0 := by
  obtain ⟨H, -, -, -, h1, h2, -⟩ := h
  rw [← h1, h2]

lemma Hom.one {α β : ℝ → Cfg n} (h : Hom α β) : β 1 = α 1 := by
  obtain ⟨H, -, -, -, h1, -, h2⟩ := h
  rw [← h1, h2]

/--
"By lifting homotopies": lifts of homotopic paths with the same initial point are homotopic with
fixed
endpoints; in particular they end at the same point. -/
lemma Hom.lift {α β A B : ℝ → Cfg n} (h : Hom α β) (hA : Continuous A) (hB : Continuous B)
    (hAl : ∀ s, IsLift (α s) (A s)) (hBl : ∀ s, IsLift (β s) (B s)) (h0 : A 0 = B 0) :
    Hom A B := by
  obtain ⟨H, hH, hY, h1, h2, h3, h4⟩ := h
  obtain ⟨G, hG, hGl, hG0⟩ := exists_lift hH hY (0, 0) (X := A 0) (by rw [h1]; exact hAl 0)
  have e1 : (fun s : ℝ => G (s, 0)) = A :=
    lift_unique (H := fun s => H (s, 0)) (by fun_prop) hA (fun s => hY _) (fun s => hGl _)
      (fun s => by rw [h1]; exact hAl s) (x₀ := 0) hG0
  have e2 : (fun t : ℝ => G (0, t)) = fun _ => A 0 :=
    lift_unique (H := fun t => H (0, t)) (by fun_prop) continuous_const (fun s => hY _)
      (fun s => hGl _) (fun t => by rw [h3]; exact hAl 0) (x₀ := 0) hG0
  have e3 : (fun s : ℝ => G (s, 1)) = B :=
    lift_unique (H := fun s => H (s, 1)) (by fun_prop) hB (fun s => hY _) (fun s => hGl _)
      (fun s => by rw [h2]; exact hBl s) (x₀ := 0) ((congrFun e2 1).trans h0)
  have e4 : (fun t : ℝ => G (1, t)) = fun _ => A 1 :=
    lift_unique (H := fun t => H (1, t)) (by fun_prop) continuous_const (fun s => hY _)
      (fun s => hGl _) (fun t => by rw [h4]; exact hAl 1) (x₀ := 0) (congrFun e1 1)
  exact
    ⟨G, hG, fun x => (hGl x).mem (hY x), congrFun e1, congrFun e3, congrFun e2, congrFun e4⟩

/-! ## Smoothing -/

/-- the retraction of `ℝ` onto `[0,1]` -/
def clamp (s : ℝ) : ℝ := max 0 (min 1 s)

@[fun_prop] lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop
lemma clamp_mem (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clamp_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp s = s := by
  unfold clamp; rw [min_eq_right hs.2, max_eq_right hs.1]
@[simp] lemma clamp_zero : clamp 0 = 0 := clamp_of_mem (by simp)
@[simp] lemma clamp_one : clamp 1 = 1 := clamp_of_mem (by simp)

lemma exists_sep {β : ℝ → Cfg n} (hβ : Continuous β) (hY : ∀ s, β s ∈ Y n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → δ ≤ ‖β s i - β s j‖ := by
  have hc : ∀ i, Continuous fun s => β s i := fun i => (continuous_apply i).comp hβ
  have h : ∀ p : Fin (n + 3) × Fin (n + 3), ∃ d : ℝ, 0 < d ∧
      ∀ s ∈ Icc (0 : ℝ) 1, p.1 ≠ p.2 → d ≤ ‖β s p.1 - β s p.2‖ := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun s _ h => absurd hp h⟩
    obtain ⟨s₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, by simp⟩ (((hc p.1).sub (hc p.2)).norm.continuousOn)
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 ((Y.injective (hY s₀)).ne hp)), fun s hs _ => hmin hs⟩
  choose d hd0 hd using h
  obtain ⟨p, hp⟩ := Finite.exists_min d
  exact ⟨d p, hd0 p, fun s hs i j hij => (hp (i, j)).trans (hd (i, j) s hs hij)⟩

/-- Points near a point of `𝒴` with the same fixed marks are in `𝒴`. -/
lemma mem_Y_of_near {y y' : Cfg n} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → δ ≤ ‖y i - y j‖) (h0 : y' 0 = 0) (h1 : y' 1 = 1)
    (h : ∀ i, ‖y' i - y i‖ < δ / 2) : y' ∈ Y n := by
  refine ⟨h0, h1, fun i j hij => ?_⟩
  by_contra hne
  have h2 := hδ i j hne
  have h3 : y i - y j = (y' j - y j) - (y' i - y i) := by rw [hij]; ring
  have h4 := norm_sub_le (y' j - y j) (y' i - y i)
  rw [← h3] at h4
  linarith [h i, h j]

/-- "Smoothing the path": a continuous path in `𝒴` is homotopic, with fixed endpoints, to a path of
finite length. -/
lemma exists_smooth {β : ℝ → Cfg n} (hβ : Continuous β) (hY : ∀ s, β s ∈ Y n)
    (hcl : ∀ s, β s = β (clamp s)) :
    ∃ α : ℝ → Cfg n, Continuous α ∧ (∀ s, α s ∈ Y n) ∧ IsPath α ∧ length α ≠ ∞ ∧ Hom β α := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_sep hβ hY
  obtain ⟨g, hg, hgβ, -⟩ := hβ.exists_contDiff_approx 1 (ε := fun _ => δ / 8) continuous_const
    (fun _ => by positivity)
  -- correct the endpoints and the fixed marks
  set a : ℝ → Cfg n := fun s i => if i = 0 then 0 else if i = 1 then 1 else
    g s i + ((1 - s : ℝ) : ℂ) * (β 0 i - g 0 i) + (s : ℂ) * (β 1 i - g 1 i) with ha
  have hgi : ∀ i, ContDiff ℝ 1 fun s => g s i := fun i => contDiff_pi.1 hg i
  have had : ContDiff ℝ 1 a := by
    rw [contDiff_pi]
    intro i
    by_cases h0 : i = 0
    · simp only [ha, h0, ite_true]; exact contDiff_const
    by_cases h1 : i = 1
    · simp only [ha, h1, fin_one_ne_zero, ite_false, ite_true]; exact contDiff_const
    simp only [ha, h0, h1, ite_false]
    have ho : ContDiff ℝ 1 (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
    have ho' : ContDiff ℝ 1 (fun s : ℝ => ((1 - s : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
    exact ((hgi i).add (ho'.mul contDiff_const)).add (ho.mul contDiff_const)
  have hgi' : ∀ s i, ‖g s i - β s i‖ < δ / 8 := fun s i => by
    have h1 := hgβ s
    rw [dist_eq_norm] at h1
    exact (norm_le_pi_norm (g s - β s) i).trans_lt h1
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ‖a s i - β s i‖ < δ / 2 := by
    intro s hs i
    by_cases h0 : i = 0
    · simp only [ha, h0, ite_true, (hY s).1, sub_zero, norm_zero]; positivity
    by_cases h1 : i = 1
    · simp only [ha, h1, fin_one_ne_zero, ite_false, ite_true, (hY s).2.1, sub_self, norm_zero]
      positivity
    simp only [ha, h0, h1, ite_false]
    have e : g s i + ((1 - s : ℝ) : ℂ) * (β 0 i - g 0 i) + (s : ℂ) * (β 1 i - g 1 i) - β s i =
      (g s i - β s i) + (((1 - s : ℝ) : ℂ) * (β 0 i - g 0 i) + (s : ℂ) * (β 1 i - g 1 i)) := by ring
    rw [e]
    have t1 : ‖((1 - s : ℝ) : ℂ) * (β 0 i - g 0 i)‖ ≤ δ / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2]), norm_sub_rev]
      nlinarith [hgi' 0 i, norm_nonneg (g 0 i - β 0 i), hs.1, hs.2]
    have t2 : ‖(s : ℂ) * (β 1 i - g 1 i)‖ ≤ δ / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, norm_sub_rev]
      nlinarith [hgi' 1 i, norm_nonneg (g 1 i - β 1 i), hs.1, hs.2]
    have t3 := norm_add_le (g s i - β s i)
      (((1 - s : ℝ) : ℂ) * (β 0 i - g 0 i) + (s : ℂ) * (β 1 i - g 1 i))
    have t4 := norm_add_le (((1 - s : ℝ) : ℂ) * (β 0 i - g 0 i)) ((s : ℂ) * (β 1 i - g 1 i))
    linarith [hgi' s i]
  have a0 : ∀ s, a s 0 = 0 := fun s => by simp [ha]
  have a1 : ∀ s, a s 1 = 1 := fun s => by simp [ha]
  have haY : ∀ s ∈ Icc (0 : ℝ) 1, a s ∈ Y n := fun s hs =>
    mem_Y_of_near (hδ s hs) (a0 s) (a1 s) (hnear s hs)
  have haz : a 0 = β 0 := by
    funext i
    by_cases h0 : i = 0
    · rw [h0, a0, (hY 0).1]
    by_cases h1 : i = 1
    · rw [h1, a1, (hY 0).2.1]
    simp [ha, h0, h1]
  have hao : a 1 = β 1 := by
    funext i
    by_cases h0 : i = 0
    · rw [h0, a0, (hY 1).1]
    by_cases h1 : i = 1
    · rw [h1, a1, (hY 1).2.1]
    simp [ha, h0, h1]
  have hac : Continuous a := had.continuous
  have hev : ∀ s ∈ Ioo (0 : ℝ) 1, (fun s => a (clamp s)) =ᶠ[𝓝 s] a := fun s hs => by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    rw [clamp_of_mem ht]
  have hdiff : ∀ s, HasDerivAt a (deriv a s) s := fun s =>
    (had.differentiable one_ne_zero s).hasDerivAt
  refine ⟨fun s => a (clamp s), hac.comp continuous_clamp, fun s => haY _ (clamp_mem s),
    ⟨(hac.comp continuous_clamp).continuousOn, fun s _ => haY _ (clamp_mem s), ∅, countable_empty,
      fun s hs => ((hdiff s).congr_of_eventuallyEq (hev s hs.1)).differentiableAt⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := dnorm_le (K := a '' Icc 0 1) (isCompact_Icc.image hac)
      (by rintro _ ⟨s, hs, rfl⟩; exact haY s hs)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (had.continuous_deriv le_rfl).continuousOn
    have : length (fun s => a (clamp s)) ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, C * ENNReal.ofReal M := by
      refine setLIntegral_mono measurable_const fun s hs => ?_
      have hsI := Ioo_subset_Icc_self hs
      rw [((hdiff s).congr_of_eventuallyEq (hev s hs)).deriv]
      simp only [clamp_of_mem hsI]
      refine (hC _ ⟨s, hsI, rfl⟩ _).trans (mul_le_mul_right ?_ _)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM s hsI)
    refine ne_top_of_le_ne_top ?_ this
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (by simp)
  · refine ⟨fun x => fun i => β x.1 i + (clamp x.2 : ℂ) * (a (clamp x.1) i - β x.1 i), ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [continuous_pi_iff]
      intro i
      have h1 : Continuous fun x : ℝ × ℝ => β x.1 i :=
        (continuous_apply i).comp (hβ.comp continuous_fst)
      have h2 : Continuous fun x : ℝ × ℝ => a (clamp x.1) i :=
        (continuous_apply i).comp (hac.comp (continuous_clamp.comp continuous_fst))
      have h3 : Continuous fun x : ℝ × ℝ => ((clamp x.2 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_clamp.comp continuous_snd)
      exact h1.add (h3.mul (h2.sub h1))
    · rintro ⟨s, t⟩
      have hs := clamp_mem s
      have ht := clamp_mem t
      refine mem_Y_of_near (hδ _ hs) ?_ ?_ fun i => ?_
      · simp only [(hY s).1, a0]; ring
      · simp only [(hY s).2.1, a1]; ring
      · simp only
        rw [hcl s, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [hnear _ hs i, norm_nonneg (a (clamp s) i - β (clamp s) i), ht.1, ht.2]
    · intro s; funext i; simp
    · intro s; funext i; simp
    · intro t; funext i; simp [haz]
    · intro t; funext i; simp [hao]

/-! ## The contraction argument -/

/--
If a path from `x` to `x'` in `𝒴` is homotopic with fixed endpoints to its lift from `x`, where
`x` is
a lift of itself, then `x = x'`. -/
theorem eq_of_hom_lift {x x' : Cfg n} (hxx : IsLift x x) {β β₁ : ℝ → Cfg n}
    (hβ : Continuous β) (hY : ∀ s, β s ∈ Y n) (hcl : ∀ s, β s = β (clamp s)) (h0 : β 0 = x)
    (h1 : β 1 = x') (hβ₁ : Continuous β₁) (hl : ∀ s, IsLift (β s) (β₁ s)) (hh : Hom β β₁) :
    x = x' := by
  obtain ⟨α, hα, hαY, hαp, hαL, hαh⟩ := exists_smooth hβ hY hcl
  set L : NNReal := (length α).toNNReal with hL
  have hLe : length α = L := (ENNReal.coe_toNNReal hαL).symm
  obtain ⟨K, hK, hKY, hKp⟩ := lemma_7_3_compact x L
  obtain ⟨l, hl1, hlK⟩ := dnorm_contracts hK hKY
  have claim :
    ∀ k : ℕ,
      ∃ A B B' : ℝ → Cfg n,
        Continuous A ∧
          (∀ s, A s ∈ Y n) ∧
            IsPath A ∧
              length A ≤ (l ^ k * L : NNReal) ∧
                Continuous B ∧
                  (∀ s, B s ∈ Y n) ∧
                    Continuous B' ∧
                      (∀ s, IsLift (B s) (B' s)) ∧
                        B 0 = x ∧ B 1 = x' ∧ Hom B B' ∧ Hom B A :=
    by
    intro k
    induction k with
    | zero =>
      exact ⟨α, β, β₁, hα, hαY, hαp, by rw [hLe]; simp, hβ, hY, hβ₁, hl, h0, h1, hh, hαh⟩
    | succ k
      ih =>
      obtain ⟨A, B, B', a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ih
      have hB'Y : ∀ s, B' s ∈ Y n := fun s => (b4 s).mem (b2 s)
      have hB'0 : B' 0 = x := b7.zero.trans b5
      have hA0 : A 0 = x := b8.zero.trans b5
      obtain ⟨A', c1, c2, c3⟩ := exists_lift a1 a2 0 (X := x) (by rw [hA0]; exact hxx)
      obtain ⟨B'', d1, d2, d3⟩ := exists_lift b3 hB'Y 0 (X := x) (by rw [hB'0]; exact hxx)
      have hAK : ∀ s ∈ Icc (0 : ℝ) 1, A s ∈ K :=
        hKp A a3 hA0
          (a4.trans
            (by
              rw [ENNReal.coe_le_coe]
              exact mul_le_of_le_one_left (zero_le) (pow_le_one₀ (zero_le) hl1.le)))
      obtain ⟨e1, e2⟩ := length_lift hlK a3 hAK c1.continuousOn (fun s _ => c2 s)
      refine
        ⟨A', B', B'', c1, fun s => (c2 s).mem (a2 s), e1, e2.trans ?_, b3, hB'Y, d1, d2,
          hB'0, b7.one.trans b6, b7.lift b3 d1 b4 d2 (hB'0.trans d3.symm),
          b8.lift b3 c1 b4 c2 (hB'0.trans c3.symm)⟩
      calc
        (l : ℝ≥0∞) * length A ≤ l * (l ^ k * L : NNReal) := mul_le_mul_right a4 _
        _ = _ := by rw [← ENNReal.coe_mul]; congr 1; ring
  obtain ⟨C, hC⟩ := le_dnorm hK hKY
  have hlim : Tendsto (fun k : ℕ => (C : ℝ≥0∞) * (l ^ k * L : NNReal)) atTop (𝓝 0) :=
    by
    have : Tendsto (fun k : ℕ => C * (l ^ k * L)) atTop (𝓝 (C * (0 * L))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le) hl1).mul_const _).const_mul _
    rw [zero_mul, mul_zero] at this
    have := ENNReal.tendsto_coe.2 this
    simpa only [ENNReal.coe_mul, ENNReal.coe_zero] using this
  funext i
  have hle : ∀ k : ℕ, ‖x' i - x i‖ₑ ≤ (C : ℝ≥0∞) * (l ^ k * L : NNReal) :=
    by
    intro k
    obtain ⟨A, B, B', a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8⟩ := claim k
    have hA0 : A 0 = x := b8.zero.trans b5
    have hA1 : A 1 = x' := b8.one.trans b6
    have hAK : ∀ s ∈ Icc (0 : ℝ) 1, A s ∈ K :=
      hKp A a3 hA0
        (a4.trans
          (by
            rw [ENNReal.coe_le_coe]
            exact mul_le_of_le_one_left (zero_le) (pow_le_one₀ (zero_le) hl1.le)))
    obtain ⟨S, hS, hd⟩ := a3.diff
    have :=
      enorm_sub_le_lintegral (φ := fun s => A s i) (g := fun s => dnorm (A s) (deriv A s))
        (C := C) hS ((continuous_apply i).comp a1).continuousOn
        (fun s hs => (hasDerivAt_pi.1 (hd s hs).hasDerivAt i).differentiableAt)
        ENNReal.coe_ne_top
        (fun s hs => by
          rw [(hasDerivAt_pi.1 (hd s hs).hasDerivAt i).deriv]
          exact hC _ (hAK s (Ioo_subset_Icc_self hs.1)) _ (a3.tangent hs.1 (hd s hs)) i)
        (ne_top_of_le_ne_top ENNReal.coe_ne_top a4) (t := 1) (by simp)
    simp only [hA0, hA1] at this
    exact this.trans (mul_le_mul_right a4 _)
  have h := ge_of_tendsto' hlim hle
  have : x' i - x i = 0 := by simpa using h
  exact (sub_eq_zero.1 this).symm

/-! ## Section 7.1: parameters, path classes, and Lemma 7.1 -/

/-- `z_i(c) = f_c^i(0)`. -/
def z (c : ℂ) (i : ℕ) : ℂ := (f c)^[i] 0

@[simp] lemma z_zero (c : ℂ) : z c 0 = 0 := rfl
lemma z_succ (c : ℂ) (i : ℕ) : z c (i + 1) = z c i ^ 2 + c := by
  unfold z; rw [Function.iterate_succ_apply']; rfl
@[simp] lemma z_one (c : ℂ) : z c 1 = c := by rw [z_succ]; simp

@[fun_prop] lemma continuous_z (i : ℕ) : Continuous fun c => z c i := by
  induction i with
  | zero => simp only [z_zero]; exact continuous_const
  | succ i ih => simp only [z_succ]; fun_prop

/--
The parameter set `X_p`: `z_0, …, z_{p-1}` are pairwise distinct and `z_p ≠ z_i` for `1 ≤ i < p`.
-/
def Xp (p : ℕ) : Set ℂ :=
  {c | (∀ i j, i < p → j < p → z c i = z c j → i = j) ∧ ∀ i, 1 ≤ i → i < p → z c p ≠ z c i}

/-- "The centers of exact period `p` lie in `X_p`." -/
lemma center_mem_Xp {p : ℕ} {a : ℂ} (h0 : z a p = 0) (h : ∀ i, 0 < i → i < p → z a i ≠ 0) :
    a ∈ Xp p := by
  have key : ∀ i j, i < j → j < p → z a i ≠ z a j := by
    intro i j hij hj he
    have hs : ∀ k, z a (i + k) = z a (j + k) := by
      intro k
      induction k with
      | zero => exact he
      | succ k ih => rw [← add_assoc, ← add_assoc, z_succ, z_succ, ih]
    have h1 := hs (p - j)
    rw [Nat.add_sub_cancel' hj.le, h0] at h1
    exact h _ (by omega) (by omega) h1
  refine ⟨fun i j hi hj he => ?_, fun i h1 hi => by rw [h0]; exact (h i h1 hi).symm⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd he (key i j hij hj)
  · exact hij
  · exact absurd he.symm (key j i hij hi)

lemma zero_notMem_Xp {p : ℕ} (hp : 2 ≤ p) : (0 : ℂ) ∉ Xp p := fun h =>
  absurd (h.1 0 1 (by omega) (by omega) (by simp)) (by norm_num)

lemma isOpen_Xp (p : ℕ) : IsOpen (Xp p) := by
  have h1 : ∀ i j : ℕ, IsOpen {c | z c i = z c j → i = j} := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · have : {c | z c i = z c j → i = j} = {c | z c i ≠ z c j} := by ext c; simp [hij]
      rw [this]; exact isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h2 : Xp p = (⋂ i ∈ Finset.range p, ⋂ j ∈ Finset.range p, {c | z c i = z c j → i = j}) ∩
      ⋂ i ∈ Finset.Ico 1 p, {c | z c p ≠ z c i} := by
    ext c
    simp only [Xp, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · exact fun h => ⟨fun i hi j hj => h.1 i j hi hj, fun i hi => h.2 i hi.1 hi.2⟩
    · exact fun h => ⟨fun i j hi hj => h.1 i hi j hj, fun i h1 h2 => h.2 i ⟨h1, h2⟩⟩
  rw [h2]
  exact (isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => h1 i j).inter
    (isOpen_biInter_finset fun i _ => isOpen_ne_fun (by fun_prop) (by fun_prop))

/-- The normalized postcritical tuple `x_i = z_i / c`, `0 ≤ i < p`. -/
noncomputable def xcfg (n : ℕ) (c : ℂ) : Cfg n := fun i => z c i.val / c

lemma Xp_ne_zero {c : ℂ} (hc : c ∈ Xp (n + 3)) : c ≠ 0 := by
  rintro rfl; exact zero_notMem_Xp (by omega) hc

lemma xcfg_two {c : ℂ} (hc : c ≠ 0) : xcfg n c 2 = c + 1 := by
  unfold xcfg
  rw [Fin.val_two, z_succ, z_one]; field_simp

lemma xcfg_mem {c : ℂ} (hc : c ∈ Xp (n + 3)) : xcfg n c ∈ Y n := by
  have h0 := Xp_ne_zero hc
  refine ⟨by simp [xcfg], by simp [xcfg, h0], fun i j hij => ?_⟩
  exact Fin.ext (hc.1 _ _ i.isLt j.isLt ((div_left_inj₀ h0).1 hij))

lemma xcfg_step {c : ℂ} (hc : c ≠ 0) (i : Fin (n + 3)) :
    1 + (xcfg n c 2 - 1) * xcfg n c i ^ 2 = z c (i.val + 1) / c := by
  rw [xcfg_two hc, z_succ]; unfold xcfg; field_simp; ring

/-- "At a center of period `p` the tuple `x` is a lift of itself." -/
lemma xcfg_isLift {a : ℂ} (ha : a ∈ Xp (n + 3)) (h0 : z a (n + 3) = 0) :
    IsLift (xcfg n a) (xcfg n a) := by
  have hne := Xp_ne_zero ha
  refine ⟨(xcfg_mem ha).2.1, fun i => ?_⟩
  rw [xcfg_step hne]
  by_cases hi : i = Fin.last (n + 2)
  · subst hi
    rw [Fin.last_add_one, (xcfg_mem ha).1, Fin.val_last, h0, zero_div]
  · unfold xcfg
    rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]

/-- **Lemma 7.1 for paths**: a path `c_s` in `X_p` together with paths `γ_s = Γ(s, ·)` from `0` to
`z_p(c_s)` in `ℂ \ {z_1, …, z_{p-1}}`, continuous in `s`, with `γ_0` and `γ_1` constant, has `c_0
= c_1`. -/
theorem lemma_7_1_path {p : ℕ} (hp : 3 ≤ p) {c : unitInterval → ℂ} (hc : Continuous c)
    (hcX : ∀ s, c s ∈ Xp p) {Γ : unitInterval × unitInterval → ℂ} (hΓ : Continuous Γ)
    (h0 : ∀ s, Γ (s, 0) = 0) (h1 : ∀ s, Γ (s, 1) = z (c s) p)
    (hav : ∀ x i, 1 ≤ i → i < p → Γ x ≠ z (c x.1) i) (e0 : ∀ t, Γ (0, t) = 0)
    (e1 : ∀ t, Γ (1, t) = 0) : c 0 = c 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  set P : ℝ → unitInterval := fun s => ⟨clamp s, clamp_mem s⟩ with hP
  have hPc : Continuous P := continuous_clamp.subtype_mk _
  have P0 : P 0 = 0 := Subtype.ext clamp_zero
  have P1 : P 1 = 1 := Subtype.ext clamp_one
  have Pcl : ∀ s, P (clamp s) = P s := fun s => Subtype.ext (clamp_of_mem (clamp_mem s))
  have hne : ∀ s, c s ≠ 0 := fun s => Xp_ne_zero (hcX s)
  set L : Fin (n + 3) := Fin.last (n + 2) with hL
  have L0 : L ≠ 0 := by rw [hL]; intro h; simpa using congrArg Fin.val h
  have L1 : L ≠ 1 := by rw [hL]; intro h; simpa using congrArg Fin.val h
  -- the moving right side and its square root
  set F : ℝ × ℝ → ℂ := fun x => (Γ (P x.1, P (1 - x.2)) / c (P x.1) - 1) / c (P x.1) with hF
  have hFc : Continuous F := by
    have h1 : Continuous fun x : ℝ × ℝ => c (P x.1) := hc.comp (hPc.comp continuous_fst)
    have h2 : Continuous fun x : ℝ × ℝ => Γ (P x.1, P (1 - x.2)) :=
      hΓ.comp ((hPc.comp continuous_fst).prodMk
        (hPc.comp (continuous_const.sub continuous_snd)))
    exact ((h2.div₀ h1 fun x => hne _).sub continuous_const).div₀ h1 fun x => hne _
  have hF0 : ∀ x, F x ≠ 0 := fun x h => by
    have h2 : Γ (P x.1, P (1 - x.2)) / c (P x.1) - 1 = 0 :=
      (div_eq_zero_iff.1 h).resolve_right (hne _)
    refine hav (P x.1, P (1 - x.2)) 1 le_rfl (by omega) ?_
    rw [z_one]
    exact (div_eq_one_iff_eq (hne _)).1 (sub_eq_zero.1 h2)
  have hFz : ∀ s, xcfg n (c (P s)) L ^ 2 = F (s, 0) := fun s => by
    have h2 := xcfg_step (n := n) (hne (P s)) L
    rw [xcfg_two (hne _)] at h2
    have h3 : Γ (P s, P (1 - 0)) = z (c (P s)) (L.val + 1) := by rw [sub_zero, P1, h1]; rfl
    simp only [hF, h3, ← h2]
    have := hne (P s)
    field_simp; ring
  obtain ⟨G, hG, hG2, hG0⟩ := exists_sqrt hFc hF0 (0, 0) (hFz 0)
  have uniq : ∀ {g g' : ℝ → ℂ} {F' : ℝ → ℂ}, Continuous g → Continuous g' →
      (∀ s, g s ^ 2 = F' s) → (∀ s, g' s ^ 2 = F' s) → (∀ s, F' s ≠ 0) → g 0 = g' 0 →
      ∀ s, g s = g' s := fun {g g' F'} hg hg' h h' hF h0 s =>
    isPreconnected_univ.eq_of_sq_eq hg.continuousOn hg'.continuousOn
      (fun x _ => (h x).trans (h' x).symm)
      (fun {x} _ hx => hF x (by rw [← h', hx]; ring)) (mem_univ 0) h0 (mem_univ s)
  have hxc : ∀ i, Continuous fun s : ℝ => xcfg n (c (P s)) i := fun i =>
    Continuous.div₀ ((continuous_z _).comp (hc.comp hPc)) (hc.comp hPc) fun s => hne _
  have G0 : ∀ s, G (s, 0) = xcfg n (c (P s)) L := uniq (F' := fun s => F (s, 0)) (by fun_prop)
    (hxc L) (fun s => hG2 _) hFz (fun s => hF0 _) hG0
  have GLt : ∀ t, G (0, t) = xcfg n (c (P 0)) L := uniq (F' := fun s => F (0, s)) (by fun_prop)
    continuous_const (fun s => hG2 _) (fun t => by
      rw [hFz 0]; simp only [hF, P0, e0]) (fun s => hF0 _) (G0 0)
  have GRt : ∀ t, G (1, t) = xcfg n (c (P 1)) L := uniq (F' := fun s => F (1, s)) (by fun_prop)
    continuous_const (fun s => hG2 _) (fun t => by
      rw [hFz 1]; simp only [hF, P1, e1]) (fun s => hF0 _) (G0 1)
  -- the homotopy moves only the last coordinate
  set H : ℝ × ℝ → Cfg n := fun x i => if i = L then G x else xcfg n (c (P x.1)) i with hH
  have hHc : Continuous H := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = L
    · simp only [hH, hi, ite_true]; exact hG
    · simp only [hH, hi, ite_false]; exact (hxc i).comp continuous_fst
  have hxY : ∀ s, xcfg n (c (P s)) ∈ Y n := fun s => xcfg_mem (hcX _)
  -- `T` of the moving root is the moving value
  have hTG : ∀ x, 1 + (xcfg n (c (P x.1)) 2 - 1) * G x ^ 2 =
      Γ (P x.1, P (1 - x.2)) / c (P x.1) := fun x => by
    have := hne (P x.1)
    rw [hG2, xcfg_two this]; simp only [hF]; field_simp; ring
  have hGne : ∀ x, ∀ i, i ≠ L → G x ≠ xcfg n (c (P x.1)) i := fun x i hi hx => by
    have h2 := hTG x
    rw [hx, xcfg_step (hne _)] at h2
    have h3 := (div_left_inj₀ (hne (P x.1))).1 h2
    have hlt : i.val + 1 < n + 3 := by
      have := Fin.lt_last_iff_ne_last.2 hi
      have h4 : i.val < n + 2 := this
      omega
    exact hav (P x.1, P (1 - x.2)) (i.val + 1) (by omega) hlt h3.symm
  have hHY : ∀ x, H x ∈ Y n := fun x => by
    refine ⟨?_, ?_, fun i j hij => ?_⟩
    · simp only [hH, L0.symm, ite_false]; exact (hxY _).1
    · simp only [hH, L1.symm, ite_false]; exact (hxY _).2.1
    · by_cases hi : i = L <;> by_cases hj : j = L
      · rw [hi, hj]
      · simp only [hH, hi, hj, ite_true, ite_false] at hij
        exact absurd hij (hGne x j hj)
      · simp only [hH, hi, hj, ite_true, ite_false] at hij
        exact absurd hij.symm (hGne x i hi)
      · simp only [hH, hi, hj, ite_false] at hij
        exact Y.injective (hxY _) hij
  have h2L : (2 : Fin (n + 3)) = L → n = 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two, hL, Fin.val_last] at this; omega
  have hlift : ∀ s, IsLift (xcfg n (c (P s))) (H (s, 1)) := fun s => by
    refine ⟨(hHY (s, 1)).2.1, fun i => ?_⟩
    by_cases hi : i = L
    · have h2 := hTG (s, 1)
      simp only [hH, hi, ite_true]
      rw [h2, sub_self, P0, h0, zero_div, hL, Fin.last_add_one]
      exact (hxY s).1.symm
    · simp only [hH, hi, ite_false]
      rw [xcfg_step (hne _)]
      unfold xcfg
      rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]
  have hHx : ∀ {x : ℝ × ℝ}, G x = xcfg n (c (P x.1)) L → H x = xcfg n (c (P x.1)) := fun {x}
      hx => by
    funext i
    by_cases hi : i = L
    · simp only [hH, hi, ite_true]; exact hx
    · simp only [hH, hi, ite_false]
  have ha0 : z (c (P 0)) (n + 3) = 0 := by rw [P0, ← h1, e0]
  have key := eq_of_hom_lift (xcfg_isLift (hcX (P 0)) ha0) (β := fun s => xcfg n (c (P s)))
    (β₁ := fun s => H (s, 1)) (x' := xcfg n (c (P 1))) (continuous_pi hxc) hxY
    (fun s => by simp only [Pcl]) rfl rfl (by fun_prop) hlift
    ⟨H, hHc, hHY, fun s => hHx (G0 s), fun s => rfl, fun t => hHx (GLt t), fun t => hHx (GRt t)⟩
  have h2 := congrFun key 2
  rw [xcfg_two (hne _), xcfg_two (hne _), P0, P1] at h2
  exact add_right_cancel h2

/--
The pairs `(c, γ)`: `c ∈ X_p` and `γ` a path from `0` to `z_p(c)` in `Y_c = ℂ \ {z_1, …, z_{p-1}}`;
topology of uniform convergence for `γ`. -/
def PathSpace (p : ℕ) : Set (ℂ × C(unitInterval, ℂ)) :=
  {q | q.1 ∈ Xp p ∧ q.2 0 = 0 ∧ q.2 1 = z q.1 p ∧ ∀ t i, 1 ≤ i → i < p → q.2 t ≠ z q.1 i}

/-- The pairs with the same parameter as `q`. -/
def fiber {p : ℕ} (q : PathSpace p) : Set (PathSpace p) := {e | e.val.1 = q.val.1}

/-- Homotopy with fixed endpoints in `Y_c`: a path in the space of paths over the same `c`.
See `rel_iff_homotopy`. -/
instance pathSetoid (p : ℕ) : Setoid (PathSpace p) where
  r q q' := JoinedIn (fiber q) q q'
  iseqv := by
    refine ⟨fun q => JoinedIn.refl rfl, fun {q q'} h => ?_, fun {q q' q''} h h' => ?_⟩
    · have e : fiber q' = fiber q := by
        have : q'.val.1 = q.val.1 := h.target_mem
        unfold fiber; rw [this]
      rw [e]; exact h.symm
    · have e : fiber q' = fiber q := by
        have : q'.val.1 = q.val.1 := h.target_mem
        unfold fiber; rw [this]
      rw [e] at h'; exact h.trans h'

/-- The relation is homotopy with fixed endpoints in `Y_c`. -/
lemma rel_iff_homotopy {p : ℕ} (q q' : PathSpace p) :
    q ≈ q' ↔
      q.val.1 = q'.val.1 ∧
        ∃ H : C(unitInterval × unitInterval, ℂ),
          (∀ t, H (0, t) = q.val.2 t) ∧
            (∀ t, H (1, t) = q'.val.2 t) ∧
              ∀ s,
                H (s, 0) = 0 ∧
                  H (s, 1) = z q.val.1 p ∧ ∀ t i, 1 ≤ i → i < p → H (s, t) ≠ z q.val.1 i :=
  by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : ∀ s, (g s).val.1 = q.val.1 := hg
    refine
      ⟨by have := hg' 1; rw [g.target] at this; exact this.symm,
        ⟨fun x => (g x.1).val.2 x.2, by fun_prop⟩, fun t => ?_, fun t => ?_, fun s => ?_⟩
    · simp
    · simp
    · have h := (g s).property
      rw [← hg' s]
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · rintro ⟨hc, H, h0, h1, h⟩
    refine
      ⟨⟨⟨fun s => ⟨(q.val.1, H.curry s), q.property.1, (h s).1, (h s).2.1, (h s).2.2⟩, by fun_prop⟩,
          ?_, ?_⟩,
        fun s => rfl⟩
    · exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext h0))
    · exact Subtype.ext (Prod.ext hc (ContinuousMap.ext h1))

/-- The space `𝒞_p` of pairs `(c, [γ])`, with the quotient topology. -/
abbrev Cp (p : ℕ) := Quotient (pathSetoid p)

/-- The constant path at a center. -/
noncomputable def constPath {p : ℕ} {a : ℂ} (ha : a ∈ Xp p) (h0 : z a p = 0) : PathSpace p :=
  ⟨(a, ContinuousMap.const _ 0), ha, rfl, h0.symm, fun _ i h1 hi => by
    have := ha.2 i h1 hi
    rw [h0] at this
    exact this⟩

/-- The constant class at a center. -/
noncomputable def constClass {p : ℕ} {a : ℂ} (ha : a ∈ Xp p) (h0 : z a p = 0) : Cp p :=
  ⟦constPath ha h0⟧

/-- paths from `0` to `0`, a real vector space -/
def loops : Submodule ℝ C(unitInterval, ℂ) where
  carrier := {d | d 0 = 0 ∧ d 1 = 0}
  add_mem' := fun {a b} ha hb => by simp [ha.1, ha.2, hb.1, hb.2]
  zero_mem' := by simp
  smul_mem' := fun c x hx => by simp [hx.1, hx.2]

/-- the segment from `0` to `w` -/
noncomputable def seg (w : ℂ) : C(unitInterval, ℂ) := ⟨fun t => ((t : ℝ) : ℂ) * w, by fun_prop⟩

lemma continuous_seg : Continuous seg := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun x : ℂ × unitInterval => ((x.2 : ℝ) : ℂ) * x.1
  fun_prop

/-- the image of `PathSpace p` after subtracting the segment -/
def Uset (p : ℕ) : Set (ℂ × loops) := {x | x.1 ∈ Xp p ∧
  ∀ i ∈ Finset.Ico 1 p, ∀ t, (x.2 : C(unitInterval, ℂ)) t + seg (z x.1 p) t ≠ z x.1 i}

lemma isOpen_Uset (p : ℕ) : IsOpen (Uset p) :=
  by
  have h1 : IsOpen {x : ℂ × loops | x.1 ∈ Xp p} := (isOpen_Xp p).preimage continuous_fst
  have h2 :
    ∀ i,
      IsOpen
        {x : ℂ × loops | ∀ t, (x.2 : C(unitInterval, ℂ)) t + seg (z x.1 p) t ≠ z x.1 i} :=
    by
    intro i
    have hcl :
      IsClosed
        {y : (ℂ × loops) × unitInterval |
          (y.1.2 : C(unitInterval, ℂ)) y.2 + ((y.2 : ℝ) : ℂ) * z y.1.1 p = z y.1.1 i} :=
      by
      refine isClosed_eq ?_ ?_
      · have :
          Continuous fun y : (ℂ × loops) × unitInterval =>
            (y.1.2 : C(unitInterval, ℂ)) y.2 :=
          by fun_prop
        exact
          this.add
            ((Complex.continuous_ofReal.comp
                  (continuous_subtypeVal.comp continuous_snd)).mul
              ((continuous_z p).comp (continuous_fst.comp continuous_fst)))
      · exact (continuous_z i).comp (continuous_fst.comp continuous_fst)
    have := (isClosedMap_fst_of_compactSpace _ hcl).isOpen_compl
    convert this using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, exists_and_right,
      exists_eq_right, not_exists]
    rfl
  have h3 :
    Uset p =
      {x : ℂ × loops | x.1 ∈ Xp p} ∩
        ⋂ i ∈ Finset.Ico 1 p,
          {x : ℂ × loops | ∀ t, (x.2 : C(unitInterval, ℂ)) t + seg (z x.1 p) t ≠ z x.1 i} :=
    by
    ext x
    simp only [Uset, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h3]
  exact h1.inter (isOpen_biInter_finset fun i _ => h2 i)

/-- `PathSpace p` is homeomorphic to an open subset of a normed space. -/
noncomputable def pathHomeo (p : ℕ) : Uset p ≃ₜ PathSpace p
    where
  toFun
    x :=
    ⟨(x.val.1, (x.val.2 : C(unitInterval, ℂ)) + seg (z x.val.1 p)), x.property.1,
      by
      have := x.val.2.property.1
      simp [seg, this], by
      have := x.val.2.property.2
      simp [seg, this], fun t i h1 h2 => x.property.2 i (Finset.mem_Ico.2 ⟨h1, h2⟩) t⟩
  invFun
    q :=
    ⟨(q.val.1,
        ⟨q.val.2 - seg (z q.val.1 p), by
          have h1 := q.property.2.1
          have h2 := q.property.2.2.1
          constructor
          · simp [seg, h1]
          · simp [seg, h2]⟩),
      q.property.1, fun i hi t =>
      by
      have := q.property.2.2.2 t i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
      simpa using this⟩
  left_inv
    x := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    simp
  right_inv
    q := by
    refine Subtype.ext (Prod.ext rfl ?_)
    simp
  continuous_toFun := by
    have h := continuous_seg
    have hz := continuous_z p
    refine
      Continuous.subtype_mk
        (Continuous.prodMk (by fun_prop) (Continuous.add (by fun_prop) ?_)) _
    exact h.comp (hz.comp (continuous_fst.comp continuous_subtypeVal))
  continuous_invFun := by
    have h := continuous_seg
    have hz := continuous_z p
    refine
      Continuous.subtype_mk
        (Continuous.prodMk (by fun_prop)
          (Continuous.subtype_mk (Continuous.sub (by fun_prop) ?_) _))
        _
    exact h.comp (hz.comp (continuous_fst.comp continuous_subtypeVal))

instance locPathConnected (p : ℕ) : LocallyPathConnectedSpace (PathSpace p) := by
  have : LocallyPathConnectedSpace (Uset p) := (isOpen_Uset p).locallyPathConnectedSpace
  exact (pathHomeo p).locallyPathConnectedSpace

/-- "A path in `𝒞_p` is represented by a path `c_s` in `X_p` and paths `γ_s`, continuous in `s`,
and `γ_s` can
be prescribed, within its class, at both ends": two classes lie in one connected component of
`𝒞_p` if and only
if any representatives are joined by a path of pairs `(c_s, γ_s)`. -/
theorem mem_component_iff {p : ℕ} (q q' : PathSpace p) :
    (⟦q'⟧ : Cp p) ∈ connectedComponent (⟦q⟧ : Cp p) ↔ Joined q q' := by
  have hquot : IsQuotientMap (Quotient.mk (pathSetoid p)) := isQuotientMap_quotient_mk'
  have hfib : ∀ y : Cp p, IsConnected (Quotient.mk (pathSetoid p) ⁻¹' {y}) := by
    intro y
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    have : Quotient.mk (pathSetoid p) ⁻¹' {⟦q⟧} = pathComponentIn (fiber q) q := by
      ext e
      constructor
      · intro h
        exact Setoid.symm (Quotient.exact h) |> fun h => h
      · intro h
        exact Quotient.sound (Setoid.symm (show q ≈ e from h))
    rw [this]
    exact (isPathConnected_pathComponentIn (show q ∈ fiber q from rfl)).isConnected
  have := hquot.isCoinducing.preimage_connectedComponent hfib q
  have h2 := @pathComponent_eq_connectedComponent (PathSpace p) _ (locPathConnected p) q
  rw [← mem_preimage, this, ← h2]
  rfl

/-- **Lemma 7.1.** The component of `𝒞_p` that contains the constant class at a center `a`
contains no
constant class at any other parameter. (`z_p(a) = 0` and `a ∈ X_p` say that `a` is a center of
exact period
`p`, see `center_mem_Xp`; a constant class exists at `a'` only if `z_p(a') = 0`.) -/
theorem lemma_7_1 {p : ℕ} (hp : 3 ≤ p) {a a' : ℂ} (ha : a ∈ Xp p) (h0 : z a p = 0)
    (ha' : a' ∈ Xp p) (h0' : z a' p = 0)
    (h : constClass ha' h0' ∈ connectedComponent (constClass ha h0)) : a' = a := by
  obtain ⟨g⟩ := (mem_component_iff _ _).1 h
  have := lemma_7_1_path hp (c := fun s => (g s).val.1) (by fun_prop) (fun s => (g s).property.1)
    (Γ := fun x => (g x.1).val.2 x.2) (by fun_prop) (fun s => (g s).property.2.1) (fun s =>
        (g s).property.2.2.1)
    (fun x i h1 hi => (g x.1).property.2.2.2 x.2 i h1 hi) (fun t => by simp only [g.source]; rfl)
    (fun t => by simp only [g.target]; rfl)
  simp only [g.source, g.target] at this
  exact this.symm

end MLC.Thurston
