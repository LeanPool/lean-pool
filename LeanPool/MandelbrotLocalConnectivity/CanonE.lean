/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.CanonA
public import LeanPool.MandelbrotLocalConnectivity.CanonC

/-!
# Canonical weighted arc diagrams, part E: hyperbolic area in the annular covers

The area transfer of `notes-canonical-diagram.md`, Section 5, and the exact area of the cell
region over an ideal interval.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf MLC.CoverFacts

variable {Y : Set ℂ} {F : Filter ℂ} {P : ℂ → ℂ} {h : ℝ}

lemma AF.univ (A : AF Y F P h) : Cusp.Univ Y fun u => P (ds h u) :=
  by
  have hh := A.h_pos
  have hm : MapsTo (ds h) (ball 0 1) (S h) := fun u hu => ds_mem hh hu
  have hd : ∀ u ∈ ball (0 : ℂ) 1, deriv (ds h) u ≠ 0 := fun u hu h0 =>
    by
    have h1 :
      HasDerivAt (fun v => cs h (ds h v)) (deriv (cs h) (ds h u) * deriv (ds h) u) u :=
      ((cs_diff hh).differentiableAt ((isOpen_S h).mem_nhds (hm hu))).hasDerivAt.comp u
        ((ds_diff h).differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have h2 : HasDerivAt (fun v => cs h (ds h v)) 1 u :=
      (hasDerivAt_id' u).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hu] with v hv using cs_ds hh hv)
    have := h1.unique h2
    rw [h0, mul_zero] at this; exact zero_ne_one this
  refine
    ⟨A.diff.comp (ds_diff h) hm, fun u hu => A.maps (hm hu), fun u hu => ?_,
      fun f hf hfm a ha b hb he => ?_⟩
  · have :=
      (((A.diff.differentiableAt ((isOpen_S h).mem_nhds (hm hu))).hasDerivAt.comp u
          ((ds_diff h).differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)).deriv
    rw [show (P ∘ ds h) = fun u => P (ds h u) from rfl] at this
    rw [this]; exact mul_ne_zero (A.deriv_ne _ (hm hu)) (hd u hu)
  · obtain ⟨G, g1, g2, g3, g4⟩ :=
      A.lift _ isOpen_ball (convex_ball 0 1) f hf hfm a ha (ds h b) (hm hb) he
    exact
      ⟨fun u => cs h (G u), (cs_diff hh).comp g1 g2, fun u hu => cs_mem hh (g2 hu),
        fun u hu => by rw [ds_cs hh (g2 hu), g3 u hu], by beta_reduce; rw [g4, cs_ds hh hb]⟩

lemma ds_metric (hh : 0 < h) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    2 / (1 - ‖u‖ ^ 2) = π / h / Real.sin (th h (ds h u)) * ‖deriv (ds h) u‖ :=
  by
  have hp := Real.pi_pos
  have hu' := mem_ball_zero_iff.1 hu
  have h1 := sub_I_ne hu'
  have h2 := wd_im hu'
  have h3 : wd u ∈ slitPlane := Or.inr h2.ne'
  have h4 : wd u ≠ 0 := slitPlane_ne_zero h3
  have h5 : HasDerivAt wd (-2 / (u - I) ^ 2) u :=
    by
    have :=
      (((hasDerivAt_id' u).const_mul I).const_sub 1).fun_div
        ((hasDerivAt_id' u).sub_const I) h1
    refine this.congr_deriv ?_
    congr 1; linear_combination I_sq
  have h6 : HasDerivAt (ds h) (h / π * (-2 / (u - I) ^ 2 / wd u)) u :=
    (h5.clog h3).const_mul _
  have h7 : th h (ds h u) = arg (wd u) := by rw [th, ds_im]; field_simp
  have h8 : Real.sin (arg (wd u)) = (wd u).im / ‖wd u‖ := Complex.sin_arg _
  have h9 : (wd u).im = (1 - ‖u‖ ^ 2) / ‖u - I‖ ^ 2 := by
    rw [wd_eq, ← normSq_eq_norm_sq (u - I)]; simp [-ofReal_div, -ofReal_sub, -ofReal_pow]
  have h10 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h11 := norm_pos_iff.2 h1
  have h12 := norm_pos_iff.2 h4
  rw [h6.deriv, h7, h8, h9, norm_mul, norm_div, norm_div, norm_div, norm_pow]
  simp only [norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hh.le,
    Real.norm_of_nonneg hp.le]
  field_simp

/-- **area transfer**: the hyperbolic density in the annular cover -/
theorem AF.lam (A : AF Y F P h) (hY : IsOpen Y) {z : ℂ} (hz : z ∈ S h) :
    Cusp.lam Y (P z) * ‖deriv P z‖ = π / h / Real.sin (th h z) :=
  by
  have hh := A.h_pos
  have hu := cs_mem hh hz
  have h1 := A.univ.lam_mul hY hu
  have h2 :=
    (((A.diff.differentiableAt ((isOpen_S h).mem_nhds (ds_mem hh hu))).hasDerivAt.comp _
        ((ds_diff h).differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)).deriv
  rw [show (P ∘ ds h) = fun u => P (ds h u) from rfl] at h2
  rw [ds_metric hh hu, h2, norm_mul, ← mul_assoc] at h1
  rw [ds_cs hh hz] at h1
  refine mul_right_cancel₀ (norm_ne_zero_iff.2 fun h0 => ?_) h1
  have h3 := ds_metric hh hu
  rw [h0, norm_zero, mul_zero] at h3
  have := mem_ball_zero_iff.1 hu
  have : 0 < 1 - ‖cs h z‖ ^ 2 := by nlinarith [norm_nonneg (cs h z)]
  have : 0 < 2 / (1 - ‖cs h z‖ ^ 2) := by positivity
  linarith

/-- the hyperbolic area density of the strip -/
noncomputable def dens (h : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((π / h / Real.sin (th h z)) ^ 2)

lemma dens_meas (h : ℝ) : Measurable (dens h) := by
  have : Measurable (th h) := by unfold th; fun_prop
  exact ((measurable_const.div (Real.measurable_sin.comp this)).pow_const 2).ennreal_ofReal

lemma AF.meas_image (A : AF Y F P h) {R : Set ℂ} (hR : MeasurableSet R) (hRS : R ⊆ S h)
    (hi : InjOn P R) : MeasurableSet (P '' R) :=
  hR.image_of_continuousOn_injOn (A.diff.continuousOn.mono hRS) hi

theorem AF.push_area (A : AF Y F P h) (hY : IsOpen Y) {R : Set ℂ} (hR : MeasurableSet R)
    (hRS : R ⊆ S h) (hi : InjOn P R) :
    ∫⁻ w in P '' R, ENNReal.ofReal (Cusp.lam Y w ^ 2) = ∫⁻ z in R, dens h z :=
  by
  have hd :
    ∀ z ∈ R,
      HasFDerivWithinAt P
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv P z)).restrictScalars ℝ) R z :=
    fun z hz =>
    ((A.diff.differentiableAt
            ((isOpen_S h).mem_nhds (hRS hz))).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hR hd hi]
  refine setLIntegral_congr_fun hR fun z hz => ?_
  rw [det_smulRight, dens, ← A.lam hY (hRS hz), ← ENNReal.ofReal_mul (by positivity)];
  congr 1; ring

/-! ## Integrals -/

lemma ftc_lint {a b : ℝ} (hab : a ≤ b) {G g : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hc : ContinuousOn g (Icc a b))
    (h0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (g x) = ENNReal.ofReal (G b - G a) :=
  by
  have hi : IntervalIntegrable g volume a b :=
    (by rwa [uIcc_of_le hab] : ContinuousOn g (uIcc a b)).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab]) hi,
    intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hi),
    restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using h0 x ⟨hx.1.le, hx.2⟩

/-- the part of a vertical line between the core and the height `arcsin f` -/
lemma inner_int (hh : 0 < h) {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) (x : ℝ) :
    ∫⁻ y in Ioo (h / 2) (h / π * (π / 2 + Real.arcsin f)), dens h (x + y * I) =
      ENNReal.ofReal (π / h * (f / √(1 - f ^ 2))) :=
  by
  have hp := Real.pi_pos
  have k0 := Real.arcsin_nonneg.2 h0
  have k1 := Real.arcsin_lt_pi_div_two.2 h1
  have eθ : ∀ y : ℝ, th h (x + y * I) = π * y / h := fun y => by simp [th]
  have hle : h / 2 ≤ h / π * (π / 2 + Real.arcsin f) :=
    by
    have : h / π * (π / 2 + Real.arcsin f) = h / 2 + h / π * Real.arcsin f := by field_simp
    rw [this]; have : 0 ≤ h / π * Real.arcsin f := by positivity
    linarith
  have hs : ∀ y ∈ Icc (h / 2) (h / π * (π / 2 + Real.arcsin f)), 0 < Real.sin (π * y / h) :=
    fun y hy => by
    refine Real.sin_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < y := by linarith [hy.1]
      positivity
    · have h3 : π * y / h ≤ π / 2 + Real.arcsin f :=
        by
        rw [div_le_iff₀ hh]
        have := mul_le_mul_of_nonneg_left hy.2 hp.le
        have e : π * (h / π * (π / 2 + Real.arcsin f)) = (π / 2 + Real.arcsin f) * h := by
          field_simp
        linarith
      linarith
  have key :=
    ftc_lint hle (G := fun y => -(Real.cos (π * y / h) / Real.sin (π * y / h)) * (π / h))
      (g := fun y => (π / h / Real.sin (π * y / h)) ^ 2)
      (fun y hy => by
        have h3 := (hs y hy).ne'
        have e : HasDerivAt (fun y : ℝ => π * y / h) (π / h) y := by
          simpa using ((hasDerivAt_id' y).const_mul π).div_const h
        refine (((e.cos).fun_div e.sin h3).fun_neg.mul_const (π / h)).congr_deriv ?_
        have := Real.sin_sq_add_cos_sq (π * y / h)
        generalize Real.sin (π * y / h) = s at *
        generalize Real.cos (π * y / h) = c at *
        field_simp; linear_combination this)
      (by
        have :
          ∀ y ∈ Icc (h / 2) (h / π * (π / 2 + Real.arcsin f)), Real.sin (π * y / h) ≠ 0 :=
          fun y hy => (hs y hy).ne'
        fun_prop (disch := assumption))
      (fun y _ => by positivity)
  simp only [dens, eθ]
  rw [key]; congr 1
  have e1 : π * (h / π * (π / 2 + Real.arcsin f)) / h = Real.arcsin f + π / 2 := by
    field_simp; ring
  have e2 : π * (h / 2) / h = π / 2 := by field_simp
  rw [e1, e2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_two,
    Real.sin_arcsin (by linarith) h1.le, Real.cos_arcsin]
  ring

/-- the heights below `arcsin f` -/
lemma height (hh : 0 < h) {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) {x y : ℝ}
    (hy : y ∈ Ioo (h / 2) (h / π * (π / 2 + Real.arcsin f))) :
    (x + y * I : ℂ) ∈ S h ∧ π / 2 < th h (x + y * I) ∧ -Real.cos (th h (x + y * I)) < f :=
  by
  have hp := Real.pi_pos
  have k0 := Real.arcsin_nonneg.2 h0
  have k1 := Real.arcsin_lt_pi_div_two.2 h1
  have eθ : th h (x + y * I) = π * y / h := by simp [th]
  have h3 : π * y / h < π / 2 + Real.arcsin f :=
    by
    rw [div_lt_iff₀ hh]
    have := mul_lt_mul_of_pos_left hy.2 hp
    have e : π * (h / π * (π / 2 + Real.arcsin f)) = (π / 2 + Real.arcsin f) * h := by
      field_simp
    linarith
  have h4 : π / 2 < π * y / h := by rw [lt_div_iff₀ hh]; nlinarith [hy.1]
  rw [eθ]
  refine ⟨⟨by simpa using (by linarith [hy.1] : 0 < y), ?_⟩, h4, ?_⟩
  · have : π * y / h < π := by linarith
    rw [div_lt_iff₀ hh] at this
    simpa using lt_of_mul_lt_mul_left this hp.le
  · have h5 : -Real.cos (π * y / h) = Real.sin (π * y / h - π / 2) := by
      rw [Real.sin_sub_pi_div_two]
    rw [h5, ← Real.sin_arcsin (by linarith) h1.le]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) k1.le (by linarith)

/-- lower bound for the area of a region given by heights -/
lemma region_area {R : Set ℂ} (hR : MeasurableSet R) (hh : 0 < h) {A : Set ℝ}
    (hA : MeasurableSet A) {f : ℝ → ℝ} (h0 : ∀ x ∈ A, 0 ≤ f x) (h1 : ∀ x ∈ A, f x < 1)
    (hs :
      ∀ x ∈ A,
        ∀ z : ℂ, z.re = x → z ∈ S h → π / 2 < th h z → -Real.cos (th h z) < f x → z ∈ R) :
    ∫⁻ x in A, ENNReal.ofReal (π / h * (f x / √(1 - f x ^ 2))) ≤ ∫⁻ z in R, dens h z :=
  by
  rw [← lintegral_indicator hR, lint_prod ((dens_meas h).indicator hR)]
  refine le_trans (setLIntegral_mono' hA fun x hx => ?_) (setLIntegral_le_lintegral A _)
  rw [← inner_int hh (h0 x hx) (h1 x hx) x, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ Ioo (h / 2) (h / π * (π / 2 + Real.arcsin (f x)))
  · obtain ⟨k1, k2, k3⟩ := height hh (h0 x hx) (h1 x hx) (x := x) hy
    rw [indicator_of_mem hy, indicator_of_mem (hs x hx _ (by simp) k1 k2 k3)]
  · rw [indicator_of_notMem hy]; exact zero_le

/-! ## The region over an ideal interval -/

/-- the height function over `J` -/
noncomputable def gf (h a b c d x : ℝ) : ℝ :=
  (-(a * c) * Real.exp (π * x / h) + -(b * d) * Real.exp (-(π * x / h))) /
    (2 * -(a * d + b * c))

/-- the part of the cell over `J` -/
def Rg (h h' : ℝ) (T : ℂ → ℂ) (a b c d : ℝ) : Set ℂ :=
  {z | z ∈ S h ∧ z.re ∈ Jv h h' T ∧ π / 2 < th h z ∧ -Real.cos (th h z) < gf h a b c d z.re}

namespace Cf
variable {h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d)
include C

lemma gf_pos (x : ℝ) : 0 < gf h a b c d x :=
  by
  have h1 := C.α_pos; have h2 := C.γ_pos; have h3 := C.β_lt
  refine
    div_pos
      (add_pos (mul_pos (by linarith) (Real.exp_pos _))
        (mul_pos (by linarith) (Real.exp_pos _)))
      (by linarith)

/-- on the closed interval the height is at most `1/2` -/
lemma gf_le {x : ℝ}
    (hx :
      0 ≤
        a * c * Real.exp (π * x / h) - (a * d + b * c) + b * d * Real.exp (-(π * x / h))) :
    gf h a b c d x ≤ 1 / 2 := by
  have h3 := C.β_lt
  rw [gf, div_le_iff₀ (by linarith)]; linarith

lemma Rg_meas (hm : MapsTo T (S h) (S h')) : MeasurableSet (Rg h h' T a b c d) :=
  by
  have h1 : Continuous (th h) := by unfold th; fun_prop
  have h2 : Continuous fun z : ℂ => gf h a b c d z.re := by unfold gf; fun_prop
  have h3 : IsOpen (Jv h h' T) := by rw [C.Jv_eq hm]; exact isOpen_Ioo
  exact
    ((isOpen_S h).inter
        ((h3.preimage continuous_re).inter
          ((isOpen_lt continuous_const h1).inter
            (isOpen_lt (Real.continuous_cos.comp h1).neg h2)))).measurableSet

/--
**The hyperbolic area of the region over `J`** is at least `2 arcsin (1 / √(3 β² + 1))`; this is
`π / 3` for `β = 1`.
-/
theorem Rg_area (hm : MapsTo T (S h) (S h')) :
    ENNReal.ofReal (2 * Real.arcsin (1 / √(3 * (a * d + b * c) ^ 2 + 1))) ≤
      ∫⁻ z in Rg h h' T a b c d, dens h z :=
  by
  have hh := C.hh
  have hp := Real.pi_pos
  have hdisc := C.disc
  set lo := h / π * Real.log ((-(a * d + b * c) - 1) / (-2 * (a * c))) with hlo
  set hi := h / π * Real.log ((-(a * d + b * c) + 1) / (-2 * (a * c))) with hhi
  have hJ : Jv h h' T = Ioo lo hi := C.Jv_eq hm
  have h1 := C.α_pos; have h2 := C.γ_pos; have h3 := C.β_lt
  have p1 : 0 < (-(a * d + b * c) - 1) / (-2 * (a * c)) :=
    div_pos (by linarith) (by linarith)
  have p2 : 0 < (-(a * d + b * c) + 1) / (-2 * (a * c)) :=
    div_pos (by linarith) (by linarith)
  have hlh : lo ≤ hi := by
    refine
      mul_le_mul_of_nonneg_left
        (Real.log_le_log p1 (div_le_div_of_nonneg_right (by linarith) (by linarith)))
        (by positivity)
  have elo : Real.exp (π * lo / h) = (-(a * d + b * c) - 1) / (-2 * (a * c)) := by
    rw [show π * lo / h = Real.log ((-(a * d + b * c) - 1) / (-2 * (a * c))) by
        rw [hlo]
        field_simp,
      Real.exp_log p1]
  have ehi : Real.exp (π * hi / h) = (-(a * d + b * c) + 1) / (-2 * (a * c)) := by
    rw [show π * hi / h = Real.log ((-(a * d + b * c) + 1) / (-2 * (a * c))) by
        rw [hhi]
        field_simp,
      Real.exp_log p2]
  have hcl :
    ∀ x ∈ Icc lo hi,
      0 ≤
        a * c * Real.exp (π * x / h) - (a * d + b * c) + b * d * Real.exp (-(π * x / h)) :=
    fun x hx => by
    have hu := Real.exp_pos (π * x / h)
    rw [Real.exp_neg, C.fac hu, ← elo, ← ehi]
    have k1 : Real.exp (π * lo / h) ≤ Real.exp (π * x / h) := by have := hx.1; gcongr
    have k2 : Real.exp (π * x / h) ≤ Real.exp (π * hi / h) := by have := hx.2; gcongr
    exact
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hu.le
  refine
    le_trans (le_of_eq ?_)
      (region_area (C.Rg_meas hm) hh (A := Ioo lo hi) measurableSet_Ioo (f := gf h a b c d)
        (fun x _ => (C.gf_pos x).le)
        (fun x hx => (C.gf_le (hcl x (Ioo_subset_Icc_self hx))).trans_lt (by norm_num))
        fun x hx z e1 e2 e3 e4 => ⟨e2, by rw [hJ, e1]; exact hx, e3, by rw [e1]; exact e4⟩)
        -- the antiderivative
  set β := -(a * d + b * c) with hβ
  have hβ1 : 1 < β := by linarith
  set Δ := √(3 * (a * d + b * c) ^ 2 + 1) with hΔ
  have hΔ2 : Δ ^ 2 = 3 * β ^ 2 + 1 := by rw [hΔ, Real.sq_sqrt (by positivity), hβ]; ring
  have hΔ0 : 0 < Δ := Real.sqrt_pos.2 (by positivity)
  let q : ℝ → ℝ := fun x =>
    -(a * c) * Real.exp (π * x / h) - -(b * d) * Real.exp (-(π * x / h))
  have hq2 : ∀ x, q x ^ 2 = 4 * β ^ 2 * gf h a b c d x ^ 2 - (β ^ 2 - 1) := fun x =>
    by
    have e1 :
      2 * β * gf h a b c d x =
        -(a * c) * Real.exp (π * x / h) + -(b * d) * Real.exp (-(π * x / h)) :=
      by rw [gf, ← hβ]; field_simp
    have e2 : Real.exp (π * x / h) * Real.exp (-(π * x / h)) = 1 := by
      rw [← Real.exp_add]
      simp
    have e3 : 4 * β ^ 2 * gf h a b c d x ^ 2 = (2 * β * gf h a b c d x) ^ 2 := by ring
    rw [e3, e1]; simp only [q]
    have e4 : β ^ 2 = 1 + 4 * (a * c) * (b * d) := by rw [hβ, neg_sq]; exact hdisc
    linear_combination (-4 * (a * c) * (b * d)) * e2 + e4
  have hf2 : ∀ x ∈ Icc lo hi, gf h a b c d x ^ 2 ≤ 1 / 4 := fun x hx => by
    have := C.gf_le (hcl x hx); have := C.gf_pos x; nlinarith
  have hsq :
    ∀ x ∈ Icc lo hi, √(1 - (q x / Δ) ^ 2) = 2 * β * √(1 - gf h a b c d x ^ 2) / Δ :=
    fun x hx =>
    by
    have e1 : 1 - (q x / Δ) ^ 2 = (2 * β / Δ) ^ 2 * (1 - gf h a b c d x ^ 2) := by
      rw [div_pow, div_pow, hq2, hΔ2]; field_simp; ring
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have key :=
    ftc_lint hlh (G := fun x => Real.arcsin (q x / Δ)) (g := fun x =>
      π / h * (gf h a b c d x / √(1 - gf h a b c d x ^ 2)))
      (fun x hx =>
        by
        have hr : 0 < √(1 - gf h a b c d x ^ 2) := Real.sqrt_pos.2 (by linarith [hf2 x hx])
        have hlt : (q x / Δ) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (by positivity), hq2, hΔ2]; nlinarith [hf2 x hx]
        have e : HasDerivAt (fun x : ℝ => π * x / h) (π / h) x := by
          simpa using ((hasDerivAt_id' x).const_mul π).div_const h
        have hq : HasDerivAt q (π / h * (2 * β * gf h a b c d x)) x :=
          by
          refine
            ((e.exp.const_mul (-(a * c))).sub
                  (e.fun_neg.exp.const_mul (-(b * d)))).congr_deriv
              ?_
          rw [gf, ← hβ]; field_simp; ring
        have hn :=
          abs_lt_of_sq_lt_sq (show (q x / Δ) ^ 2 < 1 ^ 2 by simpa using hlt) zero_le_one
        refine
          ((Real.hasDerivAt_arcsin (by linarith [(abs_lt.1 hn).1])
                    (by linarith [(abs_lt.1 hn).2])).comp
                x (hq.div_const Δ)).congr_deriv
            ?_
        rw [hsq x hx]; field_simp)
      (by
        have : ∀ x ∈ Icc lo hi, √(1 - gf h a b c d x ^ 2) ≠ 0 := fun x hx =>
          (Real.sqrt_pos.2 (by linarith [hf2 x hx])).ne'
        have : Continuous fun x => gf h a b c d x := by unfold gf; fun_prop
        fun_prop (disch := assumption))
      (fun x _ => by have := C.gf_pos x; positivity)
  rw [key]; congr 1
  have hα := h1.ne
  have hD : 4 * (a * c) * (b * d) = β ^ 2 - 1 := by rw [hβ, neg_sq]; linarith
  have q1 : q lo = -1 := by
    simp only [q]; rw [Real.exp_neg, elo]
    have : β - 1 ≠ 0 := by linarith
    generalize a * c = A at *
    generalize b * d = D at *
    field_simp; linear_combination -hD
  have q2 : q hi = 1 := by
    simp only [q]; rw [Real.exp_neg, ehi]
    have : β + 1 ≠ 0 := by linarith
    generalize a * c = A at *
    generalize b * d = D at *
    field_simp; linear_combination -hD
  rw [q1, q2, neg_div, Real.arcsin_neg]; ring

end Cf

end MLC.CanonProof
