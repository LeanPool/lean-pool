/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import LeanPool.MandelbrotLocalConnectivity.GaussB

/-! # The hyperbolic area of the plane without `n ≥ 2` points is `2π(n - 1)`

`∫ φ λ² = - ∫ (φ_x + i φ_y) V` for smooth `φ` with compact support in `ℂ \ E`. We take `φ = 1`
outside small disks about the points of `E` and inside a large disk, with radial transitions; by
the behaviour of `V` at the punctures and at `∞`,
each small circle gives `2π` in the limit and the large circle `-2π`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Gauss
open MLC.Cusp

/-! ## The radial cutoff -/

/-- `0` for `x ≤ a`, `1` for `x ≥ 2a` -/
noncomputable def psi (a x : ℝ) : ℝ := Real.smoothTransition (x / a - 1)

variable {a : ℝ}

lemma psi_cd (a : ℝ) : ContDiff ℝ 2 (psi a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const a).sub contDiff_const)
lemma psi_zero (ha : 0 < a) {x : ℝ} (h : x ≤ a) : psi a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one ha]; exact h)
lemma psi_one (ha : 0 < a) {x : ℝ} (h : 2 * a ≤ x) : psi a x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith)
lemma psi_mem (a x : ℝ) : 0 ≤ psi a x ∧ psi a x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma psi_hd (a x : ℝ) : HasDerivAt (psi a) (deriv (psi a) x) x :=
  ((psi_cd a).differentiable two_ne_zero x).hasDerivAt
lemma psi_mono (ha : 0 < a) : Monotone (psi a) := fun x y h =>
  Real.smoothTransition.monotone (by gcongr)
lemma dpsi_nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ deriv (psi a) x := (psi_mono ha).deriv_nonneg

lemma dpsi_low (ha : 0 < a) {x : ℝ} (h : x < a) : deriv (psi a) x = 0 :=
  by
  have : psi a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with y hy using psi_zero ha (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

lemma dpsi_high (ha : 0 < a) {x : ℝ} (h : 2 * a < x) : deriv (psi a) x = 0 :=
  by
  have : psi a =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with y hy using psi_one ha (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

/-- the kernel `ψ'(r)/r` -/
noncomputable def ker (a : ℝ) (z : ℂ) : ℝ := deriv (psi a) ‖z‖ / ‖z‖

lemma ker_nonneg (ha : 0 < a) (z : ℂ) : 0 ≤ ker a z := div_nonneg (dpsi_nonneg ha _) (norm_nonneg _)

lemma ker_int (ha : 0 < a) : Integrable (ker a) ∧ ∫ z, ker a z = 2 * π :=
  by
  have hlim : Tendsto (psi a) atTop (𝓝 1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (2 * a)] with x hx using (psi_one ha hx).symm)
  have h1 :=
    integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ => psi_hd a x)
      (fun x _ => dpsi_nonneg ha x) hlim
  have h2 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => psi_hd a x)
      (fun x _ => dpsi_nonneg ha x) hlim
  rw [psi_zero ha ha.le, sub_zero] at h2
  have e :
    ∀ y ∈ Ioi (0 : ℝ),
      y ^ (Module.finrank ℝ ℂ - 1) • (deriv (psi a) y / y) = deriv (psi a) y :=
    fun y hy => by
    have : y ≠ 0 := (show 0 < y from hy).ne'
    simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.add_one_sub_one, pow_one];
    field_simp
  constructor
  · exact
      (integrable_fun_norm_addHaar volume (f := fun y : ℝ => deriv (psi a) y / y)).2
        (h1.congr_fun (fun y hy => (e y hy).symm) measurableSet_Ioi)
  · have :=
      integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => deriv (psi a) y / y)
    rw [setIntegral_congr_fun measurableSet_Ioi e, h2] at this
    refine this.trans ?_
    rw [Measure.real, Complex.volume_ball, Complex.finrank_real_complex]
    simp

/-- the cutoff at `e` -/
noncomputable def S (a : ℝ) (e z : ℂ) : ℝ := psi a ‖z - e‖

variable {e z : ℂ}

lemma S_cd (ha : 0 < a) (e : ℂ) : ContDiff ℝ 2 (S a e) :=
  contDiff_iff_contDiffAt.2 fun z => by
    by_cases h : z = e
    · have : S a e =ᶠ[𝓝 z] fun _ => 0 :=
        by
        filter_upwards [ball_mem_nhds z ha] with y hy
        rw [h, mem_ball_iff_norm] at hy; exact psi_zero ha hy.le
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact
        (psi_cd a).contDiffAt.comp z
          (((contDiffAt_id.sub contDiffAt_const)).norm ℝ (sub_ne_zero.2 h))

/-- `S_x + i S_y` -/
lemma W_S (ha : 0 < a) (e z : ℂ) : conj (W (S a e) z) = ker a (z - e) * (z - e) :=
  by
  by_cases h : z = e
  · have h1 : S a e =ᶠ[𝓝 z] fun _ => 0 :=
      by
      filter_upwards [ball_mem_nhds z ha] with y hy
      rw [h, mem_ball_iff_norm] at hy; exact psi_zero ha hy.le
    rw [W_congr h1, W_const, h, sub_self, mul_zero, map_zero]
  · have h0 : z - e ≠ 0 := sub_ne_zero.2 h
    have hd : HasDerivAt (fun x => x - e) 1 z := (hasDerivAt_id' z).sub_const e
    have h1 : S a e =ᶠ[𝓝 z] fun x => psi a (Real.exp (Real.log ‖x - e‖)) :=
      by
      filter_upwards [hd.continuousAt.eventually_ne h0] with x hx
      rw [Real.exp_log (norm_pos_iff.2 hx)]; rfl
    have h2 :
      HasDerivAt (fun s => psi a (Real.exp s)) (deriv (psi a) ‖z - e‖ * ‖z - e‖)
        (Real.log ‖z - e‖) :=
      by
      have h3 :=
        (psi_hd a (Real.exp (Real.log ‖z - e‖))).comp _
          (Real.hasDerivAt_exp (Real.log ‖z - e‖))
      rwa [Real.exp_log (norm_pos_iff.2 h0)] at h3
    rw [W_congr h1,
      W_real (u := fun x => Real.log ‖x - e‖) (k := fun s => psi a (Real.exp s))
        (diff_log_norm hd h0) h2,
      W_log_norm hd h0, ker]
    have h4 : (z - e) * conj (z - e) = (‖z - e‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h5 : conj (z - e) ≠ 0 := (map_ne_zero _).2 h0
    have h6 : (‖z - e‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    rw [map_mul, Complex.conj_ofReal, map_div₀, map_one]
    push_cast
    field_simp
    linear_combination -((deriv (psi a) ‖z - e‖ : ℝ) : ℂ) * h4

/-! ## Integration by parts -/

lemma cont_W {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (W u) := by
  have := hu.continuous_fderiv one_ne_zero
  unfold W; fun_prop

lemma cont_mul {X : Set ℂ} (hX : IsOpen X) {A B : ℂ → ℂ} (hA : Continuous A)
    (hB : ContinuousOn B X) (hs : tsupport A ⊆ X) : Continuous fun z => A z * B z :=
  by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport A
  · exact hA.continuousAt.mul (hB.continuousAt (hX.mem_nhds (hs hz)))
  · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

lemma int_mul {X : Set ℂ} (hX : IsOpen X) {A B : ℂ → ℂ} (hA : Continuous A)
    (hB : ContinuousOn B X) (hc : HasCompactSupport A) (hs : tsupport A ⊆ X) :
    Integrable fun z => A z * B z :=
  (cont_mul hX hA hB hs).integrable_of_hasCompactSupport hc.mul_right

/-- **Stokes** for a cutoff -/
lemma by_parts {X : Set ℂ} (hX : IsOpen X) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ X) {F : ℂ → ℂ}
    (hF : ∀ z ∈ X, ContDiffAt ℝ 1 F z) :
    ∫ z, (φ z : ℂ) * (fderiv ℝ F z 1 + I * fderiv ℝ F z I) = -∫ z, conj (W φ z) * F z :=
  by
  set f : ℂ → ℂ := fun z => φ z
  have hf : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp hφ
  have hfs : tsupport f = tsupport φ :=
    by
    have : Function.support f = Function.support φ := by ext z; simp [f]
    rw [tsupport, tsupport, this]
  have hfc : HasCompactSupport f := by rw [HasCompactSupport, hfs]; exact hc
  have hfd : ∀ z w, fderiv ℝ f z w = (fderiv ℝ φ z w : ℂ) := fun z w =>
    by
    have :=
      (Complex.ofRealCLM.hasFDerivAt.comp z
          (hφ.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [show f = Complex.ofRealCLM ∘ φ from rfl, this]; rfl
  have hFc : ContinuousOn F X := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hFd : ∀ w, ContinuousOn (fun z => fderiv ℝ F z w) X := fun w z hz =>
    (((hF z hz).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
  have hdc : ∀ w, Continuous fun z => fderiv ℝ f z w := fun w =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : ∀ w, tsupport (fun z => fderiv ℝ f z w) ⊆ tsupport f := fun w =>
    tsupport_fderiv_apply_subset ℝ w
  have hdk : ∀ w, HasCompactSupport fun z => fderiv ℝ f z w := fun w => hfc.fderiv_apply ℝ w
  have i1 : ∀ w, Integrable fun z => fderiv ℝ f z w * F z := fun w =>
    int_mul hX (hdc w) hFc (hdk w) ((hds w).trans (hfs ▸ hs))
  have i2 : ∀ w, Integrable fun z => f z * fderiv ℝ F z w := fun w =>
    int_mul hX hf.continuous (hFd w) hfc (hfs ▸ hs)
  have key : ∀ w, ∫ z, f z * fderiv ℝ F z w = -∫ z, fderiv ℝ f z w * F z := fun w =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 w) (i2 w)
      (int_mul hX hf.continuous hFc hfc (hfs ▸ hs))
      (fun z _ => hf.differentiable one_ne_zero z) fun z hz =>
      (hF z (hs (hfs ▸ hz))).differentiableAt one_ne_zero
  have e1 :
    ∀ z,
      (φ z : ℂ) * (fderiv ℝ F z 1 + I * fderiv ℝ F z I) =
        f z * fderiv ℝ F z 1 + I * (f z * fderiv ℝ F z I) :=
    fun z => by simp only [f]; ring
  have e2 : ∀ z, conj (W φ z) * F z = fderiv ℝ f z 1 * F z + I * (fderiv ℝ f z I * F z) :=
    fun z => by
    rw [W, hfd, hfd, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I];
    ring
  simp_rw [e1, e2]
  rw [integral_add (i2 1) ((i2 I).const_mul I), integral_add (i1 1) ((i1 I).const_mul I),
    integral_const_mul, integral_const_mul, key, key];
  ring

/-! ## The contribution of a circle -/

lemma circle_est (ha : 0 < a) {F : ℂ → ℂ} {ε : ℝ}
    (hi : Integrable fun z => conj (W (S a e) z) * F z)
    (h : ∀ z, a ≤ ‖z - e‖ → ‖z - e‖ ≤ 2 * a → ‖(z - e) * F z + 1‖ ≤ ε) :
    ‖(∫ z, conj (W (S a e) z) * F z) + 2 * π‖ ≤ 2 * π * ε :=
  by
  obtain ⟨k1, k2⟩ := ker_int ha
  have k1' : Integrable fun z => ker a (z - e) := k1.comp_sub_right e
  have k2' : ∫ z, ker a (z - e) = 2 * π := by rw [integral_sub_right_eq_self (ker a) e, k2]
  have h1 :
    (∫ z, conj (W (S a e) z) * F z) + 2 * π =
      ∫ z, (conj (W (S a e) z) * F z + (ker a (z - e) : ℂ)) :=
    by
    rw [integral_add (f := fun z => conj (W (S a e) z) * F z) (g := fun z =>
        (ker a (z - e) : ℂ)) hi k1'.ofReal,
      integral_complex_ofReal, k2'];
    push_cast; rfl
  rw [h1]
  refine
    (norm_integral_le_of_norm_le (k1'.mul_const ε) (Eventually.of_forall fun z => ?_)).trans
      (le_of_eq (by rw [integral_mul_const, k2']))
  rw [W_S ha,
    show
      (ker a (z - e) : ℂ) * (z - e) * F z + ker a (z - e) =
        ker a (z - e) * ((z - e) * F z + 1)
      by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg ha _)]
  by_cases h2 : ‖z - e‖ < a
  · rw [ker, dpsi_low ha h2]; simp
  by_cases h3 : 2 * a < ‖z - e‖
  · rw [ker, dpsi_high ha h3]; simp
  push Not at h2 h3
  exact mul_le_mul_of_nonneg_left (h z h2 h3) (ker_nonneg ha _)

lemma tsupport_WS (ha : 0 < a) (e : ℂ) :
    tsupport (fun z => conj (W (S a e) z)) ⊆ {z | a ≤ ‖z - e‖ ∧ ‖z - e‖ ≤ 2 * a} :=
  by
  have hc : Continuous fun z : ℂ => ‖z - e‖ := by fun_prop
  refine
    closure_minimal (fun z hz => ?_)
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
  rw [Function.mem_support, W_S ha] at hz
  constructor
  · by_contra! h; exact hz (by rw [ker, dpsi_low ha h]; simp)
  · by_contra! h; exact hz (by rw [ker, dpsi_high ha h]; simp)

end MLC.Gauss
