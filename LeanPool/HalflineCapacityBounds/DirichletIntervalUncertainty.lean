/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HalflineGroundCertificate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! Source N=1 oscillator/resource lower bounds on the smooth Dirichlet core.
Finite-interval factorization is joined to actual complex C1 functions compactly
supported inside (0,∞), with genuine restricted-Lebesgue integrals.
Passing to H1_0, the physical Fourier form, or arbitrary densities is separate.
-/

@[expose] public section

noncomputable section
namespace CXS6105f.DirichletCore
open Real Set MeasureTheory intervalIntegral

/-- The weight x⁻¹ − kx used in the interval square completion. -/
def weight (k x : ℝ) : ℝ := x⁻¹ - k*x
/-- The weighted derivative residual whose square enters the interval identity. -/
def residual (k : ℝ) (f df : ℝ → ℝ) (x : ℝ) : ℝ := df x - weight k x*f x
/-- The boundary flux given by the weight times the square of the test function. -/
def flux (k : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := weight k x*f x^2
/-- The product-rule expression for the derivative of the boundary flux. -/
def fluxDeriv (k : ℝ) (f df : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-(x^2)⁻¹-k)*f x^2+weight k x*(2*f x*df x)

theorem hasDerivAt_flux {k x : ℝ} {f df : ℝ → ℝ} (hx : x ≠ 0)
    (hf : HasDerivAt f (df x) x) : HasDerivAt (flux k f) (fluxDeriv k f df x) x := by
  have hw : HasDerivAt (weight k) (-(x^2)⁻¹-k) x := by
    convert ((hasDerivAt_id x).inv hx).sub ((hasDerivAt_id x).const_mul k) using 1
    · ext y; rfl
    · simp [div_eq_mul_inv]
  convert hw.mul (hf.pow 2) using 1
  · rfl
  · dsimp [fluxDeriv]; ring

theorem oscillator_factorization {k x : ℝ} (hx : x ≠ 0) (f df : ℝ → ℝ) :
    df x^2 + k^2*(x^2*f x^2) - 3*k*f x^2 =
      residual k f df x^2 + fluxDeriv k f df x := by
  dsimp [residual,fluxDeriv,weight]
  field_simp
  ring

/-- Derived ground-state factorization inequality for every C1 real function
zero at the two endpoints, with no normalization or lower-bound premise. -/
theorem dirichlet_oscillator_lower_bound (a b k : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f df : ℝ → ℝ) (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdf : ContinuousOn df (Icc a b)) (hfa : f a = 0) (hfb : f b = 0) :
    3*k*(∫ x in a..b, f x^2) ≤
      (∫ x in a..b, df x^2) + k^2*(∫ x in a..b, x^2*f x^2) := by
  have hcf : ContinuousOn f (Icc a b) := HasDerivAt.continuousOn hf
  have hx : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => ne_of_gt (ha.trans_le hx.1)
  have hw : ContinuousOn (weight k) (Icc a b) := by
    exact (continuousOn_id.inv₀ hx).sub (continuousOn_const.mul continuousOn_id)
  have hcp : ContinuousOn (fluxDeriv k f df) (Icc a b) := by
    apply ContinuousOn.add
    · exact (((continuousOn_id.pow 2).inv₀ (fun x hmem => pow_ne_zero 2 (hx x hmem))).neg.sub
        continuousOn_const).mul (hcf.pow 2)
    · exact hw.mul ((continuousOn_const.mul hcf).mul hdf)
  have hflux := integral_eq_sub_of_hasDerivAt_of_le hab (hw.mul (hcf.pow 2))
    (fun x hx' => hasDerivAt_flux (hx x ⟨hx'.1.le,hx'.2.le⟩) (hf x ⟨hx'.1.le,hx'.2.le⟩))
    (hcp.intervalIntegrable_of_Icc hab)
  have hz : (∫ x in a..b, fluxDeriv k f df x) = 0 := by
    simpa [flux,hfa,hfb] using hflux
  have hid : (∫ x in a..b, df x^2 + k^2*(x^2*f x^2) - 3*k*f x^2) =
      ∫ x in a..b, residual k f df x^2 + fluxDeriv k f df x :=
    integral_congr (fun x hx' => oscillator_factorization
      (hx x (by simpa only [uIcc_of_le hab] using hx')) f df (k := k))
  have hiq : IntervalIntegrable (fun x => df x^2) volume a b :=
    (hdf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hie : IntervalIntegrable (fun x => x^2*f x^2) volume a b :=
    ((continuousOn_id.pow 2).mul (hcf.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have hin : IntervalIntegrable (fun x => f x^2) volume a b :=
    (hcf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hir : ContinuousOn (fun x => residual k f df x^2) (Icc a b) :=
    (hdf.sub (hw.mul hcf)).pow 2
  have hip := hcp.intervalIntegrable_of_Icc (μ := volume) hab
  rw [integral_sub (hiq.add (hie.const_mul (k^2))) (hin.const_mul (3*k)),
    integral_add hiq (hie.const_mul (k^2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_add (hir.intervalIntegrable_of_Icc hab) hip, hz,
    add_zero] at hid
  have hnonneg : 0 ≤ ∫ x in a..b, residual k f df x^2 :=
    integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
  linarith

/-- Actual normalized smooth real Dirichlet states on an interval strictly
inside the positive half-line obey the source N=1 product lower bound.
Energy positivity is derived from normalization, not supplied. -/
theorem normalized_dirichlet_resource_product (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f df : ℝ → ℝ) (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdf : ContinuousOn df (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hnorm : (∫ x in a..b, f x ^ 2) = 1) :
    (9 : ℝ)/4 ≤ (∫ x in a..b, x^2*f x^2)*(∫ x in a..b, df x^2) := by
  have hcf : ContinuousOn f (Icc a b) := HasDerivAt.continuousOn hf
  have hin : IntervalIntegrable (fun x => f x^2) volume a b :=
    (hcf.pow 2).intervalIntegrable_of_Icc hab
  have hie : IntervalIntegrable (fun x => x^2*f x^2) volume a b :=
    ((continuousOn_id.pow 2).mul (hcf.pow 2)).intervalIntegrable_of_Icc hab
  have henergy := integral_mono_on hab (hin.const_mul (a^2)) hie
    (fun x hx => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hx.1 2) (sq_nonneg (f x)))
  rw [intervalIntegral.integral_const_mul,hnorm,mul_one] at henergy
  let E := ∫ x in a..b, x^2*f x^2
  let Q := ∫ x in a..b, df x^2
  have hE : 0 < E := (pow_pos ha 2).trans_le henergy
  have hbound := dirichlet_oscillator_lower_bound a b (3/(2*E)) ha hab f df hf hdf hfa hfb
  rw [hnorm,mul_one] at hbound
  change 3*(3/(2*E)) ≤ Q+(3/(2*E))^2*E at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4*E)
  have hl : 4*E*(3*(3/(2*E))) = 18 := by field_simp; norm_num
  have hr : 4*E*(Q+(3/(2*E))^2*E) = 4*E*Q+9 := by field_simp; ring
  rw [hl,hr] at hmul
  change (9 : ℝ)/4 ≤ E*Q
  nlinarith

lemma complex_norm_sq (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two]

lemma integral_complex_norm_sq (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, ‖f x‖^2) =
      (∫ x in a..b, (f x).re^2)+(∫ x in a..b, (f x).im^2) := by
  simp_rw [complex_norm_sq]
  exact integral_add
    (((Complex.continuous_re.comp_continuousOn hf).pow 2).intervalIntegrable_of_Icc hab)
    (((Complex.continuous_im.comp_continuousOn hf).pow 2).intervalIntegrable_of_Icc hab)

lemma integral_complex_energy (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, x^2*‖f x‖^2) =
      (∫ x in a..b, x^2*(f x).re^2)+(∫ x in a..b, x^2*(f x).im^2) := by
  simp_rw [complex_norm_sq,mul_add]
  exact integral_add
    (((continuousOn_id.pow 2).mul
      ((Complex.continuous_re.comp_continuousOn hf).pow 2)).intervalIntegrable_of_Icc hab)
    (((continuousOn_id.pow 2).mul
      ((Complex.continuous_im.comp_continuousOn hf).pow 2)).intervalIntegrable_of_Icc hab)

/-- Actual complex-valued smooth Dirichlet interval states, with their genuine
complex norms, satisfy the same oscillator form lower bound. -/
theorem complex_dirichlet_oscillator_lower_bound (a b k : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f df : ℝ → ℂ) (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdf : ContinuousOn df (Icc a b)) (hfa : f a = 0) (hfb : f b = 0) :
    3*k*(∫ x in a..b, ‖f x‖^2) ≤
      (∫ x in a..b, ‖df x‖^2)+k^2*(∫ x in a..b, x^2*‖f x‖^2) := by
  have hcf : ContinuousOn f (Icc a b) := HasDerivAt.continuousOn hf
  have hr := dirichlet_oscillator_lower_bound a b k ha hab
    (fun x => (f x).re) (fun x => (df x).re)
    (fun x hx => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf x hx))
    (Complex.continuous_re.comp_continuousOn hdf)
    (by simp [hfa]) (by simp [hfb])
  have hi := dirichlet_oscillator_lower_bound a b k ha hab
    (fun x => (f x).im) (fun x => (df x).im)
    (fun x hx => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf x hx))
    (Complex.continuous_im.comp_continuousOn hdf)
    (by simp [hfa]) (by simp [hfb])
  rw [integral_complex_norm_sq a b hab f hcf,
    integral_complex_norm_sq a b hab df hdf,integral_complex_energy a b hab f hcf]
  linarith

theorem normalized_complex_dirichlet_resource_product (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f df : ℝ → ℂ) (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdf : ContinuousOn df (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hnorm : (∫ x in a..b, ‖f x‖ ^ 2) = 1) :
    (9 : ℝ)/4 ≤ (∫ x in a..b, x^2*‖f x‖^2)*(∫ x in a..b, ‖df x‖^2) := by
  have hcf : ContinuousOn f (Icc a b) := HasDerivAt.continuousOn hf
  have hin : IntervalIntegrable (fun x => ‖f x‖^2) volume a b :=
    (hcf.norm.pow 2).intervalIntegrable_of_Icc hab
  have hie : IntervalIntegrable (fun x => x^2*‖f x‖^2) volume a b :=
    ((continuousOn_id.pow 2).mul (hcf.norm.pow 2)).intervalIntegrable_of_Icc hab
  have henergy := integral_mono_on hab (hin.const_mul (a^2)) hie
    (fun x hx => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hx.1 2) (sq_nonneg ‖f x‖))
  rw [intervalIntegral.integral_const_mul,hnorm,mul_one] at henergy
  let E := ∫ x in a..b, x^2*‖f x‖^2
  let Q := ∫ x in a..b, ‖df x‖^2
  have hE : 0 < E := (pow_pos ha 2).trans_le henergy
  have hbound := complex_dirichlet_oscillator_lower_bound a b (3/(2*E)) ha hab f df hf hdf hfa hfb
  rw [hnorm,mul_one] at hbound
  change 3*(3/(2*E)) ≤ Q+(3/(2*E))^2*E at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4*E)
  have hl : 4*E*(3*(3/(2*E))) = 18 := by field_simp; norm_num
  have hr : 4*E*(Q+(3/(2*E))^2*E) = 4*E*Q+9 := by field_simp; ring
  rw [hl,hr] at hmul
  change (9 : ℝ)/4 ≤ E*Q
  nlinarith

lemma support_subset_closed_interval {a b : ℝ} {f : ℝ → ℂ}
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) : Function.support f ⊆ Icc a b := by
  intro x hx
  by_contra hnot
  exact hx (hz x (fun h => hnot ⟨h.1.le,h.2.le⟩))

lemma derivative_zero_outside_interval {a b : ℝ} {f df : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) :
    ∀ x, x ∉ Icc a b → df x = 0 := by
  have hs : tsupport f ⊆ Icc a b :=
    closure_minimal (support_subset_closed_interval hz) isClosed_Icc
  intro x hx
  by_contra hne
  apply hx
  apply hs
  apply support_deriv_subset
  simpa only [Function.mem_support,(hf x).deriv] using hne

lemma halfline_integral_eq_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (g : ℝ → ℝ) (hg : ∀ x, x ∉ Icc a b → g x = 0) :
    (∫ x : ℝ in Ioi 0, g x) = ∫ x in a..b, g x := by
  have hi := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) measurableSet_Ioi
    (show Icc a b ⊆ Ioi 0 from fun x hx => ha.trans_le hx.1)
    (fun x hx => hg x hx.2)
  rw [integral_Icc_eq_integral_Ioc] at hi
  simpa only [integral_of_le hab] using hi

lemma integrable_halfline_of_zero_outside {a b : ℝ} (g : ℝ → ℝ)
    (hg : Continuous g) (hz : ∀ x, x ∉ Icc a b → g x = 0) :
    Integrable g HalflineGround.halfline := by
  have hs : Function.support g ⊆ Icc a b := by
    intro x hx
    by_contra hnot
    exact hx (hz x hnot)
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  exact (hg.integrable_of_hasCompactSupport hc).integrableOn

/-- Genuine restricted-Lebesgue uncertainty bound for every normalized complex
C1 state compactly supported strictly inside the positive half-line. The actual
classical derivative is used; its support and integrability are derived. -/
theorem compact_halfline_resource_product (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f df : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0)
    (hnorm : (∫ x : ℝ, ‖f x‖ ^ 2 ∂HalflineGround.halfline) = 1) :
    Integrable (fun x => ‖f x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => x^2*‖f x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => ‖df x‖^2) HalflineGround.halfline ∧
    (9 : ℝ)/4 ≤ (∫ x : ℝ, x^2*‖f x‖^2 ∂HalflineGround.halfline)*
      (∫ x : ℝ, ‖df x‖^2 ∂HalflineGround.halfline) := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hzf : ∀ x, x ∉ Icc a b → f x = 0 :=
    fun x hx => hz x (fun hi => hx ⟨hi.1.le,hi.2.le⟩)
  have hzd := derivative_zero_outside_interval hf hz
  have hzn : ∀ x, x ∉ Icc a b → ‖f x‖^2 = 0 := fun x hx => by simp [hzf x hx]
  have hze : ∀ x, x ∉ Icc a b → x^2*‖f x‖^2 = 0 := fun x hx => by simp [hzf x hx]
  have hzq : ∀ x, x ∉ Icc a b → ‖df x‖^2 = 0 := fun x hx => by simp [hzd x hx]
  refine ⟨integrable_halfline_of_zero_outside _ (hcf.norm.pow 2) hzn,
    integrable_halfline_of_zero_outside _ ((continuous_id.pow 2).mul (hcf.norm.pow 2)) hze,
    integrable_halfline_of_zero_outside _ (hdf.norm.pow 2) hzq,?_⟩
  have hn : (∫ x in a..b, ‖f x‖^2) = 1 := by
    rwa [HalflineGround.halfline,halfline_integral_eq_interval ha hab _ hzn] at hnorm
  rw [HalflineGround.halfline,halfline_integral_eq_interval ha hab _ hze,
    halfline_integral_eq_interval ha hab _ hzq]
  exact normalized_complex_dirichlet_resource_product a b ha hab f df
    (fun x _ => hf x) hdf.continuousOn (hz a (by simp)) (hz b (by simp)) hn

/-- The smooth positive-half-line core theorem, stated directly in terms of
the actual complex classical derivative rather than a chosen derivative name. -/
theorem normalized_compact_halfline_uncertainty (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hz : ∀ x, x ∉ Ioo a b → f x = 0)
    (hnorm : (∫ x : ℝ, ‖f x‖ ^ 2 ∂HalflineGround.halfline) = 1) :
    Integrable (fun x => ‖f x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => x^2*‖f x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => ‖deriv f x‖^2) HalflineGround.halfline ∧
    (9 : ℝ)/4 ≤ (∫ x : ℝ, x^2*‖f x‖^2 ∂HalflineGround.halfline)*
      (∫ x : ℝ, ‖deriv f x‖^2 ∂HalflineGround.halfline) :=
  compact_halfline_resource_product a b ha hab f (deriv f)
    (fun x => (hf x).hasDerivAt) hdf hz hnorm

end CXS6105f.DirichletCore
