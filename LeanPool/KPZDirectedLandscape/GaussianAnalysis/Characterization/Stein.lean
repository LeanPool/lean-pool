/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A9Stein.IsBoundedC1
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A9Stein.SatisfiesSteinIdentity
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A9Stein.SatisfiesZeroVarianceSteinIdentity

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import LeanPool.KPZDirectedLandscape.GaussianAnalysis.IntegrationByParts.Real
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Bounded continuously differentiable Stein characterization

The bounded continuously differentiable Stein identity characterizes real Gaussian
laws. Sine and cosine tests give the characteristic-function equation, which is
solved by an integrating factor. Linear forms and variance polarization give the
finite-family version used in [BI-6.2] and [BI-2.3].
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sine tests at every real frequency belong to `C_b¹`, as used in [BI-6.2]. -/
theorem is_bounded_c1_sin_mul_provider (a : ℝ) :
    is_bounded_c1 (fun x => Real.sin (a * x)) := by
  refine ⟨by fun_prop, |a| + 1, ?_⟩
  intro x
  have hd : deriv (fun x => Real.sin (a * x)) x = Real.cos (a * x) * a := by
    convert (((hasDerivAt_id x).const_mul a).sin).deriv using 1 <;> simp
  rw [hd]
  constructor
  · simpa only [Real.norm_eq_abs] using
      (Real.abs_sin_le_one (a * x)).trans (by linarith only [abs_nonneg a] : (1 : ℝ) ≤ |a| + 1)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |Real.cos (a * x)| * |a| ≤ 1 * |a| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ |a| + 1 := by linarith

/-- Cosine tests at every real frequency belong to `C_b¹`, as used in [BI-6.2]. -/
theorem is_bounded_c1_cos_mul_provider (a : ℝ) :
    is_bounded_c1 (fun x => Real.cos (a * x)) := by
  refine ⟨by fun_prop, |a| + 1, ?_⟩
  intro x
  have hd : deriv (fun x => Real.cos (a * x)) x = -Real.sin (a * x) * a := by
    convert (((hasDerivAt_id x).const_mul a).cos).deriv using 1 <;> simp
  rw [hd]
  constructor
  · simpa only [Real.norm_eq_abs] using
      (Real.abs_cos_le_one (a * x)).trans (by linarith only [abs_nonneg a] : (1 : ℝ) ≤ |a| + 1)
  · rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |Real.sin (a * x)| * |a| ≤ 1 * |a| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ |a| + 1 := by linarith

variable {P : Measure Ω}

/-- For an integrable random variable, both terms of the bounded-`C¹` Stein identity
are integrable. This supplies the integral guards used in [BI-6.2]. -/
theorem integrable_stein_terms_provider [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (hX : Integrable X P)
    {F : ℝ → ℝ} (hF : is_bounded_c1 F) :
    Integrable (fun ω => (X ω - m) * F (X ω)) P ∧
      Integrable (fun ω => deriv F (X ω)) P := by
  obtain ⟨hC1, C, hC⟩ := hF
  -- Bounded tests multiply the integrable centered variable.
  have hProduct := (hX.sub (integrable_const m)).mul_bdd
    (hC1.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all P fun ω => (hC (X ω)).1)
  -- The continuous bounded derivative is integrable on the probability space.
  have hDeriv : Integrable (fun ω => deriv F (X ω)) P := by
    refine (integrable_const C).mono'
      ((hC1.continuous_deriv le_rfl).comp_aestronglyMeasurable
        hX.aestronglyMeasurable) ?_
    exact ae_of_all P fun ω => (hC (X ω)).2
  exact ⟨hProduct, hDeriv⟩

/-- The bounded-`C¹` Stein identity gives the characteristic-function differential
equation and initial value. The differentiated expectation is integrable.
At mean zero this is the sine/cosine argument of [BI-6.2]. -/
theorem charFun_map_ode_of_stein_provider [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (v : ℝ≥0) (hX : Integrable X P)
    (hStein : satisfies_stein_identity X m v P) :
    charFun (P.map X) 0 = 1 ∧
      ∀ a : ℝ,
        Integrable
          (fun ω => (X ω : ℂ) *
            Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I)) P ∧
        HasDerivAt (charFun (P.map X))
          (Complex.I *
            ∫ ω, (X ω : ℂ) *
              Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I) ∂P) a ∧
        HasDerivAt (charFun (P.map X))
          (((m : ℂ) * Complex.I -
              ((v : ℝ) : ℂ) * (a : ℂ)) *
            charFun (P.map X) a) a := by
  have hXm : AEMeasurable X P := hX.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have hid : Integrable id (P.map X) :=
    (integrable_map_measure (by fun_prop) hXm).2 hX
  have hmoment : MemLp id (1 : ℕ) (P.map X) := by
    simpa only [Nat.cast_one] using (memLp_one_iff_integrable.2 hid)
  refine ⟨by simp, ?_⟩
  intro a
  -- The first moment dominates the differentiated characteristic integrand.
  have he : AEStronglyMeasurable
      (fun ω => Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I)) P :=
    (by fun_prop : Continuous (fun x : ℝ =>
      Complex.exp (((a * x : ℝ) : ℂ) * Complex.I))).comp_aestronglyMeasurable
        hX.aestronglyMeasurable
  have hi : Integrable (fun ω => (X ω : ℂ) *
      Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I)) P :=
    hX.ofReal.mul_bdd he (ae_of_all P fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hd : HasDerivAt (charFun (P.map X))
      (Complex.I * ∫ ω, (X ω : ℂ) *
        Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I) ∂P) a := by
    have hderiv := ((contDiff_charFun hmoment).differentiable one_ne_zero a).hasDerivAt
    have hv := iteratedDeriv_charFun (t := a) hmoment
    rw [iteratedDeriv_one] at hv
    simp only [pow_one] at hv
    rw [hv, integral_map hXm (by fun_prop)] at hderiv
    simpa only [Function.comp_def, Complex.ofReal_mul] using hderiv
  refine ⟨hi, hd, ?_⟩
  -- Sine and cosine supply the imaginary and real Stein equations.
  have hs := (hStein _ (is_bounded_c1_sin_mul_provider a)).2.2
  have hc := (hStein _ (is_bounded_c1_cos_mul_provider a)).2.2
  have ds : deriv (fun x => Real.sin (a * x)) =
      fun x => a * Real.cos (a * x) := by
    funext x
    convert (((hasDerivAt_id x).const_mul a).sin).deriv using 1 <;> simp [mul_comm]
  have dc : deriv (fun x => Real.cos (a * x)) =
      fun x => -a * Real.sin (a * x) := by
    funext x
    convert (((hasDerivAt_id x).const_mul a).cos).deriv using 1 <;> simp [mul_comm]
  rw [ds, integral_const_mul] at hs
  rw [dc, integral_const_mul] at hc
  have heInt : Integrable
      (fun ω => Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I)) P :=
    (integrable_const (1 : ℝ)).mono' he
      (ae_of_all P fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hcInt : Integrable (fun ω => Real.cos (a * X ω)) P := by
    simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using heInt.re
  have hsInt : Integrable (fun ω => Real.sin (a * X ω)) P := by
    simpa only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im] using heInt.im
  have hc' : (∫ ω, X ω * Real.cos (a * X ω) ∂P) =
      m * (∫ ω, Real.cos (a * X ω) ∂P) -
        (v : ℝ) * a * (∫ ω, Real.sin (a * X ω) ∂P) := by
    have heq : (fun ω => (X ω - m) * Real.cos (a * X ω)) =
        (fun ω => X ω * Real.cos (a * X ω) - m * Real.cos (a * X ω)) := by
      funext ω; ring
    rw [heq, integral_sub (by
      simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] using hi.re)
      (hcInt.const_mul m), integral_const_mul] at hc
    linarith only [hc]
  have hs' : (∫ ω, X ω * Real.sin (a * X ω) ∂P) =
      m * (∫ ω, Real.sin (a * X ω) ∂P) +
        (v : ℝ) * a * (∫ ω, Real.cos (a * X ω) ∂P) := by
    have heq : (fun ω => (X ω - m) * Real.sin (a * X ω)) =
        (fun ω => X ω * Real.sin (a * X ω) - m * Real.sin (a * X ω)) := by
      funext ω; ring
    rw [heq, integral_sub (by
      simpa only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] using hi.im)
      (hsInt.const_mul m), integral_const_mul] at hs
    linarith only [hs]
  have hchar : charFun (P.map X) a =
      ∫ ω, Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hXm (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have her := integral_re heInt
  have hei := integral_im heInt
  have hir := integral_re hi
  have hii := integral_im hi
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at her
  simp only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im] at hei
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re] at hir
  simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] at hii
  convert hd using 1
  rw [hchar]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub,
      ← hir, ← hii, ← her, ← hei]
  · rw [hs']; ring
  · rw [hc']; ring


/-- Solving the Stein characteristic-function equation gives the Gaussian
characteristic function, including zero variance, as in [BI-6.2]. -/
theorem charFun_map_eq_of_stein_provider [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (v : ℝ≥0) (hX : Integrable X P)
    (hStein : satisfies_stein_identity X m v P) :
    ∀ a : ℝ,
      charFun (P.map X) a =
        Complex.exp ((m : ℂ) * (a : ℂ) * Complex.I -
          ((v : ℝ) : ℂ) * (a : ℂ) ^ 2 / 2) := by
  obtain ⟨hzero, hode⟩ := charFun_map_ode_of_stein_provider m v hX hStein
  -- Multiply by the reciprocal Gaussian characteristic function.
  let q : ℝ → ℂ := fun a => -(m : ℂ) * (a : ℂ) * Complex.I +
    ((v : ℝ) : ℂ) * (a : ℂ) ^ 2 / 2
  have hq (a : ℝ) : HasDerivAt q
      (-(m : ℂ) * Complex.I + ((v : ℝ) : ℂ) * (a : ℂ)) a := by
    have ha := (hasDerivAt_id a).ofReal_comp
    convert ((ha.const_mul (-(m : ℂ))).mul_const Complex.I).add
      (((ha.pow 2).const_mul ((v : ℝ) : ℂ)).div_const 2) using 1
    · ext x
      simp only [q, Pi.add_apply, Pi.pow_apply, id_eq]
    · norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, mul_one,
        id_eq, Nat.reduceSub, pow_one]
      ring
  have hprod (a : ℝ) : HasDerivAt
      (fun a => Complex.exp (q a) * charFun (P.map X) a) 0 a := by
    convert (hq a).cexp.mul (hode a).2.2 using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun a => (hprod a).differentiableAt) (fun a => (hprod a).deriv)
  intro a
  have heq := hconst a 0
  have hq0 : q 0 = 0 := by simp [q]
  rw [hq0, Complex.exp_zero, hzero, mul_one] at heq
  have hcancel : Complex.exp (-q a) * Complex.exp (q a) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hres := congrArg (fun z : ℂ => Complex.exp (-q a) * z) heq
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hres
  rw [hres]
  congr 1
  dsimp [q]
  ring


/-- The Gaussian integration-by-parts identity with arbitrary mean and variance,
including variance zero, used in [BI-6.2]. -/
theorem integral_mul_centered_gaussianReal (m : ℝ) (v : ℝ≥0)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C ∧ ‖deriv F x‖ ≤ C) :
    Integrable (fun y => (y - m) * F y) (gaussianReal m v) ∧
    Integrable (deriv F) (gaussianReal m v) ∧
    (∫ y, (y - m) * F y ∂gaussianReal m v) =
      (v : ℝ) * ∫ y, deriv F y ∂gaussianReal m v := by
  -- The Gaussian first moment and bounded test give both integral guards.
  have hId : Integrable (fun y : ℝ => y) (gaussianReal m v) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal m v)).integrable
  have hguards := integrable_stein_terms_provider m hId ⟨hF, hb⟩
  refine ⟨hguards.1, hguards.2, ?_⟩
  let s : ℝ := Real.sqrt v
  let A : ℝ → ℝ := fun x => m + s * x
  have hs : s ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  -- The affine image of a standard Gaussian has the specified law.
  have hvar : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = v := by
    ext
    exact hs
  have hA : HasLaw A (gaussianReal m v) (gaussianReal 0 1) := by
    have h := gaussianReal_const_add
      (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) s) m
    simp only [mul_zero, mul_one, zero_add, id_eq] at h
    change HasLaw A (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) (gaussianReal 0 1) at h
    rw [hvar] at h
    exact h
  let q : ℝ → ℝ := fun x => F (A x)
  have hd : deriv q = fun x => deriv F (A x) * s := by
    funext x
    have ha : HasDerivAt A s x := by
      simpa only [A, mul_one, id_eq] using ((hasDerivAt_id x).const_mul s).const_add m
    exact ((hF.differentiable one_ne_zero (A x)).hasDerivAt.comp x ha).deriv
  obtain ⟨C, hC⟩ := hb
  have hq : ContDiff ℝ 1 q := hF.comp (by fun_prop)
  have hqb : ∃ C' : ℝ, ∀ x, ‖q x‖ ≤ C' ∧ ‖deriv q x‖ ≤ C' := by
    refine ⟨max C (C * |s|), fun x => ?_⟩
    refine ⟨(hC (A x)).1.trans (le_max_left _ _), ?_⟩
    rw [hd, norm_mul, Real.norm_eq_abs s]
    exact (mul_le_mul_of_nonneg_right (hC (A x)).2 (abs_nonneg s)).trans
      (le_max_right _ _)
  -- Apply the standard identity to the affine pullback of the test.
  have hstd := (integral_deriv_gaussianReal_standard q hq hqb).2.2
  rw [hd, integral_mul_const] at hstd
  have hFc := hF.continuous
  have hleft := hA.integral_comp
    (by fun_prop : AEStronglyMeasurable (fun y => (y - m) * F y) (gaussianReal m v))
  have hright := hA.integral_comp
    ((hF.continuous_deriv le_rfl).aestronglyMeasurable)
  calc
    (∫ y, (y - m) * F y ∂gaussianReal m v) =
        ∫ x, (A x - m) * q x ∂gaussianReal 0 1 := hleft.symm
    _ = s * ∫ x, x * q x ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      congr 1
      funext x
      dsimp [A]
      ring
    _ = s * ((∫ x, deriv F (A x) ∂gaussianReal 0 1) * s) := by rw [hstd]
    _ = (v : ℝ) * ∫ y, deriv F y ∂gaussianReal m v := by
      change s * ((∫ x, (deriv F ∘ A) x ∂gaussianReal 0 1) * s) = _
      rw [hright, ← hs]
      ring

/-- A real random variable has Gaussian law with mean `m` and variance `v`
exactly when it is integrable and satisfies the bounded-`C¹` Stein identity.
The centered specialization is consumed by [BI-6.2]. -/
theorem hasLaw_gaussianReal_iff_stein_provider [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0) :
    HasLaw X (gaussianReal m v) P ↔
      Integrable X P ∧ satisfies_stein_identity X m v P := by
  constructor
  · intro hLaw
    have hX := hLaw.hasGaussianLaw.integrable
    refine ⟨hX, fun F hF => ?_⟩
    obtain ⟨hProduct, hDeriv⟩ := integrable_stein_terms_provider m hX hF
    refine ⟨hProduct, hDeriv, ?_⟩
    have hFc := hF.1.continuous
    have hleft := hLaw.integral_comp
      (by fun_prop : AEStronglyMeasurable (fun x => (x - m) * F x) (gaussianReal m v))
    have hright := hLaw.integral_comp (hF.1.continuous_deriv le_rfl).aestronglyMeasurable
    change (∫ ω, ((fun x => (x - m) * F x) ∘ X) ω ∂P) = _
    rw [hleft, (integral_mul_centered_gaussianReal m v F hF.1 hF.2).2.2, ← hright]
    rfl
  · rintro ⟨hX, hStein⟩
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    refine ⟨hX.aemeasurable, Measure.ext_of_charFun ?_⟩
    funext a
    rw [charFun_map_eq_of_stein_provider m v hX hStein a, charFun_gaussianReal]
    congr 1
    ring

/-- The zero-variance Stein identity forces the random variable to equal its
mean almost surely. This covers the degenerate case in [BI-6.2]. -/
theorem ae_eq_const_of_stein_zero_provider [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (hX : Integrable X P)
    (hStein : satisfies_stein_identity X m 0 P) :
    X =ᵐ[P] (fun _ => m) := by
  have hLaw := (hasLaw_gaussianReal_iff_stein_provider X m 0).2 ⟨hX, hStein⟩
  have hconst : ∀ᵐ x ∂gaussianReal m 0, x = m := by
    simp only [gaussianReal_zero_var]
    exact ae_eq_dirac (fun x => x)
  exact (hLaw.ae_iff (by fun_prop)).2 hconst

/-- If every real linear combination of a finite family satisfies the centered
Stein identity with the corresponding Gram variance, the family is jointly
centered Gaussian with that covariance. This is the finite-family conclusion
of [BI-6.2] and [BI-2.3]; singular Gram matrices are allowed. -/
theorem hasGaussianLaw_fin_family_of_stein_provider [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (Y : Fin n → Ω → ℝ) (g : Fin n → H)
    (hY : ∀ i, Integrable (Y i) P)
    (hStein : ∀ a : Fin n → ℝ,
      satisfies_stein_identity (fun ω => ∑ i, a i * Y i ω) 0
        ⟨‖∑ i, a i • g i‖ ^ 2, sq_nonneg _⟩ P) :
    HasGaussianLaw (fun ω i => Y i ω) P ∧
      (∀ i, (∫ ω, Y i ω ∂P) = 0) ∧
      ∀ i j,
        Integrable (fun ω => Y i ω * Y j ω) P ∧
        (∫ ω, Y i ω * Y j ω ∂P) =
          inner ℝ (g i) (g j) := by
  classical
  -- Apply the scalar characterization to every linear combination.
  have hlinear (a : Fin n → ℝ) : HasLaw (fun ω => ∑ i, a i * Y i ω)
      (gaussianReal 0 (NNReal.mk (‖∑ i, a i • g i‖ ^ 2) (sq_nonneg _))) P := by
    exact (hasLaw_gaussianReal_iff_stein_provider _ _ _).2
      ⟨integrable_finsetSum _ (fun i _ => (hY i).const_mul (a i)), hStein a⟩
  have hcoord (i : Fin n) : HasLaw (Y i)
      (gaussianReal 0 (NNReal.mk (‖g i‖ ^ 2) (sq_nonneg _))) P := by
    simpa [Pi.single_apply] using hlinear (Pi.single i 1)
  have hmean (i : Fin n) : (∫ ω, Y i ω ∂P) = 0 := by
    have hi := (hcoord i).integral_comp
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) (gaussianReal 0
        (NNReal.mk (‖g i‖ ^ 2) (sq_nonneg _))))
    simpa +instances only [Function.comp_def, integral_id_gaussianReal] using hi
  have hmem (i : Fin n) : MemLp (Y i) 2 P := by
    have : IsGaussian (gaussianReal 0 ((NNReal.mk (‖g i‖ ^ 2) (sq_nonneg _)) : ℝ≥0)) :=
      isGaussian_gaussianReal _ _
    exact (hcoord i).hasGaussianLaw.memLp_two
  -- Every linear form of the vector has a Gaussian law, also for singular Gram matrices.
  have hmeas : AEMeasurable (fun ω i => Y i ω) P := by
    exact AEMeasurable.of_eval (fun i => (hY i).aemeasurable)
  have hgauss : HasGaussianLaw (fun ω i => Y i ω) P := by
    refine ⟨hmeas, isGaussian_of_map_eq_gaussianReal (fun L => ?_)⟩
    let a : Fin n → ℝ := fun i => L (Pi.single i 1)
    have hL (x : Fin n → ℝ) : L x = ∑ i, a i * x i := by
      have hx : x = ∑ i, x i • Pi.single i 1 := by
        ext i
        simp [Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, smul_eq_mul, a, mul_comm]
    refine ⟨0, (NNReal.mk (‖∑ i, a i • g i‖ ^ 2) (sq_nonneg _)), ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas]
    have heq : (L ∘ (fun ω i => Y i ω)) = (fun ω => ∑ i, a i * Y i ω) := by
      funext ω
      exact hL _
    rw [heq]
    exact (hlinear a).map_eq
  refine ⟨hgauss, hmean, fun i j => ⟨(hmem i).integrable_mul (hmem j), ?_⟩⟩
  -- Polarize the variances to recover the uncentered second moments.
  have hsum : HasLaw (fun ω => Y i ω + Y j ω)
      (gaussianReal 0 (NNReal.mk (‖g i + g j‖ ^ 2) (sq_nonneg _))) P := by
    simpa [add_mul, Finset.sum_add_distrib, add_smul, Pi.single_apply]
      using hlinear (fun k => (Pi.single i (1 : ℝ) : Fin n → ℝ) k +
        (Pi.single j (1 : ℝ) : Fin n → ℝ) k)
  have hvi : ProbabilityTheory.variance (Y i) P = ‖g i‖ ^ 2 := by
    exact (hcoord i).variance_eq.trans variance_id_gaussianReal
  have hvj : ProbabilityTheory.variance (Y j) P = ‖g j‖ ^ 2 := by
    exact (hcoord j).variance_eq.trans variance_id_gaussianReal
  have hvsum : ProbabilityTheory.variance (Y i + Y j) P = ‖g i + g j‖ ^ 2 := by
    exact hsum.variance_eq.trans variance_id_gaussianReal
  rw [variance_add (hmem i) (hmem j), hvi, hvj,
    covariance_eq_sub (hmem i) (hmem j), hmean i, hmean j, zero_mul, sub_zero,
    norm_add_sq_real] at hvsum
  change ‖g i‖ ^ 2 + 2 * (∫ ω, Y i ω * Y j ω ∂P) + ‖g j‖ ^ 2 = _ at hvsum
  linarith only [hvsum]


end GaussianAnalysis

end
