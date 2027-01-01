/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/Basic.lean
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Isonormal Gaussian processes and correlated Hermite integrals

This file defines isonormal Gaussian processes over a real inner product space, gives their basic
properties and the realization on a finite-dimensional space with its standard Gaussian measure, and
computes the integral of a product of two Hermite polynomials in correlated Gaussian variables.

## Main declarations

* `ProbabilityTheory.IsIsonormalProcess`: a linear map `W : H →ₗ[ℝ] (Ω → ℝ)` such that `W h` has law
  `gaussianReal 0 (‖h‖₊ ^ 2)` for every `h`.
* `ProbabilityTheory.IsIsonormalProcess.memLp`, `ProbabilityTheory.IsIsonormalProcess.integral_sq`:
  finite moments and second moment of `W h`.
* `ProbabilityTheory.IsIsonormalProcess.toL2Isometry`: the linear isometry from `H` to `Lp ℝ 2 P`
  given by `W`.
* `ProbabilityTheory.stdGaussianLinearObservable`,
  `ProbabilityTheory.isIsonormalProcess_stdGaussian`: the process `h ↦ inner ℝ h ·` under
  `stdGaussian E`.
* `ProbabilityTheory.integral_hermite_mul_correlated_gaussianReal`,
  `ProbabilityTheory.HasLaw.integral_hermite_mul_hermite_of_correlated`,
  `ProbabilityTheory.IsIsonormalProcess.integral_hermite_mul_hermite_of_hasLaw`: for standard
  Gaussian variables with correlation `ρ`, the integral of `H_m * H_n` is `n! * ρ ^ n` if `m = n`
  and `0` otherwise.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Isonormal Gaussian Processes and Covariance Isometry -/

section IsonormalProcess

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- A linear map `W : H →ₗ[ℝ] (Ω → ℝ)` is an **isonormal Gaussian process** over `H` on `(Ω, P)` if
`P` is a probability measure and each `W h` is measurable with law `gaussianReal 0 (‖h‖₊ ^ 2)`. -/
def IsIsonormalProcess (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ ∀ h : H, Measurable (W h) ∧ HasLaw (W h) (gaussianReal 0 (‖h‖₊ ^ 2)) P

namespace IsIsonormalProcess

variable {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- The underlying measure of an isonormal Gaussian process is a probability measure. -/
theorem isProbabilityMeasure (hW : IsIsonormalProcess W P) : IsProbabilityMeasure P := hW.1

/-- Every observable `W h` of an isonormal Gaussian process is measurable. -/
theorem measurable (hW : IsIsonormalProcess W P) (h : H) : Measurable (W h) := (hW.2 h).1

/-- Every observable `W h` of an isonormal Gaussian process has law `gaussianReal 0 (‖h‖₊ ^ 2)`. -/
theorem hasLaw (hW : IsIsonormalProcess W P) (h : H) :
    HasLaw (W h) (gaussianReal 0 (‖h‖₊ ^ 2)) P := (hW.2 h).2

/-- Every observable `W h` of an isonormal Gaussian process belongs to `Lᵖ(P)` for `p ≠ ∞`. -/
theorem memLp (hW : IsIsonormalProcess W P) (h : H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (W h) p P := (hW.hasLaw h).memLp (memLp_id_gaussianReal' p hp)

/-- The second moment of `W h` under `P` equals `‖h‖ ^ 2`. -/
theorem integral_sq (hW : IsIsonormalProcess W P) (h : H) : ∫ ω, W h ω ^ 2 ∂P = ‖h‖ ^ 2 := by
  have hcomp := (hW.hasLaw h).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simpa only [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal,
    zero_pow two_ne_zero, add_zero, NNReal.coe_pow, coe_nnNorm] using hcomp

/-- Bundled linear isometry `H →ₗᵢ[ℝ] Lp ℝ 2 P` sending `h : H` to `[W h]_{L²(P)}`. -/
def toL2Isometry (hW : IsIsonormalProcess W P) : H →ₗᵢ[ℝ] Lp ℝ 2 P := by
  let g : H → Lp ℝ 2 P := fun h ↦ (hW.memLp (p := 2) h (by simp)).toLp (W h)
  have hg : ∀ h : H, ⇑(g h) =ᵐ[P] W h := fun h ↦ (hW.memLp (p := 2) h (by simp)).coeFn_toLp
  refine
    { toFun := g
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        filter_upwards [hg (h₁ + h₂), Lp.coeFn_add (g h₁) (g h₂), hg h₁, hg h₂]
          with ω h₁₂ hadd ha₁ ha₂
        rw [h₁₂, hadd, Pi.add_apply, ha₁, ha₂, map_add, Pi.add_apply]
      map_smul' := fun c h ↦ by
        apply Lp.ext
        filter_upwards [hg (c • h), Lp.coeFn_smul c (g h), hg h] with ω hch hsmul ha
        change _ = ⇑(c • g h) ω
        rw [hch, hsmul, Pi.smul_apply, ha, map_smul, Pi.smul_apply]
      norm_map' := fun h ↦ by
        change ‖g h‖ = ‖h‖
        have hsq : ‖g h‖ ^ 2 = ‖h‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq, ← hW.integral_sq h]
          refine integral_congr_ae ?_
          filter_upwards [hg h] with ω ha; rw [ha, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (g h), norm_nonneg h] }

/-- The `L²(P)` representative `hW.toL2Isometry h` agrees `P`-almost everywhere with `W h`. -/
theorem coeFn_toL2Isometry (hW : IsIsonormalProcess W P) (h : H) :
    ⇑(hW.toL2Isometry h) =ᵐ[P] W h := (hW.memLp (p := 2) h (by simp)).coeFn_toLp

end IsIsonormalProcess
end IsonormalProcess

section CanonicalRealizations

/-- Linear dual-pairing observable `h ↦ (fun x ↦ inner ℝ h x)` on a real inner product space `E`. -/
def stdGaussianLinearObservable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] (E → ℝ) where
  toFun h x := inner ℝ h x
  map_add' h₁ h₂ := by ext x; exact inner_add_left h₁ h₂ x
  map_smul' c h := by ext x; simp [real_inner_smul_left]

/-- Definitional expansion of `stdGaussianLinearObservable E h`. -/
lemma stdGaussianLinearObservable_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E) : stdGaussianLinearObservable E h = fun x ↦ inner ℝ h x := rfl

/-- On any finite-dimensional real inner product space `E` with its Borel `σ`-algebra,
`stdGaussianLinearObservable E` is an isonormal Gaussian process under `stdGaussian E`. -/
theorem isIsonormalProcess_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsIsonormalProcess (stdGaussianLinearObservable E) (stdGaussian E) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmeas : Measurable (stdGaussianLinearObservable E h) := by
    change Measurable fun x : E ↦ inner ℝ h x; fun_prop
  refine ⟨hmeas, ⟨hmeas.aemeasurable, ?_⟩⟩
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ h)
  have hmean : (stdGaussian E)[innerSL ℝ h] = 0 := integral_strongDual_stdGaussian (innerSL ℝ h)
  have hvar : Var[innerSL ℝ h; stdGaussian E] = ‖h‖ ^ 2 := by
    rw [variance_dual_stdGaussian, innerSL_apply_norm]
  rw [hmean, hvar] at hmap
  have hnn : (‖h‖ ^ 2).toNNReal = ‖h‖₊ ^ 2 := by apply NNReal.coe_injective; simp
  rwa [hnn] at hmap

end CanonicalRealizations

/-! ### 2. Correlated Hermite Pairing -/

section CorrelatedHermite

private lemma mehler_aeval_hermite_pair (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite n)) x =
        Real.exp (-(n : ℝ) * t) * aeval x (hermite n)) ∧
      (∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite (n + 1))) x =
        Real.exp (-((n + 1 : ℕ) : ℝ) * t) * aeval x (hermite (n + 1))) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
    rw [show (fun y : ℝ ↦ aeval y (hermite (0 + 1))) = id from funext fun y ↦ by simp,
      TauCeti.Probability.mehler_id]
    simp
  | succ n ih =>
    refine ⟨ih.2, fun x ↦ ?_⟩
    set a : ℝ := Real.exp (-t); set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
    have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have ha2 : a ^ 2 = Real.exp (-2 * t) := by
        dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
      linarith [Real.sq_sqrt ht1]
    let P_aff (m : ℕ) : ℝ[X] :=
      (TauCeti.hermiteℝ m).comp (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
    have hq_int : ∀ m : ℕ,
        Integrable (fun y ↦ aeval (a * x + b * y) (hermite m)) (gaussianReal 0 1) := fun m ↦
      (TauCeti.integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (P_aff m)).congr
        (Eventually.of_forall fun y ↦ by simp [P_aff, TauCeti.eval_hermiteℝ])
    let q : ℝ → ℝ := fun y ↦ aeval (a * x + b * y) (hermite (n + 1))
    have hyq_int : Integrable (fun y ↦ y * q y) (gaussianReal 0 1) :=
      (TauCeti.integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (Polynomial.X * P_aff (n + 1))).congr
        (Eventually.of_forall fun y ↦ by simp [P_aff, q, TauCeti.eval_hermiteℝ])
    have hq_deriv : ∀ y : ℝ, HasDerivAt q
        (((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n)) y := fun y ↦ by
      have haff : HasDerivAt (fun y : ℝ ↦ a * x + b * y) b y := by
        simpa using ((hasDerivAt_id y).const_mul b).const_add (a * x)
      refine (((hermite (n + 1)).hasDerivAt_aeval (a * x + b * y)).comp y haff).congr_deriv ?_
      rw [Polynomial.derivative_hermite_add_one]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_one]
      ring
    have hderiv_eq : deriv q = fun y ↦ ((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ (hq_deriv y).deriv
    have hibp : ∫ y, y * q y ∂(gaussianReal 0 1) =
        ((n + 1 : ℕ) : ℝ) * b * TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite n)) x := by
      rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal q
        (fun y ↦ (hq_deriv y).differentiableAt) hyq_int
        (by rw [hderiv_eq]; exact (hq_int n).const_mul _),
        hderiv_eq, integral_const_mul, TauCeti.Probability.mehler_def]
    have hrec_fn : (fun y ↦ aeval (a * x + b * y) (hermite (n + 1 + 1))) = fun y ↦
        (a * x) * q y + b * (y * q y) - ((n + 1 : ℕ) : ℝ) * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ by
        rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
        simp only [q, map_sub, map_mul, map_add, map_natCast, map_one, aeval_X, Nat.cast_add,
          Nat.cast_one]
        ring
    have h12 : Integrable (fun y ↦ (a * x) * q y + b * (y * q y)) (gaussianReal 0 1) :=
      ((hq_int (n + 1)).const_mul (a * x)).add (hyq_int.const_mul b)
    rw [TauCeti.Probability.mehler_def, hrec_fn, integral_sub h12 ((hq_int n).const_mul _),
      integral_add ((hq_int (n + 1)).const_mul (a * x)) (hyq_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, hibp,
      show ∫ y, q y ∂(gaussianReal 0 1) =
        TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite (n + 1))) x by
        dsimp only [q, a, b]; rw [TauCeti.Probability.mehler_def],
      show ∫ y, aeval (a * x + b * y) (hermite n) ∂(gaussianReal 0 1) =
        TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite n)) x by
        dsimp only [a, b]; rw [TauCeti.Probability.mehler_def],
      ih.2 x, ih.1 x]
    have hexp1 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a * Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
      dsimp only [a]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp2 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a ^ 2 * Real.exp (-(n : ℝ) * t) := by
      dsimp only [a]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hx_rec : aeval x (hermite (n + 1 + 1)) =
        x * aeval x (hermite (n + 1)) - ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) := by
      rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
      simp only [map_sub, map_mul, map_add, map_natCast, map_one, aeval_X, Nat.cast_add,
        Nat.cast_one]
    rw [hx_rec]
    linear_combination
      (x * aeval x (hermite (n + 1))) * hexp1.symm +
        ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) * Real.exp (-(n : ℝ) * t) * hab +
        ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) * hexp2

private lemma integral_correlated_hermite_inner {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (n : ℕ) (u : ℝ) :
    ∫ v : ℝ, aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) (hermite n) ∂(gaussianReal 0 1) =
      ρ ^ n * aeval u (hermite n) := by
  have hpos_case : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ z : ℝ,
      ∫ v : ℝ, aeval (r * z + Real.sqrt (1 - r ^ 2) * v) (hermite n) ∂(gaussianReal 0 1) =
        r ^ n * aeval z (hermite n) := by
    intro r hr0 hr1 z
    set t : ℝ := -Real.log r
    have ht : 0 ≤ t := by dsimp only [t]; linarith [Real.log_nonpos hr0.le hr1]
    have hexp_t : Real.exp (-t) = r := by dsimp only [t]; rw [neg_neg, Real.exp_log hr0]
    have hexp_2t : Real.exp (-2 * t) = r ^ 2 := by
      rw [show -2 * t = -t + -t by ring, Real.exp_add, hexp_t, sq]
    have hm := (mehler_aeval_hermite_pair n ht).1 z
    rw [TauCeti.Probability.mehler_def, hexp_t, hexp_2t] at hm
    rw [hm, show -(n : ℝ) * t = (n : ℕ) * (-t) by ring, Real.exp_natCast_mul, hexp_t]
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · have hr0 : 0 < -ρ := neg_pos.mpr hneg
    have hr1 : -ρ ≤ 1 := by linarith [hρ.1]
    have hneg_map : (gaussianReal 0 1).map (fun v : ℝ ↦ -v) = gaussianReal 0 1 :=
      IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])
    have hrew := integral_map (μ := gaussianReal 0 1) (φ := fun v : ℝ ↦ -v)
      (f := fun v ↦ aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) (hermite n))
      (by fun_prop) (by fun_prop)
    rw [hneg_map] at hrew; rw [hrew]
    have hpt : (fun v : ℝ ↦ aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * (-v)) (hermite n)) =
        fun v : ℝ ↦ (-1 : ℝ) ^ n * aeval ((-ρ) * u + Real.sqrt (1 - (-ρ) ^ 2) * v) (hermite n) := by
      ext v
      have harg : ρ * u + Real.sqrt (1 - ρ ^ 2) * (-v) =
          -((-ρ) * u + Real.sqrt (1 - (-ρ) ^ 2) * v) := by rw [neg_sq]; ring
      rw [harg, Polynomial.hermite_aeval_neg]
    rw [hpt, integral_const_mul, hpos_case hr0 hr1 u, ← mul_assoc, ← mul_pow]; ring
  · have hsimp : (fun v : ℝ ↦ aeval ((0 : ℝ) * u + Real.sqrt (1 - (0 : ℝ) ^ 2) * v) (hermite n)) =
        fun v : ℝ ↦ aeval v (hermite n) := by ext v; simp
    rw [hsimp]
    have horth := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 n
    simp only [hermite_zero, map_one, one_mul] at horth; rw [horth]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn.symm, zero_pow hn]
  · exact hpos_case hpos hρ.2 u

private lemma integrable_hermite_mul_correlated {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (m n : ℕ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        aeval p.1 (hermite m) * aeval (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) (hermite n))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
    rwa [sq_abs] at hpow
  have hcomb : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hρ2)]; ring
  have hpoly : ∀ k : ℕ, MemLp (fun x : ℝ ↦ aeval x (hermite k)) 2 (gaussianReal 0 1) := fun k ↦ by
    simpa only [TauCeti.eval_hermiteℝ] using
      TauCeti.memLp_eval_gaussianReal 0 1 (TauCeti.hermiteℝ k) ENNReal.ofNat_ne_top
  have hm_lp := (hpoly m).comp_measurePreserving
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination ρ _ hcomb⟩
  exact hm_lp.integrable_mul ((hpoly n).comp_measurePreserving hmp)

/-- **Correlated planar Gaussian Hermite identity**: for `ρ ∈ Set.Icc (-1 : ℝ) 1` and `m, n : ℕ`,
`∫ p : ℝ × ℝ, H_m(p.1) * H_n(ρ * p.1 + √(1 - ρ ^ 2) * p.2) ∂(γ.prod γ) =
  if m = n then n! * ρ ^ n else 0`. -/
theorem integral_hermite_mul_correlated_gaussianReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (m n : ℕ) :
    ∫ p : ℝ × ℝ,
        aeval p.1 (hermite m) * aeval (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) (hermite n)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      if m = n then (n.factorial : ℝ) * ρ ^ n else 0 := by
  rw [integral_prod _ (integrable_hermite_mul_correlated hρ m n)]
  have hcongr : (fun u : ℝ ↦
        ∫ v : ℝ, aeval u (hermite m) * aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) (hermite n)
          ∂(gaussianReal 0 1)) =
      fun u : ℝ ↦ ρ ^ n * (aeval u (hermite m) * aeval u (hermite n)) := by
    ext u; rw [integral_const_mul, integral_correlated_hermite_inner hρ n u]; ring
  rw [hcongr, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs
  · ring
  · rw [mul_zero]

/-- `HasLaw` transfer of the correlated Gaussian Hermite identity: if `(X, Y)` has the joint law
of `(U, ρ * U + √(1 - ρ ^ 2) * V)` for independent `U, V ~ N(0, 1)` and `ρ ∈ [-1, 1]`, then
`∫ ω, H_m(X ω) * H_n(Y ω) ∂P = if m = n then n! * ρ ^ n else 0`. -/
theorem HasLaw.integral_hermite_mul_hermite_of_correlated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) P)
    (m n : ℕ) :
    ∫ ω, aeval (X ω) (hermite m) * aeval (Y ω) (hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * ρ ^ n else 0 := by
  let g : ℝ × ℝ → ℝ := fun q ↦ aeval q.1 (hermite m) * aeval q.2 (hermite n)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
  have hg : Measurable g := by fun_prop
  have hT : Measurable T := by fun_prop
  exact (hXY.integral_comp (f := g) hg.aestronglyMeasurable).trans
    ((integral_map hT.aemeasurable hg.aestronglyMeasurable).trans
      (integral_hermite_mul_correlated_gaussianReal hρ m n))

/-- For an isonormal Gaussian process `W` and unit vectors `h₁, h₂ : H` (`‖h₁‖ = 1`, `‖h₂‖ = 1`)
with correlated planar Gaussian joint law,
`∫ ω, H_m(W h₁ ω) * H_n(W h₂ ω) ∂P = if m = n then n! * (inner ℝ h₁ h₂) ^ n else 0`. -/
theorem IsIsonormalProcess.integral_hermite_mul_hermite_of_hasLaw
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {h₁ h₂ : H} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1)
    (hjoint : HasLaw (fun ω ↦ (W h₁ ω, W h₂ ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (p.1, inner ℝ h₁ h₂ * p.1 + Real.sqrt (1 - inner ℝ h₁ h₂ ^ 2) * p.2))) P)
    (m n : ℕ) :
    ∫ ω, aeval (W h₁ ω) (hermite m) * aeval (W h₂ ω) (hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * inner ℝ h₁ h₂ ^ n else 0 := by
  have := hW.isProbabilityMeasure
  have hρ_abs : |inner ℝ h₁ h₂| ≤ 1 := by
    calc |inner ℝ h₁ h₂| ≤ ‖h₁‖ * ‖h₂‖ := abs_real_inner_le_norm h₁ h₂
      _ = 1 := by rw [hh₁, hh₂, mul_one]
  exact hjoint.integral_hermite_mul_hermite_of_correlated (abs_le.mp hρ_abs) m n

end CorrelatedHermite

end ProbabilityTheory
