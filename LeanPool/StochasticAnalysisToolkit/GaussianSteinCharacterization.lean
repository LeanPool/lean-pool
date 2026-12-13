/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Stein's characterization of the standard Gaussian law

A probability measure `μ` on `ℝ` with a finite first moment is the standard Gaussian law if and
only if `∫ (f'(x) - x f(x)) dμ(x) = 0` for every `f` in a class of bounded test functions with
bounded first and second derivatives. The direction "`μ = 𝒩(0, 1)` ⇒" is Gaussian integration
by parts. The converse uses only the functions `ε cos(t ·)` and `ε sin(t ·)` of the class.

## The class of test functions

`steinClass a b c` is the class of the functions `f` that are twice differentiable, with
derivatives `f'`, `f''` given explicitly and `|f| ≤ a`, `|f'| ≤ b`, `|f''| ≤ c`, for arbitrary
constants `a, b, c > 0`. A function of the class is given with its two derivatives, as a triple.

## Main results

* `ProbabilityTheory.eq_gaussianReal_of_integral_steinOperator`: if `μ` has a finite first moment
  and `∫ (f' - x f) dμ = 0` for all `f` in `steinClass a b c`, then `μ = 𝒩(0, 1)`.
* `ProbabilityTheory.integral_steinOperator_eq_zero_iff`: both directions.
* `ProbabilityTheory.map_eq_gaussianReal_iff`: the same for an integrable random variable `Y`:
  `E[f'(Y) - Y f(Y)] = 0` for all `f` in the class if and only if `Y ∼ 𝒩(0, 1)`.

## Proof

Write `φ` for the characteristic function of `μ`; it is `C¹` because `μ` has a first moment, and
`φ'(t) = i E[X e^{itX}]`. The Stein equation for `cos(t ·)` and `sin(t ·)` gives
`E[X cos(tX)] = -t E[sin(tX)]` and `E[X sin(tX)] = t E[cos(tX)]`, so `φ'(t) = -t φ(t)`. Then
`φ(t) e^{t²/2}` has zero derivative, so `φ(t) = e^{-t²/2}`, the characteristic function of
`𝒩(0, 1)`, and `μ = 𝒩(0, 1)` by injectivity of the characteristic function
(`Measure.ext_of_charFun`).

## References

* C. Stein, *A bound for the error in the normal approximation to the distribution of a sum of
  dependent random variables*, Proc. Sixth Berkeley Symp. Math. Statist. Probab. 2 (1972),
  583–602.
* N. Ross, *Fundamentals of Stein's method*, Probab. Surveys 8 (2011) 210–293,
  doi:10.1214/11-PS182, Lemma 2.1 (Stein's lemma); here the converse is proved for the smaller
  class of bounded test functions with bounded first and second derivatives.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

/-- The class of test functions of the Stein characterisation: twice differentiable `f`, with
derivatives `f'`, `f''`, and `|f| ≤ a`, `|f'| ≤ b`, `|f''| ≤ c`. A function of this class is
given with its two derivatives, as the triple `(f, f', f'')`. -/
def steinClass (a b c : ℝ) : Set ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
  {F | (∀ x, HasDerivAt F.1 (F.2.1 x) x) ∧ (∀ x, HasDerivAt F.2.1 (F.2.2 x) x) ∧
    (∀ x, |F.1 x| ≤ a) ∧ (∀ x, |F.2.1 x| ≤ b) ∧ (∀ x, |F.2.2 x| ≤ c)}

private lemma integrable_of_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall h)

private lemma integrable_mul_of_abs_le {μ : Measure ℝ} (hμ : Integrable id μ) {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable (fun x => x * f x) μ := by
  refine (hμ.norm.const_mul C).mono' (continuous_id.mul hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, id, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg x)

/-- `∫ g(x) e^{itx} dμ = ∫ g(x) cos(tx) dμ + i ∫ g(x) sin(tx) dμ`. -/
private lemma integral_mul_exp_eq {μ : Measure ℝ} (g : ℝ → ℝ) (t : ℝ)
    (hc : Integrable (fun x => g x * Real.cos (t * x)) μ)
    (hs : Integrable (fun x => g x * Real.sin (t * x)) μ) :
    ∫ x, (g x : ℂ) * cexp (t * x * I) ∂μ =
      ((∫ x, g x * Real.cos (t * x) ∂μ : ℝ) : ℂ) + ((∫ x, g x * Real.sin (t * x) ∂μ : ℝ) : ℂ) * I
    := by
  have e : (fun x : ℝ => (g x : ℂ) * cexp (t * x * I)) =
      fun x => ((g x * Real.cos (t * x) : ℝ) : ℂ) + ((g x * Real.sin (t * x) : ℝ) : ℂ) * I := by
    funext x
    rw [← ofReal_mul, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    push_cast
    ring
  rw [e, integral_add, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]
  · exact hc.ofReal
  · exact hs.ofReal.mul_const I

/-- **Converse of Stein's characterization of `𝒩(0, 1)`**: if a probability measure `μ` on `ℝ`
with a finite first moment satisfies `∫ (f'(x) - x f(x)) dμ(x) = 0` for every `(f, f', f'')` in
`steinClass a b c` (`a, b, c > 0`), then `μ = 𝒩(0, 1)`. -/
theorem eq_gaussianReal_of_integral_steinOperator {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ F ∈ steinClass a b c, ∫ x, (F.2.1 x - x * F.1 x) ∂μ = 0) :
    μ = gaussianReal 0 1 := by
  set m := min a (min b c) with hm
  have hm0 : 0 < m := lt_min ha (lt_min hb hc)
  -- the two Stein identities for `cos(t ·)` and `sin(t ·)`
  have key (t : ℝ) :
      ∫ x, x * Real.cos (t * x) ∂μ = -t * ∫ x, Real.sin (t * x) ∂μ ∧
        ∫ x, x * Real.sin (t * x) ∂μ = t * ∫ x, Real.cos (t * x) ∂μ := by
    set ε := m / (1 + t ^ 2) with hε
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have hε0 : 0 < ε := div_pos hm0 h1
    have hεa : ε ≤ a := (div_le_self hm0.le (by nlinarith)).trans (min_le_left _ _)
    have hεb : ε * |t| ≤ b := by
      have : ε * |t| ≤ m := by
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ h1]
        nlinarith [sq_abs t, abs_nonneg t, sq_nonneg (|t| - 1)]
      exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεc : ε * t ^ 2 ≤ c := by
      have : ε * t ^ 2 ≤ m := by
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ h1]
        nlinarith
      exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcos (x : ℝ) : HasDerivAt (fun x => Real.cos (t * x)) (-Real.sin (t * x) * t) x := by
      exact ((Real.hasDerivAt_cos (t * x)).comp x
        ((hasDerivAt_id x).const_mul t)).congr_deriv (by simp)
    have hsin (x : ℝ) : HasDerivAt (fun x => Real.sin (t * x)) (Real.cos (t * x) * t) x := by
      exact ((Real.hasDerivAt_sin (t * x)).comp x
        ((hasDerivAt_id x).const_mul t)).congr_deriv (by simp)
    have ic : Integrable (fun x => Real.cos (t * x)) μ :=
      integrable_of_abs_le (by fun_prop) fun x => Real.abs_cos_le_one _
    have is : Integrable (fun x => Real.sin (t * x)) μ :=
      integrable_of_abs_le (by fun_prop) fun x => Real.abs_sin_le_one _
    have ixc : Integrable (fun x => x * Real.cos (t * x)) μ :=
      integrable_mul_of_abs_le hμ (by fun_prop) fun x => Real.abs_cos_le_one _
    have ixs : Integrable (fun x => x * Real.sin (t * x)) μ :=
      integrable_mul_of_abs_le hμ (by fun_prop) fun x => Real.abs_sin_le_one _
    have habs {u v : ℝ} (hu : |u| ≤ 1) (hv : 0 ≤ v) : |v * u| ≤ v := by
      rw [abs_mul, abs_of_nonneg hv]; exact mul_le_of_le_one_right hv hu
    -- `f = ε cos(t ·)`
    have m1 : ((fun x => ε * Real.cos (t * x)), (fun x => -(ε * t) * Real.sin (t * x)),
        (fun x => -(ε * t ^ 2) * Real.cos (t * x))) ∈ steinClass a b c := by
      refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
      · convert (hcos x).const_mul ε using 1; ring
      · convert (hsin x).const_mul (-(ε * t)) using 1; ring
      · exact (habs (Real.abs_cos_le_one _) hε0.le).trans hεa
      · rw [abs_mul, abs_neg, abs_mul, abs_of_pos hε0]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans hεb
      · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hεc
    -- `f = ε sin(t ·)`
    have m2 : ((fun x => ε * Real.sin (t * x)), (fun x => ε * t * Real.cos (t * x)),
        (fun x => -(ε * t ^ 2) * Real.sin (t * x))) ∈ steinClass a b c := by
      refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
      · convert (hsin x).const_mul ε using 1; ring
      · convert (hcos x).const_mul (ε * t) using 1; ring
      · exact (habs (Real.abs_sin_le_one _) hε0.le).trans hεa
      · rw [abs_mul, abs_mul, abs_of_pos hε0]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hεb
      · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans hεc
    have e1 := h _ m1
    have e2 := h _ m2
    rw [integral_sub ((is.const_mul _)) ((ixc.const_mul ε).congr (Filter.Eventually.of_forall
      fun x => by simp only; ring)), integral_const_mul] at e1
    rw [integral_sub ((ic.const_mul _)) ((ixs.const_mul ε).congr (Filter.Eventually.of_forall
      fun x => by simp only; ring)), integral_const_mul] at e2
    have r1 : ∫ x, x * (ε * Real.cos (t * x)) ∂μ = ε * ∫ x, x * Real.cos (t * x) ∂μ := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    have r2 : ∫ x, x * (ε * Real.sin (t * x)) ∂μ = ε * ∫ x, x * Real.sin (t * x) ∂μ := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [r1] at e1
    rw [r2] at e2
    constructor
    · have : ε * (∫ x, x * Real.cos (t * x) ∂μ + t * ∫ x, Real.sin (t * x) ∂μ) = 0 := by
        linear_combination -e1
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hε0.ne'
      · linarith
    · have : ε * (t * ∫ x, Real.cos (t * x) ∂μ - ∫ x, x * Real.sin (t * x) ∂μ) = 0 := by
        linear_combination e2
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hε0.ne'
      · linarith
  -- the characteristic function solves `φ' = -t φ`
  have hL1 : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := by
    rw [Nat.cast_one]; exact memLp_one_iff_integrable.2 hμ
  have hdiff : Differentiable ℝ (charFun μ) :=
    (contDiff_charFun hL1).differentiable (by norm_num)
  have hφ (t : ℝ) : charFun μ t =
      ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) * I := by
    rw [charFun_apply_real]
    have ic : Integrable (fun x => (1 : ℝ) * Real.cos (t * x)) μ :=
      integrable_of_abs_le (by fun_prop) fun x => by simpa using Real.abs_cos_le_one (t * x)
    have is : Integrable (fun x => (1 : ℝ) * Real.sin (t * x)) μ :=
      integrable_of_abs_le (by fun_prop) fun x => by simpa using Real.abs_sin_le_one (t * x)
    simpa using integral_mul_exp_eq (μ := μ) (fun _ => 1) t ic is
  have hderiv (t : ℝ) : deriv (charFun μ) t = -t * charFun μ t := by
    have h1 := iteratedDeriv_charFun (t := t) hL1
    rw [iteratedDeriv_one, pow_one] at h1
    have h2 := integral_mul_exp_eq (μ := μ) (fun x => x) t
      (integrable_mul_of_abs_le hμ (by fun_prop) fun x => Real.abs_cos_le_one _)
      (integrable_mul_of_abs_le hμ (by fun_prop) fun x => Real.abs_sin_le_one _)
    simp only [pow_one] at h1
    rw [h1, h2, hφ t, (key t).1, (key t).2]
    push_cast
    linear_combination ((t : ℂ) * ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ)) * I_sq
  -- so `φ(t) e^{t²/2}` is constant
  set g : ℝ → ℂ := fun t => charFun μ t * cexp (((t ^ 2 / 2 : ℝ)) : ℂ) with hg
  have hE (t : ℝ) : HasDerivAt (fun t : ℝ => cexp (((t ^ 2 / 2 : ℝ)) : ℂ))
      (cexp (((t ^ 2 / 2 : ℝ)) : ℂ) * (t : ℂ)) t := by
    have h0 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    simpa using h0.ofReal_comp.cexp
  have hgd (t : ℝ) : HasDerivAt g 0 t := by
    have := (hdiff t).hasDerivAt.mul (hE t)
    rw [hderiv t] at this
    convert this using 1
    ring
  have hgc : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt) (fun t => (hgd t).deriv) t 0
  have hg0 : g 0 = 1 := by simp [hg]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have ht := hgc t
  rw [hg0, hg] at ht
  simp only at ht
  rw [charFun_gaussianReal, ← mul_right_inj' (exp_ne_zero (((t ^ 2 / 2 : ℝ)) : ℂ)), mul_comm, ht,
    ← exp_add]
  push_cast
  ring_nf
  simp

/-- **Stein's characterization of `𝒩(0, 1)`**: a probability measure `μ` on `ℝ`
with a finite first moment is `𝒩(0, 1)` if and only if `∫ (f'(x) - x f(x)) dμ(x) = 0` for every
`(f, f', f'')` in `steinClass a b c` (any `a, b, c > 0`). -/
theorem integral_steinOperator_eq_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ F ∈ steinClass a b c, ∫ x, (F.2.1 x - x * F.1 x) ∂μ = 0) ↔ μ = gaussianReal 0 1 := by
  refine ⟨eq_gaussianReal_of_integral_steinOperator hμ ha hb hc, ?_⟩
  rintro rfl ⟨f, f', f''⟩ ⟨hf, hf', hfa, hfb, -⟩
  have hN : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have cf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hd : deriv f = f' := funext fun x => (hf x).deriv
  have hxf := integrable_mul_of_abs_le hN cf hfa
  have hf'i : Integrable f' (gaussianReal 0 1) := integrable_of_abs_le cf' hfb
  rw [integral_sub hf'i hxf, TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal f
    (fun x => (hf x).differentiableAt) hxf (hd ▸ hf'i), hd, sub_self]

/-- **Stein's characterization of `𝒩(0, 1)`, for a random variable**: an integrable real random
variable `Y` is `𝒩(0, 1)` if and only if `E[f'(Y) - Y f(Y)] = 0` for every `(f, f', f'')` in
`steinClass a b c` (any `a, b, c > 0`). -/
theorem map_eq_gaussianReal_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (hYi : Integrable Y P) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ F ∈ steinClass a b c, ∫ ω, (F.2.1 (Y ω) - Y ω * F.1 (Y ω)) ∂P = 0) ↔
      P.map Y = gaussianReal 0 1 := by
  have hμ : Integrable id (P.map Y) := (integrable_map_measure
    aestronglyMeasurable_id hY.aemeasurable).2 hYi
  rw [← integral_steinOperator_eq_zero_iff hμ ha hb hc]
  refine forall₂_congr fun F hF => ?_
  have cf : Continuous F.1 := continuous_iff_continuousAt.2 fun x => (hF.1 x).continuousAt
  have cf' : Continuous F.2.1 :=
    continuous_iff_continuousAt.2 fun x => (hF.2.1 x).continuousAt
  rw [integral_map hY.aemeasurable (by fun_prop)]

end ProbabilityTheory
