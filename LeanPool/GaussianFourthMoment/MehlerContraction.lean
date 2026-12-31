/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/MehlerContraction.lean
-/

public import LeanPool.GaussianFourthMoment.NourdinPeccati
public import LeanPool.GaussianFourthMoment.SteinWeight

import LeanPool.GaussianFourthMoment.HermiteSobolev
import LeanPool.GaussianFourthMoment.PolynomialHypercontractivity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# An `Lᵖ` bound for the operator `-D L⁻¹`

This file proves that the `Lᵖ` norm of `-D L⁻¹ F` is at most that of `D F`, for `1 ≤ p` finite,
where `D` is the Malliavin derivative and `L` the Ornstein–Uhlenbeck operator of an isonormal
Gaussian process over a complete space. In finite dimension the operator is written as a time
average of a vector-valued Mehler semigroup. The general case follows by projection onto finitely
many coordinates and Fatou's lemma.

## Main declarations

* `GaussianFourthMoment.measurePreserving_piGaussianRot`: invariance under rotations of the product
  of two copies of the Gaussian measure on `ι → ℝ`.
* `GaussianFourthMoment.piMehlerVec`: the vector-valued Mehler semigroup.
* `GaussianFourthMoment.eLpNorm_malliavinDeriv_pseudoInvOU_vec_le`: the bound in finite dimension.
* `GaussianFourthMoment.isonormalNegDerivPseudoInvOU_contraction_lp`: the bound for an isonormal
  Gaussian process.

## References

* I. Nourdin and G. Peccati (2009), *Stein's method on Wiener chaos*, Probab. Theory Relat. Fields
  145, 75–118, Lemma 3.5.
* I. Nourdin and G. Peccati (2012), *Normal Approximations with Malliavin Calculus*,
  Cambridge University Press, Proposition 2.9.4.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace GaussianFourthMoment

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### 1. Gaussian Rotation Invariance and Vector-Valued Mehler Contraction -/

section MehlerContraction

/-- **Gaussian rotation invariance**: for any `a, b : ℝ` with `a ^ 2 + b ^ 2 = 1`, the planar
rotation `(x, y) ↦ (a • x + b • y, -b • x + a • y)` preserves the product standard Gaussian
measure `γ^[ι] × γ^[ι]`. -/
theorem measurePreserving_piGaussianRot {ι : Type*} [Fintype ι] {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) ↦ (a • p.1 + b • p.2, -b • p.1 + a • p.2))
      (γ^[ι].prod γ^[ι]) (γ^[ι].prod γ^[ι]) := by
  have hmeas : Measurable
      (fun p : (ι → ℝ) × (ι → ℝ) ↦ (a • p.1 + b • p.2, -b • p.1 + a • p.2)) := by
    fun_prop
  refine ⟨hmeas, ?_⟩
  set γE := stdGaussian (EuclideanSpace ℝ ι)
  let Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    ContinuousLinearMap.prod
      (a • ContinuousLinearMap.fst ℝ _ _ + b • ContinuousLinearMap.snd ℝ _ _)
      ((-b) • ContinuousLinearMap.fst ℝ _ _ + a • ContinuousLinearMap.snd ℝ _ _)
  have hΦ_std : (γE.prod γE).map Φ = γE.prod γE := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
    let L₁ : StrongDual ℝ (EuclideanSpace ℝ ι) := L.comp (.inl ℝ _ _)
    let L₂ : StrongDual ℝ (EuclideanSpace ℝ ι) := L.comp (.inr ℝ _ _)
    have hinl : (L.comp Φ).comp (.inl ℝ _ _) = a • L₁ + (-b) • L₂ := by
      ext x
      have hx : Φ (x, 0) = a • (x, 0) + (-b) • (0, x) := by
        ext <;> simp [Φ]
      change L (Φ (x, 0)) = a * L (x, 0) + (-b) * L (0, x)
      rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hinr : (L.comp Φ).comp (.inr ℝ _ _) = b • L₁ + a • L₂ := by
      ext x
      have hx : Φ (0, x) = b • (x, 0) + a • (0, x) := by
        ext <;> simp [Φ]
      change L (Φ (0, x)) = b * L (x, 0) + a * L (0, x)
      rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hinl, hinr, charFunDual_stdGaussian, charFunDual_stdGaussian,
      charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    have hns : ‖a • L₁ + (-b) • L₂‖ ^ 2 + ‖b • L₁ + a • L₂‖ ^ 2 = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
      rw [← D.norm_map (a • L₁ + (-b) • L₂), ← D.norm_map (b • L₁ + a • L₂),
        ← D.norm_map L₁, ← D.norm_map L₂, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow,
        sq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]
      linear_combination (‖D L₁‖ ^ 2 + ‖D L₂‖ ^ 2) * hab
    have hnsC : (((‖a • L₁ + (-b) • L₂‖ : ℂ) ^ 2) + ((‖b • L₁ + a • L₂‖ : ℂ) ^ 2)) =
        ((‖L₁‖ : ℂ) ^ 2) + ((‖L₂‖ : ℂ) ^ 2) := by exact_mod_cast hns
    change -((‖a • L₁ + (-b) • L₂‖ : ℂ) ^ 2) / 2 + -((‖b • L₁ + a • L₂‖ : ℂ) ^ 2) / 2 =
        -((‖L₁‖ : ℂ) ^ 2) / 2 + -((‖L₂‖ : ℂ) ^ 2) / 2
    linear_combination -hnsC / 2
  have htoLp : (γ^[ι].prod γ^[ι]).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) =
      γE.prod γE := by
    rw [← Measure.map_prod_map γ^[ι] γ^[ι] (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  have hofLp : (γE.prod γE).map (Prod.map WithLp.ofLp WithLp.ofLp) = γ^[ι].prod γ^[ι] := by
    rw [← htoLp, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, Prod.map_map]
  have hfactor : (fun p : (ι → ℝ) × (ι → ℝ) ↦ (a • p.1 + b • p.2, -b • p.1 + a • p.2)) =
      (Prod.map WithLp.ofLp WithLp.ofLp ∘ Φ) ∘ Prod.map (WithLp.toLp 2) (WithLp.toLp 2) := by
    ext p i <;> simp [Φ]
  rw [hfactor, ← Measure.map_map (by fun_prop) (by fun_prop), htoLp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hΦ_std, hofLp]

/-- Vector-valued Mehler semigroup `(P_t u)(x) = ∫ u(e^{-t} x + √(1 - e^{-2t}) y) dγ^ι(y)` on
the finite-dimensional Gaussian space `ι → ℝ`. -/
def piMehlerVec {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t : ℝ) (u : (ι → ℝ) → H) (x : ι → ℝ) : H :=
  ∫ y : ι → ℝ, u (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂γ^[ι]

/-- Pointwise evaluation of `GaussianFourthMoment.piMehlerVec`. -/
@[simp, grind =]
theorem piMehlerVec_apply {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t : ℝ) (u : (ι → ℝ) → H) (x : ι → ℝ) :
    piMehlerVec t u x =
      ∫ y : ι → ℝ, u (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂γ^[ι] := by
  rfl

private lemma exp_neg_sq_add_sqrt_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 = 1 := by
  have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
  have ha2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linarith [Real.sq_sqrt ht1]

private lemma measurePreserving_piGaussianMix {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) ↦
        Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)
      (γ^[ι].prod γ^[ι]) γ^[ι] :=
  measurePreserving_fst.comp (measurePreserving_piGaussianRot (exp_neg_sq_add_sqrt_sq ht))

private lemma stronglyMeasurable_piMehlerVec_uncurry {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {u : (ι → ℝ) → H} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun p : ℝ × (ι → ℝ) ↦ piMehlerVec p.1 u p.2) := by
  have hφ : Continuous (fun q : (ℝ × (ι → ℝ)) × (ι → ℝ) ↦
      Real.exp (-q.1.1) • q.1.2 + Real.sqrt (1 - Real.exp (-2 * q.1.1)) • q.2) := by
    fun_prop
  exact (hu.comp_measurable hφ.measurable).integral_prod_right'

private lemma eNorm_integral_rpow_le_lintegral_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ‖∫ a, f a ∂μ‖ₑ ^ p ≤ ∫⁻ a, ‖f a‖ₑ ^ p ∂μ := by
  have hp_pos : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have h1 : ‖∫ a, f a ∂μ‖ₑ ≤ eLpNorm f 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf]; exact eNorm_integral_le_lintegral_eNorm _
  have h3 := ENNReal.rpow_le_rpow (h1.trans (eLpNorm_le_eLpNorm_of_exponent_le hq1)) hp_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one] at h3
  exact h3

private lemma lintegral_rpow_eNorm_le_of_eLpNorm_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p) {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hle : eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm g (ENNReal.ofReal p) μ) :
    ∫⁻ a, ‖f a‖ₑ ^ p ∂μ ≤ ∫⁻ a, ‖g a‖ₑ ^ p ∂μ := by
  have hp_pos : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp_pos.le] at hle
  have hpow := ENNReal.rpow_le_rpow hle hp_pos.le
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  exact hpow

private lemma eLpNorm_piMehlerVec_le_of_stronglyMeasurable {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℝ} (ht : 0 ≤ t) {p : ℝ} (hp : 1 ≤ p)
    {u : (ι → ℝ) → H} (hu : StronglyMeasurable u) :
    eLpNorm (piMehlerVec t u) (ENNReal.ofReal p) γ^[ι] ≤
      eLpNorm u (ENNReal.ofReal p) γ^[ι] := by
  have hp_pos : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := by positivity
  set a : ℝ := Real.exp (-t)
  set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hφ_cont : Continuous (fun q : (ι → ℝ) × (ι → ℝ) ↦ a • q.1 + b • q.2) := by fun_prop
  have hu_comp : StronglyMeasurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ u (a • q.1 + b • q.2)) :=
    hu.comp_measurable hφ_cont.measurable
  have hP_sm : StronglyMeasurable (piMehlerVec t u) := hu_comp.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hP_sm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x, ‖piMehlerVec t u x‖ₑ ^ p ∂γ^[ι]
      ≤ ∫⁻ x, ∫⁻ y, ‖u (a • x + b • y)‖ₑ ^ p ∂γ^[ι] ∂γ^[ι] :=
        lintegral_mono fun x ↦ eNorm_integral_rpow_le_lintegral_rpow hp
          (hu.comp_measurable (by fun_prop)).aestronglyMeasurable
    _ = ∫⁻ q, ‖u (a • q.1 + b • q.2)‖ₑ ^ p ∂(γ^[ι].prod γ^[ι]) :=
        (lintegral_prod _ (hu_comp.eNorm.pow_const p).aemeasurable).symm
    _ = ∫⁻ z, ‖u z‖ₑ ^ p ∂γ^[ι] :=
        (measurePreserving_piGaussianMix (ι := ι) ht).lintegral_comp (hu.eNorm.pow_const p)

end MehlerContraction

/-! ### 2. Finite-Dimensional `Lᵖ` Contraction for `D (-L⁻¹)` -/

section FinDimContraction

private def expProbMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-t)))

private lemma isProbabilityMeasure_expProbMeasure : IsProbabilityMeasure expProbMeasure := by
  refine ⟨?_⟩
  rw [expProbMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private lemma ae_pos_expProbMeasure : ∀ᵐ t ∂expProbMeasure, (0 : ℝ) < t := by
  rw [expProbMeasure, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht _
  exact ht

private lemma integral_exp_neg_nat_expProbMeasure (k : ℕ) :
    ∫ t, Real.exp (-(k : ℝ) * t) ∂expProbMeasure = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  rw [expProbMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : ℝ ↦ (ENNReal.ofReal (Real.exp (-t))).toReal • Real.exp (-(k : ℝ) * t)) =
      fun t : ℝ ↦ Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
    ext t
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hcongr]
  have hc : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s ↦ Real.exp (-s)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hsub
  exact hsub

private lemma measurePreserving_piNeg {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun y : ι → ℝ ↦ -y) γ^[ι] γ^[ι] := by
  have hmeas : Measurable (fun y : ι → ℝ ↦ -y) :=
    measurable_pi_iff.mpr fun i ↦ (@measurable_pi_apply ι (fun _ ↦ ℝ) _ i).neg
  refine ⟨hmeas, ?_⟩
  have hmap : γ^[ι].map (fun y : ι → ℝ ↦ -y) =
      Measure.pi (fun _ : ι ↦ (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun z : ℝ ↦ -z)) := by
    have hfun : (fun y : ι → ℝ ↦ -y) = fun y i ↦ -y i := rfl
    rw [hfun, ← Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable]
  rw [hmap]
  congr 1; ext i
  rw [gaussianReal_map_neg, neg_zero]

private lemma measurePreserving_piGaussianSym {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2,
         Real.sqrt (1 - Real.exp (-2 * t)) • p.1 - Real.exp (-t) • p.2))
      (γ^[ι].prod γ^[ι]) (γ^[ι].prod γ^[ι]) := by
  set a : ℝ := Real.exp (-t)
  set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hab : a ^ 2 + (-b) ^ 2 = 1 := by
    rw [neg_sq]; exact exp_neg_sq_add_sqrt_sq ht
  have h1 := measurePreserving_piGaussianRot (ι := ι) hab
  have h2 : MeasurePreserving (Prod.map (id : (ι → ℝ) → (ι → ℝ)) (fun y : ι → ℝ ↦ -y))
      (γ^[ι].prod γ^[ι]) (γ^[ι].prod γ^[ι]) :=
    (MeasurePreserving.id γ^[ι]).prod (measurePreserving_piNeg (ι := ι))
  have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦ (a • p.1 + (-b) • p.2, -(-b) • p.1 + a • p.2)) ∘
      Prod.map (id : (ι → ℝ) → (ι → ℝ)) (fun y : ι → ℝ ↦ -y) =
      fun p : (ι → ℝ) × (ι → ℝ) ↦ (a • p.1 + b • p.2, b • p.1 - a • p.2) := by
    ext p i <;> simp [sub_eq_add_neg]
  simpa only [heq] using h1.comp h2

private lemma piMehlerVec_hermitePiFun {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    (b : ι → ℕ) (x : ι → ℝ) :
    piMehlerVec t (hermitePiFun b) x =
      Real.exp (-((multiIndexDeg b : ℕ) : ℝ) * t) * hermitePiFun b x := by
  set a : ℝ := Real.exp (-t)
  set c : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  rw [piMehlerVec_apply]
  have hprod_fn : (fun y : ι → ℝ ↦ hermitePiFun b (a • x + c • y)) =
      fun y : ι → ℝ ↦ ∏ i : ι,
        aeval (a * x i + c * y i) (Polynomial.hermite (b i)) /
          Real.sqrt ((b i).factorial : ℝ) := by
    ext y; rw [hermitePiFun_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [a, c]
  rw [hprod_fn, integral_fintype_prod_eq_prod
    (fun (i : ι) (y : ℝ) ↦ aeval (a * x i + c * y) (Polynomial.hermite (b i)) /
      Real.sqrt ((b i).factorial : ℝ))
    (μ := fun _ : ι ↦ (gaussianReal (0 : ℝ) (1 : ℝ≥0)))]
  have hfac : ∀ i : ι,
      (∫ y : ℝ, aeval (a * x i + c * y) (Polynomial.hermite (b i)) /
          Real.sqrt ((b i).factorial : ℝ) ∂gaussianReal 0 1) =
        Real.exp (-(b i : ℝ) * t) *
          (aeval (x i) (Polynomial.hermite (b i)) / Real.sqrt ((b i).factorial : ℝ)) := by
    intro i
    rw [integral_div,
      show (∫ y : ℝ, aeval (a * x i + c * y) (Polynomial.hermite (b i)) ∂gaussianReal 0 1) =
          TauCeti.Probability.mehler t (fun z ↦ aeval z (Polynomial.hermite (b i))) (x i) by
        rw [TauCeti.Probability.mehler_def],
      mehler_aeval_hermite (b i) ht (x i), mul_div_assoc]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, ← hermitePiFun_apply]
  congr 1
  rw [← Real.exp_sum, multiIndexDeg_apply]
  congr 1
  simp only [Nat.cast_sum, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

private lemma eLpNorm_expIntegral_piMehlerVec_le {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p : ℝ} (hp : 1 ≤ p)
    {u : (ι → ℝ) → H} (hu : StronglyMeasurable u) :
    eLpNorm (fun x ↦ ∫ t, piMehlerVec t u x ∂expProbMeasure) (ENNReal.ofReal p) γ^[ι] ≤
      eLpNorm u (ENNReal.ofReal p) γ^[ι] := by
  have := isProbabilityMeasure_expProbMeasure
  have hp_pos : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hP_sm : StronglyMeasurable (fun q : ℝ × (ι → ℝ) ↦ piMehlerVec q.1 u q.2) :=
    stronglyMeasurable_piMehlerVec_uncurry hu
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        hP_sm.integral_prod_left'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have ht_le : ∀ᵐ t ∂expProbMeasure,
      ∫⁻ x, ‖piMehlerVec t u x‖ₑ ^ p ∂γ^[ι] ≤ ∫⁻ x, ‖u x‖ₑ ^ p ∂γ^[ι] := by
    filter_upwards [ae_pos_expProbMeasure] with t ht
    exact lintegral_rpow_eNorm_le_of_eLpNorm_le hp
      (hP_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hu.aestronglyMeasurable (eLpNorm_piMehlerVec_le_of_stronglyMeasurable ht.le hp hu)
  have hP_swap : StronglyMeasurable (fun q : (ι → ℝ) × ℝ ↦ piMehlerVec q.2 u q.1) :=
    hP_sm.comp_measurable measurable_swap
  calc ∫⁻ x, ‖∫ t, piMehlerVec t u x ∂expProbMeasure‖ₑ ^ p ∂γ^[ι]
      ≤ ∫⁻ x, ∫⁻ t, ‖piMehlerVec t u x‖ₑ ^ p ∂expProbMeasure ∂γ^[ι] :=
        lintegral_mono fun x ↦ eNorm_integral_rpow_le_lintegral_rpow hp
          (hP_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    _ = ∫⁻ t, ∫⁻ x, ‖piMehlerVec t u x‖ₑ ^ p ∂γ^[ι] ∂expProbMeasure :=
        lintegral_lintegral_swap (hP_swap.eNorm.pow_const p).aemeasurable
    _ ≤ ∫⁻ _t, (∫⁻ x, ‖u x‖ₑ ^ p ∂γ^[ι]) ∂expProbMeasure := lintegral_mono_ae ht_le
    _ = ∫⁻ x, ‖u x‖ₑ ^ p ∂γ^[ι] := by rw [lintegral_const, measure_univ, mul_one]

private lemma memLp_two_expIntegral_piMehlerVec {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ} (hg_sm : StronglyMeasurable g) (hg_lp : MemLp g 2 γ^[ι]) :
    MemLp (fun x ↦ ∫ t, piMehlerVec t g x ∂expProbMeasure) 2 γ^[ι] := by
  have := isProbabilityMeasure_expProbMeasure
  have hle := eLpNorm_expIntegral_piMehlerVec_le (p := 2) (by norm_num) hg_sm
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hle
  exact (memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).2
    (hle.trans_lt hg_lp.eLpNorm_lt_top)

private lemma integral_hermitePiFun_mul_piMehlerVec {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {g : (ι → ℝ) → ℝ} (hg_lp : MemLp g 2 γ^[ι]) (b : ι → ℕ) :
    ∫ x, hermitePiFun b x * piMehlerVec t g x ∂γ^[ι] =
      Real.exp (-((multiIndexDeg b : ℕ) : ℝ) * t) * ∫ x, hermitePiFun b x * g x ∂γ^[ι] := by
  set a : ℝ := Real.exp (-t)
  set c : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hb_lp : MemLp (hermitePiFun b) 2 γ^[ι] :=
    (isAdmissibleObservable_hermitePiFun b).memLp_two_pi_gaussianReal
  have hF_lp1 : MemLp (fun q : (ι → ℝ) × (ι → ℝ) ↦ hermitePiFun b q.1) 2 (γ^[ι].prod γ^[ι]) :=
    hb_lp.comp_measurePreserving measurePreserving_fst
  have hF_lp2 : MemLp (fun q : (ι → ℝ) × (ι → ℝ) ↦ g (a • q.1 + c • q.2)) 2
      (γ^[ι].prod γ^[ι]) :=
    hg_lp.comp_measurePreserving (measurePreserving_piGaussianMix ht)
  have hjoint : Integrable (fun q : (ι → ℝ) × (ι → ℝ) ↦ hermitePiFun b q.1 * g (a • q.1 + c • q.2))
      (γ^[ι].prod γ^[ι]) :=
    hF_lp1.integrable_mul hF_lp2
  have hstep1 : ∫ x, hermitePiFun b x * piMehlerVec t g x ∂γ^[ι] =
      ∫ q, hermitePiFun b q.1 * g (a • q.1 + c • q.2) ∂(γ^[ι].prod γ^[ι]) := by
    rw [integral_prod _ hjoint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [piMehlerVec_apply, integral_const_mul])
  have hsym := measurePreserving_piGaussianSym (ι := ι) ht
  have hab : a ^ 2 + c ^ 2 = 1 := exp_neg_sq_add_sqrt_sq ht
  have hlin_id : ∀ q : (ι → ℝ) × (ι → ℝ),
      a • (a • q.1 + c • q.2) + c • (c • q.1 - a • q.2) = q.1 := by
    intro q; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination q.1 i * hab
  have hstep2 : ∫ q, hermitePiFun b q.1 * g (a • q.1 + c • q.2) ∂(γ^[ι].prod γ^[ι]) =
      ∫ q, hermitePiFun b (a • q.1 + c • q.2) * g q.1 ∂(γ^[ι].prod γ^[ι]) := by
    have hjoint_map : AEStronglyMeasurable
        (fun q : (ι → ℝ) × (ι → ℝ) ↦ hermitePiFun b q.1 * g (a • q.1 + c • q.2))
        ((γ^[ι].prod γ^[ι]).map fun p : (ι → ℝ) × (ι → ℝ) ↦
          (a • p.1 + c • p.2, c • p.1 - a • p.2)) := by
      rw [hsym.map_eq]; exact hjoint.aestronglyMeasurable
    have hmap := integral_map hsym.measurable.aemeasurable hjoint_map
    rw [hsym.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [hlin_id q]
  have hjoint2 : Integrable
      (fun q : (ι → ℝ) × (ι → ℝ) ↦ hermitePiFun b (a • q.1 + c • q.2) * g q.1)
      (γ^[ι].prod γ^[ι]) :=
    (hb_lp.comp_measurePreserving (measurePreserving_piGaussianMix ht)).integrable_mul
      (hg_lp.comp_measurePreserving measurePreserving_fst)
  rw [hstep1, hstep2, integral_prod _ hjoint2]
  have hstep3 : ∀ x : ι → ℝ,
      (∫ y, hermitePiFun b (a • x + c • y) * g x ∂γ^[ι]) =
        Real.exp (-((multiIndexDeg b : ℕ) : ℝ) * t) * (hermitePiFun b x * g x) := by
    intro x
    rw [integral_mul_const, ← piMehlerVec_apply, piMehlerVec_hermitePiFun ht b x, mul_assoc]
  simp_rw [hstep3, integral_const_mul]

private lemma expIntegral_piMehlerVec_repr {ι : Type*} [Fintype ι]
    (g : Lp ℝ 2 γ^[ι]) {g' : (ι → ℝ) → ℝ} (hg'_sm : StronglyMeasurable g')
    (hg'_ae : ⇑g =ᵐ[γ^[ι]] g') (b : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr
        ((memLp_two_expIntegral_piMehlerVec hg'_sm ((Lp.memLp g).ae_eq hg'_ae)).toLp
          (fun x ↦ ∫ t, piMehlerVec t g' x ∂expProbMeasure)) b =
      ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ * (TauCeti.gaussianHermitePiBasis ℝ ι).repr g b := by
  have := isProbabilityMeasure_expProbMeasure
  have hg'_lp : MemLp g' 2 γ^[ι] := (Lp.memLp g).ae_eq hg'_ae
  have hb_lp : MemLp (hermitePiFun b) 2 γ^[ι] :=
    (isAdmissibleObservable_hermitePiFun b).memLp_two_pi_gaussianReal
  have hP_sm : StronglyMeasurable (fun q : ℝ × (ι → ℝ) ↦ piMehlerVec q.1 g' q.2) :=
    stronglyMeasurable_piMehlerVec_uncurry hg'_sm
  have hjoint : Integrable
      (fun q : ℝ × (ι → ℝ) ↦ hermitePiFun b q.2 * piMehlerVec q.1 g' q.2)
      (expProbMeasure.prod γ^[ι]) := by
    have hb_sm : StronglyMeasurable (hermitePiFun b) :=
      (isAdmissibleObservable_hermitePiFun b).contDiff.continuous.stronglyMeasurable
    have hsm_prod : StronglyMeasurable
        (fun q : ℝ × (ι → ℝ) ↦ hermitePiFun b q.2 * piMehlerVec q.1 g' q.2) :=
      (hb_sm.comp_measurable measurable_snd).mul hP_sm
    refine ⟨hsm_prod.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm_prod.eNorm.aemeasurable]
    have hbound : ∀ᵐ t ∂expProbMeasure,
        ∫⁻ x, ‖hermitePiFun b x * piMehlerVec t g' x‖ₑ ∂γ^[ι] ≤
          eLpNorm (hermitePiFun b) 2 γ^[ι] * eLpNorm g' 2 γ^[ι] := by
      filter_upwards [ae_pos_expProbMeasure] with t ht
      have hPt_sm : StronglyMeasurable (piMehlerVec t g') :=
        hP_sm.comp_measurable (measurable_const.prodMk measurable_id)
      have hPt_le :=
        eLpNorm_piMehlerVec_le_of_stronglyMeasurable ht.le (p := 2) (by norm_num) hg'_sm
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hPt_le
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq γ^[ι]
        (p := 2) (q := 2) (by constructor <;> norm_num)
        hb_lp.aestronglyMeasurable.eNorm hPt_sm.eNorm.aemeasurable
      have heq_cs : ∫⁻ x, ‖hermitePiFun b x * piMehlerVec t g' x‖ₑ ∂γ^[ι] =
          ∫⁻ x, (fun y ↦ ‖hermitePiFun b y‖ₑ) x * (fun y ↦ ‖piMehlerVec t g' y‖ₑ) x ∂γ^[ι] := by
        refine lintegral_congr fun x ↦ ?_; exact eNorm_mul _ _
      rw [heq_cs]
      refine hcs.trans ?_
      have hlp_b : (∫⁻ x, ‖hermitePiFun b x‖ₑ ^ (2 : ℝ) ∂γ^[ι]) ^ (1 / (2 : ℝ)) =
          eLpNorm (hermitePiFun b) 2 γ^[ι] := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
          hb_lp.aestronglyMeasurable, ENNReal.toReal_ofNat]
      have hlp_Pt : (∫⁻ x, ‖piMehlerVec t g' x‖ₑ ^ (2 : ℝ) ∂γ^[ι]) ^ (1 / (2 : ℝ)) =
          eLpNorm (piMehlerVec t g') 2 γ^[ι] := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
          hPt_sm.aestronglyMeasurable, ENNReal.toReal_ofNat]
      rw [hlp_b, hlp_Pt]
      exact mul_le_mul_right hPt_le _
    calc ∫⁻ t, ∫⁻ x, ‖hermitePiFun b x * piMehlerVec t g' x‖ₑ ∂γ^[ι] ∂expProbMeasure
        ≤ ∫⁻ _t, (eLpNorm (hermitePiFun b) 2 γ^[ι] * eLpNorm g' 2 γ^[ι]) ∂expProbMeasure :=
          lintegral_mono_ae hbound
      _ = eLpNorm (hermitePiFun b) 2 γ^[ι] * eLpNorm g' 2 γ^[ι] := by
          rw [lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.mul_lt_top hb_lp.eLpNorm_lt_top hg'_lp.eLpNorm_lt_top
  rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  have hcoe : ∫ x, hermitePiFun b x *
      ((memLp_two_expIntegral_piMehlerVec hg'_sm ((Lp.memLp g).ae_eq hg'_ae)).toLp
        (fun x ↦ ∫ t, piMehlerVec t g' x ∂expProbMeasure)) x ∂γ^[ι] =
      ∫ x, hermitePiFun b x * (∫ t, piMehlerVec t g' x ∂expProbMeasure) ∂γ^[ι] :=
    integral_congr_ae
      ((memLp_two_expIntegral_piMehlerVec hg'_sm ((Lp.memLp g).ae_eq hg'_ae)).coeFn_toLp.mono
        fun x hx ↦ by dsimp only; rw [hx])
  have hswap : ∫ x, hermitePiFun b x * (∫ t, piMehlerVec t g' x ∂expProbMeasure) ∂γ^[ι] =
      ∫ t, (∫ x, hermitePiFun b x * piMehlerVec t g' x ∂γ^[ι]) ∂expProbMeasure := by
    have h1 : ∫ x, hermitePiFun b x * (∫ t, piMehlerVec t g' x ∂expProbMeasure) ∂γ^[ι] =
        ∫ x, ∫ t, hermitePiFun b x * piMehlerVec t g' x ∂expProbMeasure ∂γ^[ι] :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (integral_const_mul _ _).symm)
    rw [h1, ← integral_prod_symm _ hjoint, integral_prod _ hjoint]
  rw [hcoe, hswap]
  have hinner : (fun t : ℝ ↦ ∫ x, hermitePiFun b x * piMehlerVec t g' x ∂γ^[ι]) =ᵐ[expProbMeasure]
      fun t : ℝ ↦ Real.exp (-((multiIndexDeg b : ℕ) : ℝ) * t) *
        ∫ x, hermitePiFun b x * g' x ∂γ^[ι] := by
    filter_upwards [ae_pos_expProbMeasure] with t ht
    exact integral_hermitePiFun_mul_piMehlerVec ht.le hg'_lp b
  rw [integral_congr_ae hinner, integral_mul_const, integral_exp_neg_nat_expProbMeasure,
    gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  congr 1
  exact integral_congr_ae (hg'_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])

/-- **Finite-dimensional `Lᵖ` contraction for `D (-L⁻¹)`**: for any orthonormal tuple
`e : Fin N → H`, any `f ∈ InMalliavinSobolev` on `γ^[Fin N]`, and any `1 ≤ p`,
`‖∑ i, malliavinDeriv (pseudoInvOU (Fin N) f) i • e i‖_{Lᵖ} ≤ ‖∑ i, malliavinDeriv f i • e i‖_{Lᵖ}`.
-/
theorem eLpNorm_malliavinDeriv_pseudoInvOU_vec_le {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e : Fin N → H} (he : Orthonormal ℝ e)
    {f : Lp ℝ 2 γ^[Fin N]} (hf : InMalliavinSobolev f) {p : ℝ} (hp : 1 ≤ p)
    (hu : MemLp (fun x ↦ ∑ i : Fin N, malliavinDeriv f i x • e i) (ENNReal.ofReal p) γ^[Fin N]) :
    MemLp (fun x ↦ ∑ i : Fin N, malliavinDeriv (pseudoInvOU (Fin N) f) i x • e i)
        (ENNReal.ofReal p) γ^[Fin N] ∧
      eLpNorm (fun x ↦ ∑ i : Fin N, malliavinDeriv (pseudoInvOU (Fin N) f) i x • e i)
          (ENNReal.ofReal p) γ^[Fin N] ≤
        eLpNorm (fun x ↦ ∑ i : Fin N, malliavinDeriv f i x • e i)
          (ENNReal.ofReal p) γ^[Fin N] := by
  have := isProbabilityMeasure_expProbMeasure
  have hp_pos : 0 < p := by linarith
  let u_i' : Fin N → (Fin N → ℝ) → ℝ := fun i ↦
    (Lp.aestronglyMeasurable (malliavinDeriv f i)).mk (malliavinDeriv f i)
  have hu_i'_sm : ∀ i, StronglyMeasurable (u_i' i) := fun i ↦
    (Lp.aestronglyMeasurable (malliavinDeriv f i)).stronglyMeasurable_mk
  have hu_i'_ae : ∀ i, ⇑(malliavinDeriv f i) =ᵐ[γ^[Fin N]] u_i' i := fun i ↦
    (Lp.aestronglyMeasurable (malliavinDeriv f i)).ae_eq_mk
  let u' : (Fin N → ℝ) → H := fun x ↦ ∑ i : Fin N, u_i' i x • e i
  have hu'_sm : StronglyMeasurable u' :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hu_i'_sm i).smul_const (e i)
  have hu'_ae : (fun x ↦ ∑ i : Fin N, malliavinDeriv f i x • e i) =ᵐ[γ^[Fin N]] u' := by
    filter_upwards [ae_all_iff.mpr hu_i'_ae] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
  let v' : (Fin N → ℝ) → H := fun x ↦ ∫ t, piMehlerVec t u' x ∂expProbMeasure
  have hv'_le : eLpNorm v' (ENNReal.ofReal p) γ^[Fin N] ≤
      eLpNorm u' (ENNReal.ofReal p) γ^[Fin N] :=
    eLpNorm_expIntegral_piMehlerVec_le hp hu'_sm
  have hv'_decomp : v' =ᵐ[γ^[Fin N]]
      fun x ↦ ∑ i : Fin N, (∫ t, piMehlerVec t (u_i' i) x ∂expProbMeasure) • e i := by
    have hite := orthonormal_iff_ite.mp he
    have hinner_u' : ∀ (i : Fin N) (z : Fin N → ℝ), innerSL ℝ (e i) (u' z) = u_i' i z := by
      intro i z
      rw [innerSL_apply_apply, inner_sum]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by
          rw [real_inner_smul_right, hite i j, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj,
            mul_zero])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
        real_inner_smul_right, hite i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    let Pe : H →L[ℝ] H := ∑ i : Fin N, (innerSL ℝ (e i)).smulRight (e i)
    have hPe_u' : ∀ z : Fin N → ℝ, Pe (u' z) = u' z := fun z ↦ by
      simp only [Pe, sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner_u' i z]
    have hu'_int : Integrable u' γ^[Fin N] :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (((Lp.memLp (malliavinDeriv f i)).integrable one_le_two).congr
          (hu_i'_ae i)).smul_const (e i)
    have hcomp_swap :
        Integrable (fun q : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦
          u' (Real.exp (-q.1.2) • q.1.1 + Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2))
          ((γ^[Fin N].prod expProbMeasure).prod γ^[Fin N]) := by
      have hφ : Continuous (fun q : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦
          Real.exp (-q.1.2) • q.1.1 + Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2) := by fun_prop
      have hsm : StronglyMeasurable (fun q : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦
          u' (Real.exp (-q.1.2) • q.1.1 + Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2)) :=
        hu'_sm.comp_measurable hφ.measurable
      refine ⟨hsm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hsm.eNorm.aemeasurable,
        lintegral_prod_symm _ hsm.eNorm.lintegral_prod_right'.aemeasurable]
      have ht_eq : ∀ᵐ t ∂expProbMeasure,
          (∫⁻ x, ∫⁻ y, ‖u' (Real.exp (-t) • x +
              Real.sqrt (1 - Real.exp (-2 * t)) • y)‖ₑ ∂γ^[Fin N] ∂γ^[Fin N]) =
            ∫⁻ z, ‖u' z‖ₑ ∂γ^[Fin N] := by
        filter_upwards [ae_pos_expProbMeasure] with t ht
        have hsm_xy : StronglyMeasurable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
            u' (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)) :=
          hu'_sm.comp_measurable (by fun_prop)
        rw [← lintegral_prod _ hsm_xy.eNorm.aemeasurable]
        exact (measurePreserving_piGaussianMix (ι := Fin N) ht.le).lintegral_comp hu'_sm.eNorm
      rw [lintegral_congr_ae ht_eq, lintegral_const, measure_univ, mul_one]
      exact hu'_int.2
    have hae_y : ∀ᵐ x ∂γ^[Fin N], ∀ᵐ t ∂expProbMeasure,
        Integrable (fun y : Fin N → ℝ ↦
          u' (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)) γ^[Fin N] :=
      Measure.ae_ae_of_ae_prod hcomp_swap.prod_right_ae
    have hae_t : ∀ᵐ x ∂γ^[Fin N],
        Integrable (fun t : ℝ ↦ piMehlerVec t u' x) expProbMeasure :=
      hcomp_swap.integral_prod_left.prod_right_ae
    filter_upwards [hae_y, hae_t] with x hxy hxt
    have hPe_t : (fun t : ℝ ↦ piMehlerVec t u' x) =ᵐ[expProbMeasure]
        fun t : ℝ ↦ Pe (piMehlerVec t u' x) := by
      filter_upwards [hxy] with t ht
      rw [piMehlerVec_apply, ← Pe.integral_comp_comm ht]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (hPe_u' _).symm)
    have hcoord_t : ∀ i : Fin N,
      (fun t : ℝ ↦ innerSL ℝ (e i) (piMehlerVec t u' x)) =ᵐ[expProbMeasure]
        fun t : ℝ ↦ piMehlerVec t (u_i' i) x := fun i ↦ by
      filter_upwards [hxy] with t ht
      rw [piMehlerVec_apply, ← (innerSL ℝ (e i)).integral_comp_comm ht, piMehlerVec_apply]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ hinner_u' i _)
    calc v' x = ∫ t, Pe (piMehlerVec t u' x) ∂expProbMeasure := integral_congr_ae hPe_t
      _ = Pe (v' x) := Pe.integral_comp_comm hxt
      _ = ∑ i : Fin N, (innerSL ℝ (e i) (v' x)) • e i := by
          simp only [Pe, sum_apply, ContinuousLinearMap.smulRight_apply]
      _ = ∑ i : Fin N, (∫ t, innerSL ℝ (e i) (piMehlerVec t u' x) ∂expProbMeasure) • e i := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • e i) ?_
          exact ((innerSL ℝ (e i)).integral_comp_comm hxt).symm
      _ = ∑ i : Fin N, (∫ t, piMehlerVec t (u_i' i) x ∂expProbMeasure) • e i :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (· • e i) (integral_congr_ae (hcoord_t i))
  have hident_i : ∀ i : Fin N,
      (fun x ↦ ∫ t, piMehlerVec t (u_i' i) x ∂expProbMeasure) =ᵐ[γ^[Fin N]]
        malliavinDeriv (pseudoInvOU (Fin N) f) i := by
    intro i
    have hTg_lp := memLp_two_expIntegral_piMehlerVec (hu_i'_sm i)
      ((Lp.memLp (malliavinDeriv f i)).ae_eq (hu_i'_ae i))
    have hLp_eq : hTg_lp.toLp (fun x ↦ ∫ t, piMehlerVec t (u_i' i) x ∂expProbMeasure) =
        malliavinDeriv (pseudoInvOU (Fin N) f) i := by
      apply (TauCeti.gaussianHermitePiBasis ℝ (Fin N)).repr.injective
      ext b
      rw [expIntegral_piMehlerVec_repr (malliavinDeriv f i) (hu_i'_sm i) (hu_i'_ae i) b,
        HasMalliavinDerivative.gaussianHermitePiBasis_repr_eq hf.hasMalliavinDerivative i b,
        gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU f i b]
      ring
    exact hTg_lp.coeFn_toLp.symm.trans (by rw [hLp_eq])
  have hv'_eq : v' =ᵐ[γ^[Fin N]]
      fun x ↦ ∑ i : Fin N, malliavinDeriv (pseudoInvOU (Fin N) f) i x • e i := by
    filter_upwards [hv'_decomp, ae_all_iff.mpr hident_i] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h2 i]
  have hle_final :
      eLpNorm (fun x ↦ ∑ i : Fin N, malliavinDeriv (pseudoInvOU (Fin N) f) i x • e i)
          (ENNReal.ofReal p) γ^[Fin N] ≤
        eLpNorm (fun x ↦ ∑ i : Fin N, malliavinDeriv f i x • e i)
          (ENNReal.ofReal p) γ^[Fin N] := by
    rw [← eLpNorm_congr_ae hv'_eq, eLpNorm_congr_ae hu'_ae]
    exact hv'_le
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)).2
      (hle_final.trans_lt hu.eLpNorm_lt_top), hle_final⟩

end FinDimContraction

/-! ### 3. General Hilbert-Space Meyer–Malliavin `Lᵖ` Contraction for `-D L⁻¹` -/

section IsonormalContraction

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω]

private abbrev smulLp {P : Measure Ω} (v : H) : Lp ℝ 2 P →L[ℝ] Lp H 2 P :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).compLpL 2 P

omit [CompleteSpace H] in
private lemma coeFn_smulLp {P : Measure Ω} (v : H) (G : Lp ℝ 2 P) :
    ⇑(smulLp v G) =ᵐ[P] fun ω ↦ G ω • v := by
  filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).coeFn_compLp G] with ω hω
  change ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).compLp G) ω = G ω • v
  rw [hω, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]

omit [CompleteSpace H] [MeasurableSpace Ω] in
private lemma norm_sum_inner_smul_le_of_orthonormal {N : ℕ} {e : Fin N → H}
    (he : Orthonormal ℝ e) (v : H) :
    ‖∑ i : Fin N, inner ℝ v (e i) • e i‖ ≤ ‖v‖ := by
  let w : H := ∑ i : Fin N, inner ℝ v (e i) • e i
  have hite := orthonormal_iff_ite.mp he
  have hnorm_w : ‖w‖ ^ 2 = ∑ i : Fin N, inner ℝ v (e i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ Finset.univ,
        ⟪inner ℝ v (e i) • e i, inner ℝ v (e j) • e j⟫ =
          if i = j then inner ℝ v (e i) ^ 2 else 0 := fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, hite i j]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq Finset.univ i,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  have hinner_vw : inner ℝ v w = ∑ i : Fin N, inner ℝ v (e i) ^ 2 := by
    dsimp only [w]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, sq]
  have hsub : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hinner_vw, ← hnorm_w] at hsub
  have hsq : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

omit [CompleteSpace H] in
private lemma exists_compMeasurePreserving_proj {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {N : ℕ} {e : Fin N → H} (he : Orthonormal ℝ e)
    (G : Lp ℝ 2 P) :
    ∃ g : Lp ℝ 2 γ^[Fin N],
      (∀ h : Lp ℝ 2 γ^[Fin N],
        inner ℝ g h = inner ℝ G (Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
          (hW.measurePreserving_orthonormal_pi he) h)) ∧
      (∀ h : Lp ℝ 2 γ^[Fin N],
        ‖G - Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
            (hW.measurePreserving_orthonormal_pi he) g‖ ≤
          ‖G - Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
            (hW.measurePreserving_orthonormal_pi he) h‖) := by
  let X : Ω → Fin N → ℝ := fun ω i ↦ W (e i) ω
  have hmp := hW.measurePreserving_orthonormal_pi he
  let ι : Lp ℝ 2 γ^[Fin N] →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ X hmp
  let K : Submodule ℝ (Lp ℝ 2 P) := LinearMap.range ι.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 P)) := by
    refine IsSeqClosed.isClosed fun un u hun htu ↦ ?_
    choose gn hgn using hun
    have hgn' : ∀ n, ι (gn n) = un n := hgn
    have hcauchy : CauchySeq gn := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp htu.cauchySeq ε hε
      exact ⟨M, fun m hm n hn ↦ by
        rw [← ι.dist_map, hgn' m, hgn' n]; exact hM m hm n hn⟩
    obtain ⟨g, htg⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hιg : Tendsto un atTop (𝓝 (ι g)) :=
      ((ι.continuous.tendsto g).comp htg).congr hgn'
    exact ⟨g, tendsto_nhds_unique hιg htu⟩
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let pG : K := K.orthogonalProjectionOnto G
  obtain ⟨g, hg_eq⟩ : ∃ g : Lp ℝ 2 γ^[Fin N], ι g = (pG : Lp ℝ 2 P) := pG.property
  have hortho : ∀ h : Lp ℝ 2 γ^[Fin N], inner ℝ (G - ι g) (ι h) = 0 := fun h ↦ by
    have hmem : G - (pG : Lp ℝ 2 P) ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal G
    rw [real_inner_comm, hg_eq]
    exact (Submodule.mem_orthogonal K (G - (pG : Lp ℝ 2 P))).mp hmem (ι h) ⟨h, rfl⟩
  refine ⟨g, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := hortho h
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← ι.inner_map_map g h, ← h0]
    rfl
  · have hsplit : G - ι h = (G - ι g) + ι (g - h) := by rw [map_sub]; abel
    have hsq : ‖G - ι h‖ ^ 2 = ‖G - ι g‖ ^ 2 + ‖ι (g - h)‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, hortho (g - h), mul_zero, add_zero]
    have hle : ‖G - ι g‖ ^ 2 ≤ ‖G - ι h‖ ^ 2 := by linarith [sq_nonneg ‖ι (g - h)‖]
    change ‖G - ι g‖ ≤ ‖G - ι h‖
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

omit [CompleteSpace H] in
private lemma finDim_proj_malliavinDeriv {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {N : ℕ} {e : Fin N → H} (he : Orthonormal ℝ e)
    {G : Lp ℝ 2 P} (hG : InIsonormalSobolev W P G) {g : Lp ℝ 2 γ^[Fin N]}
    (hg : ∀ h : Lp ℝ 2 γ^[Fin N],
      inner ℝ g h = inner ℝ G (Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
        (hW.measurePreserving_orthonormal_pi he) h)) :
    InMalliavinSobolev g ∧
      ∀ (i : Fin N) (h : Lp ℝ 2 γ^[Fin N]),
        inner ℝ (malliavinDeriv g i) h =
          ∫ ω, inner ℝ (isonormalDeriv W P G ω) (e i) *
            (Lp.compMeasurePreserving (fun ω j ↦ W (e j) ω)
              (hW.measurePreserving_orthonormal_pi he) h) ω ∂P := by
  let X : Ω → Fin N → ℝ := fun ω i ↦ W (e i) ω
  have hmp := hW.measurePreserving_orthonormal_pi he
  let B := TauCeti.gaussianHermitePiBasis ℝ (Fin N)
  have hu_ex : ∀ i : Fin N, ∃ u : Lp ℝ 2 γ^[Fin N], ∀ h : Lp ℝ 2 γ^[Fin N],
      inner ℝ u h =
        ∫ ω, inner ℝ (isonormalDeriv W P G ω) (e i) *
          (Lp.compMeasurePreserving X hmp h) ω ∂P := fun i ↦ by
    let DGi : Lp ℝ 2 P := (innerSL ℝ (e i)).compLp (isonormalDeriv W P G)
    obtain ⟨u, hu, _⟩ := exists_compMeasurePreserving_proj hW he DGi
    refine ⟨u, fun h ↦ ?_⟩
    rw [hu h, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ (e i)).coeFn_compLp (isonormalDeriv W P G)] with ω hω
    change inner ℝ (DGi ω) ((Lp.compMeasurePreserving X hmp h) ω) = _
    rw [RCLike.inner_apply, conj_trivial, hω, innerSL_apply_apply, real_inner_comm, mul_comm]
  choose u hu using hu_ex
  have hrepr : ∀ (i : Fin N) (b : Fin N → ℕ),
      B.repr (u i) b =
        Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr g (Function.update b i (b i + 1)) := by
    intro i b
    have hcomp_b : ⇑(Lp.compMeasurePreserving X hmp (B b)) =ᵐ[P] fun ω ↦ hermitePiFun b (X ω) :=
      (Lp.coeFn_compMeasurePreserving (B b) hmp).trans
        (hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_gaussianHermitePiBasis_eq_hermitePiFun b))
    have hcomp_u : ⇑(Lp.compMeasurePreserving X hmp (B (Function.update b i (b i + 1)))) =ᵐ[P]
        fun ω ↦ hermitePiFun (Function.update b i (b i + 1)) (X ω) :=
      (Lp.coeFn_compMeasurePreserving (B (Function.update b i (b i + 1))) hmp).trans
        (hmp.quasiMeasurePreserving.ae_eq_comp
          (coeFn_gaussianHermitePiBasis_eq_hermitePiFun (Function.update b i (b i + 1))))
    have h1 : B.repr (u i) b =
        ∫ ω, inner ℝ (isonormalDeriv W P G ω) (hermitePiFun b (X ω) • e i) ∂P := by
      rw [B.repr_apply_apply, real_inner_comm, hu i (B b)]
      refine integral_congr_ae (hcomp_b.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω, real_inner_smul_right, mul_comm]
    rw [h1, hG.hasIsonormalDeriv.integral_inner_cylindrical_eq hW he
      (isAdmissibleObservable_hermitePiFun b) (e i)]
    have hite := orthonormal_iff_ite.mp he
    have hdiv : ∀ ω : Ω,
        W (e i) ω * hermitePiFun b (X ω) -
          ∑ j : Fin N, coordPartial j (hermitePiFun b) (X ω) * inner ℝ (e j) (e i) =
        Real.sqrt ((b i + 1 : ℕ) : ℝ) *
          hermitePiFun (Function.update b i (b i + 1)) (X ω) := fun ω ↦ by
      have hsum : ∑ j : Fin N, coordPartial j (hermitePiFun b) (X ω) * inner ℝ (e j) (e i) =
          coordPartial i (hermitePiFun b) (X ω) := by
        rw [Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [hite j i, ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
          hite i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      rw [hsum]
      have hcl := classicalSkorokhodDiv_single_hermitePiFun i b (X ω)
      rw [classicalSkorokhodDiv_apply, Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [hj]) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))] at hcl
      simp only [↓reduceIte] at hcl
      exact hcl
    have hint_div : ∫ ω, G ω * (W (e i) ω * hermitePiFun b (X ω) -
        ∑ j : Fin N, coordPartial j (hermitePiFun b) (X ω) * inner ℝ (e j) (e i)) ∂P =
        ∫ ω, Real.sqrt ((b i + 1 : ℕ) : ℝ) *
          (G ω * hermitePiFun (Function.update b i (b i + 1)) (X ω)) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hdiv ω]; ring)
    rw [hint_div, integral_const_mul]
    congr 1
    rw [B.repr_apply_apply, real_inner_comm, hg (B (Function.update b i (b i + 1))), L2.inner_def]
    refine integral_congr_ae (hcomp_u.symm.mono fun ω hω ↦ ?_)
    change G ω * hermitePiFun (Function.update b i (b i + 1)) (X ω) =
      inner ℝ (G ω) ((Lp.compMeasurePreserving X hmp (B (Function.update b i (b i + 1)))) ω)
    rw [RCLike.inner_apply, conj_trivial, ← hω, mul_comm]
  have hsum_i : ∀ i : Fin N, Summable (fun a : Fin N → ℕ ↦ (a i : ℝ) * ‖B.repr g a‖ ^ 2) := by
    intro i
    have hu_sum : Summable (fun b : Fin N → ℕ ↦ ‖B.repr (u i) b‖ ^ 2) := by
      simpa only [B.repr_apply_apply] using (B.hasSum_norm_inner_sq (u i)).summable
    have hshift : Summable (fun b : Fin N → ℕ ↦
        ((Function.update b i (b i + 1)) i : ℝ) * ‖B.repr g (Function.update b i (b i + 1))‖ ^ 2) :=
      hu_sum.congr fun b ↦ by
        rw [hrepr i b, Function.update_self, norm_mul, mul_pow,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ((hasSum_update_succ_iff i (f := fun a : Fin N → ℕ ↦ (a i : ℝ) * ‖B.repr g a‖ ^ 2)
      (fun a ha ↦ by simp [ha])).mp hshift.hasSum).summable
  have hsob : InMalliavinSobolev g := by
    rw [inMalliavinSobolev_iff_summable]
    have htot := summable_sum (f := fun i (a : Fin N → ℕ) ↦ (a i : ℝ) * ‖B.repr g a‖ ^ 2)
      (s := Finset.univ) fun i _ ↦ hsum_i i
    exact htot.congr fun a ↦ by dsimp only [B]; rw [Finset.sum_mul]
  have hderiv_eq : ∀ i : Fin N, malliavinDeriv g i = u i := fun i ↦ by
    apply B.repr.injective
    ext b
    rw [HasMalliavinDerivative.gaussianHermitePiBasis_repr_eq hsob.hasMalliavinDerivative i b,
      hrepr i b]
  exact ⟨hsob, fun i h ↦ by rw [hderiv_eq i]; exact hu i h⟩

private lemma eLpNorm_finDim_proj_malliavinDeriv_le {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {N : ℕ} {e : Fin N → H} (he : Orthonormal ℝ e)
    {G : Lp ℝ 2 P} (hG : InIsonormalSobolev W P G) {g : Lp ℝ 2 γ^[Fin N]}
    (hg : ∀ h : Lp ℝ 2 γ^[Fin N],
      inner ℝ g h = inner ℝ G (Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
        (hW.measurePreserving_orthonormal_pi he) h))
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∑ i : Fin N, malliavinDeriv g i x • e i) (ENNReal.ofReal p) γ^[Fin N] ≤
      eLpNorm (isonormalDeriv W P G) (ENNReal.ofReal p) P := by
  have := hW.isProbabilityMeasure
  let X : Ω → Fin N → ℝ := fun ω i ↦ W (e i) ω
  have hmp := hW.measurePreserving_orthonormal_pi he
  obtain ⟨_, hu_inner⟩ := finDim_proj_malliavinDeriv hW he hG hg
  let u_i' : Fin N → (Fin N → ℝ) → ℝ := fun i ↦
    (Lp.aestronglyMeasurable (malliavinDeriv g i)).mk (malliavinDeriv g i)
  have hu_i'_sm : ∀ i, StronglyMeasurable (u_i' i) := fun i ↦
    (Lp.aestronglyMeasurable (malliavinDeriv g i)).stronglyMeasurable_mk
  have hu_i'_ae : ∀ i, ⇑(malliavinDeriv g i) =ᵐ[γ^[Fin N]] u_i' i := fun i ↦
    (Lp.aestronglyMeasurable (malliavinDeriv g i)).ae_eq_mk
  let U_fin : (Fin N → ℝ) → H := fun x ↦ ∑ i : Fin N, u_i' i x • e i
  have hU_fin_sm : StronglyMeasurable U_fin :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hu_i'_sm i).smul_const (e i)
  let U : Ω → H := U_fin ∘ X
  let V : Ω → H := fun ω ↦ ∑ i : Fin N, inner ℝ (isonormalDeriv W P G ω) (e i) • e i
  have hm : MeasurableSpace.comap X inferInstance ≤ mΩ := hmp.measurable.comap_le
  have : IsFiniteMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top P _⟩
  have hU_mX : StronglyMeasurable[MeasurableSpace.comap X inferInstance] U :=
    hU_fin_sm.comp_measurable (comap_measurable X)
  have hU_int_i : ∀ i : Fin N, Integrable (fun ω ↦ u_i' i (X ω) • e i) P := fun i ↦
    (((Lp.memLp (malliavinDeriv g i)).ae_eq (hu_i'_ae i)).comp_measurePreserving hmp |>.integrable
      one_le_two).smul_const (e i)
  have hU_int : Integrable U P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hU_int_i i
  have hV_int_i : ∀ i : Fin N,
    Integrable (fun ω ↦ inner ℝ (isonormalDeriv W P G ω) (e i) • e i) P :=
    fun i ↦ by
      have hi : Integrable (fun ω ↦ inner ℝ (isonormalDeriv W P G ω) (e i)) P := by
        have h1 := (Lp.memLp ((innerSL ℝ (e i)).compLp (isonormalDeriv W P G))).integrable
          one_le_two
        refine h1.congr ?_
        filter_upwards [(innerSL ℝ (e i)).coeFn_compLp (isonormalDeriv W P G)] with ω hω
        rw [hω, innerSL_apply_apply, real_inner_comm]
      exact hi.smul_const (e i)
  have hV_int : Integrable V P := integrable_finsetSum Finset.univ fun i _ ↦ hV_int_i i
  have hcond : U =ᵐ[P] P[V | MeasurableSpace.comap X inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hV_int
      (fun s _ _ ↦ hU_int.integrableOn) (fun s hs _ ↦ ?_) hU_mX.aestronglyMeasurable
    rcases hs with ⟨t, ht, rfl⟩
    have hs_meas : MeasurableSet (X ⁻¹' t) := hmp.measurable ht
    have hset_U : ∫ ω in X ⁻¹' t, U ω ∂P =
        ∑ i : Fin N, (∫ ω in X ⁻¹' t, u_i' i (X ω) ∂P) • e i := by
      change ∫ ω in X ⁻¹' t, ∑ i : Fin N, u_i' i (X ω) • e i ∂P = _
      rw [integral_finsetSum Finset.univ fun i _ ↦ (hU_int_i i).integrableOn]
      exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ (e i)
    have hset_V : ∫ ω in X ⁻¹' t, V ω ∂P =
        ∑ i : Fin N, (∫ ω in X ⁻¹' t, inner ℝ (isonormalDeriv W P G ω) (e i) ∂P) • e i := by
      change ∫ ω in X ⁻¹' t, ∑ i : Fin N, inner ℝ (isonormalDeriv W P G ω) (e i) • e i ∂P = _
      rw [integral_finsetSum Finset.univ fun i _ ↦ (hV_int_i i).integrableOn]
      exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ (e i)
    rw [hset_U, hset_V]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • e i) ?_
    have hχ_lp : MemLp (t.indicator (fun _ : Fin N → ℝ ↦ (1 : ℝ))) 2 γ^[Fin N] :=
      memLp_indicator_const 2 ht.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
    let χ : Lp ℝ 2 γ^[Fin N] := hχ_lp.toLp (t.indicator (fun _ ↦ (1 : ℝ)))
    have hχ_comp : ⇑(Lp.compMeasurePreserving X hmp χ) =ᵐ[P]
        (X ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving χ hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp hχ_lp.coeFn_toLp] with ω h1 h2
      rw [h1, h2]
      change t.indicator (fun _ ↦ (1 : ℝ)) (X ω) = (X ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω
      by_cases hω : X ω ∈ t <;> simp [hω]
    have hlhs : ∫ ω in X ⁻¹' t, u_i' i (X ω) ∂P = inner ℝ (malliavinDeriv g i) χ := by
      rw [← integral_indicator hs_meas]
      have hmap_int : ∫ ω, (X ⁻¹' t).indicator (fun ω ↦ u_i' i (X ω)) ω ∂P =
          ∫ x, t.indicator (u_i' i) x ∂γ^[Fin N] := by
        have hsm_ind : StronglyMeasurable (t.indicator (u_i' i)) := (hu_i'_sm i).indicator ht
        have hcomp_eq : (X ⁻¹' t).indicator (fun ω ↦ u_i' i (X ω)) =
            (t.indicator (u_i' i)) ∘ X := by
          ext ω; by_cases hω : X ω ∈ t <;> simp [hω]
        rw [hcomp_eq]
        have hmap := integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hsm_ind.aestronglyMeasurable)
        rw [hmp.map_eq] at hmap
        exact hmap.symm
      rw [hmap_int, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_i'_ae i, hχ_lp.coeFn_toLp] with x h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      by_cases hx : x ∈ t <;> simp [hx]
    have hrhs : ∫ ω in X ⁻¹' t, inner ℝ (isonormalDeriv W P G ω) (e i) ∂P =
        ∫ ω, inner ℝ (isonormalDeriv W P G ω) (e i) *
          (Lp.compMeasurePreserving X hmp χ) ω ∂P := by
      rw [← integral_indicator hs_meas]
      refine integral_congr_ae (hχ_comp.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω]
      by_cases hω' : X ω ∈ t <;> simp [hω']
    rw [hlhs, hrhs, hu_inner i χ]
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hfin_ae : (fun x ↦ ∑ i : Fin N, malliavinDeriv g i x • e i) =ᵐ[γ^[Fin N]] U_fin := by
    filter_upwards [ae_all_iff.mpr hu_i'_ae] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
  calc eLpNorm (fun x ↦ ∑ i : Fin N, malliavinDeriv g i x • e i) (ENNReal.ofReal p) γ^[Fin N]
      = eLpNorm U_fin (ENNReal.ofReal p) γ^[Fin N] := eLpNorm_congr_ae hfin_ae
    _ = eLpNorm U (ENNReal.ofReal p) P :=
        (eLpNorm_comp_measurePreserving hU_fin_sm.aestronglyMeasurable hmp).symm
    _ = eLpNorm (P[V | MeasurableSpace.comap X inferInstance]) (ENNReal.ofReal p) P :=
        eLpNorm_congr_ae hcond
    _ ≤ eLpNorm V (ENNReal.ofReal p) P := eLpNorm_condExp_le_eLpNorm V hq1
    _ ≤ eLpNorm (isonormalDeriv W P G) (ENNReal.ofReal p) P :=
        eLpNorm_mono hV_int.aestronglyMeasurable
          fun ω ↦ norm_sum_inner_smul_le_of_orthonormal he (isonormalDeriv W P G ω)

private lemma pseudoInvOU_sub_const {ι : Type*} [Fintype ι]
    (g : Lp ℝ 2 γ^[ι]) (c : ℝ) :
    pseudoInvOU ι (g - Lp.const 2 γ^[ι] c) = pseudoInvOU ι g := by
  classical
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  apply B.repr.injective
  ext a
  rw [gaussianHermitePiBasis_repr_pseudoInvOU, gaussianHermitePiBasis_repr_pseudoInvOU]
  split_ifs with ha0
  · rfl
  · congr 1
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
    have hc0 : B.repr (Lp.const 2 γ^[ι] c) a = 0 := by
      have ha_ne : a ≠ 0 := fun h ↦ ha0 (by rw [h, multiIndexDeg_zero])
      rw [B.repr_apply_apply]
      have hconst_eq : Lp.const 2 γ^[ι] c = c • B 0 := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_const 2 γ^[ι] c, Lp.coeFn_smul c (B 0),
          coeFn_gaussianHermitePiBasis_eq_hermitePiFun (ι := ι) 0] with x hc hsm hb0
        rw [hc, hsm, Pi.smul_apply, hb0, hermitePiFun_apply]
        simp [Function.const_apply]
      rw [hconst_eq, inner_smul_right, B.orthonormal.2 ha_ne, mul_zero]
    rw [hc0, sub_zero]

private lemma isonormalNegDerivPseudoInvOU_comp_eq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {N : ℕ} {e : Fin N → H} (he : Orthonormal ℝ e)
    (g : Lp ℝ 2 γ^[Fin N]) :
    isonormalNegDerivPseudoInvOU hW
        (Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
          (hW.measurePreserving_orthonormal_pi he) g) =
      ∑ i : Fin N, smulLp (e i)
        (Lp.compMeasurePreserving (fun ω j ↦ W (e j) ω)
          (hW.measurePreserving_orthonormal_pi he)
          (malliavinDeriv (pseudoInvOU (Fin N) g) i)) := by
  have := hW.isProbabilityMeasure
  let X : Ω → Fin N → ℝ := fun ω i ↦ W (e i) ω
  have hmp := hW.measurePreserving_orthonormal_pi he
  let k : Lp ℝ 2 γ^[Fin N] := pseudoInvOU (Fin N) g
  let RHS : Lp H 2 P :=
    ∑ i : Fin N, smulLp (e i) (Lp.compMeasurePreserving X hmp (malliavinDeriv k i))
  have hk_deriv : HasIsonormalDeriv W P (Lp.compMeasurePreserving X hmp k) RHS := by
    have hcomp := HasIsonormalDeriv.comp_orthonormal_pi hW he
      (inMalliavinSobolev_pseudoInvOU g).hasMalliavinDerivative
    exact hcomp
  have hk_mean : ∫ ω, (Lp.compMeasurePreserving X hmp k) ω ∂P = 0 := by
    have hint : ∫ ω, (Lp.compMeasurePreserving X hmp k) ω ∂P = ∫ x, k x ∂γ^[Fin N] := by
      rw [integral_congr_ae (Lp.coeFn_compMeasurePreserving k hmp)]
      have hmap := integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact Lp.aestronglyMeasurable k)
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    rw [hint, ← gaussianHermitePiBasis_repr_zero, gaussianHermitePiBasis_repr_pseudoInvOU,
      multiIndexDeg_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hRHS_mem : RHS ∈ isonormalCenteredDerivRange hW :=
    (mem_isonormalCenteredDerivRange_iff hW).mpr
      ⟨Lp.compMeasurePreserving X hmp k, hk_deriv.inIsonormalSobolev, hk_mean,
        hk_deriv.isonormalDeriv_eq hW⟩
  let u_lhs : isonormalCenteredDerivRange hW :=
    ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) (Lp.compMeasurePreserving X hmp g)
  let u_rhs : isonormalCenteredDerivRange hW := ⟨RHS, hRHS_mem⟩
  suffices hu_eq : u_lhs = u_rhs by
    rw [isonormalNegDerivPseudoInvOU_def, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    exact congrArg Subtype.val hu_eq
  refine ext_inner_left ℝ fun v ↦ ?_
  obtain ⟨H₀, hH₀, hmH₀, hDH₀⟩ := (mem_isonormalCenteredDerivRange_iff hW).mp v.property
  have hv_lhs : inner ℝ v u_lhs =
      ∫ ω, H₀ ω * (Lp.compMeasurePreserving X hmp g) ω ∂P := by
    have hcoe : inner ℝ v u_lhs =
        inner ℝ (v : Lp H 2 P)
          (isonormalNegDerivPseudoInvOU hW (Lp.compMeasurePreserving X hmp g)) := by
      rw [isonormalNegDerivPseudoInvOU_def]; rfl
    rw [hcoe, ← hDH₀, L2.inner_def,
      inner_isonormalDeriv_isonormalNegDerivPseudoInvOU_cov hW hH₀
        (Lp.compMeasurePreserving X hmp g),
      hmH₀]
    simp only [sub_zero]
  obtain ⟨h, hh, _⟩ := exists_compMeasurePreserving_proj hW he H₀
  obtain ⟨hh_sob, hh_deriv⟩ := finDim_proj_malliavinDeriv hW he hH₀ hh
  have hh_mean : ∫ x, h x ∂γ^[Fin N] = 0 := by
    have h1 : ∫ x, h x ∂γ^[Fin N] = inner ℝ h (Lp.const 2 γ^[Fin N] (1 : ℝ)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ((Lp.coeFn_const 2 γ^[Fin N] (1 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hx, Function.const_apply, one_mul]
    rw [h1, hh (Lp.const 2 γ^[Fin N] (1 : ℝ)), L2.inner_def]
    have hconst :
        ⇑(Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω) hmp (Lp.const 2 γ^[Fin N] (1 : ℝ))) =ᵐ[P]
          fun _ ↦ (1 : ℝ) :=
      (Lp.coeFn_compMeasurePreserving _ hmp).trans
        (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 γ^[Fin N] (1 : ℝ)))
    have h2 : ∫ ω, inner ℝ (H₀ ω)
        ((Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω) hmp
          (Lp.const 2 γ^[Fin N] (1 : ℝ))) ω) ∂P = ∫ ω, H₀ ω ∂P :=
      integral_congr_ae (hconst.mono fun ω hω ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hω, one_mul])
    exact h2.trans hmH₀
  have hv_rhs : inner ℝ v u_rhs = ∫ x, h x * g x ∂γ^[Fin N] := by
    have hcoe : inner ℝ v u_rhs = inner ℝ (v : Lp H 2 P) RHS := rfl
    rw [hcoe, ← hDH₀]
    dsimp only [RHS]
    rw [inner_sum]
    have hterm : ∀ i : Fin N,
        inner ℝ (isonormalDeriv W P H₀)
          (smulLp (e i) (Lp.compMeasurePreserving X hmp (malliavinDeriv k i))) =
        ∫ x, malliavinDeriv h i x * malliavinDeriv k i x ∂γ^[Fin N] := fun i ↦ by
      rw [L2.inner_def]
      have h1 : ∫ ω, inner ℝ (isonormalDeriv W P H₀ ω)
            ((smulLp (e i) (Lp.compMeasurePreserving X hmp (malliavinDeriv k i))) ω) ∂P =
          ∫ ω, inner ℝ (isonormalDeriv W P H₀ ω) (e i) *
            (Lp.compMeasurePreserving X hmp (malliavinDeriv k i)) ω ∂P := by
        refine integral_congr_ae
          ((coeFn_smulLp (e i) (Lp.compMeasurePreserving X hmp (malliavinDeriv k i))).mono
            fun ω hω ↦ ?_)
        dsimp only
        rw [hω, real_inner_smul_right, mul_comm]
      rw [h1, ← hh_deriv i (malliavinDeriv k i), L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    let g₀ : Lp ℝ 2 γ^[Fin N] := g - Lp.const 2 γ^[Fin N] (∫ x, g x ∂γ^[Fin N])
    have hg₀_mean : ∫ x, g₀ x ∂γ^[Fin N] = 0 := by
      have hsub : (fun x ↦ g₀ x) =ᵐ[γ^[Fin N]]
          fun x ↦ g x - (Lp.const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N])) x :=
        Lp.coeFn_sub g (Lp.const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N]))
      have hc : (fun x ↦ (Lp.const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N])) x) =ᵐ[γ^[Fin N]]
          fun _ ↦ ∫ y, g y ∂γ^[Fin N] :=
        Lp.coeFn_const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N])
      rw [integral_congr_ae hsub,
        integral_sub ((Lp.memLp g).integrable one_le_two)
          ((Lp.memLp _).integrable one_le_two),
        integral_congr_ae hc, integral_const, probReal_univ, one_smul, sub_self]
    have hk_eq : k = pseudoInvOU (Fin N) g₀ := (pseudoInvOU_sub_const g _).symm
    rw [hk_eq, sum_integral_malliavinDeriv_mul_pseudoInvOU_eq hg₀_mean hh_sob]
    have hmul_sub : (fun x ↦ h x * g₀ x) =ᵐ[γ^[Fin N]]
        fun x ↦ h x * g x - (∫ y, g y ∂γ^[Fin N]) * h x := by
      filter_upwards [Lp.coeFn_sub g (Lp.const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N])),
        Lp.coeFn_const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N])] with x hsub hc
      change h x * (g - Lp.const 2 γ^[Fin N] (∫ y, g y ∂γ^[Fin N])) x = _
      rw [hsub, Pi.sub_apply, hc, Function.const_apply]; ring
    have hhg_int : Integrable (fun x ↦ h x * g x) γ^[Fin N] :=
      (Lp.memLp h).integrable_mul (Lp.memLp g)
    rw [integral_congr_ae hmul_sub,
      integral_sub hhg_int (((Lp.memLp h).integrable one_le_two).const_mul _),
      integral_const_mul, hh_mean, mul_zero, sub_zero]
  rw [hv_lhs, hv_rhs]
  have hinner_eq : ∫ ω, H₀ ω * (Lp.compMeasurePreserving X hmp g) ω ∂P =
      inner ℝ H₀ (Lp.compMeasurePreserving X hmp g) := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [hinner_eq, ← hh g, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- **Meyer–Malliavin `Lᵖ` contraction for `-D L⁻¹`**: for any isonormal Gaussian process `W` on a
complete real Hilbert space `H`, any `F ∈ InIsonormalSobolev W P`, and any `1 ≤ p` such that
`isonormalDeriv W P F ∈ Lᵖ(P; H)`, the vector field `isonormalNegDerivPseudoInvOU hW F` belongs to
`Lᵖ(P; H)` and satisfies
`eLpNorm (isonormalNegDerivPseudoInvOU hW F) (ENNReal.ofReal p) P ≤`
`eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P`. -/
theorem isonormalNegDerivPseudoInvOU_contraction_lp {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    {p : ℝ} (hp : 1 ≤ p) (hDp : MemLp (isonormalDeriv W P F) (ENNReal.ofReal p) P) :
    MemLp (isonormalNegDerivPseudoInvOU hW F) (ENNReal.ofReal p) P ∧
      eLpNorm (isonormalNegDerivPseudoInvOU hW F) (ENNReal.ofReal p) P ≤
        eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P := by
  have := hW.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  obtain ⟨Fn, DFn, hcyl, hFn_lim, _⟩ := hasIsonormalDeriv_iff.mp hF.hasIsonormalDeriv
  have happrox : ∀ n : ℕ, ∃ G : Lp ℝ 2 P,
      ‖F - G‖ ≤ ‖F - Fn n‖ ∧
      eLpNorm (isonormalNegDerivPseudoInvOU hW G) (ENNReal.ofReal p) P ≤
        eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P := by
    intro n
    obtain ⟨m, e, ψ, he, hψ, hFn_ae, _⟩ := isCylindricalObservable_iff.mp (hcyl n)
    let X : Ω → Fin m → ℝ := fun ω i ↦ W (e i) ω
    have hmp := hW.measurePreserving_orthonormal_pi he
    obtain ⟨f, hf_inner, hf_min⟩ := exists_compMeasurePreserving_proj hW he F
    obtain ⟨hf_sob, _⟩ := finDim_proj_malliavinDeriv hW he hF hf_inner
    refine ⟨Lp.compMeasurePreserving X hmp f, ?_, ?_⟩
    · have hFn_eq : Fn n =
          Lp.compMeasurePreserving X hmp (hψ.memLp_two_pi_gaussianReal.toLp ψ) := by
        apply Lp.ext
        filter_upwards [hFn_ae,
          Lp.coeFn_compMeasurePreserving (hψ.memLp_two_pi_gaussianReal.toLp ψ) hmp,
          hmp.quasiMeasurePreserving.ae_eq_comp hψ.memLp_two_pi_gaussianReal.coeFn_toLp]
          with ω h1 h2 h3
        rw [h1, h2, h3]; rfl
      rw [hFn_eq]
      exact hf_min (hψ.memLp_two_pi_gaussianReal.toLp ψ)
    · have hDf_le := eLpNorm_finDim_proj_malliavinDeriv_le hW he hF hf_inner hp
      have hDf_mem : MemLp (fun x ↦ ∑ i : Fin m, malliavinDeriv f i x • e i)
          (ENNReal.ofReal p) γ^[Fin m] :=
        (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)).2
          (hDf_le.trans_lt hDp.eLpNorm_lt_top)
      have hcontr := (eLpNorm_malliavinDeriv_pseudoInvOU_vec_le he hf_sob hp hDf_mem).2
      have hcomp_eq := isonormalNegDerivPseudoInvOU_comp_eq hW he f
      let W_fin : (Fin m → ℝ) → H :=
        fun x ↦ ∑ i : Fin m, malliavinDeriv (pseudoInvOU (Fin m) f) i x • e i
      have hW_ae : ⇑(isonormalNegDerivPseudoInvOU hW (Lp.compMeasurePreserving X hmp f)) =ᵐ[P]
          W_fin ∘ X := by
        rw [hcomp_eq]
        have hterm : ∀ i : Fin m,
            ⇑(smulLp (e i) (Lp.compMeasurePreserving X hmp
              (malliavinDeriv (pseudoInvOU (Fin m) f) i))) =ᵐ[P]
              fun ω ↦ malliavinDeriv (pseudoInvOU (Fin m) f) i (X ω) • e i := fun i ↦ by
          filter_upwards [coeFn_smulLp (e i) _,
            Lp.coeFn_compMeasurePreserving (malliavinDeriv (pseudoInvOU (Fin m) f) i) hmp]
            with ω h1 h2
          rw [h1, h2]; rfl
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
            (fun i ↦ smulLp (e i) (Lp.compMeasurePreserving X hmp
              (malliavinDeriv (pseudoInvOU (Fin m) f) i))),
          ae_all_iff.mpr hterm] with ω hsum ht
        rw [hsum]
        exact Finset.sum_congr rfl fun i _ ↦ ht i
      have hW_asm : AEStronglyMeasurable W_fin γ^[Fin m] :=
        (eLpNorm_malliavinDeriv_pseudoInvOU_vec_le he hf_sob hp hDf_mem).1.aestronglyMeasurable
      calc eLpNorm (isonormalNegDerivPseudoInvOU hW (Lp.compMeasurePreserving X hmp f))
              (ENNReal.ofReal p) P
          = eLpNorm (W_fin ∘ X) (ENNReal.ofReal p) P := eLpNorm_congr_ae hW_ae
        _ = eLpNorm W_fin (ENNReal.ofReal p) γ^[Fin m] :=
            eLpNorm_comp_measurePreserving hW_asm hmp
        _ ≤ eLpNorm (fun x ↦ ∑ i : Fin m, malliavinDeriv f i x • e i)
              (ENNReal.ofReal p) γ^[Fin m] := hcontr
        _ ≤ eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P := hDf_le
  choose Gn hGn_dist hGn_bound using happrox
  have hGn_lim : Tendsto Gn atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hFn_lim)
    rw [norm_sub_rev (Gn n) F, norm_sub_rev (Fn n) F]
    exact hGn_dist n
  let Un : ℕ → Lp H 2 P := fun n ↦ isonormalNegDerivPseudoInvOU hW (Gn n)
  let U : Lp H 2 P := isonormalNegDerivPseudoInvOU hW F
  have hUn_lim : Tendsto Un atTop (𝓝 U) :=
    ((isonormalNegDerivPseudoInvOU hW).continuous.tendsto F).comp hGn_lim
  have hUn_eLp : Tendsto (fun n ↦ eLpNorm (⇑(Un n) - ⇑U) 2 P) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Un U).mp hUn_lim
  have hUn_meas : TendstoInMeasure P (fun n ↦ ⇑(Un n)) atTop ⇑U :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hUn_eLp
  obtain ⟨ns, _, hns_ae⟩ := hUn_meas.exists_seq_tendsto_ae
  have hle_final : eLpNorm U (ENNReal.ofReal p) P ≤
      eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (Lp.aestronglyMeasurable U),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (Lp.aestronglyMeasurable _), hq_toReal]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hlim_ae : ∀ᵐ ω ∂P,
        ‖U ω‖ₑ ^ p = liminf (fun k ↦ ‖Un (ns k) ω‖ₑ ^ p) atTop := by
      filter_upwards [hns_ae] with ω hω
      have h1 : Tendsto (fun k ↦ ‖Un (ns k) ω‖ₑ ^ p) atTop (𝓝 (‖U ω‖ₑ ^ p)) :=
        ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp hω)
      exact h1.liminf_eq.symm
    have hfatou := lintegral_liminf_le' (μ := P) (u := atTop)
      (f := fun k ω ↦ ‖Un (ns k) ω‖ₑ ^ p)
      (fun k ↦ ((Lp.aestronglyMeasurable (Un (ns k))).eNorm).pow_const p)
    have hbound_k : ∀ k : ℕ,
        ∫⁻ ω, ‖Un (ns k) ω‖ₑ ^ p ∂P ≤ ∫⁻ ω, ‖isonormalDeriv W P F ω‖ₑ ^ p ∂P := fun k ↦
      lintegral_rpow_eNorm_le_of_eLpNorm_le hp (Lp.aestronglyMeasurable (Un (ns k)))
        (Lp.aestronglyMeasurable _) (hGn_bound (ns k))
    calc ∫⁻ ω, ‖U ω‖ₑ ^ p ∂P
        = ∫⁻ ω, liminf (fun k ↦ ‖Un (ns k) ω‖ₑ ^ p) atTop ∂P := lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun k ↦ ∫⁻ ω, ‖Un (ns k) ω‖ₑ ^ p ∂P) atTop := hfatou
      _ ≤ liminf (fun _ : ℕ ↦ ∫⁻ ω, ‖isonormalDeriv W P F ω‖ₑ ^ p ∂P) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound_k)
      _ = ∫⁻ ω, ‖isonormalDeriv W P F ω‖ₑ ^ p ∂P := liminf_const _
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)).2
      (hle_final.trans_lt hDp.eLpNorm_lt_top), hle_final⟩

end IsonormalContraction

end GaussianFourthMoment
