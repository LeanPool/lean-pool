/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173GibbsTail
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

/-! # The initial Gibbs density in the likelihood formula

The native Gibbs law with the diagonal quartic term is a tilt of the
harmonic Gibbs law. This verifies the equilibrium factor at time zero in
(19)–(21) for a coercive quadratic potential.
-/

@[expose] public section

namespace C173.RootDensity

open MeasureTheory
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι]

private theorem harmonic_normalizer_pos {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (K : ι → ι → ℝ)
    (hcoercive : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    0 < gibbsNormalizer 0 0 K T := by
  have hG : Integrable (fun x : ι → ℝ ↦ Real.exp (-(a / T) * radiusSq x)) := by
    rw [volume_pi]
    simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
      (Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
        (fun _ ↦ integrable_exp_neg_mul_sq (div_pos ha hT)))
  apply integral_exp_pos
  apply hG.mono' (continuous_gibbsWeight 0 0 K T).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [gibbsWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hc := div_le_div_of_nonneg_right (hcoercive x) hT.le
  convert neg_le_neg hc using 1 <;> ring

private theorem gibbsWeight_quartic_factor (u T : ℝ) (K : ι → ι → ℝ) (x : ι → ℝ) :
    gibbsWeight (fun _ ↦ u) 0 K T x =
      gibbsWeight 0 0 K T x * Real.exp (-(u * ∑ i, x i ^ 4) / (4 * T)) := by
  have hpot : quarticPotential (fun _ ↦ u) 0 K x =
      quarticPotential 0 0 K x + u * (∑ i, x i ^ 4) / 4 := by
    simp [quarticPotential, Finset.mul_sum]
  unfold gibbsWeight
  rw [hpot, show -(quarticPotential 0 0 K x + u * (∑ i, x i ^ 4) / 4) / T =
      (-quarticPotential 0 0 K x / T) + (-(u * ∑ i, x i ^ 4) / (4 * T)) by ring,
    Real.exp_add]

/-- The actual physical equilibrium likelihood factor in (21). With `u=0`
the tilt is one. For `u>0` its normalization is the exact ratio of the
native Gibbs normalizers. -/
theorem initial_gibbs_tilt {a T u : ℝ} (ha : 0 < a) (hT : 0 < T) (hu : 0 ≤ u)
    (K : ι → ι → ℝ)
    (hcoercive : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    gibbsMeasure (fun _ ↦ u) 0 K T =
      (gibbsMeasure 0 0 K T).withDensity fun x ↦ ENNReal.ofReal
        ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
          Real.exp (-(u * ∑ i, x i ^ 4) / (4 * T))) := by
  have hZ₀ := harmonic_normalizer_pos ha hT K hcoercive
  have hZ₁ : 0 < gibbsNormalizer (fun _ ↦ u) 0 K T := by
    rcases hu.eq_or_lt with hu0 | hup
    · subst u
      exact hZ₀
    · exact gibbsNormalizer_pos _ _ _ (fun _ ↦ hup) hT
  let Z₀ := gibbsNormalizer 0 0 K T
  let Z₁ := gibbsNormalizer (fun _ ↦ u) 0 K T
  let r (x : ι → ℝ) := Z₀ / Z₁ * Real.exp (-(u * ∑ i, x i ^ 4) / (4 * T))
  have hr : Measurable r := by unfold r; fun_prop
  have hw₀ : Measurable (fun x ↦ gibbsWeight 0 0 K T x / Z₀) :=
    ((continuous_gibbsWeight 0 0 K T).div_const _).measurable
  unfold gibbsMeasure
  rw [← withDensity_mul _ hw₀.ennreal_ofReal hr.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (gibbsWeight (fun _ ↦ u) 0 K T x / Z₁) =
    ENNReal.ofReal (gibbsWeight 0 0 K T x / Z₀) * ENNReal.ofReal (r x)
  have hweight : 0 ≤ gibbsWeight 0 0 K T x / Z₀ := by
    unfold gibbsWeight
    exact div_nonneg (Real.exp_pos _).le hZ₀.le
  rw [← ENNReal.ofReal_mul hweight]
  congr 1
  rw [gibbsWeight_quartic_factor]
  unfold r
  field_simp [show Z₀ ≠ 0 from hZ₀.ne', show Z₁ ≠ 0 from hZ₁.ne']

/-- The harmonic expectation in (21) equals the ratio of native Gibbs
normalizers. The statement uses the exact harmonic equilibrium measure. -/
theorem initial_gibbs_normalizer_expectation {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (u : ℝ)
    (K : ι → ι → ℝ)
    (hcoercive : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    (∫ x, Real.exp (-(u * ∑ i, x i ^ 4) / (4 * T)) ∂gibbsMeasure 0 0 K T) =
      gibbsNormalizer (fun _ ↦ u) 0 K T / gibbsNormalizer 0 0 K T := by
  let Z₀ := gibbsNormalizer 0 0 K T
  have hZ₀ := harmonic_normalizer_pos ha hT K hcoercive
  have hm : Measurable (fun x ↦ gibbsWeight 0 0 K T x / Z₀) :=
    ((continuous_gibbsWeight 0 0 K T).div_const _).measurable
  have hp (x : ι → ℝ) : 0 ≤ gibbsWeight 0 0 K T x / Z₀ :=
    div_nonneg (Real.exp_pos _).le hZ₀.le
  rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let f (x : ι → ℝ) := gibbsWeight (fun _ ↦ u) 0 K T x / Z₀
  have he (x : ι → ℝ) :
      (ENNReal.ofReal (gibbsWeight 0 0 K T x / Z₀)).toReal •
        Real.exp (-(u * ∑ i, x i ^ 4) / (4 * T)) = f x := by
    rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul]
    dsimp only [f]
    rw [gibbsWeight_quartic_factor]
    ring
  simp_rw [he]
  exact integral_div _ _

end C173.RootDensity
