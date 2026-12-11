/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PhysicalObservation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Probability.Moments.Determinacy
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact Gaussian law of the initial unweighted readout of the harmonic native Gibbs model. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace C173.RootDensity

variable {ι : Type*} [Fintype ι]

private theorem harmonic_weight_integrable {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (K : ι → ι → ℝ) (hcoercive : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    Integrable (gibbsWeight 0 0 K T) := by
  have hG : Integrable (fun x : ι → ℝ ↦ Real.exp (-(a / T) * radiusSq x)) := by
    rw [volume_pi]
    simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
      (Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
        (fun _ ↦ integrable_exp_neg_mul_sq (div_pos ha hT)))
  apply hG.mono' (continuous_gibbsWeight 0 0 K T).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  rw [gibbsWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hc := div_le_div_of_nonneg_right (hcoercive x) hT.le
  convert neg_le_neg hc using 1 <;> ring

private theorem harmonic_quadratic_translate (K : ι → ι → ℝ) (α c : ℝ)
    (hrow : ∀ i, ∑ j, K i j = α) (hsym : ∀ i j, K i j = K j i) (x : ι → ℝ) :
    quarticPotential 0 0 K (x - fun _ ↦ c) =
      quarticPotential 0 0 K x - α * c * (∑ i, x i) + (Fintype.card ι : ℝ) * α * c ^ 2 / 2 := by
  have hcol (j : ι) : ∑ i, K i j = α := by
    simpa only [hsym] using hrow j
  have hxc : (∑ i, ∑ j, K i j * x i * c) = α * c * ∑ i, x i := by
    simp_rw [← Finset.sum_mul, hrow]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcx : (∑ i, ∑ j, K i j * c * x j) = α * c * ∑ j, x j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, ← Finset.mul_sum]
  have hcc : (∑ i, ∑ j, K i j * c * c) = (Fintype.card ι : ℝ) * α * c ^ 2 := by
    simp only [← Finset.sum_mul, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hx (i j : ι) : K i j * (x i - c) * (x j - c) =
      K i j * x i * x j - K i j * x i * c - K i j * c * x j + K i j * c * c := by ring
  simp only [quarticPotential, Pi.sub_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_div, add_zero, hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, hxc, hcx, hcc]
  ring

/-- The moment generating function of the initial sum under the literal harmonic Gibbs law.
The calculation translates the full Gibbs integral along the common mode. -/
theorem harmonic_readout_mgf (K : ι → ι → ℝ) {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hrow : ∀ i, ∑ j, K i j = α)
    (hsym : ∀ i j, K i j = K j i) (hZ : 0 < gibbsNormalizer 0 0 K T) (t : ℝ) :
    mgf (ObservedWords.scalarReadout : (ι → ℝ) → ℝ) (gibbsMeasure 0 0 K T) t =
      Real.exp (((Fintype.card ι : ℝ) * T / α) * t ^ 2 / 2) := by
  let c : ℝ := T * t / α
  let Z := gibbsNormalizer 0 0 K T
  let e := Real.exp (((Fintype.card ι : ℝ) * T / α) * t ^ 2 / 2)
  have hw : Measurable (fun x ↦ gibbsWeight 0 0 K T x / Z) :=
    ((continuous_gibbsWeight 0 0 K T).div_const _).measurable
  have hp (x : ι → ℝ) : 0 ≤ gibbsWeight 0 0 K T x / Z :=
    div_nonneg (Real.exp_pos _).le hZ.le
  have hpoint (x : ι → ℝ) :
      (ENNReal.ofReal (gibbsWeight 0 0 K T x / Z)).toReal •
        Real.exp (t * ObservedWords.scalarReadout x) =
      (e / Z) * gibbsWeight 0 0 K T (x - fun _ ↦ c) := by
    rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul, gibbsWeight, gibbsWeight,
      harmonic_quadratic_translate K α c hrow hsym]
    change Real.exp (-quarticPotential 0 0 K x / T) / Z *
      Real.exp (t * ∑ i, x i) = (e / Z) * Real.exp _
    unfold e
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    dsimp only [c]
    field_simp [hα.ne', hT.ne']; ring
  rw [mgf, gibbsMeasure, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub_right_eq_self (gibbsWeight 0 0 K T)]
  change e / Z * Z = e
  exact div_mul_cancel₀ e hZ.ne'

/-- The unweighted observations at time zero have the printed physical Gaussian variance. -/
theorem harmonic_initial_readout_hasLaw (K : ι → ι → ℝ) {a α T : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hT : 0 < T) (hrow : ∀ i, ∑ j, K i j = α)
    (hsym : ∀ i j, K i j = K j i)
    (hcoercive : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    HasLaw (ObservedWords.scalarReadout : (ι → ℝ) → ℝ)
      (gaussianReal 0 (Real.toNNReal ((Fintype.card ι : ℝ) * T / α))) (gibbsMeasure 0 0 K T) := by
  let Q := gibbsMeasure 0 0 K T
  let v := Real.toNNReal ((Fintype.card ι : ℝ) * T / α)
  let F : (ι → ℝ) → ℝ := ObservedWords.scalarReadout
  have hF : Measurable F := by unfold F ObservedWords.scalarReadout; fun_prop
  have hInt := harmonic_weight_integrable ha hT K hcoercive
  have hZ : 0 < gibbsNormalizer 0 0 K T := integral_exp_pos hInt
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have hwm : Measurable (fun x ↦ gibbsWeight 0 0 K T x / gibbsNormalizer 0 0 K T) :=
      ((continuous_gibbsWeight 0 0 K T).div_const _).measurable
    unfold Q gibbsMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hInt.div_const _) (Eventually.of_forall fun _ ↦
        div_nonneg (Real.exp_pos _).le hZ.le), integral_div]
    change ENNReal.ofReal (gibbsNormalizer 0 0 K T / gibbsNormalizer 0 0 K T) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  refine ⟨hF.aemeasurable, ?_⟩
  symm
  apply TauCeti.Measure.ext_of_mgf
  · simp [integrableExpSet_id_gaussianReal]
  · filter_upwards with t
    rw [mgf_id_map hF.aemeasurable, harmonic_readout_mgf K hα hT hrow hsym hZ]
    have hg : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) := by simp
    rw [mgf_gaussianReal hg, Real.coe_toNNReal _ (by positivity : 0 ≤ (Fintype.card ι : ℝ) * T / α)]
    congr 1
    ring

/-- The normalized initial readout of the native harmonic path is standard normal. -/
theorem harmonic_path_initial_standard_normal {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [Nonempty ι] {K : ι → ι → ℝ} {a α T : ℝ}
    (path : GibbsQuarticPath Q K 0 0 T)
    (ha : 0 < a) (hα : 0 < α) (hT : 0 < T) (hrow : ∀ i, ∑ j, K i j = α)
    (hsym : ∀ i j, K i j = K j i)
    (hcoercive : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    HasLaw (fun w ↦ ObservedWords.scalarReadout (path.state 0 w) /
        Real.sqrt ((Fintype.card ι : ℝ) * T / α)) (gaussianReal 0 1) Q := by
  let v : ℝ := (Fintype.card ι : ℝ) * T / α
  have hv : 0 < v := by
    dsimp only [v]
    positivity
  let c := (Real.sqrt v)⁻¹
  have hscale : HasLaw (fun x : ℝ ↦ c * x) (gaussianReal 0 1) (gaussianReal 0 v.toNNReal) := by
    refine ⟨(by fun_prop), ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ hv.le,
      c, inv_pow, Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  have hlaw := harmonic_initial_readout_hasLaw K ha hα hT hrow hsym hcoercive
  have h := hscale.fun_comp (hlaw.fun_comp path.state_initial)
  simpa only [c, v, div_eq_mul_inv, mul_comm] using h

end C173.RootDensity
