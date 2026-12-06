/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The literal potential and Gibbs tail for C173, Eq. (2) and Appendix A. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace C173

variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean radius in the coordinates of Eq. (2). -/
noncomputable def radiusSq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem coordinate_sq_le_radiusSq (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ radiusSq x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

/-- Half of the original positive quartic term survives after absorbing the indefinite quadratic
and the field. An arbitrary quadratic margin can be retained at the cost of the constant. -/
theorem quarticPotential_lower_bound (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) (a : ℝ) :
    ∃ C : ℝ, ∀ x : ι → ℝ,
      (∑ i, (g i / 8) * x i ^ 4) + a * radiusSq x - C ≤ quarticPotential g h K x := by
  let A : ℝ := ∑ i, ∑ j, |K i j|
  let B : ℝ := ∑ i, |h i|
  let b : ℝ := a + A / 2 + B
  refine ⟨B + ∑ i, 2 * b ^ 2 / g i, fun x => ?_⟩
  have hprod (i j : ι) : |x i| * |x j| ≤ radiusSq x := by
    have hs := sq_nonneg (|x i| - |x j|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith [coordinate_sq_le_radiusSq x i, coordinate_sq_le_radiusSq x j]
  have hsingle (i : ι) : |x i| ≤ 1 + radiusSq x := by
    have hs := sq_nonneg (|x i| - 1)
    rw [sub_sq, sq_abs] at hs
    linarith [coordinate_sq_le_radiusSq x i, sq_nonneg (x i)]
  have hK : -A * radiusSq x ≤ ∑ i, ∑ j, K i j * x i * x j := by
    calc
      -A * radiusSq x = ∑ i, ∑ j, -(|K i j| * radiusSq x) := by
        simp only [A, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        calc
          -(|K i j| * radiusSq x) ≤ -(|K i j| * (|x i| * |x j|)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg _))
          _ = -|K i j * x i * x j| := by rw [abs_mul, abs_mul, mul_assoc]
          _ ≤ _ := neg_abs_le _
  have hh : -B * (1 + radiusSq x) ≤ ∑ i, h i * x i := by
    calc
      -B * (1 + radiusSq x) = ∑ i, -(|h i| * (1 + radiusSq x)) := by
        simp only [B, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc
          -(|h i| * (1 + radiusSq x)) ≤ -(|h i| * |x i|) :=
            neg_le_neg (mul_le_mul_of_nonneg_left (hsingle i) (abs_nonneg _))
          _ = -|h i * x i| := by rw [abs_mul]
          _ ≤ _ := neg_abs_le _
  have absorb (i : ι) :
      b * x i ^ 2 ≤ (g i / 8) * x i ^ 4 + 2 * b ^ 2 / g i := by
    have identity :
        (g i / 8) * x i ^ 4 + 2 * b ^ 2 / g i - b * x i ^ 2 =
          (g i * x i ^ 2 - 4 * b) ^ 2 / (8 * g i) := by
      field_simp [(hg i).ne']
      ring
    have hn : 0 ≤ (g i * x i ^ 2 - 4 * b) ^ 2 / (8 * g i) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hg i).le)
    linarith
  have hs : b * radiusSq x ≤ (∑ i, (g i / 8) * x i ^ 4) + ∑ i, 2 * b ^ 2 / g i := by
    simpa only [radiusSq, Finset.mul_sum, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => absorb i))
  have hquarter : (∑ i, g i * x i ^ 4) / 4 = 2 * (∑ i, (g i / 8) * x i ^ 4) := by
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold quarticPotential
  rw [hquarter]
  dsimp [b] at hs
  linarith

/-- The printed lower bound by a positive multiple of the fourth power of the Euclidean radius. -/
theorem quarticPotential_coercive (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : ι → ℝ,
      c * radiusSq x ^ 2 - C ≤ quarticPotential g h K x := by
  obtain ⟨C, hC⟩ := quarticPotential_lower_bound g h K hg 0
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ g i / 8 := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨1, zero_lt_one, fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i, hi⟩ := Finite.exists_min (fun j => g j / 8)
      exact ⟨g i / 8, div_pos (hg i) (by norm_num), hi⟩
  let n : ℝ := Fintype.card ι
  have hn : 0 < n + 1 := by dsimp [n]; positivity
  refine ⟨c / (n + 1), C, div_pos hc hn, fun x => ?_⟩
  have hcs : radiusSq x ^ 2 ≤ n * ∑ i, x i ^ 4 := by
    have htriv : ∀ i ∈ (Finset.univ : Finset ι), (x i ^ 2) ^ 2 = (1 : ℝ) * x i ^ 4 :=
      fun i _ => by ring
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) => zero_le_one (α := ℝ))
      (fun i _ => by positivity : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ x i ^ 4)
      (fun i hi => (htriv i hi).le)
    simpa only [radiusSq, n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hcs
  have hS : 0 ≤ ∑ i, x i ^ 4 := Finset.sum_nonneg (fun i _ => by positivity)
  have hrad : c / (n + 1) * radiusSq x ^ 2 ≤ c * ∑ i, x i ^ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    calc
      c * radiusSq x ^ 2 ≤ c * (n * ∑ i, x i ^ 4) := mul_le_mul_of_nonneg_left hcs hc.le
      _ ≤ (c * ∑ i, x i ^ 4) * (n + 1) := by nlinarith [mul_nonneg hc.le hS]
  have hsum : c * (∑ i, x i ^ 4) ≤ ∑ i, (g i / 8) * x i ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hsmall i) (by positivity))
  exact (sub_le_sub_right (hrad.trans hsum) C).trans (by simpa only [zero_mul, add_zero] using hC x)

/-- The literal quartic exponential tail used in Appendix A. -/
theorem gibbsWeight_le_quartic (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : ι → ℝ, gibbsWeight g h K T x ≤ C * Real.exp (-c * radiusSq x ^ 2) := by
  obtain ⟨c, C, hc, hC⟩ := quarticPotential_coercive g h K hg
  refine ⟨c / T, Real.exp (C / T), div_pos hc hT, Real.exp_pos _, fun x => ?_⟩
  rw [gibbsWeight, ← Real.exp_add, Real.exp_le_exp]
  apply (div_le_iff₀ hT).2
  have heq : (C / T + -(c / T) * radiusSq x ^ 2) * T = C - c * radiusSq x ^ 2 := by
    field_simp [hT.ne']
    ring
  rw [heq]
  linarith only [hC x]

/-- The Gibbs density is dominated by a Gaussian with any prescribed positive quadratic rate. -/
theorem gibbsWeight_le_gaussian (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    ∃ C : ℝ, ∀ x : ι → ℝ,
      gibbsWeight g h K T x ≤ Real.exp (C / T) * Real.exp (-a * radiusSq x) := by
  obtain ⟨C, hC⟩ := quarticPotential_lower_bound g h K hg (T * a)
  refine ⟨C, fun x => ?_⟩
  rw [gibbsWeight, ← Real.exp_add, Real.exp_le_exp]
  have hsum : 0 ≤ ∑ i, (g i / 8) * x i ^ 4 :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (div_nonneg (hg i).le (by norm_num)) (by positivity))
  apply (div_le_iff₀ hT).2
  rw [add_mul, div_mul_cancel₀ C hT.ne']
  linarith only [hC x, hsum]

theorem continuous_gibbsWeight (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) :
    Continuous (gibbsWeight g h K T) := by
  unfold gibbsWeight quarticPotential
  fun_prop

theorem integrable_gibbsWeight (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    Integrable (gibbsWeight g h K T) := by
  obtain ⟨C, hC⟩ := gibbsWeight_le_gaussian g h K hg hT 1
  have hG : Integrable (fun x : ι → ℝ => Real.exp (-1 * radiusSq x)) := by
    rw [volume_pi]
    simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
      (Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
        (fun _ => integrable_exp_neg_mul_sq zero_lt_one))
  apply (hG.const_mul (Real.exp (C / T))).mono'
    (continuous_gibbsWeight g h K T).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), gibbsWeight] using hC x)

theorem gibbsNormalizer_pos (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    0 < gibbsNormalizer g h K T :=
  integral_exp_pos (integrable_gibbsWeight g h K hg hT)

theorem isProbabilityMeasure_gibbsMeasure (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (gibbsMeasure g h K T) := by
  have hZ := gibbsNormalizer_pos g h K hg hT
  have hi := (integrable_gibbsWeight g h K hg hT).div_const (gibbsNormalizer g h K T)
  refine ⟨?_⟩
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun x => div_nonneg (Real.exp_pos _).le hZ.le)),
    integral_div, ← gibbsNormalizer, div_self hZ.ne', ENNReal.ofReal_one]

theorem isOpenPosMeasure_gibbsMeasure (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    (gibbsMeasure g h K T).IsOpenPosMeasure := by
  have hZ := gibbsNormalizer_pos g h K hg hT
  have hc : Continuous (fun x => gibbsWeight g h K T x / gibbsNormalizer g h K T) :=
    (continuous_gibbsWeight g h K T).div_const _
  have hs : {x | ENNReal.ofReal (gibbsWeight g h K T x / gibbsNormalizer g h K T) ≠ 0} =
      Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ x, fun _ => (ENNReal.ofReal_pos.mpr
      (div_pos (Real.exp_pos _) hZ)).ne'⟩
  refine ⟨fun U hU hne => ?_⟩
  rw [gibbsMeasure, ne_eq, withDensity_apply_eq_zero hc.measurable.ennreal_ofReal, hs,
    Set.univ_inter]
  exact hU.measure_ne_zero volume hne

end C173
