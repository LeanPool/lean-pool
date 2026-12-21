/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntrance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Normalization of the Gaussian chamber entrance densities. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PathLaws

/-- The equally spaced initial Vandermonde is positive. This is the
normalization in `PathLaws.gaussian_vandermonde_harmonic`. -/
theorem spaced_vandermonde_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det := by
  -- Each difference between two distinct, ordered starting positions is positive.
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  have hij : (i : ℝ) < (j : ℝ) := by
    exact_mod_cast (Finset.mem_Ioi.mp hj)
  exact sub_pos.mpr (mul_lt_mul_of_pos_left hij hε)

/-- The normalized Gaussian determinant has unit mass on the ascending chamber,
by `PathLaws.gaussian_vandermonde_harmonic`. -/
theorem integral_spaced_gaussian_chamber_eq_one {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
        (Matrix.vandermonde y).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det)
      {y | StrictMono y} ∧
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
        (Matrix.vandermonde y).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) = 1 := by
  -- Divide the harmonic integral by the positive initial Vandermonde.
  have h := gaussian_vandermonde_harmonic (fun i : Fin n => ε * (i : ℝ)) ht
  refine ⟨h.1.integrableOn.div_const _, ?_⟩
  rw [integral_div, h.2, div_self (ne_of_gt (spaced_vandermonde_pos hε))]

/-- Completing the square bounds a linear exponential by a Gaussian with twice
the variance. This is the scalar envelope for the factorization in
`PathLaws.gaussian_det_eq_exp_vandermonde`. -/
theorem gaussian_exponent_complete_square {t : ℝ} (ht : 0 < t) (b x : ℝ) :
    Real.exp (-x ^ 2 / (2 * t) + b * |x|) ≤
      Real.exp (b ^ 2 * t) * Real.exp (-x ^ 2 / (4 * t)) := by
  -- The difference of the two exponents is a nonnegative square.
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : 0 ≤ (|x| - 2 * b * t) ^ 2 := sq_nonneg _
  have ha : |x| ^ 2 = x ^ 2 := sq_abs x
  have hden : 0 < 4 * t := by positivity
  apply (div_le_div_iff_of_pos_right hden).mp
  field_simp
  nlinarith

/-- Gaussian polynomial envelope integrability, using the scalar moments from
`PathLaws.integrable_gaussianPDFReal_mul_pow`. -/
theorem integrable_gaussianPDFReal_mul_one_add_abs_pow {t : ℝ≥0} (ht : t ≠ 0)
    (k : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 t x * (1 + |x|) ^ k) := by
  -- Every absolute Gaussian moment is integrable.
  have hm (j : ℕ) : Integrable (fun x : ℝ => gaussianPDFReal 0 t x * |x| ^ j) := by
    have h := (integrable_gaussianPDFReal_mul_pow 0 ht j).norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 t _)]
      using h
  -- Expand the polynomial and integrate its finitely many terms.
  have hs : Integrable (fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (gaussianPDFReal 0 t x * |x| ^ (k - j))) := by
    exact integrable_finsetSum _ (fun j _ => (hm (k - j)).const_mul _)
  convert hs using 1
  funext x
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, one_mul]
  ring

/-- A finite product of the scalar Gaussian polynomial envelopes is integrable,
by `PathLaws.integrable_gaussianPDFReal_mul_one_add_abs_pow`. -/
theorem integrable_product_gaussian_polynomial_envelope {n : ℕ} {t : ℝ≥0}
    (ht : t ≠ 0) (k : ℕ) :
    Integrable (fun y : Fin n → ℝ => ∏ i : Fin n,
      gaussianPDFReal 0 t (y i) * (1 + |y i|) ^ k) := by
  -- Integrate the independent coordinate factors as a finite product.
  exact Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal_mul_one_add_abs_pow ht k)

/-- The scalar Gaussian times a linear exponential is bounded by a constant
multiple of the Gaussian with twice the variance, by
`PathLaws.gaussian_exponent_complete_square`. -/
theorem gaussianPDFReal_mul_exp_abs_le {t : ℝ≥0} (ht : 0 < t) (b x : ℝ) :
    gaussianPDFReal 0 t x * Real.exp (b * |x|) ≤
      ((Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
        Real.sqrt (2 * Real.pi * (t : ℝ))) * Real.exp (b ^ 2 * (t : ℝ))) *
        gaussianPDFReal 0 (2 * t) x := by
  -- Apply the completed-square estimate to the exponential factors.
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hs : 0 < Real.sqrt (2 * Real.pi * (t : ℝ)) := by positivity
  have hs2 : 0 < Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
  calc
    _ = (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * (t : ℝ)) + b * |x|) := by rw [Real.exp_add]; ring
    _ ≤ (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ *
        (Real.exp (b ^ 2 * (t : ℝ)) * Real.exp (-x ^ 2 / (4 * (t : ℝ)))) :=
      mul_le_mul_of_nonneg_left (gaussian_exponent_complete_square htR b x) (inv_nonneg.mpr hs.le)
    _ = _ := by
      have he : -(x ^ 2) / (2 * (2 * (t : ℝ))) = -x ^ 2 / (4 * (t : ℝ)) := by ring
      rw [he]
      field_simp

/-- An integrable product Gaussian majorant for linear exponential and
polynomial coordinate factors, from
`PathLaws.gaussianPDFReal_mul_exp_abs_le`. -/
theorem gaussian_product_envelope {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (b : ℝ) (k : ℕ) :
    Integrable (fun y : Fin n → ℝ => ∏ i : Fin n,
      ((Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
        Real.sqrt (2 * Real.pi * (t : ℝ))) * Real.exp (b ^ 2 * (t : ℝ))) *
        (gaussianPDFReal 0 (2 * t) (y i) * (1 + |y i|) ^ k)) ∧
    ∀ y : Fin n → ℝ,
      (∏ i : Fin n, gaussianPDFReal 0 t (y i) * Real.exp (b * |y i|) *
        (1 + |y i|) ^ k) ≤
      (∏ i : Fin n,
        ((Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
          Real.sqrt (2 * Real.pi * (t : ℝ))) * Real.exp (b ^ 2 * (t : ℝ))) *
          (gaussianPDFReal 0 (2 * t) (y i) * (1 + |y i|) ^ k)) := by
  -- Each larger-variance coordinate factor is integrable.
  constructor
  · exact Integrable.fintype_prod (fun _ : Fin n =>
      (integrable_gaussianPDFReal_mul_one_add_abs_pow (by positivity : 2 * t ≠ 0) k).const_mul _)
  -- Multiply the completed-square bounds over coordinates.
  · intro y
    apply Finset.prod_le_prod₀
    · intro i hi
      exact mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le) (by
        positivity)
    · intro i hi
      have h := mul_le_mul_of_nonneg_right (gaussianPDFReal_mul_exp_abs_le ht b (y i))
        (show 0 ≤ (1 + |y i|) ^ k by positivity)
      convert h using 1; ring

/-- The exponential divided-difference estimate from the mean value theorem,
used with the factorization `PathLaws.gaussian_det_eq_exp_vandermonde`. -/
theorem abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp b - Real.exp a| ≤ Real.exp (|a| + |b|) * |b - a| := by
  -- Both endpoints lie in an interval on which the derivative is bounded.
  let M : ℝ := |a| + |b|
  have ha : a ∈ Set.Icc (-M) M := by
    constructor <;> dsimp [M] <;> linarith [neg_abs_le a, le_abs_self a, abs_nonneg b]
  have hb : b ∈ Set.Icc (-M) M := by
    constructor <;> dsimp [M] <;> linarith [neg_abs_le b, le_abs_self b, abs_nonneg a]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (s := Set.Icc (-M) M)
    (fun x hx => Real.differentiableAt_exp)
    (fun x hx => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr hx.2)
    (convex_Icc _ _) ha hb
  simpa only [Real.norm_eq_abs, M] using h

/-- The divided exponential factor for equally spaced starts is bounded
uniformly for small positive spacing, using `PathLaws.abs_exp_sub_exp_le`. -/
theorem abs_exp_pair_factor_le (a b t d ε : ℝ) (ht : 0 < t) (hd : 0 < d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(Real.exp (ε * b / t) - Real.exp (ε * a / t)) / (ε * d)| ≤
      (|b - a| / (t * d)) * Real.exp ((|a| + |b|) / t) := by
  -- Bound both endpoints of the exponential interval uniformly in ε.
  have hab (x : ℝ) : |ε * x / t| ≤ |x| / t := by
    rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg x) hε1) ht.le
  have hexp : Real.exp (|ε * a / t| + |ε * b / t|) ≤
      Real.exp ((|a| + |b|) / t) := by
    apply Real.exp_le_exp.mpr
    rw [add_div]
    exact add_le_add (hab a) (hab b)
  have hdiff : |ε * b / t - ε * a / t| = ε * |b - a| / t := by
    rw [show ε * b / t - ε * a / t = ε * (b - a) / t by ring,
      abs_div, abs_mul, abs_of_pos hε, abs_of_pos ht]
  -- Apply the mean-value estimate and cancel the positive spacing.
  rw [abs_div, abs_of_pos (mul_pos hε hd)]
  calc
    _ ≤ (Real.exp (|ε * a / t| + |ε * b / t|) *
        |ε * b / t - ε * a / t|) / (ε * d) :=
      div_le_div_of_nonneg_right (abs_exp_sub_exp_le _ _) (mul_pos hε hd).le
    _ ≤ (Real.exp ((|a| + |b|) / t) * (ε * |b - a| / t)) / (ε * d) := by
      rw [hdiff]
      gcongr
    _ = _ := by field_simp

/-- A coordinate-gap bound for the Vandermonde factors in
`PathLaws.exp_vandermonde_div_spaced`. -/
theorem abs_sub_le_one_add_abs_mul (a b : ℝ) :
    |b - a| ≤ (1 + |a|) * (1 + |b|) := by
  -- Apply the triangle inequality and add nonnegative terms.
  have h := abs_sub b a
  have hp : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  nlinarith

/-- Equally spaced starting positions are strictly increasing for positive
spacing, as required by `PathLaws.gaussian_vandermonde_harmonic`. -/
theorem strictMono_spaced_start {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    StrictMono (fun i : Fin n => ε * (i : ℝ)) := by
  -- Multiplication by positive spacing preserves the order of the indices.
  intro i j hij
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hε

/-- The normalized Gaussian determinant is nonnegative on the ascending
chamber, by the product in `PathLaws.gaussian_det_eq_exp_vandermonde`. -/
theorem spaced_gaussian_chamber_density_nonneg {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (y : Fin n → ℝ)
    (hy : StrictMono y) :
    0 ≤ (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
      (Matrix.vandermonde y).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det := by
  -- Ordered coordinates give nonnegative Vandermonde differences.
  have hv : 0 ≤ (Matrix.vandermonde y).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_nonneg (fun i hi => Finset.prod_nonneg (fun j hj =>
      sub_nonneg.mpr (le_of_lt (hy (Finset.mem_Ioi.mp hj)))))
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have he : 0 ≤ (Matrix.vandermonde (fun j => Real.exp (ε * y j / (t : ℝ)))).det := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_lt (hy (Finset.mem_Ioi.mp hj))) hε.le) htR.le
  -- The row and column Gaussian factors are nonnegative.
  rw [gaussian_det_eq_exp_vandermonde]
  apply div_nonneg _ (spaced_vandermonde_pos hε).le
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
      (Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _))) he) hv

/-- A product over ordered pairs is bounded by coordinate powers, as used
for the Vandermonde factors in `PathLaws.exp_vandermonde_div_spaced`. -/
theorem ordered_pair_product_le_coordinate_powers {n : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 1 ≤ u i) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i * u j)) ≤
      ∏ i : Fin n, u i ^ (2 * n) := by
  -- Add all missing pairs, whose factors are at least one.
  calc
    _ ≤ ∏ i : Fin n, ∏ j : Fin n, (u i * u j) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.prod_nonneg (fun j hj => mul_nonneg (by linarith [hu i]) (by linarith [hu j]))
      · intro i hi
        apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        · intro j hj
          exact mul_nonneg (by linarith [hu i]) (by linarith [hu j])
        · intro j hj hjnot
          nlinarith [hu i, hu j, mul_nonneg (show 0 ≤ u i - 1 by linarith [hu i]) (show 0 ≤ u j - 1
            by linarith [hu j])]
    -- Reorder the full product and count each coordinate twice per index.
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        ← Finset.prod_pow]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← pow_add]
      congr 1
      omega

/-- The explicit pointwise entrance density is nonnegative on the chamber,
from `PathLaws.tendsto_gaussian_chamber_entrance` and
`PathLaws.spaced_gaussian_chamber_density_nonneg`. -/
theorem gaussian_chamber_entrance_nonneg {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (y : Fin n → ℝ) (hy : StrictMono y) :
    0 ≤ (∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
      (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) := by
  -- The nonnegative approximating densities converge pointwise.
  apply ge_of_tendsto (tendsto_gaussian_chamber_entrance y t ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact spaced_gaussian_chamber_density_nonneg ht hε y hy

/-- A uniform finite-product bound for the normalized density, obtained from
`PathLaws.gaussian_det_eq_exp_vandermonde` and
`PathLaws.abs_exp_pair_factor_le`. -/
theorem abs_spaced_gaussian_chamber_density_le {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin n → ℝ) :
    |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
      (Matrix.vandermonde y).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| ≤
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
    (∏ i : Fin n, gaussianPDFReal 0 t (y i) *
      Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |y i|) *
      (1 + |y i|) ^ (4 * n)) := by
  classical
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let u : Fin n → ℝ := fun i => (1 + |y i|) ^ 2 * Real.exp (|y i| / (t : ℝ))
  have hu : ∀ i, 1 ≤ u i := by
    intro i
    have he : 1 ≤ Real.exp (|y i| / (t : ℝ)) :=
      Real.one_le_exp (by positivity)
    dsimp [u]
    have hp : 1 ≤ (1 + |y i|) ^ 2 := by nlinarith [abs_nonneg (y i)]
    nlinarith
  -- Multiply the gap estimate and the uniform divided-exponential estimate.
  have hpair (i j : Fin n) (hij : j ∈ Finset.Ioi i) :
      |(y j - y i) * ((Real.exp (ε * y j / (t : ℝ)) -
        Real.exp (ε * y i / (t : ℝ))) / (ε * ((j : ℝ) - (i : ℝ))))| ≤
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ * (u i * u j) := by
    have hd : 0 < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hij)
    have hg := abs_sub_le_one_add_abs_mul (y i) (y j)
    have hf := abs_exp_pair_factor_le (y i) (y j) (t : ℝ) _ ε htR hd hε hε1
    rw [abs_mul]
    calc
      _ ≤ ((1 + |y i|) * (1 + |y j|)) *
          ((|y j - y i| / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) *
            Real.exp ((|y i| + |y j|) / (t : ℝ))) :=
        mul_le_mul hg hf (abs_nonneg _) (by positivity)
      _ ≤ ((1 + |y i|) * (1 + |y j|)) *
          ((((1 + |y i|) * (1 + |y j|)) /
            ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) *
            Real.exp ((|y i| + |y j|) / (t : ℝ))) := by gcongr
      _ = _ := by
        dsimp [u]
        rw [add_div, Real.exp_add]
        ring
  have hprod :
      |∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) * ((Real.exp (ε * y j / (t : ℝ)) -
          Real.exp (ε * y i / (t : ℝ))) / (ε * ((j : ℝ) - (i : ℝ))))| ≤
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) * ∏ i : Fin n, u i ^ (2 * n) := by
    -- Separate the deterministic denominators and collect the coordinate powers.
    simp only [Finset.abs_prod]
    calc
      _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ * (u i * u j) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Finset.prod_nonneg (fun j hj => abs_nonneg _)
        · intro i hi
          exact Finset.prod_le_prod₀ (fun j hj => abs_nonneg _) (fun j hj => hpair i j hj)
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i * u j)) := by
            simp only [Finset.prod_mul_distrib]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (ordered_pair_product_le_coordinate_powers u hu)
        apply Finset.prod_nonneg
        intro i hi
        apply Finset.prod_nonneg
        intro j hj
        have hd : 0 < (j : ℝ) - (i : ℝ) :=
          sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
        positivity
  -- The row exponential factors have absolute value at most one.
  have hrow : |∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))| ≤ 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro i hi
      exact abs_nonneg _
    · intro i hi
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have heq :
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
        (Matrix.vandermonde y).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det =
      (∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) *
      (∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) * ((Real.exp (ε * y j / (t : ℝ)) -
          Real.exp (ε * y i / (t : ℝ))) / (ε * ((j : ℝ) - (i : ℝ))))) := by
    rw [gaussian_det_eq_exp_vandermonde]
    have hp := exp_vandermonde_div_spaced y (t : ℝ) ε
    rw [show (Matrix.vandermonde y).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j - y i) from Matrix.det_vandermonde y]
    simp only [Finset.prod_mul_distrib]
    rw [← hp]
    ring
  rw [heq, abs_mul, abs_mul]
  have hg : 0 ≤ ∏ i : Fin n, gaussianPDFReal 0 t (y i) :=
    Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
  rw [abs_of_nonneg hg]
  calc
    _ ≤ (1 * ∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) * ∏ i : Fin n, u i ^ (2 * n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hrow hg) hprod (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [one_mul]
      simp only [u, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      rw [show (2 * (2 * n)) = 4 * n by omega]
      rw [show (∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
            ∏ i : Fin n, (1 + |y i|) ^ (4 * n) *
              Real.exp ((2 * n : ℕ) * (|y i| / (t : ℝ)))) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
          ((∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
            ∏ i : Fin n, (1 + |y i|) ^ (4 * n) *
              Real.exp ((2 * n : ℕ) * (|y i| / (t : ℝ)))) by ring]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have he : Real.exp ((2 * n : ℕ) * (|y i| / (t : ℝ))) =
          Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |y i|) := by
        congr 1
        ring
      rw [he]
      ring

/-- A common integrable majorant for the exact normalized densities, from
`PathLaws.abs_spaced_gaussian_chamber_density_le` and
`PathLaws.gaussian_product_envelope`. -/
theorem exists_spaced_gaussian_chamber_majorant {n : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M ∧ (∀ y, 0 ≤ M y) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Fin n → ℝ,
        |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| ≤ M y := by
  classical
  let C : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹
  have hC : 0 ≤ C := by
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hd : 0 < (j : ℝ) - (i : ℝ) :=
      sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
    positivity
  -- Enlarge the variance to absorb the exponential coordinate factors.
  obtain ⟨hI, hB⟩ := gaussian_product_envelope (n := n) ht
    (((2 * n : ℕ) : ℝ) / (t : ℝ)) (4 * n)
  refine ⟨_, hI.const_mul C, ?_, ?_⟩
  · intro y
    apply mul_nonneg hC
    exact Finset.prod_nonneg (fun i hi => by
      have hg := gaussianPDFReal_nonneg 0 (2 * t) (y i)
      positivity)
  · intro ε hε hε1 y
    exact (abs_spaced_gaussian_chamber_density_le ht hε hε1 y).trans
      (mul_le_mul_of_nonneg_left (hB y) hC)

/-- The exact chamber densities converge in L1 to their unit-mass entrance
 density. This is the density calculation for DOV, Section `SS:brownian`, using
`PathLaws.tendsto_gaussian_chamber_entrance` and
`PathLaws.gaussian_vandermonde_harmonic`. -/
theorem gaussian_chamber_entrance_l1 {n : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    IntegrableOn (fun y : Fin n → ℝ =>
      (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))) {y | StrictMono y} ∧
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))) = 1 ∧
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : Fin n → ℝ | StrictMono y},
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → IntegrableOn (fun y : Fin n → ℝ =>
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))|)
      {y | StrictMono y} := by
  classical
  let D := fun (ε : ℝ) (y : Fin n → ℝ) =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
      (Matrix.vandermonde y).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det
  let L := fun y : Fin n → ℝ =>
    (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))
  let μ := volume.restrict {y : Fin n → ℝ | StrictMono y}
  change Integrable L μ ∧ (∫ y, L y ∂μ) = 1 ∧
    Filter.Tendsto (fun ε : ℝ => ∫ y, |D ε y - L y| ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → Integrable (fun y => |D ε y - L y|) μ
  obtain ⟨M, hM, _hMpos, hbound⟩ := exists_spaced_gaussian_chamber_majorant (n := n) ht
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 from
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with ε
          hε hε1
    exact ⟨hε, hε1.le⟩
  have hlim (y : Fin n → ℝ) : Filter.Tendsto (fun ε => D ε y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L y)) := tendsto_gaussian_chamber_entrance y t ht
  -- Pass the common bound to the pointwise limit and obtain its integrability.
  have hLbound (y : Fin n → ℝ) : |L y| ≤ M y := by
    apply le_of_tendsto (hlim y |>.abs)
    filter_upwards [hsmall] with ε hε using hbound ε hε.1 hε.2 y
  have hLcont : Continuous L := by
    dsimp [L, gaussianPDFReal_def]
    simp only [Matrix.det_vandermonde]
    fun_prop
  have hLI : Integrable L μ := (hM.integrableOn).mono'
    hLcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs] using hLbound y))
  -- Dominated convergence transfers the exact harmonic unit mass to the limit.
  have hmasslim : Filter.Tendsto (fun ε => ∫ y, D ε y ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ y, L y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence M
    · filter_upwards [hsmall] with ε hε using
        (integral_spaced_gaussian_chamber_eq_one (n := n) ht hε.1).1.aestronglyMeasurable
    · filter_upwards [hsmall] with ε hε
      exact Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using hbound ε hε.1 hε.2 y)
    · exact hM.integrableOn
    · exact Filter.Eventually.of_forall hlim
  have hmass : (∫ y, L y ∂μ) = 1 := by
    apply tendsto_nhds_unique hmasslim
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hsmall] with ε hε using
      (integral_spaced_gaussian_chamber_eq_one (n := n) ht hε.1).2.symm
  refine ⟨hLI, hmass, ?_, ?_⟩
  -- The absolute differences tend to zero and are bounded by twice the majorant.
  have hconv : Filter.Tendsto (fun ε : ℝ => ∫ y, |D ε y - L y| ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _y, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => 2 * M y)
    · filter_upwards [hsmall] with ε hε using
        ((integral_spaced_gaussian_chamber_eq_one (n := n) ht hε.1).1.aestronglyMeasurable.sub
          hLI.aestronglyMeasurable).norm
    · filter_upwards [hsmall] with ε hε
      exact Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        have hb := hbound ε hε.1 hε.2 y
        have hl := hLbound y
        linarith [abs_sub (D ε y) (L y)])
    · exact (hM.const_mul 2).integrableOn
    · exact Filter.Eventually.of_forall (fun y => by
        simpa only [sub_self, abs_zero] using ((hlim y).sub_const (L y)).abs)
  · simpa only [integral_zero] using hconv
  · intro ε hε
    -- Subtraction and absolute value preserve integrability of the two densities.
    exact ((integral_spaced_gaussian_chamber_eq_one (n := n) ht hε).1.sub hLI).norm

end PathLaws
