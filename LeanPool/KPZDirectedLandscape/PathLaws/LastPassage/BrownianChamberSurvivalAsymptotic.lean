/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberArbitraryRay
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntranceLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDensity
public import Mathlib.Analysis.Complex.Exponential

/-! Preparatory identities for Brownian chamber survival asymptotics. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws

/-- Scaling the starting vector scales its Vandermonde determinant by the
product of the column powers, as in `inv_vandermonde_exp_det_eq`. -/
theorem vandermonde_det_mul_start {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    (Matrix.vandermonde (fun i => ε * x i)).det =
      (∏ k : Fin n, ε ^ k.val) * (Matrix.vandermonde x).det := by
  -- Extract the scaling factor from each power column.
  have he : Matrix.vandermonde (fun i => ε * x i) =
      Matrix.of (fun i j : Fin n => ε ^ j.val * (Matrix.vandermonde x) i j) := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.of_apply, mul_pow]
  rw [he, Matrix.det_mul_row]

/-- The Vandermonde-normalized killed Gaussian density is integrable on the
chamber, by `integrable_brownian_chamber_det`. -/
theorem integrableOn_normalized_brownian_chamber_det {n : ℕ}
    (t : ℝ≥0) (x : Fin n → ℝ) (ε : ℝ) :
    IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * x i) t (y j)).det /
        (Matrix.vandermonde (fun i => ε * x i)).det) {y | StrictMono y} := by
  -- The denominator is constant in the terminal vector.
  exact ((integrable_brownian_chamber_det t (fun i => ε * x i)).integrableOn).div_const _

/-- The exponential Taylor remainder is bounded globally by a power times an
exponential, by `Complex.norm_exp_sub_sum_le_norm_mul_exp`. -/
theorem abs_exp_sub_taylor_le (z : ℝ) (k : ℕ) :
    |Real.exp z - ∑ m ∈ Finset.range k, z ^ m / (m.factorial : ℝ)| ≤
      |z| ^ k * Real.exp |z| := by
  -- Restrict the complex exponential remainder estimate to the real axis.
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) k
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using h

/-- Inverse Vandermonde rows cancel the Taylor polynomial below their row
order, by `inv_vandermonde_power_sum`. -/
theorem inv_vandermonde_exp_eq_remainders {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (k : Fin n) (ε b : ℝ) :
    (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b))) =
      ∑ i, (Matrix.vandermonde x)⁻¹ k i *
        (Real.exp (ε * (x i * b)) -
          ∑ ℓ ∈ Finset.range k.val, (ε * (x i * b)) ^ ℓ / (ℓ.factorial : ℝ)) := by
  classical
  -- Each Taylor coefficient below k is an inverse-Vandermonde moment.
  have hz (ℓ : ℕ) (hℓ : ℓ < k.val) :
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * x i ^ ℓ) = 0 := by
    have hn : k ≠ (⟨ℓ, lt_trans hℓ k.isLt⟩ : Fin n) := by
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    simpa only [hn, ↓reduceIte] using
      inv_vandermonde_power_sum x hx k ⟨ℓ, lt_trans hℓ k.isLt⟩
  have hp : (∑ i, (Matrix.vandermonde x)⁻¹ k i *
      (∑ ℓ ∈ Finset.range k.val, (ε * (x i * b)) ^ ℓ / (ℓ.factorial : ℝ))) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro ℓ hℓ
    have he : (∑ i, (Matrix.vandermonde x)⁻¹ k i *
        ((ε * (x i * b)) ^ ℓ / (ℓ.factorial : ℝ))) =
        (ε ^ ℓ * b ^ ℓ / (ℓ.factorial : ℝ)) *
          (∑ i, (Matrix.vandermonde x)⁻¹ k i * x i ^ ℓ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [mul_pow]
      ring
    rw [he, hz ℓ (Finset.mem_range.mp hℓ), mul_zero]
  -- Subtract the vanishing finite Taylor polynomial.
  simp only [mul_sub, Finset.sum_sub_distrib, hp, sub_zero]

/-- The scaled exponential remainder has a uniform bound for small positive
scales, by `abs_exp_sub_taylor_le`. -/
theorem abs_scaled_exp_remainder_le (a ε : ℝ) (k : ℕ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(Real.exp (ε * a) - ∑ ℓ ∈ Finset.range k,
      (ε * a) ^ ℓ / (ℓ.factorial : ℝ)) / ε ^ k| ≤
      |a| ^ k * Real.exp |a| := by
  -- Divide the Taylor estimate by the positive scale and enlarge its exponent.
  have hp : 0 < ε ^ k := pow_pos hε k
  have ha : |ε * a| ≤ |a| := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg a]
  have h := abs_exp_sub_taylor_le (ε * a) k
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ |ε * a| ^ k * Real.exp |ε * a| := h
    _ ≤ (ε ^ k * |a| ^ k) * Real.exp |a| := by
      rw [abs_mul, abs_of_pos hε, mul_pow]
      gcongr
      simpa only [abs_mul, abs_of_pos hε] using ha
    _ = _ := by ring

/-- An inverse-Vandermonde row of the normalized exponential matrix is
bounded by the sum of its scalar Taylor envelopes, using
`inv_vandermonde_exp_eq_remainders` and `abs_scaled_exp_remainder_le`. -/
theorem abs_inv_vandermonde_exp_entry_le {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (k : Fin n) (ε b : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b))) / ε ^ k.val| ≤
      ∑ i, |(Matrix.vandermonde x)⁻¹ k i| *
        (|x i * b| ^ k.val * Real.exp |x i * b|) := by
  -- Cancel the lower Taylor coefficients before dividing by the scale.
  rw [inv_vandermonde_exp_eq_remainders x hx k ε b, Finset.sum_div]
  calc
    _ ≤ ∑ i, |(Matrix.vandermonde x)⁻¹ k i *
        (Real.exp (ε * (x i * b)) -
          ∑ ℓ ∈ Finset.range k.val, (ε * (x i * b)) ^ ℓ / (ℓ.factorial : ℝ)) /
          ε ^ k.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_div_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_scaled_exp_remainder_le (x i * b) ε k.val hε hε1) (abs_nonneg _)

/-- A common exponential envelope for a normalized inverse-Vandermonde row,
obtained from `abs_inv_vandermonde_exp_entry_le`. -/
theorem abs_inv_vandermonde_exp_entry_envelope {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (k : Fin n) (ε b : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b))) / ε ^ k.val| ≤
      (∑ i, |(Matrix.vandermonde x)⁻¹ k i| * |x i| ^ k.val) *
        (|b| ^ k.val * Real.exp ((∑ i, |x i|) * |b|)) := by
  classical
  -- Bound every starting coordinate by the sum of their absolute values.
  have hxbound (i : Fin n) : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, |(Matrix.vandermonde x)⁻¹ k i| *
        (|x i * b| ^ k.val * Real.exp |x i * b|) :=
      abs_inv_vandermonde_exp_entry_le x hx k ε b hε hε1
    _ ≤ ∑ i, (|(Matrix.vandermonde x)⁻¹ k i| * |x i| ^ k.val) *
        (|b| ^ k.val * Real.exp ((∑ j, |x j|) * |b|)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, mul_pow]
      have he : Real.exp (|x i| * |b|) ≤ Real.exp ((∑ j, |x j|) * |b|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hxbound i) (abs_nonneg b))
      nlinarith [mul_nonneg (abs_nonneg ((Matrix.vandermonde x)⁻¹ k i))
        (pow_nonneg (abs_nonneg (x i)) k.val),
        mul_nonneg (pow_nonneg (abs_nonneg b) k.val) (sub_nonneg.mpr he)]
    _ = _ := (Finset.sum_mul ..).symm

/-- Expanding the determinant bounds the normalized exponential determinant
by products of the row envelopes, using `abs_inv_vandermonde_exp_entry_envelope`. -/
theorem abs_inv_vandermonde_exp_det_le {n : ℕ} (x b : Fin n → ℝ)
    (hx : StrictMono x) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val).det| ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
        (∑ i, |(Matrix.vandermonde x)⁻¹ (σ j) i| * |x i| ^ (σ j).val) *
          (|b j| ^ (σ j).val * Real.exp ((∑ i, |x i|) * |b j|)) := by
  classical
  -- Apply the triangle inequality to the permutation expansion.
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n,
          (∑ i, (Matrix.vandermonde x)⁻¹ (σ j) i * Real.exp (ε * (x i * b j))) /
            ε ^ (σ j).val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro σ hσ
      -- Bound each matrix entry by its uniform row estimate.
      rw [abs_mul, Finset.abs_prod]
      have hs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [hs, one_mul]
      apply Finset.prod_le_prod₀
      · intro j hj
        exact abs_nonneg _
      · intro j hj
        exact abs_inv_vandermonde_exp_entry_envelope x hx (σ j) ε (b j) hε hε1

/-- A common rank-dependent polynomial envelope for the determinant, obtained
from `abs_inv_vandermonde_exp_det_le`. -/
theorem abs_inv_vandermonde_exp_det_rank_envelope {n : ℕ} (x b : Fin n → ℝ)
    (hx : StrictMono x) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val).det| ≤
      (∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
        ∑ i, |(Matrix.vandermonde x)⁻¹ (σ j) i| * |x i| ^ (σ j).val) *
      ∏ j : Fin n, ((1 + |b j|) ^ n * Real.exp ((∑ i, |x i|) * |b j|)) := by
  classical
  -- Enlarge each row power, then factor out the common coordinate product.
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
        (∑ i, |(Matrix.vandermonde x)⁻¹ (σ j) i| * |x i| ^ (σ j).val) *
          (|b j| ^ (σ j).val * Real.exp ((∑ i, |x i|) * |b j|)) :=
      abs_inv_vandermonde_exp_det_le x b hx ε hε hε1
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
        (∑ i, |(Matrix.vandermonde x)⁻¹ (σ j) i| * |x i| ^ (σ j).val) *
          ((1 + |b j|) ^ n * Real.exp ((∑ i, |x i|) * |b j|)) := by
      apply Finset.sum_le_sum
      intro σ hσ
      apply Finset.prod_le_prod₀
      · intro j hj
        positivity
      · intro j hj
        have hp : |b j| ^ (σ j).val ≤ (1 + |b j|) ^ n := by
          calc
            _ ≤ (1 + |b j|) ^ (σ j).val :=
              pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
            _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg (b j)]) (σ j).isLt.le
        have hc : 0 ≤ ∑ i, |(Matrix.vandermonde x)⁻¹ (σ j) i| * |x i| ^ (σ j).val :=
          Finset.sum_nonneg (fun i hi => by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) hc
    _ = _ := by
      simp only [Finset.prod_mul_distrib, ← Finset.sum_mul]

/-- The normalized unit-time Gaussian determinant admits a common integrable
majorant, by `abs_inv_vandermonde_exp_det_rank_envelope` and
`gaussian_product_envelope`. -/
theorem exists_arbitrary_ray_gaussian_majorant {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) :
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M ∧ (∀ y, 0 ≤ M y) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Fin n → ℝ,
        |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * x i) 1 (y j)).det /
          (Matrix.vandermonde (fun i => ε * x i)).det| ≤ M y := by
  classical
  let C : ℝ := ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
    ∑ i, |(Matrix.vandermonde x)⁻¹ (σ j) i| * |x i| ^ (σ j).val
  let B : ℝ := ∑ i, |x i|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  -- A larger variance absorbs each exponential coordinate factor.
  obtain ⟨hI, hB⟩ := gaussian_product_envelope (n := n) (t := 1) (by norm_num) B n
  refine ⟨fun y => C * ∏ i : Fin n,
      ((Real.sqrt (2 * Real.pi * (2 * (1 : ℝ))) /
        Real.sqrt (2 * Real.pi * (1 : ℝ))) * Real.exp (B ^ 2 * (1 : ℝ))) *
        (gaussianPDFReal 0 (2 * (1 : ℝ≥0)) (y i) * (1 + |y i|) ^ n),
    hI.const_mul C, ?_, ?_⟩
  · intro y
    apply mul_nonneg hC
    apply Finset.prod_nonneg
    intro i hi
    exact mul_nonneg (by positivity) (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))
  · intro ε hε hε1 y
    -- Factor the Gaussian determinant and identify its normalized exponential matrix.
    have heq :
        (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * x i) 1 (y j)).det /
          (Matrix.vandermonde (fun i => ε * x i)).det =
        (∏ i : Fin n, Real.exp (-(ε * x i) ^ 2 / 2)) *
        (∏ j : Fin n, gaussianPDFReal 0 1 (y j)) *
        (Matrix.of fun (k j : Fin n) =>
          (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * y j))) / ε ^ k.val).det := by
      rw [gaussian_det_eq_exp_matrix, inv_vandermonde_exp_det_eq x y hx (ne_of_gt hε)]
      simp only [NNReal.coe_one, mul_one, div_one, mul_assoc]
      ring
    have hr : |∏ i : Fin n, Real.exp (-(ε * x i) ^ 2 / 2)| ≤ 1 := by
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀
      · intro i hi
        exact abs_nonneg _
      · intro i hi
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    have hg : 0 ≤ ∏ i : Fin n, gaussianPDFReal 0 1 (y i) :=
      Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
    have hd := abs_inv_vandermonde_exp_det_rank_envelope x y hx ε hε hε1
    change _ ≤ C * ∏ j : Fin n, ((1 + |y j|) ^ n * Real.exp (B * |y j|)) at hd
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hg]
    calc
      _ ≤ (1 * ∏ i : Fin n, gaussianPDFReal 0 1 (y i)) *
          (C * ∏ j : Fin n, ((1 + |y j|) ^ n * Real.exp (B * |y j|))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hr hg) hd (abs_nonneg _) (by positivity)
      _ = C * ∏ j : Fin n, gaussianPDFReal 0 1 (y j) * Real.exp (B * |y j|) *
          (1 + |y j|) ^ n := by
        rw [one_mul, show (∏ i : Fin n, gaussianPDFReal 0 1 (y i)) *
          (C * ∏ j : Fin n, ((1 + |y j|) ^ n * Real.exp (B * |y j|))) =
          C * ((∏ i : Fin n, gaussianPDFReal 0 1 (y i)) *
            ∏ j : Fin n, ((1 + |y j|) ^ n * Real.exp (B * |y j|))) by ring,
          ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB y) hC

/-- Integrating the arbitrary-ray limit at unit time gives the chamber integral
limit, using `tendsto_gaussian_chamber_arbitrary_ray` and
`exists_arbitrary_ray_gaussian_majorant`. -/
theorem tendsto_integral_arbitrary_ray_gaussian {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) :
    IntegrableOn (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) {y | StrictMono y} ∧
    (∀ ε : ℝ, 0 < ε → IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * x i) 1 (y j)).det /
        (Matrix.vandermonde (fun i => ε * x i)).det) {y | StrictMono y}) ∧
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : Fin n → ℝ | StrictMono y},
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * x i) 1 (y j)).det /
        (Matrix.vandermonde (fun i => ε * x i)).det)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in {y : Fin n → ℝ | StrictMono y},
        ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
          (∏ k : Fin n, (k.val.factorial : ℝ)))) := by
  classical
  let D := fun (ε : ℝ) (y : Fin n → ℝ) =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * x i) 1 (y j)).det /
      (Matrix.vandermonde (fun i => ε * x i)).det
  let L := fun y : Fin n → ℝ =>
    ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
      (∏ k : Fin n, (k.val.factorial : ℝ))
  let μ := volume.restrict {y : Fin n → ℝ | StrictMono y}
  change Integrable L μ ∧ (∀ ε : ℝ, 0 < ε → Integrable (D ε) μ) ∧ Filter.Tendsto (fun ε => ∫ y,
    D ε y ∂μ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ y, L y ∂μ))
  obtain ⟨M, hM, _, hbound⟩ := exists_arbitrary_ray_gaussian_majorant x hx
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 from
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)]
      with ε hε hε1
    exact ⟨hε, hε1.le⟩
  have hlim (y : Fin n → ℝ) : Filter.Tendsto (fun ε => D ε y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L y)) := by
    simpa only [NNReal.coe_one, one_pow, one_mul] using
      tendsto_gaussian_chamber_arbitrary_ray x y hx 1 (by norm_num)
  -- The common bound passes to the pointwise limit.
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
  refine ⟨hLI, fun ε _ => integrableOn_normalized_brownian_chamber_det 1 x ε, ?_⟩
  -- Dominated convergence exchanges the arbitrary-ray limit and chamber integral.
  apply tendsto_integral_filter_of_dominated_convergence M
  · exact Filter.Eventually.of_forall fun ε =>
      (integrableOn_normalized_brownian_chamber_det 1 x ε).aestronglyMeasurable
  · filter_upwards [hsmall] with ε hε
    exact Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs] using hbound ε hε.1 hε.2 y)
  · exact hM.integrableOn
  · exact Filter.Eventually.of_forall hlim

/-- The explicit limiting mass in `tendsto_integral_arbitrary_ray_gaussian`
is integrable and positive, as required in DOV, Section `SS:brownian`. -/
theorem integral_arbitrary_ray_gaussian_pos (n : ℕ) :
    IntegrableOn (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) {y | StrictMono y} ∧
    0 < ∫ y in {y : Fin n → ℝ | StrictMono y},
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ)) := by
  classical
  let L := fun y : Fin n → ℝ =>
    ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
      (∏ k : Fin n, (k.val.factorial : ℝ))
  let C := {y : Fin n → ℝ | StrictMono y}
  -- A fixed ascending ray supplies integrability, including the empty vector.
  have hx : StrictMono (fun i : Fin n => (i : ℝ)) := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact Nat.cast_lt.mpr hij
  have hI := (tendsto_integral_arbitrary_ray_gaussian _ hx).1
  have hpos (y : Fin n → ℝ) (hy : y ∈ C) : 0 < L y := by
    have hv : 0 < (Matrix.vandermonde y).det := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
        sub_pos.mpr (hy (Finset.mem_Ioi.mp hj))
    exact div_pos (mul_pos (Finset.prod_pos fun j _ =>
      gaussianPDFReal_pos 0 1 (y j) (by norm_num)) hv)
      (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  -- The chamber is nonempty and open, so it has positive Lebesgue measure.
  have hC : IsOpen C := by
    change IsOpen {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  have hnonneg : 0 ≤ᵐ[volume.restrict C] L := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with y hy
    exact (hpos y hy).le
  -- Positivity on the chamber identifies the support of the restricted density.
  refine ⟨hI, (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hI).mpr ?_⟩
  have heq : Function.support L ∩ C = C := by
    apply Set.inter_eq_right.mpr
    intro y hy
    exact (hpos y hy).ne'
  rw [heq]
  exact hC.measure_pos volume ⟨_, hx⟩

/-- The total real mass of the actual killed endpoint kernel is its chamber
integral, by `brownian_chamber_killed_transition_density`. -/
theorem brownian_chamber_killed_total_mass {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    let Q := fun i => (W i).toMeasure.map (brownianChamberPath T (x i))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
      ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
    let N := ((Measure.pi Q).restrict A).map
      (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
    IntegrableOn (fun y : Fin n → ℝ =>
      Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) {y | StrictMono y} ∧
    (N Set.univ).toReal = ∫ y in {y : Fin n → ℝ | StrictMono y},
      Matrix.det (fun i j => gaussianPDFReal (x i) T (y j)) := by
  classical
  intro Q A N
  let C := {y : Fin n → ℝ | StrictMono y}
  let d := fun y : Fin n → ℝ => Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  -- The accepted density theorem identifies the full killed endpoint measure.
  have hN := brownian_chamber_killed_transition_density W hW T hT x hx
  change N = (volume.withDensity (fun y => ENNReal.ofReal (d y))).restrict C at hN
  have hI : IntegrableOn d C := (integrable_brownian_chamber_det T x).integrableOn
  have hnonneg : 0 ≤ᵐ[volume.restrict C] d := by
    filter_upwards [ae_restrict_mem hC] with y hy
    exact brownian_chamber_det_nonneg W hW T hT x hx y hy
  -- Convert the nonnegative density integral to the real total mass.
  refine ⟨hI, ?_⟩
  change (N Set.univ).toReal = ∫ y in C, d y
  have hmass : N Set.univ = ENNReal.ofReal (∫ y in C, d y) := by
    rw [hN, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      withDensity_apply _ hC, ← ofReal_integral_eq_lintegral_ofReal hI hnonneg]
  rw [hmass, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Gaussian scaling at positive time, by `gaussianPDFReal_def`. -/
theorem gaussianPDFReal_sqrt_time_scale (T : ℝ≥0) (hT : 0 < T) (x z : ℝ) :
    gaussianPDFReal x T (Real.sqrt T * z) =
      (Real.sqrt T)⁻¹ * gaussianPDFReal ((Real.sqrt T)⁻¹ * x) 1 z := by
  have htp : (0 : ℝ) < T := hT
  have ha : 0 < Real.sqrt T := Real.sqrt_pos.2 htp
  have hasq : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt htp.le
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  -- Extract the positive time scale from the normalizing square root.
  have hs : Real.sqrt (2 * Real.pi * (T : ℝ)) =
      Real.sqrt T * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul htp.le]
    congr 1
    ring
  -- The rescaled displacement has the same Gaussian exponent.
  have hexp : -(Real.sqrt T * z - x) ^ 2 / (2 * (T : ℝ)) =
      -(z - (Real.sqrt T)⁻¹ * x) ^ 2 / 2 := by
    field_simp
    nlinarith [hasq]
  rw [hs, mul_inv_rev, hexp]
  ring

/-- The killed Gaussian determinant scales entrywise at positive time, by
`gaussianPDFReal_sqrt_time_scale` and `Matrix.det_smul`. -/
theorem gaussian_det_sqrt_time_scale {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (x z : Fin n → ℝ) :
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) T (Real.sqrt T * z j)).det =
      ((Real.sqrt T)⁻¹) ^ n *
        (Matrix.of fun (i j : Fin n) =>
          gaussianPDFReal ((Real.sqrt T)⁻¹ * x i) 1 (z j)).det := by
  -- Scale every Gaussian entry, then extract the common determinant factor.
  have he : (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) T (Real.sqrt T * z j)) =
      (Real.sqrt T)⁻¹ • (Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal ((Real.sqrt T)⁻¹ * x i) 1 (z j)) := by
    ext i j
    exact gaussianPDFReal_sqrt_time_scale T hT (x i) (z j)
  rw [he, Matrix.det_smul]
  simp only [Fintype.card_fin]

/-- Positive coordinatewise scaling pushes finite-dimensional volume forward
with the inverse determinant, by `Real.map_linearMap_volume_pi_eq_smul_volume_pi`. -/
theorem map_volume_positive_pi_scale {n : ℕ} (a : ℝ) (ha : 0 < a) :
    Measure.map (fun x : Fin n → ℝ => fun i => a * x i) volume =
      ENNReal.ofReal ((a ^ n)⁻¹) • volume := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := a • LinearMap.id
  -- The determinant of scalar multiplication is the dimension power.
  have hd : LinearMap.det f = a ^ n := by
    simp [f, LinearMap.det_smul]
  have hf : LinearMap.det f ≠ 0 := by rw [hd]; exact pow_ne_zero _ (ne_of_gt ha)
  -- Apply the linear change-of-variables formula with the correct inverse factor.
  have hm := Real.map_linearMap_volume_pi_eq_smul_volume_pi hf
  rw [hd, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hm
  exact hm

/-- Positive scaling preserves the ordered chamber and rescales its volume,
by `map_volume_positive_pi_scale`. -/
theorem map_restrict_chamber_positive_pi_scale {n : ℕ} (a : ℝ) (ha : 0 < a) :
    Measure.map (fun x : Fin n → ℝ => fun i => a * x i)
      (volume.restrict {x | StrictMono x}) =
      ENNReal.ofReal ((a ^ n)⁻¹) • volume.restrict {x | StrictMono x} := by
  let C := {x : Fin n → ℝ | StrictMono x}
  let f := fun x : Fin n → ℝ => fun i => a * x i
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  -- Strict ordering is unchanged by multiplication by a positive scalar.
  have hpre : f ⁻¹' C = C := by
    ext x
    change (∀ i j, i < j → a * x i < a * x j) ↔ StrictMono x
    simp only [mul_lt_mul_iff_right₀ ha]
    rfl
  -- Restrict the volume pushforward to the invariant chamber.
  have hm := Measure.restrict_map hf hC (μ := (volume : Measure (Fin n → ℝ)))
  rw [hpre, map_volume_positive_pi_scale a ha, Measure.restrict_smul] at hm
  exact hm.symm

/-- Positive scaling in a chamber integral, by
`map_restrict_chamber_positive_pi_scale` and `integral_map`. -/
theorem integral_chamber_positive_pi_scale {n : ℕ} (a : ℝ) (ha : 0 < a)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    (hgi : IntegrableOn g {y | StrictMono y}) :
    IntegrableOn (fun z => g (fun i => a * z i)) {z | StrictMono z} ∧
    (∫ z in {z : Fin n → ℝ | StrictMono z}, g (fun i => a * z i)) =
      (a ^ n)⁻¹ * ∫ y in {y : Fin n → ℝ | StrictMono y}, g y := by
  let μ := volume.restrict {z : Fin n → ℝ | StrictMono z}
  let f := fun z : Fin n → ℝ => fun i => a * z i
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hm := map_restrict_chamber_positive_pi_scale (n := n) a ha
  change Measure.map f μ = _ at hm
  -- The positive finite volume factor transfers integrability through the map.
  have hc : ENNReal.ofReal ((a ^ n)⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos ha n))
  have hmap : Integrable g (Measure.map f μ) := by
    rw [hm]
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).2 hgi
  refine ⟨hmap.comp_measurable hf, ?_⟩
  -- Transfer the integral through the restricted measure map.
  have hi := integral_map (μ := μ) hf.aemeasurable hg.aestronglyMeasurable
  change (∫ y, g y ∂Measure.map f μ) = ∫ z, g (f z) ∂μ at hi
  rw [hm, integral_smul_measure] at hi
  simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le n)), smul_eq_mul] using
    hi.symm

/-- Gaussian chamber mass at positive time equals the unit-time mass with
rescaled start, by `gaussian_det_sqrt_time_scale` and
`integral_chamber_positive_pi_scale`. -/
theorem integral_gaussian_chamber_sqrt_time_scale {n : ℕ} (T : ℝ≥0)
    (hT : 0 < T) (x : Fin n → ℝ) :
    IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) T (y j)).det)
      {y | StrictMono y} ∧
    IntegrableOn (fun z : Fin n → ℝ =>
      (Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal ((Real.sqrt T)⁻¹ * x i) 1 (z j)).det) {z | StrictMono z} ∧
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) T (y j)).det) =
    ∫ z in {z : Fin n → ℝ | StrictMono z},
      (Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal ((Real.sqrt T)⁻¹ * x i) 1 (z j)).det := by
  let g := fun y : Fin n → ℝ =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) T (y j)).det
  have hg : Continuous g := by
    dsimp [g, gaussianPDFReal_def]
    fun_prop
  have ha : 0 < Real.sqrt T := Real.sqrt_pos.2 (show (0 : ℝ) < T from hT)
  -- Apply the chamber change of variables at the square-root time scale.
  have hgi : IntegrableOn g {y | StrictMono y} :=
    (integrable_brownian_chamber_det T x).integrableOn
  refine ⟨hgi, (integrable_brownian_chamber_det 1 _).integrableOn, ?_⟩
  have hi := (integral_chamber_positive_pi_scale (Real.sqrt T) ha g hg hgi).2
  -- The determinant factor equals the inverse volume factor.
  have he : (∫ z in {z : Fin n → ℝ | StrictMono z}, g (fun i => Real.sqrt T * z i)) =
      ((Real.sqrt T)⁻¹) ^ n * ∫ z in {z : Fin n → ℝ | StrictMono z},
        (Matrix.of fun (i j : Fin n) =>
          gaussianPDFReal ((Real.sqrt T)⁻¹ * x i) 1 (z j)).det := by
    simp_rw [show ∀ z : Fin n → ℝ, g (fun i => Real.sqrt T * z i) =
      ((Real.sqrt T)⁻¹) ^ n * (Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal ((Real.sqrt T)⁻¹ * x i) 1 (z j)).det from
      fun z => gaussian_det_sqrt_time_scale T hT x z]
    rw [integral_const_mul]
  rw [he, inv_pow] at hi
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n (ne_of_gt ha))) hi.symm)

end PathLaws
