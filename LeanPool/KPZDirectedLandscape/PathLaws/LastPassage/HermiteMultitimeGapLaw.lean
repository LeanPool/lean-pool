/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteHistoryGapDeterminant

/-! Scalar estimates for the finite Hermite gap determinant. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws

/-- The normalized polynomial mode is integrable under each affine Gaussian
transition and has the same eigenvalue as the unnormalized Hermite polynomial,
by `integral_hermite_gaussian_transition` (Adler–van Moerbeke §7.1). -/
theorem integral_hermitePolynomialMode_gaussian_transition (r x : ℝ)
    (hr : r ^ 2 ≤ 1) (n : ℕ) :
    Integrable (hermitePolynomialMode n)
      (gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩) ∧
    (∫ y, hermitePolynomialMode n y
      ∂gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩) =
      r ^ n * hermitePolynomialMode n x := by
  -- Divide the accepted Hermite eigenfunction identity by the mode normalization.
  have h := integral_hermite_gaussian_transition r x hr n
  refine ⟨h.1.div_const _, ?_⟩
  simp only [hermitePolynomialMode, integral_div, h.2]
  ring

/-- Every polynomial envelope has finite Gaussian expectation, by
`memLp_id_gaussianReal` and the closure of L^k under norms and addition. -/
theorem integrable_gaussian_polynomial_envelope (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ => (1 + |y|) ^ k) (gaussianReal m v) := by
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) (k : ℝ≥0∞) (gaussianReal m v) :=
    memLp_const 1
  have h := hone.add (memLp_id_gaussianReal (μ := m) (v := v) k).norm
  have hnonneg (y : ℝ) : 0 ≤ 1 + |y| := add_nonneg zero_le_one (abs_nonneg y)
  simpa only [Pi.add_apply, Real.norm_eq_abs, id_eq,
    fun y : ℝ => abs_of_nonneg (hnonneg y)] using h.integrable_norm_pow'

-- Scale the standard Gaussian and translate the resulting law.
private theorem gaussianReal_standard_map_affine (m s : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ => m + s * z) =
      gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ := by
  rw [show (fun z : ℝ => m + s * z) = (m + ·) ∘ (s * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  congr 1

/-- A Gaussian transition with coefficients of magnitude at most one preserves
polynomial growth, using `gaussianReal_map_const_mul` and
`integrable_gaussian_polynomial_envelope`. This is an auxiliary moment estimate
for the finite derivation of the downstream Adler–van Moerbeke §7.1 formula. -/
theorem gaussian_transition_polynomial_envelope (r s x : ℝ)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (k : ℕ) :
    Integrable (fun y : ℝ => (1 + |y|) ^ k) (gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ∧
    Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
    (∫ y : ℝ, (1 + |y|) ^ k ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ≤
      (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1) * (1 + |x|) ^ k := by
  refine ⟨integrable_gaussian_polynomial_envelope _ _ _,
    integrable_gaussian_polynomial_envelope _ _ _, ?_⟩
  -- Express the transition as an affine image of the standard Gaussian.
  have hmap := gaussianReal_standard_map_affine (r * x) s
  have hi := integrable_gaussian_polynomial_envelope 0 1 k
  have hc : Integrable (fun z : ℝ => (1 + |r * x + s * z|) ^ k)
      (gaussianReal 0 1) := by
    have h := integrable_gaussian_polynomial_envelope (r * x) ⟨s ^ 2, sq_nonneg s⟩ k
    rw [← hmap] at h
    exact h.comp_aemeasurable (by fun_prop)
  -- Bound the affine argument by a product of the two polynomial envelopes.
  have hp (z : ℝ) : (1 + |r * x + s * z|) ^ k ≤
      (1 + |x|) ^ k * (1 + |z|) ^ k := by
    have hx : |r * x| ≤ |x| := by
      rw [abs_mul]
      nlinarith [abs_nonneg x, abs_nonneg r]
    have hz : |s * z| ≤ |z| := by
      rw [abs_mul]
      nlinarith [abs_nonneg z, abs_nonneg s]
    have hbase : 1 + |r * x + s * z| ≤ (1 + |x|) * (1 + |z|) := by
      have := abs_add_le (r * x) (s * z)
      nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg z)]
    calc
      _ ≤ ((1 + |x|) * (1 + |z|)) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase _
      _ = _ := mul_pow _ _ _
  calc
    _ = ∫ z : ℝ, (1 + |r * x + s * z|) ^ k ∂gaussianReal 0 1 := by
      rw [← hmap]
      exact integral_map (by fun_prop) (by fun_prop)
    _ ≤ ∫ z : ℝ, (1 + |x|) ^ k * (1 + |z|) ^ k ∂gaussianReal 0 1 :=
      integral_mono hc (hi.const_mul _) hp
    _ = _ := by rw [integral_const_mul]; ring


/-- A measurable cutoff of a polynomially bounded overlap remains integrable,
and its transition integral has the same polynomial growth. This uses
`gaussian_transition_polynomial_envelope`, as needed for the masked overlaps
in Adler–van Moerbeke §7.1. -/
theorem gaussian_transition_masked_overlap_bound (r s x C : ℝ) (k : ℕ)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hf : Measurable f) (S : Set ℝ) (hS : MeasurableSet S)
    (hbound : ∀ y, |f y| ≤ C * (1 + |y|) ^ k) :
    IntegrableOn f S (gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ∧
    Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
    |∫ y in S, f y ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩| ≤
      (C * (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1)) * (1 + |x|) ^ k := by
  let μ := gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩
  let g : ℝ → ℝ := S.indicator f
  have he := (integrable_gaussian_polynomial_envelope (r * x) ⟨s ^ 2, sq_nonneg s⟩ k).const_mul C
  -- The indicator is bounded by the same nonnegative envelope.
  have hb (y : ℝ) : |g y| ≤ C * (1 + |y|) ^ k := by
    by_cases hy : y ∈ S
    · simpa [g, Set.indicator_of_mem hy] using hbound y
    · simp only [g, Set.indicator_of_notMem hy, abs_zero]
      positivity
  have hg : Integrable g μ := by
    apply he.mono' ((hf.indicator hS).aestronglyMeasurable)
    filter_upwards with y
    simpa only [Real.norm_eq_abs] using hb y
  refine ⟨(integrable_indicator_iff hS).1 hg, integrable_gaussian_polynomial_envelope _ _ _, ?_⟩
  -- Integrate the envelope and apply the affine Gaussian moment estimate.
  rw [← integral_indicator hS]
  calc
    |∫ y, g y ∂μ| ≤ ∫ y, |g y| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm g)
    _ ≤ ∫ y, C * (1 + |y|) ^ k ∂μ := integral_mono hg.abs he hb
    _ = C * (∫ y, (1 + |y|) ^ k ∂μ) := integral_const_mul _ _
    _ ≤ C * ((∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1) * (1 + |x|) ^ k) :=
      mul_le_mul_of_nonneg_left (gaussian_transition_polynomial_envelope r s x hr hs k).2.2 hC
    _ = _ := by ring


/-- The masked affine Gaussian transition is measurable in its starting point,
by `gaussianReal_map_const_mul` and `StronglyMeasurable.integral_prod_right'`.
This supplies the scalar measurability for the finite derivation of the
downstream Adler–van Moerbeke §7.1 formula. -/
theorem measurable_gaussian_masked_transition (r s : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (S : Set ℝ) (hS : MeasurableSet S)
    (C : ℝ) (k : ℕ)
    (hb : ∀ y, |f y| ≤ C * (1 + |y|) ^ k) :
    (∀ x, IntegrableOn f S (gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩)) ∧
    Measurable (fun x => ∫ y in S, f y ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) := by
  -- Dominate the masked integrand by an integrable Gaussian envelope.
  have hi (x : ℝ) : IntegrableOn f S (gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) := by
    apply Integrable.integrableOn
    apply ((integrable_gaussian_polynomial_envelope (r * x) ⟨s ^ 2, sq_nonneg s⟩ k).const_mul
      C).mono'
      hf.aestronglyMeasurable
    filter_upwards with y
    simpa only [Real.norm_eq_abs] using hb y
  refine ⟨hi, ?_⟩
  let g := S.indicator f
  have hg : Measurable g := hf.indicator hS
  have hmap (x : ℝ) := gaussianReal_standard_map_affine (r * x) s
  -- Rewrite the parameter-dependent law as an affine image of one fixed law.
  have he (x : ℝ) : (∫ y in S, f y ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) =
      ∫ z, g (r * x + s * z) ∂gaussianReal 0 1 := by
    rw [← integral_indicator hS, ← hmap x]
    exact integral_map (by fun_prop) hg.aestronglyMeasurable
  simp_rw [he]
  have hm : Measurable (fun p : ℝ × ℝ => g (r * p.1 + s * p.2)) := by
    apply hg.comp
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable


/-- Measurable masked scalar overlaps exist for every finite recursion and
retain polynomial growth. This constructs the Gaussian transition recursion
from `measurable_gaussian_masked_transition` and
`gaussian_transition_masked_overlap_bound` for Adler–van Moerbeke §7.1. -/
theorem exists_gaussian_masked_overlaps (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (r s : ℕ → ℝ) (S : ℕ → Set ℝ) (f₀ : ℝ → ℝ)
    (hr : ∀ j, |r j| ≤ 1) (hs : ∀ j, |s j| ≤ 1)
    (hS : ∀ j, MeasurableSet (S j)) (hf₀ : Measurable f₀)
    (hbound : ∀ x, |f₀ x| ≤ C * (1 + |x|) ^ k) :
    ∃ f : ℕ → ℝ → ℝ, f 0 = f₀ ∧
      Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
      (∀ j, Measurable (f j)) ∧
      ∀ j, (∀ x, IntegrableOn (f j) (S j)
        (gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) ∧
        f (j + 1) x = ∫ y in S j, f j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) ∧
        ∀ x, |f j x| ≤
          (C * (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1) ^ j) * (1 + |x|) ^ k := by
  let f : ℕ → ℝ → ℝ := fun j => Nat.rec f₀
    (fun j g x => ∫ y in S j, g y
      ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) j
  let M := ∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1
  have hM : 0 ≤ M := integral_nonneg (fun z => by positivity)
  -- Induction constructs each measurable overlap and bounds its growth.
  have hh : ∀ j, Measurable (f j) ∧
      ∀ x, |f j x| ≤ (C * M ^ j) * (1 + |x|) ^ k := by
    intro j
    induction j with
    | zero =>
      exact ⟨hf₀, by simpa only [f, Nat.rec_zero, pow_zero, mul_one] using hbound⟩
    | succ j ih =>
      have hc : 0 ≤ C * M ^ j := mul_nonneg hC (pow_nonneg hM j)
      constructor
      · change Measurable (fun x => ∫ y in S j, f j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩)
        exact (measurable_gaussian_masked_transition (r j) (s j) (f j) ih.1
          (S j) (hS j) (C * M ^ j) k ih.2).2
      · intro x
        have ht := gaussian_transition_masked_overlap_bound (r j) (s j) x (C * M ^ j) k
          (hr j) (hs j) hc (f j) ih.1 (S j) (hS j) ih.2
        change |∫ y in S j, f j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩| ≤ _
        calc
          _ ≤ ((C * M ^ j) * M) * (1 + |x|) ^ k := ht.2.2
          _ = _ := by rw [pow_succ]; ring
  -- The same envelope supplies integrability of every recursion step.
  refine ⟨f, rfl, integrable_gaussian_polynomial_envelope _ _ _, fun j => (hh j).1, ?_⟩
  intro j
  refine ⟨?_, (hh j).2⟩
  intro x
  refine ⟨?_, rfl⟩
  exact (gaussian_transition_masked_overlap_bound (r j) (s j) x (C * M ^ j) k
    (hr j) (hs j) (mul_nonneg hC (pow_nonneg hM j))
    (f j) (hh j).1 (S j) (hS j) (hh j).2).1


/-- Identify the backward density in the finite derivation of the
Adler–van Moerbeke §7.1 formula, using `gaussian_relative_density_symm`
and `gaussianReal_of_var_ne_zero`. -/
theorem gaussian_relative_transition_withDensity (r : ℝ) (hr : r ^ 2 < 1) (x : ℝ) :
    let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
    (gaussianReal 0 1).withDensity
      (fun y => ENNReal.ofReal
        (gaussianPDFReal (r * y) v x / gaussianPDFReal 0 1 x)) =
      gaussianReal (r * x) v := by
  let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
  have hv : v ≠ 0 := fun h => (sub_pos.mpr hr).ne' (congrArg NNReal.toReal h)
  have hp (y : ℝ) : gaussianPDFReal 0 1 y ≠ 0 :=
    (gaussianPDFReal_pos 0 1 y (by norm_num)).ne'
  -- Reverse the Gaussian bridge by detailed balance.
  change (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal
    (gaussianPDFReal (r * y) v x / gaussianPDFReal 0 1 x)) = _
  have hsymm (y : ℝ) : gaussianPDFReal (r * y) v x / gaussianPDFReal 0 1 x =
      gaussianPDFReal (r * x) v y / gaussianPDFReal 0 1 y :=
    gaussian_relative_density_symm r x y hr
  simp_rw [hsymm]
  -- Multiply the reference and relative densities to recover the affine law.
  have hm : Measurable (fun y => ENNReal.ofReal
      (gaussianPDFReal (r * x) v y / gaussianPDFReal 0 1 y)) :=
    ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _)).ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) hm]
  congr 1
  funext y
  change ENNReal.ofReal (gaussianPDFReal 0 1 y) * ENNReal.ofReal
    (gaussianPDFReal (r * x) v y / gaussianPDFReal 0 1 y) =
    ENNReal.ofReal (gaussianPDFReal (r * x) v y)
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y),
    mul_div_cancel₀ _ (hp y)]

private theorem polynomial_eval_envelope (p : Polynomial ℝ) (x : ℝ) :
    |p.eval x| ≤ (∑ j ∈ p.support, |p.coeff j|) * (1 + |x|) ^ p.natDegree := by
  -- Bound every monomial by the envelope of degree equal to the polynomial degree.
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg x) (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x])
        (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)))) (abs_nonneg _)

/-- The endpoint modes from `hermitePolynomialMode_det` have polynomial
growth, supplying the initial bound for Adler–van Moerbeke §7.1. -/
theorem hermitePolynomialMode_polynomial_envelope (i : ℕ) :
    Measurable (hermitePolynomialMode i) ∧
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ x, |hermitePolynomialMode i x| ≤ C * (1 + |x|) ^ k := by
  unfold hermitePolynomialMode
  let p : Polynomial ℝ := (Polynomial.hermite i).map (algebraMap ℤ ℝ)
  have heval (x : ℝ) : Polynomial.aeval x (Polynomial.hermite i) = p.eval x := by
    simp only [p, Polynomial.eval_map, Polynomial.aeval_def]
  simp_rw [heval]
  -- Divide the coefficient bound by the positive mode normalization.
  have hd : 0 < Real.sqrt (i.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos i))
  refine ⟨p.continuous.measurable.div_const _, ?_⟩
  refine ⟨(∑ j ∈ p.support, |p.coeff j|) / Real.sqrt (i.factorial : ℝ), p.natDegree,
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hd.le, fun x => ?_⟩
  rw [abs_div, abs_of_nonneg hd.le, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (polynomial_eval_envelope p x) hd.le

/-- In the Gaussian reference density the chamber removes the Andréief
factorial, by `integral_strictMono_det_products` and the unit Gaussian
density formula. This is a slice integration in the finite Andréief derivation
for the downstream Adler–van Moerbeke §7.1 formula. -/
theorem integral_strictMono_gaussian_det_products {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) (gaussianReal 0 1)) :
    let F := fun y : Fin n → ℝ => (∏ j, gaussianPDFReal 0 1 (y j)) *
      ((Matrix.of fun i j => f i (y j)).det * (Matrix.of fun i j => g i (y j)).det)
    IntegrableOn F {y | StrictMono y} ∧
    (∫ y in {y | StrictMono y}, F y) =
      (Matrix.of fun i j => ∫ y, f i y * g j y ∂gaussianReal 0 1).det := by
  let G (j : Fin n) (y : ℝ) := gaussianPDFReal 0 1 y * g j y
  -- Attach each Gaussian factor to a column of the second determinant.
  have hcross (i j : Fin n) : Integrable (fun y => f i y * G j y) ∧
      (∫ y, f i y * G j y) = ∫ y, f i y * g j y ∂gaussianReal 0 1 := by
    have hfin : ∀ᵐ y ∂(volume : Measure ℝ), gaussianPDF 0 1 y < ∞ :=
      ae_of_all _ fun _ => gaussianPDF_lt_top
    have hi := hfg i j
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1) hfin] at hi
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1) hfin]
    simpa only [G, toReal_gaussianPDF, smul_eq_mul, mul_left_comm] using And.intro hi trivial
  have hdet (y : Fin n → ℝ) :
      (Matrix.of fun i j => G i (y j)).det =
        (∏ j, gaussianPDFReal 0 1 (y j)) * (Matrix.of fun i j => g i (y j)).det :=
    Matrix.det_mul_row _ _
  -- On the ordered chamber the sector factor cancels the Andréief factorial.
  have h := integral_strictMono_det_products f G hf
    (fun j => (by unfold G gaussianPDFReal; fun_prop)) (fun i j => (hcross i j).1)
  simp_rw [hdet, mul_left_comm, (hcross _ _).2] at h
  exact h

/-- One masked Andréief step on the ordered chamber, using
`integral_strictMono_gaussian_det_products` and
`gaussian_relative_transition_withDensity` for Adler–van Moerbeke §7.1. -/
theorem integral_masked_relative_transition_det {n : ℕ}
    (r : ℝ) (hr : r ^ 2 < 1) (z : Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ i, Measurable (f i)) :
    let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
    let F := fun y : Fin n → ℝ => (∏ j, gaussianPDFReal 0 1 (y j)) *
      ((Matrix.of fun i j => S.indicator (f i) (y j)).det *
        (Matrix.of fun i j => gaussianPDFReal (r * y j) v (z i) /
          gaussianPDFReal 0 1 (z i)).det)
    (∀ i j, IntegrableOn (f i) S (gaussianReal (r * z j) v)) →
    IntegrableOn F {y | StrictMono y} ∧
    (∫ y in {y | StrictMono y}, F y) =
      (Matrix.of fun i j => ∫ y in S, f i y ∂gaussianReal (r * z j) v).det := by
  dsimp only
  let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
  intro hi
  let g (j : Fin n) (y : ℝ) := gaussianPDFReal (r * y) v (z j) /
    gaussianPDFReal 0 1 (z j)
  -- Transfer each masked overlap to the backward conditional Gaussian.
  have hcross (i j : Fin n) :
      Integrable (fun y => S.indicator (f i) y * g j y) (gaussianReal 0 1) ∧
      (∫ y, S.indicator (f i) y * g j y ∂gaussianReal 0 1) =
        ∫ y in S, f i y ∂gaussianReal (r * z j) v := by
    have hm : Measurable (fun y => ENNReal.ofReal (g j y)) := by
      have hg : Measurable (g j) := by
        unfold g gaussianPDFReal
        fun_prop
      exact hg.ennreal_ofReal
    have hn (y : ℝ) : 0 ≤ g j y :=
      div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
    have hfin : ∀ᵐ y ∂gaussianReal 0 1, ENNReal.ofReal (g j y) < ∞ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have hμ := gaussian_relative_transition_withDensity r hr (z j)
    change (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (g j y)) = _ at hμ
    rw [← integral_indicator hS, ← hμ,
      integral_withDensity_eq_integral_toReal_smul hm hfin]
    have h := (integrable_indicator_iff hS).2 (hi i j)
    rw [← hμ, integrable_withDensity_iff_integrable_smul' hm hfin] at h
    have he (y : ℝ) : (ENNReal.ofReal (g j y)).toReal • S.indicator (f i) y =
        S.indicator (f i) y * g j y := by
      rw [ENNReal.toReal_ofReal (hn y), smul_eq_mul, mul_comm]
    simp_rw [he] at h ⊢
    exact ⟨h, trivial⟩
  -- Ordered chamber symmetrization cancels the Andréief factorial.
  have ha := integral_strictMono_gaussian_det_products
    (fun i => S.indicator (f i)) g (fun i => (hf i).indicator hS)
    (fun j => by unfold g gaussianPDFReal; fun_prop) (fun i j => (hcross i j).1)
  refine ⟨ha.1, ha.2.trans ?_⟩

  congr 1
  ext i j
  exact (hcross i j).2

private theorem integrable_gaussian_envelope_product
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ) (k l : ℕ)
    (hb : ∀ y, |f y| ≤ C * (1 + |y|) ^ k)
    (hc : ∀ y, |g y| ≤ D * (1 + |y|) ^ l) :
    Integrable (fun y => f y * g y) (gaussianReal 0 1) := by
  -- The product is dominated by an envelope of the sum of the degrees.
  apply ((integrable_gaussian_polynomial_envelope 0 1 (k + l)).const_mul (C * D)).mono'
    (hf.mul hg).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  calc
    _ ≤ (C * (1 + |y|) ^ k) * (D * (1 + |y|) ^ l) :=
      mul_le_mul (hb y) (hc y) (abs_nonneg _) ((abs_nonneg _).trans (hb y))
    _ = _ := by rw [pow_add]; ring

/-- The masked overlap recursion starting from the modes (7.2) is integrable
at each transition and against each terminal mode. This instantiates
`exists_gaussian_masked_overlaps` and
`hermitePolynomialMode_polynomial_envelope` for Adler–van Moerbeke §7.1. -/
theorem exists_hermite_masked_overlaps (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, (r j) ^ 2 < 1) (S : ℕ → Set ℝ) (hS : ∀ j, MeasurableSet (S j)) :
    ∃ f : ℕ → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ j i x,
        let v : ℝ≥0 := ⟨1 - (r j) ^ 2, (sub_pos.mpr (hr j)).le⟩
        IntegrableOn (f j i) (S j) (gaussianReal (r j * x) v) ∧
        f (j + 1) i x = ∫ y in S j, f j i y ∂gaussianReal (r j * x) v) ∧
      ∀ j i l, IntegrableOn (fun y => f j i y * hermitePolynomialMode (l : Fin n) y)
        (S j) (gaussianReal 0 1) := by
  classical
  let s (j : ℕ) := Real.sqrt (1 - (r j) ^ 2)
  have hsq (j : ℕ) : s j ^ 2 = 1 - (r j) ^ 2 :=
    Real.sq_sqrt (sub_pos.mpr (hr j)).le
  have hr' (j : ℕ) : |r j| ≤ 1 := by
    have h := hr j
    rw [← sq_abs] at h
    nlinarith [abs_nonneg (r j)]
  have hs' (j : ℕ) : |s j| ≤ 1 := by
    have h := hsq j
    rw [← sq_abs] at h
    nlinarith [abs_nonneg (s j), sq_nonneg (r j)]
  -- Start each row of the scalar recursion at its own polynomial mode.
  have hmode (i : Fin n) := hermitePolynomialMode_polynomial_envelope i.val
  choose C k hC hb using fun i => (hmode i).2
  choose g hzero _ hg hstep using fun i =>
    exists_gaussian_masked_overlaps (k i) (C i) (hC i) r s S
      (hermitePolynomialMode i.val) hr' hs' hS (hmode i).1 (hb i)
  refine ⟨fun j i => g i j, hzero, fun j i => hg i j, ?_, ?_⟩
  · intro j i x
    -- The square-root coefficient recovers precisely the conditional variance.
    have hv : (⟨s j ^ 2, sq_nonneg (s j)⟩ : ℝ≥0) =
        ⟨1 - (r j) ^ 2, (sub_pos.mpr (hr j)).le⟩ := Subtype.ext (hsq j)
    simpa only [hv] using (hstep i j).1 x
  · intro j i l
    -- The terminal mode times the remaining overlap has finite Gaussian moment.
    exact (integrable_gaussian_envelope_product _ _ (hg i j) (hmode l).1 _ _ _ _
      (hstep i j).2 (hb l)).integrableOn

/-- The final chamber integral pairs the accumulated scalar overlaps with
the terminal polynomial modes, by `integral_strictMono_gaussian_det_products`
for Adler–van Moerbeke §7.1. -/
theorem integral_hermite_terminal_det {n : ℕ}
    (f : Fin n → ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ i, Measurable (f i))
    (hi : ∀ i j, IntegrableOn (fun y => f i y * hermitePolynomialMode (j : Fin n) y)
      S (gaussianReal 0 1)) :
    let F := fun y : Fin n → ℝ => (∏ j, gaussianPDFReal 0 1 (y j)) *
      ((Matrix.of fun i j => S.indicator (f i) (y j)).det *
        (Matrix.of fun i j : Fin n => hermitePolynomialMode i (y j)).det)
    IntegrableOn F {y | StrictMono y} ∧
    (∫ y in {y | StrictMono y}, F y) =
      (Matrix.of fun i j : Fin n =>
        ∫ y in S, f i y * hermitePolynomialMode j y ∂gaussianReal 0 1).det := by
  -- Attach the scalar cutoff to one determinant and use the guarded pairings.
  have hmask (i j : Fin n) (y : ℝ) :
      S.indicator (f i) y * hermitePolynomialMode j y =
        S.indicator (fun x => f i x * hermitePolynomialMode j x) y :=
    (Set.indicator_mul_left (i := y) S (f i) (hermitePolynomialMode j)).symm
  have h := integral_strictMono_gaussian_det_products (fun i => S.indicator (f i))
    (fun j : Fin n => hermitePolynomialMode j) (fun i => (hf i).indicator hS)
    (fun j => (hermitePolynomialMode_polynomial_envelope j).1) (fun i j => by
      simp_rw [hmask]
      exact (integrable_indicator_iff hS).2 (hi i j))
  simpa only [hmask, integral_indicator hS] using h

private theorem integral_pi_cons {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SigmaFinite μ] {m : ℕ} (F : (Fin (m + 1) → E) → ℝ)
    (hF : Integrable F (Measure.pi fun _ => μ)) :
    let P := Measure.pi fun _ : Fin m => μ
    Integrable (fun z : Fin m → E => ∫ y, F (Fin.cons y z) ∂μ) P ∧
    (∫ z, F z ∂(Measure.pi fun _ => μ)) = ∫ z, ∫ y, F (Fin.cons y z) ∂μ ∂P := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) 0
  -- Split off the first coordinate by the product measure equivalence.
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
  change MeasurePreserving e.symm _ _ at he
  have hp := he.integrable_comp_of_integrable hF
  have happly (p : E × (Fin m → E)) : e.symm p = Fin.cons p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero']
    rfl
  refine ⟨?_, (he.integral_comp' F).symm.trans ?_⟩
  · simpa only [Function.comp_def, happly] using hp.integral_prod_right
  · simpa only [Function.comp_def, happly] using integral_prod_symm _ hp

/-- A history integral over a product of ordered chambers can integrate
the first slice by `integral_masked_relative_transition_det`, leaving
an integrable determinant against the same product reference on the tail.
This is the repeated Fubini step for Adler–van Moerbeke §7.1. -/
theorem integral_hermite_history_first_slice {n m : ℕ}
    (r : ℝ) (hr : r ^ 2 < 1) (f : Fin n → ℝ → ℝ)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ i, Measurable (f i))
    (W : (Fin (m + 1) → Fin n → ℝ) → ℝ)
    (hi : ∀ i x, IntegrableOn (f i) S
      (gaussianReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩)) :
    let μ := (volume : Measure (Fin n → ℝ)).restrict {y | StrictMono y}
    let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
    let F := fun z : Fin (m + 2) → Fin n → ℝ =>
      ((∏ j, gaussianPDFReal 0 1 (z 0 j)) *
        ((Matrix.of fun i j => S.indicator (f i) (z 0 j)).det *
          (Matrix.of fun i j => gaussianPDFReal (r * z 0 j) v (z 1 i) /
            gaussianPDFReal 0 1 (z 1 i)).det)) * W (fun j => z j.succ)
    let G := fun z : Fin (m + 1) → Fin n → ℝ =>
      (Matrix.of fun i j => ∫ y in S, f i y ∂gaussianReal (r * z 0 j) v).det * W z
    Integrable F (Measure.pi fun _ => μ) →
      Integrable G (Measure.pi fun _ => μ) ∧
      (∫ z, F z ∂(Measure.pi fun _ => μ)) = ∫ z, G z ∂(Measure.pi fun _ => μ) := by
  dsimp only
  intro hF
  -- Fubini retains integrability of the remaining history integral.
  have h := integral_pi_cons _ _ hF
  -- Apply the factorial-free chamber identity with the tail fixed.
  simp only [Fin.cons_zero, Fin.cons_succ, show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ
    from rfl, integral_mul_const] at h
  simp_rw [(integral_masked_relative_transition_det r hr _ f S hS hf
    (fun i j => hi i _)).2] at h
  exact h

/-- The coordinate cutoff multiplies the corresponding determinant columns
by scalar indicators, by `Matrix.det_mul_row` in the finite Andréief
derivation for the downstream Adler–van Moerbeke §7.1 formula. -/
theorem hermite_det_column_mask {n : ℕ}
    (S : Set ℝ) (f : Fin n → ℝ → ℝ) (z : Fin n → ℝ) :
    (Matrix.of fun i j => S.indicator (f i) (z j)).det =
      {y : Fin n → ℝ | ∀ j, y j ∈ S}.indicator
        (fun y => (Matrix.of fun i j => f i (y j)).det) z := by
  classical
  -- Use the same indicator multiplier for every entry of each column.
  have h (i j : Fin n) :
      S.indicator (f i) (z j) = S.indicator (fun _ => (1 : ℝ)) (z j) * f i (z j) := by
    simpa only [Pi.one_apply, one_mul, show (1 : ℝ → ℝ) = (fun _ => (1 : ℝ)) from funext fun y
      => Pi.one_apply y] using
      Set.indicator_mul_left (i := z j) S (1 : ℝ → ℝ) (f i)
  simp_rw [h]
  have hm := Matrix.det_mul_row (fun j => S.indicator (fun _ => (1 : ℝ)) (z j))
    (Matrix.of fun i j => f i (z j))
  simp only [Matrix.of_apply] at hm
  rw [hm]
  -- The product of the indicators tests the intersection over coordinates.
  let U : Set (Fin n → ℝ) := {y | ∀ j, y j ∈ S}
  have hpi : Set.pi Set.univ (fun _ : Fin n => S) = U := by
    ext y
    simp only [Set.mem_pi, Set.mem_univ, true_implies, U, Set.mem_ofPred_eq]
  have hone : (1 : ℝ → ℝ) = fun _ => (1 : ℝ) := funext fun y => Pi.one_apply y
  have hp : U.indicator (1 : (Fin n → ℝ) → ℝ) z =
      ∏ j, S.indicator (fun _ => (1 : ℝ)) (z j) := by
    simpa only [Finset.coe_univ, hpi, hone] using
      Set.indicator_pi_one_apply (M₀ := ℝ) Finset.univ (fun _ : Fin n => S) z
  rw [← hp]
  simpa only [Pi.one_apply, one_mul] using (Set.indicator_mul_left (i := z) U
    (1 : (Fin n → ℝ) → ℝ) (fun y => (Matrix.of fun i j => f i (y j)).det)).symm

end PathLaws
