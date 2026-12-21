/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianHermiteOrthogonality
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntrance

/-! # Hermite modes for the Brownian chamber entrance law

Adler–van Moerbeke, *PDEs for the joint distributions of the Dyson, Airy and Sine
processes*, Ann. Probab. 33 (2005), arXiv:math/0403504, §7 and equations
(7.1)–(7.2), use the physicists' Hermite normalization. The modes here use the
unit-variance coordinate `x`, which corresponds to the source argument
`x / √2`. The ordered density
below follows by factoring the exact Brownian entrance Vandermonde density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal BigOperators

namespace PathLaws

/-- The normalized probabilists' Hermite mode in the unit-variance coordinate
of Adler–van Moerbeke (7.2). -/
noncomputable def hermiteMode (j : ℕ) (x : ℝ) : ℝ :=
  aeval x (hermite j) * Real.sqrt (gaussianPDFReal 0 1 x) / Real.sqrt (j.factorial : ℝ)

/-- The equal-time branch of the Hermite kernel in Adler–van Moerbeke §7,
in the unit-variance coordinate. -/
noncomputable def hermiteKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ j : Fin n, hermiteMode j x * hermiteMode j y

private theorem hermiteMode_mul (m n : ℕ) (x : ℝ) :
    hermiteMode m x * hermiteMode n x =
      (aeval x (hermite m) * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))) *
        ((Real.sqrt (2 * Real.pi) * Real.sqrt (m.factorial : ℝ) *
          Real.sqrt (n.factorial : ℝ))⁻¹) := by
  -- Replace the squared Gaussian square root by the Gaussian density.
  have hg := Real.sq_sqrt (gaussianPDFReal_nonneg 0 1 x)
  have hp : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(x ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1; ring_nf
  unfold hermiteMode
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
  calc
    _ = (aeval x (hermite m) * aeval x (hermite n)) *
        (Real.sqrt (gaussianPDFReal 0 1 x)) ^ 2 *
        ((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹) := by ring
    _ = _ := by rw [hg, hp]; ring

/-- The Hermite modes are orthonormal, by `integral_hermite_mul_hermite_gaussian`. -/
theorem hermiteMode_orthonormal (m n : ℕ) :
    Integrable (fun x : ℝ => hermiteMode m x * hermiteMode n x) ∧
    (∫ x : ℝ, hermiteMode m x * hermiteMode n x) = if m = n then 1 else 0 := by
  -- Reduce to the Gaussian-weighted polynomial integral.
  simp_rw [hermiteMode_mul]
  refine ⟨(integral_hermite_mul_hermite_gaussian m n).1.mul_const _, ?_⟩
  rw [integral_mul_const, (integral_hermite_mul_hermite_gaussian m n).2]
  split_ifs with h
  · subst m
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hs := Real.sq_sqrt hf.le
    have hp : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have hn : Real.sqrt (n.factorial : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hf)
    field_simp
    nlinarith [hs]
  · simp

 /-- The equal-time kernel determinant is the square of the mode determinant,
by `Matrix.det_mul` and `Matrix.det_transpose`, for the equal-time kernel in
Adler–van Moerbeke §7. -/
theorem hermiteKernel_det_eq_sq (n : ℕ) (y : Fin n → ℝ) :
    (Matrix.of fun i j => hermiteKernel n (y i) (y j)).det =
      (Matrix.of fun (i j : Fin n) => hermiteMode j (y i)).det ^ 2 := by
  -- The kernel matrix is the mode matrix times its transpose.
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => hermiteMode j (y i)
  have h : (Matrix.of fun i j => hermiteKernel n (y i) (y j)) = A * A.transpose := by
    ext i j
    change hermiteKernel n (y i) (y j) = ∑ k : Fin n, A i k * A j k
    rfl
  -- Multiplicativity and transpose invariance give the square.
  rw [h, Matrix.det_mul, Matrix.det_transpose, pow_two]
  rfl

 /-- The Hermite mode determinant has Vandermonde form, by
`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde` and
`Polynomial.hermite_monic`. -/
theorem hermiteMode_det (n : ℕ) (y : Fin n → ℝ) :
    (Matrix.of fun (i j : Fin n) => hermiteMode j (y i)).det =
      (∏ i : Fin n, Real.sqrt (gaussianPDFReal 0 1 (y i))) *
      (∏ j : Fin n, (Real.sqrt ((j.val.factorial : ℕ) : ℝ))⁻¹) *
      (Matrix.vandermonde y).det := by
  -- The Hermite polynomials are monic of their indexed degree.
  let p : Fin n → Polynomial ℝ := fun j => (hermite j).map (algebraMap ℤ ℝ)
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y p
    (fun j => by simpa [p] using (hermite_monic j).natDegree_map (algebraMap ℤ ℝ))
    (fun j => (hermite_monic j).map _)
  -- Pull the Gaussian square roots from rows and factorials from columns.
  have he : (Matrix.of fun (i j : Fin n) => hermiteMode j (y i)) =
      Matrix.of (fun i j => Real.sqrt (gaussianPDFReal 0 1 (y i)) *
        ((Real.sqrt ((j.val.factorial : ℕ) : ℝ))⁻¹ * (p j).eval (y i))) := by
    ext i j
    simp only [Matrix.of_apply, hermiteMode, p, Polynomial.eval_map, Polynomial.aeval_def,
      div_eq_mul_inv]
    ring
  rw [he]
  change (Matrix.of fun i j => Real.sqrt (gaussianPDFReal 0 1 (y i)) *
    (Matrix.of fun i j => (Real.sqrt ((j.val.factorial : ℕ) : ℝ))⁻¹ * (p j).eval (y i)) i j).det = _
  rw [Matrix.det_mul_column]
  change _ * (Matrix.of fun i j => (Real.sqrt ((j.val.factorial : ℕ) : ℝ))⁻¹ *
    (Matrix.of fun i j => (p j).eval (y i)) i j).det = _
  rw [Matrix.det_mul_row, ← hv, mul_assoc]

/-- The equal-time kernel of Adler–van Moerbeke §7 has a Gaussian Vandermonde
determinant in unit-variance coordinates, by `hermiteMode_det` and
`hermiteKernel_det_eq_sq`. -/
theorem hermiteKernel_det (n : ℕ) (y : Fin n → ℝ) :
    (Matrix.of fun i j => hermiteKernel n (y i) (y j)).det =
      (∏ i : Fin n, gaussianPDFReal 0 1 (y i)) *
      (∏ j : Fin n, ((j.val.factorial : ℕ) : ℝ))⁻¹ *
      (Matrix.vandermonde y).det ^ 2 := by
  -- Square the row and column normalization factors.
  rw [hermiteKernel_det_eq_sq, hermiteMode_det, mul_pow, mul_pow]
  have hg : (∏ i : Fin n, Real.sqrt (gaussianPDFReal 0 1 (y i))) ^ 2 =
      ∏ i : Fin n, gaussianPDFReal 0 1 (y i) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt (gaussianPDFReal_nonneg 0 1 (y i)))
  have hf : (∏ j : Fin n, (Real.sqrt ((j.val.factorial : ℕ) : ℝ))⁻¹) ^ 2 =
      (∏ j : Fin n, ((j.val.factorial : ℕ) : ℝ))⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [hg, hf]

private theorem index_gap_product (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ))) =
      ∏ j : Fin n, (j.val.factorial : ℝ) := by
  -- The Vandermonde determinant at consecutive integers is the superfactorial.
  rw [← Matrix.det_vandermonde]
  cases n with
  | zero => simp
  | succ k =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    change (k.superFactorial : ℝ) = ∏ j : Fin (k + 1), ((fun m : ℕ => (m.factorial : ℝ)) j.val)
    have hp := Fin.prod_univ_eq_prod_range (fun m : ℕ => (m.factorial : ℝ)) (k + 1)
    rw [hp]
    rw [← Nat.cast_prod, Nat.prod_range_succ_factorial]

/-- The equal-time Hermite kernel of Adler–van Moerbeke §7 gives the ordered
time-one density, as derived from `brownianChamberEntranceMeasure_map` and
`hermiteKernel_det`. -/
theorem brownianChamberEntranceMeasure_map_hermiteKernel (n : ℕ) :
    (brownianChamberEntranceMeasure n 1).map Subtype.val =
      ((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((Matrix.of fun i j => hermiteKernel n (y i) (y j)).det))).restrict
          {y | StrictMono y} := by
  -- Express the entrance pushforward as a restricted density and compare the
  -- weights pointwise.
  rw [brownianChamberEntranceMeasure_map]
  congr 2
  funext y
  congr 1
  rw [hermiteKernel_det]
  -- Separate the two Vandermonde products and evaluate the one at the indices.
  have hgap : (Matrix.vandermonde (fun i : Fin n => (i : ℝ))).det =
      ∏ j : Fin n, (j.val.factorial : ℝ) := by
    rw [Matrix.det_vandermonde, index_gap_product]
  simp only [NNReal.coe_one, one_mul, Finset.prod_div_distrib, ← Matrix.det_vandermonde, hgap]
  ring

end PathLaws
