/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianVandermondeHarmonic
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Pointwise Gaussian chamber entrance asymptotics for DOV, Section `SS:brownian`. -/

@[expose] public section

open Filter
open scoped Topology BigOperators NNReal

namespace PathLaws

/-- Algebraic derivative calculation for a pair of starting positions. DOV,
Section `SS:brownian`, supplies the equally spaced Brownian starts and conditioned
motion limit that motivate this auxiliary formula; it does not state this formula. -/
theorem tendsto_exp_pair_factor (a b t d : ℝ) :
    Tendsto (fun ε : ℝ => (Real.exp (ε * b / t) - Real.exp (ε * a / t)) / (ε * d))
      (𝓝[>] 0) (𝓝 ((b - a) / (t * d))) := by
  -- Differentiate the difference of the two exponentials at zero.
  have hderiv : HasDerivAt ((fun ε : ℝ => Real.exp (ε * b / t)) - (fun ε : ℝ => Real.exp (ε * a /
    t)))
      (b / t - a / t) 0 := by
    simpa only [id_eq, Pi.sub_apply, zero_mul, zero_div, Real.exp_zero, one_mul] using
      (((hasDerivAt_id 0).mul_const b |>.div_const t).exp.sub
        (((hasDerivAt_id 0).mul_const a |>.div_const t).exp))
  -- Divide the resulting difference quotient by the fixed spacing.
  have h := hderiv.tendsto_slope_zero_right.div_const d
  simp only [Pi.sub_apply, zero_add, zero_mul, zero_div, Real.exp_zero, sub_self, sub_zero] at h
  convert h using 1
  · funext ε
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring_nf
  · simp only [div_eq_mul_inv, mul_inv_rev]
    ring_nf

/-- Auxiliary finite-product calculation from the pair derivative. It is motivated
by the equally spaced Brownian starts and conditioned motion limit in DOV,
Section `SS:brownian`; DOV does not state this algebraic formula. -/
theorem tendsto_exp_pair_product {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    Tendsto (fun ε : ℝ => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Real.exp (ε * y j / t) - Real.exp (ε * y i / t)) /
        (ε * ((j : ℝ) - (i : ℝ))))
      (𝓝[>] 0) (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / (t * ((j : ℝ) - (i : ℝ))))) := by
  -- Take the product of the individual derivative limits.
  apply tendsto_finsetProd
  intro i hi
  apply tendsto_finsetProd
  intro j hj
  exact tendsto_exp_pair_factor (y i) (y j) t _

/-- Auxiliary Gaussian determinant factorization. The equally spaced Brownian
starts and conditioned motion limit in DOV, Section `SS:brownian`, motivate its
use, but DOV does not state this algebraic formula. -/
theorem gaussian_det_eq_exp_vandermonde {n : ℕ} (y : Fin n → ℝ)
    (t : ℝ≥0) (ε : ℝ) :
    (Matrix.of fun (i j : Fin n) => ProbabilityTheory.gaussianPDFReal (ε * (i : ℝ)) t (y j)).det =
      (∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) *
      (∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t (y j)) *
      (Matrix.vandermonde (fun j => Real.exp (ε * y j / (t : ℝ)))).det := by
  classical
  -- Complete the square and rewrite the exponential as an integral power.
  have hentry (i j : Fin n) :
      ProbabilityTheory.gaussianPDFReal (ε * (i : ℝ)) t (y j) =
        Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ))) *
        (ProbabilityTheory.gaussianPDFReal 0 t (y j) *
          Real.exp (ε * y j / (t : ℝ)) ^ (i : ℕ)) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero]
    rw [← Real.exp_natCast_mul]
    have he : -(y j - ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)) =
        -(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)) +
          (-y j ^ 2 / (2 * (t : ℝ)) + (i : ℝ) * (ε * y j / (t : ℝ))) := by ring
    rw [he, Real.exp_add, Real.exp_add]
    ring
  -- Pull the row and column factors out and transpose the Vandermonde matrix.
  calc
    _ = (Matrix.of fun (i j : Fin n) => Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ))) *
        (ProbabilityTheory.gaussianPDFReal 0 t (y j) *
          Real.exp (ε * y j / (t : ℝ)) ^ (i : ℕ))).det := by
            congr 1
            ext i j
            exact hentry i j
    _ = _ := by
      let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        Real.exp (ε * y j / (t : ℝ)) ^ (i : ℕ)
      change (Matrix.of fun (i j : Fin n) => Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ))) *
        (Matrix.of fun i j => ProbabilityTheory.gaussianPDFReal 0 t (y j) * A i j) i j).det = _
      rw [Matrix.det_mul_column, Matrix.det_mul_row]
      rw [mul_assoc, ← Matrix.det_transpose A]
      rfl

/-- Auxiliary Vandermonde determinant identity. It is motivated by the equally
spaced Brownian starts and conditioned motion limit in DOV, Section `SS:brownian`;
DOV does not state this algebraic formula. -/
theorem exp_vandermonde_div_spaced {n : ℕ} (y : Fin n → ℝ) (t ε : ℝ) :
    (Matrix.vandermonde (fun j => Real.exp (ε * y j / t))).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det =
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Real.exp (ε * y j / t) - Real.exp (ε * y i / t)) /
        (ε * ((j : ℝ) - (i : ℝ))) := by
  -- Expand both determinants and divide each corresponding pair.
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  ring

/-- Auxiliary pointwise limit for a Vandermonde-normalized Gaussian determinant.
It is motivated by the equally spaced Brownian starts and conditioned motion limit
in DOV, Section `SS:brownian`; DOV states the motion limit, not this pointwise
algebraic formula. -/
theorem tendsto_gaussian_chamber_entrance {n : ℕ} (y : Fin n → ℝ)
    (t : ℝ≥0) (_ht : 0 < t) :
    Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => ProbabilityTheory.gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
        (Matrix.vandermonde y).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det)
      (𝓝[>] 0) (𝓝 ((∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t (y j)) *
        (Matrix.vandermonde y).det *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))))) := by
  -- The row factors tend to one.
  have hrow : Tendsto (fun ε : ℝ => ∏ i : Fin n,
      Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ => ∏ i : Fin n,
        Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ))))
        (𝓝[>] 0) (𝓝 (∏ _i : Fin n, (1 : ℝ))) := by
      apply tendsto_finsetProd
      intro i hi
      have hc : Continuous (fun ε : ℝ => Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) := by
        fun_prop
      simpa only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero] using hc.continuousAt (x := 0) |>.tendsto.mono_left
          nhdsWithin_le_nhds
    simpa only [Finset.prod_const_one] using h
  -- Combine the row limit with the exact pair-product limit.
  have h := (hrow.mul_const ((∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t (y j)) *
      (Matrix.vandermonde y).det)).mul (tendsto_exp_pair_product y (t : ℝ))
  simp only [one_mul] at h
  convert h using 1
  funext ε
  rw [gaussian_det_eq_exp_vandermonde, ← exp_vandermonde_div_spaced]
  ring

end PathLaws
