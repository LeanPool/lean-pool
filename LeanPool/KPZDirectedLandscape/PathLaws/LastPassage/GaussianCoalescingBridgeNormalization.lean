/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntranceLaw

/-! Pair factors for coalescing Gaussian bridge endpoints. -/

@[expose] public section

open Filter
open scoped Topology BigOperators NNReal

namespace PathLaws

/-- The squared-spacing pair factors converge by `PathLaws.tendsto_exp_pair_factor`. -/
theorem tendsto_coalescing_exp_pair_product {n : ℕ} (t : ℝ) :
    Tendsto (fun ε : ℝ => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Real.exp (ε ^ 2 * (j : ℝ) / t) - Real.exp (ε ^ 2 * (i : ℝ) / t)) /
        (ε ^ 2 * ((j : ℝ) - (i : ℝ)) ^ 2))
      (𝓝[>] 0) (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((j : ℝ) - (i : ℝ)) / (t * ((j : ℝ) - (i : ℝ)) ^ 2))) := by
  -- Squaring maps positive spacings tending to zero to positive spacings tending to zero.
  have hs : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun ε : ℝ => ε ^ 2) := by fun_prop
      simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact pow_pos hε 2
  -- Multiply the scalar derivative limits over all ordered pairs.
  apply tendsto_finsetProd
  intro i hi
  apply tendsto_finsetProd
  intro j hj
  exact (tendsto_exp_pair_factor (i : ℝ) (j : ℝ) t _).comp hs

/-- The limiting product is positive for positive time, as in
`PathLaws.tendsto_exp_pair_factor`. -/
theorem coalescing_pair_limit_pos {n : ℕ} {t : ℝ} (ht : 0 < t) :
    0 < ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (1 : ℝ) / (t * ((j : ℝ) - (i : ℝ))) := by
  -- Every ordered pair has a positive gap.
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  have hij : (i : ℝ) < (j : ℝ) := by
    exact_mod_cast (Finset.mem_Ioi.mp hj)
  exact div_pos zero_lt_one (mul_pos ht (sub_pos.mpr hij))

/-- The two Vandermonde denominators give the squared pair gaps, using
`PathLaws.gaussian_det_eq_exp_vandermonde`. -/
theorem coalescing_exp_vandermonde_div {n : ℕ} (t ε : ℝ) :
    (Matrix.vandermonde (fun j : Fin n => Real.exp (ε * (ε * (j : ℝ)) / t))).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2 =
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Real.exp (ε ^ 2 * (j : ℝ) / t) - Real.exp (ε ^ 2 * (i : ℝ) / t)) /
        (ε ^ 2 * ((j : ℝ) - (i : ℝ)) ^ 2) := by
  -- Expand both determinants into their ordered pair factors.
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_pow,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  congr 1 <;> ring_nf

/-- The coalescing determinant normalization from `PathLaws.gaussian_det_eq_exp_vandermonde`
converges to the Gaussian value times the ordered gap product. -/
theorem tendsto_gaussian_coalescing_bridge_normalization {n : ℕ} (t : ℝ≥0)
    (ht : 0 < t) :
    Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => ProbabilityTheory.gaussianPDFReal
        (ε * (i : ℝ)) t (ε * (j : ℝ))).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2)
      (𝓝[>] 0) (𝓝 ((ProbabilityTheory.gaussianPDFReal 0 t 0) ^ n *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))) := by
  -- Both Gaussian prefactors converge by continuity.
  have hrow : Tendsto (fun ε : ℝ => ∏ i : Fin n,
      Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ => ∏ i : Fin n,
        Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ))))
        (𝓝[>] 0) (𝓝 (∏ _i : Fin n, (1 : ℝ))) := by
      apply tendsto_finsetProd
      intro i hi
      have hc : Continuous (fun ε : ℝ => Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) := by
        fun_prop
      simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hcol : Tendsto (fun ε : ℝ => ∏ j : Fin n,
      ProbabilityTheory.gaussianPDFReal 0 t (ε * (j : ℝ))) (𝓝[>] 0)
      (𝓝 ((ProbabilityTheory.gaussianPDFReal 0 t 0) ^ n)) := by
    have h : Tendsto (fun ε : ℝ => ∏ j : Fin n,
        ProbabilityTheory.gaussianPDFReal 0 t (ε * (j : ℝ))) (𝓝[>] 0)
        (𝓝 (∏ _j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t 0)) := by
      apply tendsto_finsetProd
      intro j hj
      have hc : Continuous (fun ε : ℝ => ProbabilityTheory.gaussianPDFReal 0 t (ε * (j : ℝ))) := by
        simp only [ProbabilityTheory.gaussianPDFReal_def]
        fun_prop
      simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  -- Simplify each positive ordered gap in the pair limit.
  have hpair := tendsto_coalescing_exp_pair_product (n := n) (t : ℝ)
  have heq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((j : ℝ) - (i : ℝ)) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)) ^ 2)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro j hj
    have hij : (i : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ioi.mp hj)
    have hgap : (j : ℝ) - (i : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hij)
    field_simp
  rw [heq] at hpair
  -- Factor the determinant and multiply the three limits.
  have h := (hrow.mul hcol).mul hpair
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  -- Positive spacing makes the normalizing Vandermonde nonzero.
  have hne : (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ≠ 0 :=
    ne_of_gt (spaced_vandermonde_pos hε)
  rw [gaussian_det_eq_exp_vandermonde, ← coalescing_exp_vandermonde_div]
  field_simp

/-- The limiting normalization is positive, by the Gaussian positivity in
`ProbabilityTheory.gaussianPDFReal_pos` and the ordered gap product. -/
theorem gaussian_coalescing_bridge_normalization_pos {n : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    0 < (ProbabilityTheory.gaussianPDFReal 0 t 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))) := by
  -- The Gaussian density and every ordered pair factor are positive.
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  exact mul_pos (pow_pos (ProbabilityTheory.gaussianPDFReal_pos 0 t 0 (ne_of_gt ht)) n)
    (coalescing_pair_limit_pos ht')

end PathLaws
