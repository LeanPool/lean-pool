/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntrance

/-! Equally spaced drift determinant, Biane–Bougerol–O’Connell §§5.1 and 5.4. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace PathLaws

/-- Vandermonde factorization for equally spaced drift, an auxiliary identity
for the chamber argument of Biane–Bougerol–O’Connell §§5.1 and 5.4. -/
theorem equispaced_drift_det {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    Real.exp (-(∑ i : Fin n, r * (i : ℝ) * x i)) *
      (Matrix.of fun i j : Fin n => Real.exp (x i * (r * (j : ℝ)))).det =
      ∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))) := by
  classical
  -- Recognize the determinant as a Vandermonde determinant.
  have hm : (Matrix.of fun i j : Fin n => Real.exp (x i * (r * (j : ℝ)))) =
      Matrix.vandermonde (fun i => Real.exp (r * x i)) := by
    ext i j
    change Real.exp (x i * (r * (j : ℝ))) = Real.exp (r * x i) ^ (j : ℕ)
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [hm, Matrix.det_vandermonde]
  -- Count the upper-index exponential once for each lower index.
  have he : Real.exp (-(∑ i : Fin n, r * (i : ℝ) * x i)) =
      ∏ j : Fin n, ∏ i ∈ Finset.Iio j, Real.exp (-(r * x j)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.prod_const, Fin.card_Iio, ← Real.exp_natCast_mul]
    congr 1
    ring
  rw [he]
  -- Put both products in upper-index order and factor each pair.
  have hp : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Real.exp (r * x j) - Real.exp (r * x i))) =
      ∏ j : Fin n, ∏ i ∈ Finset.Iio j,
      (Real.exp (r * x j) - Real.exp (r * x i)) := by
    apply Finset.prod_comm'
    intro i j
    simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]
  rw [hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
  have h1 : -(r * x j) + r * x j = 0 := by ring
  have h2 : -(r * x j) + r * x i = -r * (x j - x i) := by ring
  rw [h1, h2, Real.exp_zero]

/-- Positivity of the auxiliary gap product for the chamber argument of
Biane–Bougerol–O’Connell §§5.1 and 5.4. -/
theorem equispaced_drift_product_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {r : ℝ} (hr : 0 < r) :
    0 < ∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))) := by
  -- Every gap is positive, so each exponential is strictly below one.
  apply Finset.prod_pos
  intro j hj
  apply Finset.prod_pos
  intro i hi
  have hgap : 0 < x j - x i := sub_pos.mpr (hx (Finset.mem_Iio.mp hi))
  have hexp : Real.exp (-r * (x j - x i)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- The zero-drift limit of the auxiliary gap product used with
Biane–Bougerol–O’Connell §§5.1 and 5.4, with each gap factor divided by the drift spacing. -/
theorem tendsto_equispaced_drift_product {n : ℕ} (x : Fin n → ℝ) :
    Tendsto (fun r : ℝ => ∏ j, ∏ i ∈ Finset.Iio j,
      (1 - Real.exp (-r * (x j - x i))) / r)
      (𝓝[>] 0) (𝓝 (Matrix.vandermonde x).det) := by
  classical
  -- Specialize the scalar exponential difference quotient.
  have hfactor (a : ℝ) : Tendsto (fun r : ℝ => (1 - Real.exp (-r * a)) / r)
      (𝓝[>] 0) (𝓝 a) := by
    simpa [mul_neg, neg_mul] using tendsto_exp_pair_factor (-a) 0 1 1
  -- Take the finite product and reorder the Vandermonde factors.
  have hp : (∏ j : Fin n, ∏ i ∈ Finset.Iio j, (x j - x i)) =
      (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_comm'
    intro j i
    simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]
  rw [← hp]
  apply tendsto_finsetProd
  intro j hj
  apply tendsto_finsetProd
  intro i hi
  exact hfactor (x j - x i)

end PathLaws
