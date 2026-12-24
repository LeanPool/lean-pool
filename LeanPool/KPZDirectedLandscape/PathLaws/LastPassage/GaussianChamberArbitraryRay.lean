/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntrance
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Gaussian chamber calculations for arbitrary starting shapes. -/

@[expose] public section

open Filter Asymptotics
open scoped BigOperators NNReal Topology

namespace PathLaws

/-- Gaussian determinant factorization for arbitrary starting positions, extending
`PathLaws.gaussian_det_eq_exp_vandermonde` to arbitrary shapes. -/
theorem gaussian_det_eq_exp_matrix {n : ℕ} (x y : Fin n → ℝ)
    (t : ℝ≥0) (ε : ℝ) :
    (Matrix.of fun (i j : Fin n) =>
      ProbabilityTheory.gaussianPDFReal (ε * x i) t (y j)).det =
      (∏ i : Fin n, Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ)))) *
      (∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t (y j)) *
      (Matrix.of fun (i j : Fin n) => Real.exp (ε * x i * y j / (t : ℝ))).det := by
  classical
  -- Complete the square in each Gaussian exponent.
  have hentry (i j : Fin n) :
      ProbabilityTheory.gaussianPDFReal (ε * x i) t (y j) =
        Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ))) *
        (ProbabilityTheory.gaussianPDFReal 0 t (y j) *
          Real.exp (ε * x i * y j / (t : ℝ))) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero]
    have he : -(y j - ε * x i) ^ 2 / (2 * (t : ℝ)) =
        -(ε * x i) ^ 2 / (2 * (t : ℝ)) +
          (-y j ^ 2 / (2 * (t : ℝ)) + ε * x i * y j / (t : ℝ)) := by ring
    rw [he, Real.exp_add, Real.exp_add]
    ring
  -- Pull the row and column factors out of the determinant.
  calc
    _ = (Matrix.of fun (i j : Fin n) => Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ))) *
        (ProbabilityTheory.gaussianPDFReal 0 t (y j) *
          Real.exp (ε * x i * y j / (t : ℝ)))).det := by
            congr 1
            ext i j
            exact hentry i j
    _ = _ := by
      let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        Real.exp (ε * x i * y j / (t : ℝ))
      change (Matrix.of fun (i j : Fin n) => Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ))) *
        (Matrix.of fun i j => ProbabilityTheory.gaussianPDFReal 0 t (y j) * A i j) i j).det = _
      rw [Matrix.det_mul_column, Matrix.det_mul_row]
      rw [mul_assoc]
      rfl

/-- The scalar Taylor remainder after a linear change of variable, from
`Real.exp_sub_sum_range_succ_isLittleO_pow`. -/
theorem exp_linear_taylor_remainder (a : ℝ) (k : ℕ) :
    (fun ε : ℝ => Real.exp (ε * a) -
      ∑ ℓ ∈ Finset.range (k + 1), (ε * a) ^ ℓ / (ℓ.factorial : ℝ)) =o[𝓝 0]
      (fun ε : ℝ => ε ^ k) := by
  -- Compose the exponential remainder with the linear map.
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow k).comp_tendsto
    ((continuous_id.mul (continuous_const : Continuous (fun _ : ℝ => a))).tendsto' 0 0 (by simp))
  -- The changed comparison function is a constant multiple of ε^k.
  apply Asymptotics.IsLittleO.of_const_mul_right (c := a ^ k)
  simpa only [Function.comp_def, Pi.mul_apply, id_eq, mul_pow, mul_comm] using h

/-- A finite linear combination of exponential Taylor remainders, obtained from
`Real.exp_sub_sum_range_succ_isLittleO_pow`. -/
theorem exp_linear_combination_taylor_remainder {n : ℕ} (a c : Fin n → ℝ) (k : ℕ) :
    (fun ε : ℝ => (∑ i, c i * Real.exp (ε * a i)) -
      ∑ i, c i * (∑ ℓ ∈ Finset.range (k + 1),
        (ε * a i) ^ ℓ / (ℓ.factorial : ℝ))) =o[𝓝 0]
      (fun ε : ℝ => ε ^ k) := by
  -- Add the finitely many scalar remainders with their fixed coefficients.
  have h : (fun ε : ℝ => ∑ i, c i * (Real.exp (ε * a i) -
      ∑ ℓ ∈ Finset.range (k + 1), (ε * a i) ^ ℓ / (ℓ.factorial : ℝ))) =o[𝓝 0]
      (fun ε : ℝ => ε ^ k) := by
    convert (Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ =>
      (exp_linear_taylor_remainder (a i) k).const_mul_left (c i))
    simp only [Finset.sum_apply]
  simpa only [mul_sub, Finset.sum_sub_distrib] using h

/-- A linear combination of exponentials has its first nonzero Taylor
coefficient as its normalized limit, by `exp_linear_combination_taylor_remainder`. -/
theorem tendsto_exp_linear_combination {n : ℕ} (a c : Fin n → ℝ) (k : ℕ)
    (hzero : ∀ ℓ < k, ∑ i, c i * (a i) ^ ℓ = 0) :
    Tendsto (fun ε : ℝ => (∑ i, c i * Real.exp (ε * a i)) / ε ^ k)
      (𝓝[>] 0) (𝓝 ((∑ i, c i * (a i) ^ k) / (k.factorial : ℝ))) := by
  -- Reorder the finite Taylor polynomial and cancel its lower moments.
  have hpoly (ε : ℝ) :
      (∑ i, c i * (∑ ℓ ∈ Finset.range (k + 1),
        (ε * a i) ^ ℓ / (ℓ.factorial : ℝ))) =
        ε ^ k * ((∑ i, c i * (a i) ^ k) / (k.factorial : ℝ)) := by
    simp_rw [Finset.mul_sum, mul_pow]
    rw [Finset.sum_comm, Finset.sum_range_succ]
    have hz : (∑ ℓ ∈ Finset.range k, ∑ i, c i * (ε ^ ℓ * a i ^ ℓ / (ℓ.factorial : ℝ))) = 0 := by
      apply Finset.sum_eq_zero
      intro ℓ hℓ
      have hm := hzero ℓ (Finset.mem_range.mp hℓ)
      have he : (∑ i, c i * (ε ^ ℓ * a i ^ ℓ / (ℓ.factorial : ℝ))) =
          ε ^ ℓ / (ℓ.factorial : ℝ) * (∑ i, c i * a i ^ ℓ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he, hm, mul_zero]
    rw [hz, zero_add, div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  -- Divide the little-oh remainder by ε^k and add the leading term.
  have hr := (exp_linear_combination_taylor_remainder a c k).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ne_of_gt hε
  have heq : (fun ε : ℝ => (∑ i, c i * Real.exp (ε * a i)) / ε ^ k) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ((∑ i, c i * Real.exp (ε * a i)) -
        ∑ i, c i * (∑ ℓ ∈ Finset.range (k + 1), (ε * a i) ^ ℓ / (ℓ.factorial : ℝ))) / ε ^ k +
        ((∑ i, c i * a i ^ k) / (k.factorial : ℝ))) := by
    filter_upwards [hevent] with ε hε
    rw [hpoly]
    field_simp
    ring
  apply Tendsto.congr' heq.symm
  simpa only [zero_add] using hr.add tendsto_const_nhds

/-- The inverse Vandermonde rows recover the coefficients of the power
vectors, by `Matrix.nonsing_inv_mul` and `Matrix.det_vandermonde_ne_zero_iff`. -/
theorem inv_vandermonde_power_sum {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (k ℓ : Fin n) :
    (∑ i, (Matrix.vandermonde x)⁻¹ k i * x i ^ ℓ.val) =
      if k = ℓ then 1 else 0 := by
  classical
  -- Strict monotonicity makes the Vandermonde matrix invertible.
  have hdet : IsUnit (Matrix.vandermonde x).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  -- Read the (k, ℓ) entry of the inverse-matrix identity.
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k ℓ)
    (Matrix.nonsing_inv_mul (Matrix.vandermonde x) hdet)
  simpa only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] using h

/-- The normalized entries of the inverse-Vandermonde exponential matrix
converge to the exponential coefficients, by `inv_vandermonde_power_sum`. -/
theorem tendsto_inv_vandermonde_exp_entry {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (k : Fin n) (b : ℝ) :
    Tendsto (fun ε : ℝ =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b))) / ε ^ k.val)
      (𝓝[>] 0) (𝓝 (b ^ k.val / (k.val.factorial : ℝ))) := by
  classical
  -- Inverse Vandermonde rows annihilate all lower power vectors.
  have hsum (ℓ : ℕ) (hℓ : ℓ < n) :
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * (x i * b) ^ ℓ) =
        b ^ ℓ * (if k = ⟨ℓ, hℓ⟩ then 1 else 0) := by
    calc
      _ = ∑ i, b ^ ℓ * ((Matrix.vandermonde x)⁻¹ k i * x i ^ ℓ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_pow]
        ring
      _ = _ := by rw [← Finset.mul_sum, inv_vandermonde_power_sum x hx k ⟨ℓ, hℓ⟩]
  have hz : ∀ ℓ < k.val, ∑ i, (Matrix.vandermonde x)⁻¹ k i * (x i * b) ^ ℓ = 0 := by
    intro ℓ hℓ
    rw [hsum ℓ (lt_trans hℓ k.isLt)]
    have hne : k ≠ (⟨ℓ, lt_trans hℓ k.isLt⟩ : Fin n) := by
      intro he
      have := congrArg Fin.val he
      change k.val = ℓ at this
      omega
    simp only [hne, ↓reduceIte, mul_zero]
  -- The remaining coefficient is the k-th power of b divided by k!.
  have h := tendsto_exp_linear_combination (fun i => x i * b)
    (fun i => (Matrix.vandermonde x)⁻¹ k i) k.val hz
  have hk := hsum k.val k.isLt
  simp only [Fin.eta, ↓reduceIte, mul_one] at hk
  rw [hk] at h
  exact h

/-- Entrywise convergence gives determinant convergence for the normalized
inverse-Vandermonde exponential matrix, by `tendsto_inv_vandermonde_exp_entry`. -/
theorem tendsto_inv_vandermonde_exp_det {n : ℕ} (x b : Fin n → ℝ)
    (hx : StrictMono x) :
    Tendsto (fun ε : ℝ => (Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val).det)
      (𝓝[>] 0) (𝓝 ((Matrix.of fun (k j : Fin n) =>
        b j ^ k.val / (k.val.factorial : ℝ)).det)) := by
  -- First take the limit of every matrix coordinate.
  have hm : Tendsto (fun ε : ℝ => (Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val))
      (𝓝[>] 0) (𝓝 (Matrix.of fun (k j : Fin n) =>
        b j ^ k.val / (k.val.factorial : ℝ))) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_inv_vandermonde_exp_entry x hx k (b j)
  -- The determinant is continuous on finite real matrices.
  exact (continuous_id.matrix_det.tendsto _).comp hm

/-- Row normalization identifies the transformed exponential determinant with
the Vandermonde-normalized determinant, using `Matrix.det_mul_column`. -/
theorem inv_vandermonde_exp_det_eq {n : ℕ} (x b : Fin n → ℝ)
    (hx : StrictMono x) {ε : ℝ} (hε : ε ≠ 0) :
    (Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val).det =
    (Matrix.of fun (i j : Fin n) => Real.exp (ε * (x i * b j))).det /
      (Matrix.vandermonde (fun i => ε * x i)).det := by
  classical
  let V := Matrix.vandermonde x
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.exp (ε * (x i * b j))
  have hv : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hp : (∏ k : Fin n, ε ^ k.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ hε)
  -- Scaling the power columns gives the starting Vandermonde determinant.
  have hvscale : (Matrix.vandermonde (fun i => ε * x i)).det =
      (∏ k : Fin n, ε ^ k.val) * V.det := by
    have he : Matrix.vandermonde (fun i => ε * x i) =
        Matrix.of (fun i j : Fin n => ε ^ j.val * V i j) := by
      ext i j
      simp only [Matrix.vandermonde_apply, Matrix.of_apply, V, mul_pow]
    rw [he, Matrix.det_mul_row]
  -- Pull inverse powers from the rows and use determinant multiplicativity.
  have hn : (Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val).det =
      (∏ k : Fin n, (ε ^ k.val)⁻¹) * (V⁻¹ * E).det := by
    have he : (Matrix.of fun (k j : Fin n) =>
      (∑ i, (Matrix.vandermonde x)⁻¹ k i * Real.exp (ε * (x i * b j))) / ε ^ k.val) =
      Matrix.of (fun k j : Fin n => (ε ^ k.val)⁻¹ * (V⁻¹ * E) k j) := by
      ext k j
      simp only [Matrix.of_apply, Matrix.mul_apply, V, E, div_eq_mul_inv, mul_comm]
    rw [he, Matrix.det_mul_column]
  rw [hn, hvscale, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Finset.prod_inv_distrib]
  dsimp only [E]
  field_simp

/-- The limiting coefficient matrix is a row-scaled transpose of the
Vandermonde matrix, by `Matrix.det_mul_column`. -/
theorem exp_coefficient_det {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    (Matrix.of fun (k j : Fin n) => (y j / t) ^ k.val / (k.val.factorial : ℝ)).det =
      (Matrix.vandermonde y).det /
        (∏ k : Fin n, t ^ k.val * (k.val.factorial : ℝ)) := by
  classical
  -- Extract the power and factorial from each row.
  have he : (Matrix.of fun (k j : Fin n) => (y j / t) ^ k.val / (k.val.factorial : ℝ)) =
      Matrix.of (fun k j : Fin n => (t ^ k.val * (k.val.factorial : ℝ))⁻¹ *
        (Matrix.transpose (Matrix.vandermonde y)) k j) := by
    ext k j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, Matrix.det_mul_column, Matrix.det_transpose, Finset.prod_inv_distrib]
  ring

/-- Pointwise Gaussian chamber entrance asymptotics for arbitrary strictly
ascending initial shapes, using `gaussian_det_eq_exp_matrix` and
`tendsto_inv_vandermonde_exp_det`; motivated by DOV, Section `SS:brownian`. -/
theorem tendsto_gaussian_chamber_arbitrary_ray {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (t : ℝ≥0) (_ht : 0 < t) :
    Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => ProbabilityTheory.gaussianPDFReal (ε * x i) t (y j)).det /
        (Matrix.vandermonde (fun i => ε * x i)).det)
      (𝓝[>] 0) (𝓝 (((∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t (y j)) *
        (Matrix.vandermonde y).det) /
          (∏ k : Fin n, (t : ℝ) ^ k.val * (k.val.factorial : ℝ)))) := by
  -- The normalized exponential determinant converges by the entrywise calculation.
  have hd : Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => Real.exp (ε * (x i * (y j / (t : ℝ))))).det /
        (Matrix.vandermonde (fun i => ε * x i)).det)
      (𝓝[>] 0) (𝓝 ((Matrix.vandermonde y).det /
        (∏ k : Fin n, (t : ℝ) ^ k.val * (k.val.factorial : ℝ)))) := by
    have h := tendsto_inv_vandermonde_exp_det x (fun j => y j / (t : ℝ)) hx
    rw [exp_coefficient_det] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact inv_vandermonde_exp_det_eq x (fun j => y j / (t : ℝ)) hx (ne_of_gt hε)
  -- The Gaussian row factors tend to one.
  have hrow : Tendsto (fun ε : ℝ => ∏ i : Fin n,
      Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ => ∏ i : Fin n,
        Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ))))
        (𝓝[>] 0) (𝓝 (∏ _i : Fin n, (1 : ℝ))) := by
      apply tendsto_finsetProd
      intro i hi
      have hc : Continuous (fun ε : ℝ => Real.exp (-(ε * x i) ^ 2 / (2 * (t : ℝ)))) := by
        fun_prop
      simpa only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero] using
          hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Finset.prod_const_one] using h
  -- Multiply the limits and use the Gaussian factorization.
  have h := (hrow.mul_const (∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 t (y j))).mul hd
  simp only [one_mul] at h
  convert h using 1
  · funext ε
    rw [gaussian_det_eq_exp_matrix]
    have he : (Matrix.of fun (i j : Fin n) => Real.exp (ε * x i * y j / (t : ℝ))) =
        Matrix.of (fun (i j : Fin n) => Real.exp (ε * (x i * (y j / (t : ℝ))))) := by
      ext i j
      simp only [Matrix.of_apply]
      congr 1
      ring
    rw [he]
    ring
  · simp only [div_eq_mul_inv, mul_assoc]

end PathLaws
