/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeTimeChange
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Probability.BridgeDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoob
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSurvivalAsymptotic

/-! Gaussian densities under the DOV §2 bridge-to-motion clock. -/

@[expose] public section

namespace PathLaws

open ProbabilityTheory
open scoped NNReal BigOperators

/-- The DOV §2 inverse clock in `bridgeToMotion_inverse` has the indicated positive increment. -/
theorem bridge_motion_clock_increment {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v < T) :
    0 < v / (T - v) - u / (T - u) ∧
      v / (T - v) - u / (T - u) = T * (v - u) / ((T - v) * (T - u)) := by
  -- Put the two clock values over their common positive denominator.
  have htu : 0 < T - u := by linarith
  have htv : 0 < T - v := by linarith
  have hT : 0 < T := by linarith
  have heq : v / (T - v) - u / (T - u) =
      T * (v - u) / ((T - v) * (T - u)) := by
    field_simp
    ring
  rw [heq]
  exact ⟨div_pos (mul_pos hT (sub_pos.mpr huv)) (mul_pos htv htu), rfl⟩

/-- The real and nonnegative-real clock increments agree, using `bridge_motion_clock_increment`. -/
theorem bridge_motion_clock_increment_toNNReal {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v < T) :
    ((v / (T - v)).toNNReal - (u / (T - u)).toNNReal : ℝ≥0) =
      (v / (T - v) - u / (T - u)).toNNReal := by
  -- The increment is positive, so truncation does not change subtraction.
  have h := bridge_motion_clock_increment hu huv hv
  apply Subtype.ext
  have htu : 0 ≤ u / (T - u) := div_nonneg hu (by linarith)
  have htv : 0 ≤ v / (T - v) := div_nonneg (by linarith) (by linarith)
  change max (max (v / (T - v)) 0 - max (u / (T - u)) 0) 0 =
    max (v / (T - v) - u / (T - u)) 0
  rw [max_eq_left htu, max_eq_left htv, max_eq_left h.1.le]

/-- The DOV §2 inverse clock transforms the Gaussian transition density into
its Brownian bridge density, with the endpoint Jacobian, using
`GaussianAnalysis.gaussianPDFReal_bridge_product` and `gaussianPDFReal_inv_mul`. -/
theorem gaussian_bridge_motion_density {T u v : ℝ} (hT : 0 < T) (hu : 0 ≤ u)
    (huv : u < v) (hv : v < T) (x y : ℝ) :
    gaussianPDFReal (x / ((T-u) / Real.sqrt T))
      (v / (T-v) - u / (T-u)).toNNReal (y / ((T-v) / Real.sqrt T)) /
        ((T-v) / Real.sqrt T) =
      gaussianPDFReal x (v-u).toNNReal y * gaussianPDFReal y (T-v).toNNReal 0 /
        gaussianPDFReal x (T-u).toNNReal 0 := by
  let a : ℝ := (T-v) / Real.sqrt T
  let b : ℝ := (T-u) / Real.sqrt T
  let r : ℝ := v / (T-v) - u / (T-u)
  have hd : 0 < v-u := sub_pos.mpr huv
  have he : 0 < T-v := sub_pos.mpr hv
  have hf : 0 < T-u := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hs2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have ha : 0 < a := div_pos he hs
  have hb : 0 < b := div_pos hf hs
  have hr : 0 < r := (bridge_motion_clock_increment hu huv hv).1
  -- The inverse clock gives the bridge mean and variance after scaling.
  have hm' : a * (x / b) = (T-v) / (T-u) * x := by
    dsimp [a, b]
    field_simp
  have hvar : a ^ 2 * r = (T-v) * (v-u) / (T-u) := by
    dsimp [a, r]
    rw [(bridge_motion_clock_increment hu huv hv).2]
    field_simp
    rw [hs2]
  have hscale := gaussianPDFReal_inv_mul (μ := x / b) (v := r.toNNReal)
    (c := a) (ne_of_gt ha) y
  have hco : NNReal.mk (a ^ 2) (sq_nonneg a) * r.toNNReal =
      ((T-v) * (v-u) / (T-u)).toNNReal := by
    apply Subtype.ext
    change a ^ 2 * max r 0 = max ((T-v) * (v-u) / (T-u)) 0
    rw [max_eq_left hr.le, max_eq_left (div_nonneg (mul_nonneg he.le hd.le) hf.le)]
    exact hvar
  rw [abs_of_pos ha, hco, hm'] at hscale
  have hprod := GaussianAnalysis.gaussianPDFReal_bridge_product (T-v) (v-u) x y he hd
  have hsum : T-v + (v-u) = T-u := by ring
  rw [hsum] at hprod
  -- The product formula supplies the conditional density; divide by its positive endpoint factor.
  have hden : gaussianPDFReal x (T-u).toNNReal 0 ≠ 0 := by
    apply ne_of_gt
    apply gaussianPDFReal_pos
    exact ne_of_gt (Real.toNNReal_pos.mpr hf)
  have hsym1 : gaussianPDFReal 0 (v-u).toNNReal (x-y) =
      gaussianPDFReal x (v-u).toNNReal y := by rw [gaussianPDFReal_def, gaussianPDFReal_def];
        ring_nf
  have hsym2 : gaussianPDFReal 0 (T-v).toNNReal y =
      gaussianPDFReal y (T-v).toNNReal 0 := by rw [gaussianPDFReal_def, gaussianPDFReal_def];
        ring_nf
  have hsym3 : gaussianPDFReal 0 (T-u).toNNReal x =
      gaussianPDFReal x (T-u).toNNReal 0 := by rw [gaussianPDFReal_def, gaussianPDFReal_def];
        ring_nf
  rw [hsym2, hsym1, hsym3] at hprod
  change gaussianPDFReal (x / b) r.toNNReal (y / a) / a = _
  rw [div_eq_inv_mul y a, hscale]
  field_simp
  convert hprod.symm using 1 <;> ring_nf


/-- Factoring the DOV §2 Gaussian identity over rows and columns gives the
finite-rank determinant density with its full Jacobian, by
`gaussian_bridge_motion_density`. -/
theorem gaussian_det_bridge_motion_density {n : ℕ} {T u v : ℝ} (hT : 0 < T)
    (hu : 0 ≤ u) (huv : u < v) (hv : v < T) (x y : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => gaussianPDFReal (x i / ((T-u) / Real.sqrt T))
      (v / (T-v) - u / (T-u)).toNNReal (y j / ((T-v) / Real.sqrt T))).det /
        ((T-v) / Real.sqrt T) ^ n =
      (Matrix.of fun i j : Fin n => gaussianPDFReal (x i) (v-u).toNNReal (y j)).det *
        (∏ j : Fin n, gaussianPDFReal (y j) (T-v).toNNReal 0) /
        (∏ i : Fin n, gaussianPDFReal (x i) (T-u).toNNReal 0) := by
  classical
  let a : ℝ := (T-v) / Real.sqrt T
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    gaussianPDFReal (x i / ((T-u) / Real.sqrt T))
      (v / (T-v) - u / (T-u)).toNNReal (y j / a)
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    gaussianPDFReal (x i) (v-u).toNNReal (y j)
  let p : Fin n → ℝ := fun i => gaussianPDFReal (x i) (T-u).toNNReal 0
  let q : Fin n → ℝ := fun j => gaussianPDFReal (y j) (T-v).toNNReal 0
  -- Apply the scalar identity to every matrix entry.
  have he : Matrix.of (fun i j : Fin n => a⁻¹ * A i j) =
      Matrix.of (fun i j : Fin n => (p i)⁻¹ * (q j * B i j)) := by
    ext i j
    change a⁻¹ * A i j = (p i)⁻¹ * (q j * B i j)
    have h := gaussian_bridge_motion_density hT hu huv hv (x i) (y j)
    change A i j / a = B i j * q j / p i at h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h
    nlinarith only [h]
  -- Extract one Jacobian from each column and the endpoint factors from rows and columns.
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul_row] at hdet
  change (∏ i : Fin n, a⁻¹) * A.det =
    (Matrix.of fun i j : Fin n => (p i)⁻¹ * (Matrix.of fun i j => q j * B i j) i j).det at hdet
  rw [Matrix.det_mul_column, Matrix.det_mul_row] at hdet
  simp only [Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib] at hdet
  change A.det / a ^ n = B.det * (∏ j, q j) / (∏ i, p i)
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  linarith only [hdet]


/-- The DOV §2 clock transforms the chamber Doob density into the killed
Gaussian determinant times the ratio of its time-dependent endpoint weights, by
`gaussian_det_bridge_motion_density` and `vandermonde_det_mul_start`. -/
theorem gaussian_doob_bridge_motion_density {n : ℕ} {T u v : ℝ} (hT : 0 < T)
    (hu : 0 ≤ u) (huv : u < v) (hv : v < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) :
    ((Matrix.of fun i j : Fin n => gaussianPDFReal (x i / ((T-u) / Real.sqrt T))
      (v / (T-v) - u / (T-u)).toNNReal (y j / ((T-v) / Real.sqrt T))).det /
        ((T-v) / Real.sqrt T) ^ n) *
      ((Matrix.vandermonde (fun i => y i / ((T-v) / Real.sqrt T))).det /
       (Matrix.vandermonde (fun i => x i / ((T-u) / Real.sqrt T))).det) =
    (Matrix.of fun i j : Fin n => gaussianPDFReal (x i) (v-u).toNNReal (y j)).det *
      (((Matrix.vandermonde y).det * (∏ j : Fin n, gaussianPDFReal (y j) (T-v).toNNReal 0) /
          ((T-v) / Real.sqrt T) ^ (∑ k : Fin n, k.val)) /
       ((Matrix.vandermonde x).det * (∏ i : Fin n, gaussianPDFReal (x i) (T-u).toNNReal 0) /
          ((T-u) / Real.sqrt T) ^ (∑ k : Fin n, k.val))) := by
  classical
  let a : ℝ := (T-v) / Real.sqrt T
  let b : ℝ := (T-u) / Real.sqrt T
  let d : ℕ := ∑ k : Fin n, k.val
  have ha : 0 < a := div_pos (sub_pos.mpr hv) (Real.sqrt_pos.mpr hT)
  have hb : 0 < b := div_pos (by linarith) (Real.sqrt_pos.mpr hT)
  have hp : (∏ i : Fin n, gaussianPDFReal (x i) (T-u).toNNReal 0) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact ne_of_gt (gaussianPDFReal_pos _ _ _ (ne_of_gt (Real.toNNReal_pos.mpr (by linarith))))
  have hxv : (Matrix.vandermonde x).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono x hx)
  -- Vandermonde homogeneity supplies the degree of each endpoint scale.
  have hscale (z : Fin n → ℝ) (c : ℝ) :
      (Matrix.vandermonde (fun i => z i / c)).det =
        (c⁻¹) ^ d * (Matrix.vandermonde z).det := by
    have h := vandermonde_det_mul_start z c⁻¹
    rw [Finset.prod_pow_eq_pow_sum] at h
    simpa only [div_eq_inv_mul] using h
  -- Substitute the determinant density and cancel the positive endpoint factors.
  rw [gaussian_det_bridge_motion_density hT hu huv hv, hscale y a, hscale x b]
  change ((_ * (∏ j : Fin n, gaussianPDFReal (y j) (T-v).toNNReal 0) /
      (∏ i : Fin n, gaussianPDFReal (x i) (T-u).toNNReal 0)) *
      (a⁻¹ ^ d * (Matrix.vandermonde y).det / (b⁻¹ ^ d * (Matrix.vandermonde x).det))) =
    _ * (((Matrix.vandermonde y).det * (∏ j : Fin n, gaussianPDFReal (y j) (T-v).toNNReal 0) / a ^
      d) /
      ((Matrix.vandermonde x).det * (∏ i : Fin n, gaussianPDFReal (x i) (T-u).toNNReal 0) / b ^ d))
  rw [inv_pow, inv_pow]
  field_simp [ne_of_gt ha, ne_of_gt hb, hp, hxv]


/-- At two interior bridge times, `bridgeToMotion_inverse` gives the two
endpoint rescalings used in the density calculation. -/
theorem bridge_motion_inverse_pair {T : ℝ} (hT : 0 < T)
    (p : C(Set.Icc (0 : ℝ) T, ℝ)) (u v : Set.Icc (0 : ℝ) T)
    (hu : (u : ℝ) < T) (hv : (v : ℝ) < T) :
    p u = (T-u) / Real.sqrt T * bridgeToMotion hT p
      ⟨u / (T-u), div_nonneg u.property.1 (sub_pos.mpr hu).le⟩ ∧
    p v = (T-v) / Real.sqrt T * bridgeToMotion hT p
      ⟨v / (T-v), div_nonneg v.property.1 (sub_pos.mpr hv).le⟩ := by
  -- Apply the accepted inverse map separately at the two endpoints.
  exact ⟨bridgeToMotion_inverse hT p u hu, bridgeToMotion_inverse hT p v hv⟩


end PathLaws
