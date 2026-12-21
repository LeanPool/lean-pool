/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBridgeMotionDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescingBridgeInteriorLimit

/-! Scalar identities for the DOV §2 coalesced bridge clock densities. -/

@[expose] public section

open ProbabilityTheory
open scoped NNReal BigOperators

namespace PathLaws.DL

/-- The DOV §2 inverse clock and spatial scale give the bridge variance, as in
`PathLaws.bridgeToMotion_inverse`. -/
theorem coalesced_bridge_clock_variance {T u : ℝ} (hT : 0 < T)
    (huT : u < T) :
    ((T - u) / Real.sqrt T) ^ 2 * (u / (T - u)) = u * (T - u) / T := by
  -- Cancel the positive time-to-end and use the square of the spatial scale.
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsne : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hT)
  have hne : T - u ≠ 0 := ne_of_gt (sub_pos.mpr huT)
  field_simp
  rw [hs]
  ring

/-- At the first interior time the DOV §2 clock converts a Gaussian motion
entrance factor, including its Jacobian, into the scalar bridge product, by
`PathLaws.gaussian_bridge_motion_density`. -/
theorem coalesced_bridge_clock_gaussian {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : ℝ) :
    gaussianPDFReal 0 (u / (T-u)).toNNReal (z / ((T-u) / Real.sqrt T)) /
        ((T-u) / Real.sqrt T) =
      gaussianPDFReal 0 u.toNNReal z * gaussianPDFReal z (T-u).toNNReal 0 /
        gaussianPDFReal 0 T.toNNReal 0 := by
  -- Specialize the accepted two-time identity to the zero starting point.
  simpa only [zero_div, sub_zero] using
    (PathLaws.gaussian_bridge_motion_density hT (le_refl (0 : ℝ)) hu huT 0 z)

/-- Multiplying the scalar bridge identity over coordinates gives the full
Gaussian Jacobian factor in `coalescing_bridge_interior_limit`. -/
theorem coalesced_bridge_clock_gaussian_product {n : ℕ} {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : Fin n → ℝ) :
    (∏ j : Fin n, gaussianPDFReal 0 (u / (T-u)).toNNReal
      (z j / ((T-u) / Real.sqrt T))) / ((T-u) / Real.sqrt T) ^ n =
    ((∏ j : Fin n, gaussianPDFReal 0 u.toNNReal (z j)) *
      (∏ j : Fin n, gaussianPDFReal (z j) (T-u).toNNReal 0)) /
        (gaussianPDFReal 0 T.toNNReal 0) ^ n := by
  classical
  -- Apply the scalar identity to every coordinate and factor finite products.
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun j _ => coalesced_bridge_clock_gaussian hT hu huT (z j))
  simpa only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, div_pow] using h

/-- The ordered-pair factors in the entrance density match the two limiting
determinant factors and normalization in `coalescing_bridge_interior_limit`. -/
theorem coalesced_bridge_clock_pair_factors {n : ℕ} {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : Fin n → ℝ) :
    (Matrix.vandermonde (fun i => z i / ((T-u) / Real.sqrt T))).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j / ((T-u) / Real.sqrt T) - z i / ((T-u) / Real.sqrt T)) /
          ((u / (T-u)) * ((j : ℝ) - (i : ℝ)))) =
    ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) / (u * ((j : ℝ) - (i : ℝ)))) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) / ((T-u) * ((j : ℝ) - (i : ℝ))))) /
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / (T * ((j : ℝ) - (i : ℝ)))) := by
  classical
  have hq : 0 < T - u := sub_pos.mpr huT
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsn : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hT)
  -- Match the contribution of one ordered pair by cancelling the spatial scale.
  have hp (i j : Fin n) (hij : i < j) :
      (z j / ((T-u) / Real.sqrt T) - z i / ((T-u) / Real.sqrt T)) *
      ((z j / ((T-u) / Real.sqrt T) - z i / ((T-u) / Real.sqrt T)) /
        ((u / (T-u)) * ((j : ℝ) - (i : ℝ)))) =
      (((z j - z i) / (u * ((j : ℝ) - (i : ℝ)))) *
        ((z j - z i) / ((T-u) * ((j : ℝ) - (i : ℝ))))) /
        ((1 : ℝ) / (T * ((j : ℝ) - (i : ℝ)))) := by
    have hd : (j : ℝ) - (i : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hij))
    field_simp
    rw [hs]
  -- Extract the Vandermonde and combine all ordered pairs, including the empty product.
  rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun j hj => hp i j (Finset.mem_Ioi.mp hj))

private theorem entrance_density_clock_transport {n : ℕ} {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : Fin n → ℝ) :
    ((∏ j : Fin n, gaussianPDFReal 0 (u / (T-u)).toNNReal
      (z j / ((T-u) / Real.sqrt T))) *
      (Matrix.vandermonde (fun i => z i / ((T-u) / Real.sqrt T))).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j / ((T-u) / Real.sqrt T) - z i / ((T-u) / Real.sqrt T)) /
          ((u / (T-u)) * ((j : ℝ) - (i : ℝ))))) / ((T-u) / Real.sqrt T) ^ n =
    (∏ j : Fin n, gaussianPDFReal 0 (u * (T-u) / T).toNNReal (z j)) *
      (Matrix.vandermonde z).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j - z i) / ((u * (T-u) / T) * ((j : ℝ) - (i : ℝ)))) := by
  classical
  let a : ℝ := (T-u) / Real.sqrt T
  let r : ℝ≥0 := (u / (T-u)).toNNReal
  let s : ℝ≥0 := (u * (T-u) / T).toNNReal
  have ha : 0 < a := div_pos (sub_pos.mpr huT) (Real.sqrt_pos.mpr hT)
  have hr : 0 < r := Real.toNNReal_pos.mpr (div_pos hu (sub_pos.mpr huT))
  have hs : 0 < s := Real.toNNReal_pos.mpr (div_pos (mul_pos hu (sub_pos.mpr huT)) hT)
  -- The accepted clock variance identifies the two Gaussian scales.
  have hvar : (s : ℝ) = a ^ 2 * (r : ℝ) := by
    dsimp [s, r, a]
    rw [max_eq_left (div_nonneg (mul_nonneg hu.le (sub_pos.mpr huT).le) hT.le),
      max_eq_left (div_nonneg hu.le (sub_pos.mpr huT).le)]
    exact (coalesced_bridge_clock_variance hT huT).symm
  have hsqrt : Real.sqrt s = a * Real.sqrt r := by
    rw [hvar, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  let x : Fin n → ℝ := fun i => z i / Real.sqrt s
  have hsqrtpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (show (0 : ℝ) < s from hs)
  have hrroot : 0 < Real.sqrt r := Real.sqrt_pos.mpr (show (0 : ℝ) < r from hr)
  have hsx : (fun i => Real.sqrt s * x i) = z := by
    funext i
    dsimp [x]
    field_simp
  have hrx : (fun i => Real.sqrt r * x i) = (fun i => z i / a) := by
    funext i
    dsimp [x]
    rw [hsqrt]
    field_simp
  -- Compare the accepted entrance scaling at the clock time and bridge variance.
  have hscale_r := PathLaws.brownian_entrance_density_sqrt_scale r hr x
  have hscale_s := PathLaws.brownian_entrance_density_sqrt_scale s hs x
  have hrxi (i : Fin n) : Real.sqrt r * x i = z i / a := congrFun hrx i
  have hsxi (i : Fin n) : Real.sqrt s * x i = z i := congrFun hsx i
  simp_rw [hrxi] at hscale_r
  simp_rw [hsxi] at hscale_s
  have hrval : (r : ℝ) = u / (T-u) := Real.coe_toNNReal _ (div_nonneg hu.le (sub_pos.mpr huT).le)
  have hsval : (s : ℝ) = u * (T-u) / T := Real.coe_toNNReal _ (div_nonneg (mul_nonneg hu.le
    (sub_pos.mpr huT).le) hT.le)
  rw [hsqrt, mul_inv_rev, mul_pow] at hscale_s
  rw [hrval] at hscale_r hscale_s
  rw [hsval] at hscale_s
  change _ / a ^ n = _
  rw [hscale_r, hscale_s]
  simp only [div_eq_mul_inv, inv_pow]
  ring

private theorem bridge_variance_gaussian_product {n : ℕ} {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : Fin n → ℝ) :
    (∏ j : Fin n, gaussianPDFReal 0 (u * (T-u) / T).toNNReal (z j)) =
    ((∏ j : Fin n, gaussianPDFReal 0 u.toNNReal (z j)) *
      (∏ j : Fin n, gaussianPDFReal (z j) (T-u).toNNReal 0)) /
        (gaussianPDFReal 0 T.toNNReal 0) ^ n := by
  classical
  let a : ℝ := (T-u) / Real.sqrt T
  let r : ℝ := u / (T-u)
  have ha : 0 < a := div_pos (sub_pos.mpr huT) (Real.sqrt_pos.mpr hT)
  have hr : 0 < r := div_pos hu (sub_pos.mpr huT)
  have hs : 0 < u * (T-u) / T := div_pos (mul_pos hu (sub_pos.mpr huT)) hT
  have hco : NNReal.mk (a ^ 2) (sq_nonneg a) * r.toNNReal =
      (u * (T-u) / T).toNNReal := by
    apply Subtype.ext
    change a ^ 2 * max r 0 = max (u * (T-u) / T) 0
    rw [max_eq_left hr.le, max_eq_left hs.le]
    exact coalesced_bridge_clock_variance hT huT
  -- Scale the one-coordinate motion Gaussian to bridge variance.
  have hpoint (j : Fin n) :
      gaussianPDFReal 0 (u * (T-u) / T).toNNReal (z j) =
      gaussianPDFReal 0 r.toNNReal (z j / a) / a := by
    have h := gaussianPDFReal_inv_mul (μ := (0 : ℝ)) (v := r.toNNReal)
      (c := a) (ne_of_gt ha) (z j)
    rw [abs_of_pos ha, hco, mul_zero] at h
    apply (eq_div_iff (ne_of_gt ha)).2
    simpa only [mul_comm, div_eq_mul_inv] using h.symm
  -- The accepted scalar bridge product supplies the two endpoint Gaussians.
  have h := coalesced_bridge_clock_gaussian_product hT hu huT z
  calc
    _ = (∏ j : Fin n, gaussianPDFReal 0 r.toNNReal (z j / a)) / a ^ n := by
      simp only [hpoint, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    _ = _ := h

private theorem bridge_variance_pair_factors {n : ℕ} {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : Fin n → ℝ) :
    (Matrix.vandermonde z).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j-z i) / ((u * (T-u) / T) * ((j : ℝ)-(i : ℝ)))) =
    ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / (u * ((j : ℝ)-(i : ℝ)))) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / ((T-u) * ((j : ℝ)-(i : ℝ))))) /
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / (T * ((j : ℝ)-(i : ℝ)))) := by
  classical
  let a : ℝ := (T-u) / Real.sqrt T
  let r : ℝ := u / (T-u)
  have ha : 0 < a := div_pos (sub_pos.mpr huT) (Real.sqrt_pos.mpr hT)
  have hr : 0 < r := div_pos hu (sub_pos.mpr huT)
  have hvar : a ^ 2 * r = u * (T-u) / T :=
    coalesced_bridge_clock_variance hT huT
  -- The two scale factors on each gap give the clock variance.
  have hscale : (Matrix.vandermonde z).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j-z i) / ((a ^ 2 * r) * ((j : ℝ)-(i : ℝ)))) =
      (Matrix.vandermonde (fun i => z i / a)).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j / a - z i / a) / (r * ((j : ℝ)-(i : ℝ)))) := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have ha' : a ≠ 0 := ne_of_gt ha
    field_simp
  -- The accepted clock pair factorization supplies the literal normalizer.
  rw [hvar] at hscale
  calc
    _ = _ := hscale
    _ = _ := coalesced_bridge_clock_pair_factors hT hu huT z

/-- The scaled Doob entrance density is the product of the literal limiting
determinant factors divided by their normalization in `coalescing_bridge_interior_limit`. -/
theorem coalesced_bridge_clock_entrance_density {n : ℕ} {T u : ℝ} (hT : 0 < T)
    (hu : 0 < u) (huT : u < T) (z : Fin n → ℝ) :
    ((∏ j : Fin n, gaussianPDFReal 0 (u / (T-u)).toNNReal
      (z j / ((T-u) / Real.sqrt T))) *
      (Matrix.vandermonde (fun i => z i / ((T-u) / Real.sqrt T))).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z j / ((T-u) / Real.sqrt T) - z i / ((T-u) / Real.sqrt T)) /
          ((u / (T-u)) * ((j : ℝ) - (i : ℝ))))) / ((T-u) / Real.sqrt T) ^ n =
    (((∏ j : Fin n, gaussianPDFReal 0 u.toNNReal (z j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / (u * ((j : ℝ)-(i : ℝ))))) *
     ((∏ j : Fin n, gaussianPDFReal 0 (T-u).toNNReal (z j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / ((T-u) * ((j : ℝ)-(i : ℝ)))))) /
     ((gaussianPDFReal 0 T.toNNReal 0) ^ n *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / (T * ((j : ℝ)-(i : ℝ))))) := by
  classical
  -- Transport the full entrance density to the clock's bridge variance.
  rw [entrance_density_clock_transport hT hu huT z]
  -- Compare its Gaussian factor with the actual scalar Gaussian bridge product.
  have hsym (j : Fin n) : gaussianPDFReal (z j) (T-u).toNNReal 0 =
      gaussianPDFReal 0 (T-u).toNNReal (z j) := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    ring_nf
  have hg := bridge_variance_gaussian_product hT hu huT z
  simp_rw [hsym] at hg
  -- Factor the ordered gaps with the exact denominator normalization.
  have hp := bridge_variance_pair_factors hT hu huT z
  calc
    _ = (∏ j : Fin n, gaussianPDFReal 0 (u * (T-u) / T).toNNReal (z j)) *
      ((Matrix.vandermonde z).det *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (z j-z i) / ((u * (T-u) / T) * ((j : ℝ)-(i : ℝ))))) := by ring
    _ = _ := by rw [hg, hp]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The endpoint factor in `gaussian_doob_bridge_motion_density` differs from
the limiting determinant factor of `coalescing_bridge_interior_limit` by a
constant depending only on the rank and terminal time. -/
theorem coalesced_bridge_endpoint_factor {n : ℕ} {T t : ℝ} (hT : 0 < T)
    (ht : 0 < t) (z : Fin n → ℝ) :
    (∏ j : Fin n, gaussianPDFReal 0 t.toNNReal (z j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / (t * ((j : ℝ)-(i : ℝ)))) =
    ((Matrix.vandermonde z).det * (∏ j : Fin n, gaussianPDFReal (z j) t.toNNReal 0) /
      (t / Real.sqrt T) ^ (∑ k : Fin n, k.val)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / (Real.sqrt T * ((j : ℝ)-(i : ℝ)))) := by
  classical
  have hs : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hT)
  -- Count ordered pairs by their upper index.
  have hcount : (∏ k : Fin n, (t / Real.sqrt T) ^ k.val) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, t / Real.sqrt T := by
    calc
      _ = ∏ j : Fin n, ∏ i ∈ Finset.Iio j, t / Real.sqrt T := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.prod_const, Fin.card_Iio]
      _ = _ := by
        apply Finset.prod_comm'
        intro j i
        simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]
  -- Split each divided gap into the endpoint scale and the common constant.
  have hp : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / (t * ((j : ℝ)-(i : ℝ)))) =
      ((Matrix.vandermonde z).det / (t / Real.sqrt T) ^ (∑ k : Fin n, k.val)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / (Real.sqrt T * ((j : ℝ)-(i : ℝ)))) := by
    rw [Matrix.det_vandermonde, ← Finset.prod_pow_eq_pow_sum, hcount,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    field_simp
  have hsym (j : Fin n) : gaussianPDFReal 0 t.toNNReal (z j) =
      gaussianPDFReal (z j) t.toNNReal 0 := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    ring_nf
  -- Restore the Gaussian factor and use symmetry.
  rw [hp]
  simp_rw [hsym]
  ring

/-- The DOV §2 transformed Doob transition is the killed determinant times
the ratio of the literal limiting endpoint factors, by
`gaussian_doob_bridge_motion_density` and `coalesced_bridge_endpoint_factor`. -/
theorem coalesced_bridge_clock_transition_density {n : ℕ} {T u v : ℝ} (hT : 0 < T)
    (hu : 0 ≤ u) (huv : u < v) (hv : v < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) :
    let A : ℝ → (Fin n → ℝ) → ℝ := fun t z =>
      (∏ j : Fin n, gaussianPDFReal 0 t.toNNReal (z j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j-z i) / (t * ((j : ℝ)-(i : ℝ))))
    ((Matrix.of fun i j : Fin n => gaussianPDFReal (x i / ((T-u) / Real.sqrt T))
      (v / (T-v) - u / (T-u)).toNNReal (y j / ((T-v) / Real.sqrt T))).det /
        ((T-v) / Real.sqrt T) ^ n) *
      ((Matrix.vandermonde (fun i => y i / ((T-v) / Real.sqrt T))).det /
       (Matrix.vandermonde (fun i => x i / ((T-u) / Real.sqrt T))).det) =
    (Matrix.of fun i j : Fin n => gaussianPDFReal (x i) (v-u).toNNReal (y j)).det *
      (A (T-v) y / A (T-u) x) := by
  classical
  intro A
  let C : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (1 : ℝ) / (Real.sqrt T * ((j : ℝ)-(i : ℝ)))
  -- The factor shared by both endpoints is strictly positive.
  have hC : C ≠ 0 := ne_of_gt (PathLaws.coalescing_pair_limit_pos (Real.sqrt_pos.mpr hT))
  -- Substitute the common factor into the accepted transition formula.
  have hxA := coalesced_bridge_endpoint_factor hT (show 0 < T-u by linarith) x
  have hyA := coalesced_bridge_endpoint_factor hT (sub_pos.mpr hv) y
  change A (T-u) x = _ * C at hxA
  change A (T-v) y = _ * C at hyA
  rw [PathLaws.gaussian_doob_bridge_motion_density hT hu huv hv x y hx, hxA, hyA]
  rw [mul_div_mul_right _ _ hC]

/-- Finite endpoint ratios telescope, including an empty transition product,
as required by the density factorization in `gaussian_doob_bridge_motion_density`. -/
theorem coalesced_bridge_endpoint_ratios_telescope (k : ℕ) (w d : ℕ → ℝ)
    (hw : ∀ i ≤ k, w i ≠ 0) :
    w 0 * (∏ i ∈ Finset.range k, (d i * (w (i + 1) / w i))) =
      (∏ i ∈ Finset.range k, d i) * w k := by
  -- Cancel one positive-time endpoint weight at each successive transition.
  induction k with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, mul_one, one_mul]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hprev := ih (fun i hi => hw i (Nat.le_trans hi (Nat.le_succ k)))
    have hk := hw k (Nat.le_succ k)
    calc
      _ = (w 0 * (∏ i ∈ Finset.range k, d i * (w (i + 1) / w i))) *
          (d k * (w (k+1) / w k)) := by ring
      _ = ((∏ i ∈ Finset.range k, d i) * w k) *
          (d k * (w (k+1) / w k)) := by rw [hprev]
      _ = _ := by field_simp

/-- At any nonempty ordered list of interior times, the scaled entrance and
Doob transition densities telescope to the finite-density identity derived from the DOV §2 clock,
using `coalesced_bridge_clock_entrance_density` and
`coalesced_bridge_clock_transition_density`. -/
theorem coalesced_bridge_clock_finite_density {n : ℕ} (k : ℕ) {T : ℝ} (hT : 0 < T)
    (t : ℕ → ℝ) (z : ℕ → Fin n → ℝ)
    (ht : ∀ i ≤ k, 0 < t i ∧ t i < T)
    (hord : ∀ i < k, t i < t (i + 1))
    (hz : ∀ i ≤ k, StrictMono (z i)) :
    let A : ℝ → (Fin n → ℝ) → ℝ := fun s x =>
      (∏ j : Fin n, gaussianPDFReal 0 s.toNNReal (x j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j-x i) / (s * ((j : ℝ)-(i : ℝ))))
    let B : ℝ := (gaussianPDFReal 0 T.toNNReal 0) ^ n *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / (T * ((j : ℝ)-(i : ℝ))))
    let E : ℝ := ((∏ j : Fin n, gaussianPDFReal 0 (t 0 / (T-t 0)).toNNReal
      (z 0 j / ((T-t 0) / Real.sqrt T))) *
      (Matrix.vandermonde (fun i => z 0 i / ((T-t 0) / Real.sqrt T))).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (z 0 j / ((T-t 0) / Real.sqrt T) - z 0 i / ((T-t 0) / Real.sqrt T)) /
          ((t 0 / (T-t 0)) * ((j : ℝ) - (i : ℝ))))) / ((T-t 0) / Real.sqrt T) ^ n
    let Q : ℕ → ℝ := fun l =>
      ((Matrix.of fun i j : Fin n => gaussianPDFReal (z l i / ((T-t l) / Real.sqrt T))
        (t (l+1) / (T-t (l+1)) - t l / (T-t l)).toNNReal
        (z (l+1) j / ((T-t (l+1)) / Real.sqrt T))).det /
          ((T-t (l+1)) / Real.sqrt T) ^ n) *
        ((Matrix.vandermonde (fun i => z (l+1) i / ((T-t (l+1)) / Real.sqrt T))).det /
         (Matrix.vandermonde (fun i => z l i / ((T-t l) / Real.sqrt T))).det)
    E * (∏ l ∈ Finset.range k, Q l) =
      A (t 0) (z 0) *
        (∏ l ∈ Finset.range k,
          (Matrix.of fun i j : Fin n => gaussianPDFReal (z l i)
            (t (l+1)-t l).toNNReal (z (l+1) j)).det) * A (T-t k) (z k) / B := by
  classical
  intro A B E Q
  let w : ℕ → ℝ := fun i => A (T-t i) (z i)
  let d : ℕ → ℝ := fun l => (Matrix.of fun i j : Fin n =>
    gaussianPDFReal (z l i) (t (l+1)-t l).toNNReal (z (l+1) j)).det
  -- Strict chamber gaps and positive Gaussian densities make each endpoint factor nonzero.
  have hw : ∀ i ≤ k, w i ≠ 0 := by
    intro l hl
    have hs : 0 < T-t l := sub_pos.mpr (ht l hl).2
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact ne_of_gt (gaussianPDFReal_pos _ _ _ (ne_of_gt (Real.toNNReal_pos.mpr hs)))
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hd : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hij)
      exact ne_of_gt (div_pos (sub_pos.mpr (hz l hl hij)) (mul_pos hs hd))
  -- Replace the first density and each transition by the accepted factor formulas.
  have he : E = A (t 0) (z 0) * w 0 / B :=
    coalesced_bridge_clock_entrance_density hT (ht 0 (Nat.zero_le k)).1
      (ht 0 (Nat.zero_le k)).2 (z 0)
  have hp : (∏ l ∈ Finset.range k, Q l) =
      ∏ l ∈ Finset.range k, d l * (w (l+1) / w l) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hlk : l < k := Finset.mem_range.mp hl
    exact coalesced_bridge_clock_transition_density hT (ht l (Nat.le_of_lt hlk)).1.le
      (hord l hlk) (ht (l+1) hlk).2 (z l) (z (l+1)) (hz l (Nat.le_of_lt hlk))
  -- Cancel intermediate endpoint factors; the case k = 0 has an empty product.
  rw [he, hp]
  have htel := coalesced_bridge_endpoint_ratios_telescope k w d hw
  change A (t 0) (z 0) * w 0 / B * _ = A (t 0) (z 0) * _ * w k / B
  calc
    _ = (A (t 0) (z 0) / B) * (w 0 *
      ∏ l ∈ Finset.range k, d l * (w (l+1) / w l)) := by ring
    _ = _ := by rw [htel]; ring

end PathLaws.DL
