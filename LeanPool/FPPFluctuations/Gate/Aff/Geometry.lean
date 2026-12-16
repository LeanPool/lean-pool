/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Coords

/-! # Distance estimates at the front and back of the gate circle -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private theorem gate_distance_le_add {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : d ^ 2 ≤ a ^ 2 + a * b) : d ≤ a + b := by
  apply (pow_le_pow_iff_left₀ hd (add_nonneg ha hb) two_ne_zero).mp
  nlinarith only [hs, mul_nonneg ha hb, sq_nonneg b]

theorem gate_dist_axis_center (p : Pt 1) (θ E : ℝ) :
    dist (gatePt p θ E 0) p = |E| := by
  apply (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).mp
  simp [dist_sq_eq_xi_eta p θ, sq_abs]

/-- The angular mesh gives a bounded displacement on the circle. -/
theorem gate_axis_dist_le_one {p q : Pt 1} {θ Λ ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ)
    (hΛℓ : Λ ≤ ℓ)
    (hq : dist (dirVec θ) ((Λ * ℓ)⁻¹ • (q - p)) ≤ (ℓ ^ 2)⁻¹) :
    dist (gatePt p θ (Λ * ℓ) 0) q ≤ 1 := by
  have hE : 0 < Λ * ℓ := mul_pos hΛ hℓ
  have hq' : p + (Λ * ℓ) • ((Λ * ℓ)⁻¹ • (q - p)) = q := by
    rw [smul_smul, mul_inv_cancel₀ hE.ne', one_smul, add_sub_cancel]
  have hdist : dist (gatePt p θ (Λ * ℓ) 0) q =
      Λ * ℓ * dist (dirVec θ) ((Λ * ℓ)⁻¹ • (q - p)) := by
    conv_lhs => rw [gatePt_axis, ← hq']
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hE, ← dist_eq_norm]
  rw [hdist]
  refine (mul_le_mul_of_nonneg_left hq hE.le).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hℓ), one_mul, pow_two]
  exact mul_le_mul_of_nonneg_right hΛℓ hℓ.le

/-- From the forward point on the gate axis, transverse displacement has quadratic cost. -/
theorem gate_dist_front_le (p : Pt 1) (θ : ℝ) {E : ℝ} (hE : 0 < E)
    {x : Pt 1} (hx : dist x p ≤ E / 3) :
    dist x (gatePt p θ E 0) ≤ E - xi p θ x + 2 * (eta p θ x ^ 2 / E) := by
  have hx' := (abs_le.mp ((gate_abs_xi_le_dist p θ x).trans hx)).2
  have ht : 0 ≤ eta p θ x ^ 2 / E := div_nonneg (sq_nonneg _) hE.le
  have htid : eta p θ x ^ 2 / E * E = eta p θ x ^ 2 := div_mul_cancel₀ _ hE.ne'
  apply gate_distance_le_add dist_nonneg (by linarith) (by linarith)
  rw [dist_sq_eq_xi_eta p θ, xi_gatePt, eta_gatePt, sub_zero]
  have hh := mul_nonneg (show 0 ≤ E - 2 * xi p θ x by linarith) ht
  nlinarith only [hh, htid]

/-- A nearly diametrical chord bounds the longitudinal defect of its rear endpoint. -/
theorem gate_back_defect_le (p : Pt 1) (θ : ℝ) {E L : ℝ} (hE : 0 < E)
    {y : Pt 1} (hy : dist y p = E) (hgap : 2 * E - dist y (gatePt p θ E 0) ≤ L) :
    E + xi p θ y ≤ 2 * L := by
  let d := dist y (gatePt p θ E 0)
  have hd : d ≤ 2 * E := by
    calc
      d ≤ dist y p + dist p (gatePt p θ E 0) := dist_triangle _ _ _
      _ = 2 * E := by rw [hy, dist_comm p, gate_dist_axis_center, abs_of_pos hE]; ring
  have hf := mul_le_mul hgap (show 2 * E + d ≤ 4 * E by linarith)
    (show 0 ≤ 2 * E + d from add_nonneg (by positivity) dist_nonneg)
    (show 0 ≤ L by linarith)
  have hy2 := dist_sq_eq_xi_eta p θ y p
  rw [hy, xi_self, eta_self, sub_zero, sub_zero] at hy2
  have hd2 : d ^ 2 = (xi p θ y - E) ^ 2 + eta p θ y ^ 2 := by
    simp [d, dist_sq_eq_xi_eta p θ]
  apply (le_of_mul_le_mul_left ?_ (show 0 < 2 * E by positivity))
  nlinarith only [hf, hd2, hy2]

/-- The rear endpoint estimate in the same coordinates as the forward axis point. -/
theorem gate_dist_back_le (p : Pt 1) (θ : ℝ) {E : ℝ} (hE : 0 < E)
    {x y : Pt 1} (hx : dist x p ≤ E / 3) (hy : dist y p = E) :
    dist x y ≤ E + xi p θ x + 7 * (E + xi p θ y) + 3 * (eta p θ x ^ 2 / E) := by
  let a := E + xi p θ x
  let z := E + xi p θ y
  let T := eta p θ x ^ 2 / E
  have ha : 2 * E / 3 ≤ a := by
    have := (abs_le.mp ((gate_abs_xi_le_dist p θ x).trans hx)).1
    dsimp [a]
    linarith
  obtain ⟨hylo, hyhi⟩ := abs_le.mp ((gate_abs_xi_le_dist p θ y).trans_eq hy)
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hE.le
  have hT' : T * E = eta p θ x ^ 2 := div_mul_cancel₀ _ hE.ne'
  have hy2 := dist_sq_eq_xi_eta p θ y p
  rw [hy, xi_self, eta_self, sub_zero, sub_zero] at hy2
  have hη : eta p θ y ^ 2 ≤ 2 * E * z := by
    dsimp [z]
    nlinarith only [hy2, sq_nonneg (E + xi p θ y)]
  have hξ : (xi p θ x - xi p θ y) ^ 2 ≤ (a + z) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ a + z by linarith)]
    have heq : xi p θ x - xi p θ y = a - z := by dsimp [a, z]; ring
    rw [heq]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc : dist x y ≤ (a + z) + (6 * z + 3 * T) := by
    apply gate_distance_le_add dist_nonneg (by linarith) (by linarith)
    rw [dist_sq_eq_xi_eta p θ]
    have hm := mul_le_mul_of_nonneg_right (show 2 * E / 3 ≤ a + z by linarith)
      (show 0 ≤ 6 * z + 3 * T by linarith)
    nlinarith only [hξ, hη, hm, hT', sq_nonneg (eta p θ x + eta p θ y)]
  calc
    _ ≤ _ := hc
    _ = _ := by dsimp [a, z, T]; ring

end FPPFluctuations.Gate
