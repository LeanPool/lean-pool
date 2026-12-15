/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeBoundary
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! A ball and a point at distance greater than the dimension enclose a
strictly larger ellipsoid. The argument uses support functions and applies to
arbitrary closed convex bodies. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace

/-- The unit vector in the last coordinate. -/
noncomputable def lastUnit (k : ℕ) : Space (k + 1) :=
  EuclideanSpace.single (Fin.last k) 1

@[simp] theorem norm_lastUnit (k : ℕ) : ‖lastUnit k‖ = 1 := by
  simp [lastUnit]

@[simp] theorem inner_lastUnit {k : ℕ} (v : Space (k + 1)) :
    ⟪v, lastUnit k⟫_ℝ = v (Fin.last k) := by
  simp [lastUnit, EuclideanSpace.inner_single_right]

private theorem spike_parameters (k : ℕ) {t : ℝ} (ht : (k : ℝ) + 1 < t) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (t - 1) * x / 2 < 1 ∧
    1 < (Real.sqrt (1 - x)) ^ k * (1 + (t - 1) * x / 2) := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  have ht1 : 0 < t - 1 := by linarith
  have htpos : 0 < t := by linarith
  let H := (t - 1) * (k : ℝ) + 1
  have hH : 0 < H := by dsimp [H]; positivity
  have hmin : 0 < min (1 / (t + 1)) ((t - ((k : ℝ) + 1)) / H) := by
    apply lt_min
    · positivity
    · exact div_pos (sub_pos.mpr ht) hH
  obtain ⟨x, hx, hx'⟩ := exists_between hmin
  have ht' : 0 < t + 1 := by linarith
  have hx1 := (lt_div_iff₀ ht').mp (hx'.trans_le (min_le_left _ _))
  have hx2 := (lt_div_iff₀ hH).mp (hx'.trans_le (min_le_right _ _))
  have htx : 0 < t * x := mul_pos (by linarith) hx
  have hxlt : x < 1 := by nlinarith only [hx1, htx]
  have hcx : (t - 1) * x / 2 < 1 := by nlinarith only [hx1, hx.le]
  refine ⟨x, hx, hxlt, hcx,?_⟩
  have hb := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) k
  have hB : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by simpa only [mul_neg, ← sub_eq_add_neg] using hb
  have hkx : 0 ≤ 1 - (k : ℝ) * x := by
    nlinarith only [hx1, mul_nonneg (show 0 ≤ t + 1 - (k : ℝ) by linarith) hx.le]
  have hA : 1 + (t - 1) * x ≤ (1 + (t - 1) * x / 2) ^ 2 := by
    nlinarith only [sq_nonneg ((t - 1) * x / 2)]
  have hprod := mul_le_mul hA hB hkx (sq_nonneg _)
  have hgap : 0 < x * (t - ((k : ℝ) + 1) - (t - 1) * (k : ℝ) * x) := by
    apply mul_pos hx
    dsimp only [H] at hx2
    nlinarith only [hx2, hx.le]
  have hs : (Real.sqrt (1 - x)) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have heq : ((Real.sqrt (1 - x)) ^ k * (1 + (t - 1) * x / 2)) ^ 2 =
      (1 + (t - 1) * x / 2) ^ 2 * (1 - x) ^ k := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, hs, mul_comm]
  have hpos : 0 ≤ (Real.sqrt (1 - x)) ^ k * (1 + (t - 1) * x / 2) := by positivity
  apply (sq_lt_sq₀ (zero_le_one' ℝ) hpos).mp
  nlinarith only [hprod, hgap, heq]

private theorem spike_support {t x z v : ℝ} (ht : 1 < t) (hx : 0 < x) (hx' : x < 1)
    (hc : (t - 1) * x / 2 < 1) (hz : |z| ≤ 1)
    (hv : v ^ 2 = (1 - x) + ((1 + (t - 1) * x / 2) ^ 2 - (1 - x)) * z ^ 2) :
    (t - 1) * x / 2 * z + v ≤ max 1 (t * z) := by
  let c := (t - 1) * x / 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hv' : v ^ 2 = (1 - x) + ((1 + c) ^ 2 - (1 - x)) * z ^ 2 := hv
  rcases le_total (t * z) 1 with h | h
  · rw [max_eq_left h]
    have hsq : (1 - c * z) ^ 2 - v ^ 2 = x * (1 + z) * (1 - t * z) := by rw [hv']; dsimp [c]; ring
    have hnon := mul_nonneg (mul_nonneg hx.le (by linarith [(abs_le.mp hz).1] : 0 ≤ 1 + z))
      (sub_nonneg.mpr h)
    have hc' : c * z ≤ c := by simpa using mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hc0
    change c * z + v ≤ 1
    have hs : 0 ≤ 1 - c * z := by linarith [show c < 1 from hc]
    have hle := (sq_le_sq₀ (abs_nonneg v) hs).mp (by rw [sq_abs]; linarith only [hsq, hnon])
    linarith only [(le_abs_self v).trans hle]
  · rw [max_eq_right h]
    have hsq : (t * z - c * z) ^ 2 - v ^ 2 = (1 - x) * ((t * z) ^ 2 - 1) := by
      rw [hv']
      dsimp [c]
      ring
    have hz' : 0 ≤ z := by
      by_contra! he
      nlinarith only [mul_neg_of_pos_of_neg (by linarith : 0 < t) he, h]
    have hnon := mul_nonneg (sub_nonneg.mpr hx'.le)
      (show 0 ≤ (t * z) ^ 2 - 1 by nlinarith only [h, sq_nonneg (t * z - 1)])
    have htcz := mul_nonneg (show 0 ≤ t - c by linarith [show c < 1 from hc]) hz'
    change c * z + v ≤ t * z
    have hs : 0 ≤ t * z - c * z := by linarith only [htcz]
    have hle := (sq_le_sq₀ (abs_nonneg v) hs).mp (by rw [sq_abs]; linarith only [hsq, hnon])
    linarith only [(le_abs_self v).trans hle]

private theorem diagonal_inner {k : ℕ} (w : Fin k → ℝ) (v u : Space k) :
    ⟪v, diagonalMap w u⟫_ℝ = ⟪diagonalMap w v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, Real.inner_apply, diagonalMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The ellipsoid is wider in the direction of the distant point and is
translated toward it. Its determinant strictly exceeds one. -/
theorem ellipsoid_of_long_spike {k : ℕ} {C : Set (Space (k + 1))}
    (hconv : Convex ℝ C) (hclosed : IsClosed C) (hball : closedBall 0 1 ⊆ C)
    {t : ℝ} (ht : (k : ℝ) + 1 < t) (hspike : t • lastUnit k ∈ C) :
    ∃ (D : Space (k + 1) ≃ₗ[ℝ] Space (k + 1)) (p : Space (k + 1)),
      1 < |D.toLinearMap.det| ∧ (fun u => p + D u) '' closedBall 0 1 ⊆ C := by
  obtain ⟨x, hx, hx', hc, hdet⟩ := spike_parameters k ht
  let b := Real.sqrt (1 - x)
  let c := (t - 1) * x / 2
  let w : Fin (k + 1) → ℝ := Fin.snoc (fun _ => b) (1 + c)
  have ht1 : 1 < t := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have hb2 : b ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hw (i) : 0 < w i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [w, Fin.snoc_last] using (by linarith : 0 < 1 + c)
    · simpa [w, b] using Real.sqrt_pos.2 (sub_pos.mpr hx')
  let D := baseEquiv w hw
  refine ⟨D, c • lastUnit k,?_,?_⟩
  · change 1 < |(baseEquiv w hw).toLinearMap.det|
    rw [det_baseEquiv, abs_of_pos (Finset.prod_pos fun i _ => hw i), Fin.prod_univ_castSucc]
    simpa [w, b, c] using hdet
  rintro _ ⟨u, hu, rfl⟩
  have hu' : ‖u‖ ≤ 1 := by simpa using hu
  by_contra hy
  obtain ⟨f, l, hf, hl⟩ := geometric_hahn_banach_closed_point hconv hclosed hy
  let q := (InnerProductSpace.toDual ℝ (Space (k + 1))).symm f
  have hq (y : Space (k + 1)) : ⟪q, y⟫_ℝ = f y := InnerProductSpace.toDual_symm_apply
  have hq0 : q ≠ 0 := by
    intro eq
    have h0 (y : Space (k + 1)) : f y = 0 := by rw [← hq, eq, inner_zero_left]
    have hlow := hf _ hspike
    rw [h0] at hlow hl
    linarith
  have hn := norm_pos_iff.mpr hq0
  let v := ‖q‖⁻¹ • q
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn.ne']
  have hf' (y : Space (k + 1)) : f y = ‖q‖ * ⟪v, y⟫_ℝ := by
    rw [← hq]
    simp [v, real_inner_smul_left, hn.ne']
  let z := v (Fin.last k)
  have hz : |z| ≤ 1 := by simpa [z, hv] using abs_real_inner_le_norm v (lastUnit k)
  have hv2 : ‖D v‖ ^ 2 = (1 - x) + ((1 + c) ^ 2 - (1 - x)) * z ^ 2 := by
    have hsum := EuclideanSpace.real_norm_sq_eq v
    rw [hv, Fin.sum_univ_castSucc] at hsum
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    change (∑ i : Fin k, (w i.castSucc * v i.castSucc) ^ 2) +
      (w (Fin.last k) * z) ^ 2 = _
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, mul_pow, ← Finset.mul_sum, hb2]
    dsimp only [z] at *
    linear_combination -(1 - x) * hsum
  have hbound := spike_support ht1 hx hx' hc hz hv2
  have hinner : ⟪v, D u⟫_ℝ ≤ ‖D v‖ := by
    change ⟪v, diagonalMap w u⟫_ℝ ≤ _
    rw [diagonal_inner]
    change ⟪D v, u⟫_ℝ ≤ ‖D v‖
    calc
      _ ≤ ‖D v‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖D v‖ := mul_le_of_le_one_right (norm_nonneg _) hu'
  have hsup : ⟪v, c • lastUnit k + D u⟫_ℝ ≤ max 1 (t * z) := by
    rw [inner_add_right, real_inner_smul_right, inner_lastUnit]
    change c * z + ⟪v, D u⟫_ℝ ≤ _
    calc
      _ ≤ c * z + ‖D v‖ := add_le_add_right hinner _
      _ ≤ _ := hbound
  have hcmp : f (c • lastUnit k + D u) ≤ max (f v) (f (t • lastUnit k)) := by
    simp only [hf', real_inner_self_eq_norm_sq, hv, one_pow, real_inner_smul_right, inner_lastUnit]
    simpa [mul_max_of_nonneg _ _ hn.le, z] using mul_le_mul_of_nonneg_left hsup hn.le
  have hvC : v ∈ C := hball (by simp [hv])
  exact (not_lt_of_ge hcmp) (lt_trans (max_lt (hf _ hvC) (hf _ hspike)) hl)

end OpaqueSets
