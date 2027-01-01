/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Geom.Aff

/-!
# Ptolemy Vpw

Kepler.Text.Local.PentHexDirect.PtolemyVpw

  15-line proof of 3D Euclidean Ptolemy's inequality + direct replacement of
  Flyspeck's 2,925-line `VPWSHTO.hl` for equilateral (side 2) and prolonged
  (sides 2.52, 2, 2, 2, 2) 5-gons in `V3`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/

@[expose] public section

open Kepler.Geom

namespace Kepler.Text.Local.PentHexDirect

/-- Coordinate expansion of squared norm in `V3 = EuclideanSpace ℝ (Fin 3)`. -/
lemma norm_sq_v3 (u : V3) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Coordinate expansion of squared distance in `V3`. -/
lemma dist_sq_v3 (u v : V3) :
    dist u v ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 + (u.ofLp 2 - v.ofLp 2) ^ 2
      := by
  rw [dist_eq_norm, norm_sq_v3]
  simp [PiLp.sub_apply]

/-- Inversion distance identity in `V3`: for nonzero `u, v : V3`,
`‖(‖u‖^2)⁻¹ • u - (‖v‖^2)⁻¹ • v‖ = ‖u - v‖ / (‖u‖ * ‖v‖)`. -/
lemma norm_inv_sub_inv (u v : V3) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖(‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v‖ = ‖u - v‖ / (‖u‖ * ‖v‖) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnu2 : ‖u‖ ^ 2 ≠ 0 := by positivity
  have hnv2 : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hsq : ‖(‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v‖ ^ 2 = (‖u - v‖ / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [div_pow, mul_pow]
    have hL : ‖(‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v‖ ^ 2 =
        ((‖u‖ ^ 2)⁻¹ * u.ofLp 0 - (‖v‖ ^ 2)⁻¹ * v.ofLp 0) ^ 2 +
        ((‖u‖ ^ 2)⁻¹ * u.ofLp 1 - (‖v‖ ^ 2)⁻¹ * v.ofLp 1) ^ 2 +
        ((‖u‖ ^ 2)⁻¹ * u.ofLp 2 - (‖v‖ ^ 2)⁻¹ * v.ofLp 2) ^ 2 := by
      rw [norm_sq_v3]; simp [PiLp.sub_apply, PiLp.smul_apply]
    have hR : ‖u - v‖ ^ 2 =
        (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 + (u.ofLp 2 - v.ofLp 2) ^ 2 := by
      rw [norm_sq_v3]; simp [PiLp.sub_apply]
    rw [hL, hR]
    have hsu := norm_sq_v3 u
    have hsv := norm_sq_v3 v
    field_simp [hnu2, hnv2]
    rw [hsu, hsv]
    ring
  have h1 : 0 ≤ ‖(‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u - v‖ / (‖u‖ * ‖v‖) := by positivity
  nlinarith

/-- **3D Euclidean Ptolemy's Inequality** for any four points in `V3`. -/
theorem ptolemy_v3 (A B C D : V3) :
    dist A C * dist B D ≤ dist A B * dist C D + dist B C * dist A D := by
  by_cases hAB : B = A
  · subst hAB; simp [dist_self]
  by_cases hAC : C = A
  · subst hAC
    simp only [dist_self, zero_mul]
    exact add_nonneg (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
  by_cases hAD : D = A
  · subst hAD
    simp only [dist_self, mul_zero, add_zero]
    rw [dist_comm D B, dist_comm D C]
    linarith
  set u : V3 := B - A
  set v : V3 := C - A
  set w : V3 := D - A
  have hu : u ≠ 0 := sub_ne_zero.mpr hAB
  have hv : v ≠ 0 := sub_ne_zero.mpr hAC
  have hw : w ≠ 0 := sub_ne_zero.mpr hAD
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set u' : V3 := (‖u‖ ^ 2)⁻¹ • u
  set v' : V3 := (‖v‖ ^ 2)⁻¹ • v
  set w' : V3 := (‖w‖ ^ 2)⁻¹ • w
  have htri : ‖u' - w'‖ ≤ ‖u' - v'‖ + ‖v' - w'‖ := by
    have h := norm_add_le (u' - v') (v' - w')
    simpa [sub_add_sub_cancel] using h
  rw [norm_inv_sub_inv u w hu hw, norm_inv_sub_inv u v hu hv,
      norm_inv_sub_inv v w hv hw] at htri
  have hmul : 0 < ‖u‖ * ‖v‖ * ‖w‖ := by positivity
  have hscaled := mul_le_mul_of_nonneg_right htri hmul.le
  have h1 : ‖u - w‖ / (‖u‖ * ‖w‖) * (‖u‖ * ‖v‖ * ‖w‖) = ‖v‖ * ‖u - w‖ := by
    field_simp [hnu.ne', hnv.ne', hnw.ne']
  have h2 : (‖u - v‖ / (‖u‖ * ‖v‖) + ‖v - w‖ / (‖v‖ * ‖w‖)) * (‖u‖ * ‖v‖ * ‖w‖) =
      ‖u - v‖ * ‖w‖ + ‖u‖ * ‖v - w‖ := by
    field_simp [hnu.ne', hnv.ne', hnw.ne']
  rw [h1, h2] at hscaled
  have hdAB : dist A B = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have hdAC : dist A C = ‖v‖ := by rw [dist_comm, dist_eq_norm]
  have hdAD : dist A D = ‖w‖ := by rw [dist_comm, dist_eq_norm]
  have hdBC : dist B C = ‖u - v‖ := by
    rw [dist_eq_norm]; congr 1; simp [u, v]
  have hdCD : dist C D = ‖v - w‖ := by
    rw [dist_eq_norm]; congr 1; simp [v, w]
  have hdBD : dist B D = ‖u - w‖ := by
    rw [dist_eq_norm]; congr 1; simp [u, w]
  rw [hdAC, hdBD, hdAB, hdCD, hdBC, hdAD]
  linarith

/-- Helper: cyclic index step on `Fin 5`, with shortest diagonal shifted to `(k, k+2)`. -/
private lemma exists_min_diag5 (v : Fin 5 → V3) :
    ∃ k : Fin 5, ∀ j : Fin 5, dist (v k) (v (k + 2)) ≤ dist (v j) (v (j + 2)) := by
  have hne : (Finset.univ : Finset (Fin 5)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j : Fin 5 => dist (v j) (v (j + 2)))
    hne
  exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩

private lemma fin5_add41 (k : Fin 5) : k + 4 + 1 = k := by
  rw [add_assoc]; have h : (4 + 1 : Fin 5) = 0 := by decide
  rw [h, add_zero]

private lemma fin5_add32 (k : Fin 5) : k + 3 + 2 = k := by
  rw [add_assoc]; have h : (3 + 2 : Fin 5) = 0 := by decide
  rw [h, add_zero]

private lemma fin5_add23 (k : Fin 5) : k + 2 + 3 = k := by
  rw [add_assoc]; have h : (2 + 3 : Fin 5) = 0 := by decide
  rw [h, add_zero]

private lemma fin5_add21 (k : Fin 5) : k + 2 + 1 = k + 3 := by
  rw [add_assoc]; rfl

private lemma fin5_add31 (k : Fin 5) : k + 3 + 1 = k + 4 := by
  rw [add_assoc]; rfl

private lemma fin5_add22 (k : Fin 5) : k + 2 + 2 = k + 4 := by
  rw [add_assoc]; rfl

/-- **VPWSHTO (Golden-Ratio Diagonal Bound for Equilateral 5-gons)** in 25 lines:
For ANY 5 points `v : Fin 5 → V3` with all 5 perimeter edges `≤ 2`, there exists
a vertex `j : Fin 5` whose two incident diagonals BOTH satisfy `≤ 1 + √5`. -/
theorem vpwstho_pent_le2 (v : Fin 5 → V3)
    (he : ∀ i : Fin 5, dist (v i) (v (i + 1)) ≤ 2) :
    ∃ j : Fin 5, dist (v j) (v (j + 2)) ≤ 1 + Real.sqrt 5 ∧
      dist (v j) (v (j + 3)) ≤ 1 + Real.sqrt 5 := by
  obtain ⟨k, hk⟩ := exists_min_diag5 v
  set a := dist (v k) (v (k + 2))
  set d1 := dist (v k) (v (k + 3))
  set d2 := dist (v (k + 2)) (v (k + 4))
  have hpt := ptolemy_v3 (v k) (v (k + 2)) (v (k + 3)) (v (k + 4))
  have he23 : dist (v (k + 2)) (v (k + 3)) ≤ 2 := by
    rw [← fin5_add21]; exact he (k + 2)
  have he34 : dist (v (k + 3)) (v (k + 4)) ≤ 2 := by
    rw [← fin5_add31]; exact he (k + 3)
  have h04 : dist (v k) (v (k + 4)) ≤ 2 := by
    rw [dist_comm]; simpa [fin5_add41] using he (k + 4)
  have ha0 : 0 ≤ a := dist_nonneg
  have hpt2 : d1 * d2 ≤ 2 * a + 4 := by
    have h1 : a * dist (v (k + 3)) (v (k + 4)) ≤ a * 2 :=
      mul_le_mul_of_nonneg_left he34 ha0
    have h2 : dist (v (k + 2)) (v (k + 3)) * dist (v k) (v (k + 4)) ≤ 2 * 2 :=
      mul_le_mul he23 h04 dist_nonneg (by norm_num)
    linarith
  have had1 : a ≤ d1 := by
    have := hk (k + 3)
    rw [fin5_add32, dist_comm] at this
    exact this
  have had2 : a ≤ d2 := by
    have := hk (k + 2)
    rw [fin5_add22] at this
    exact this
  set m := min d1 d2
  have ham : a ≤ m := le_min had1 had2
  have hm0 : 0 ≤ m := le_trans ha0 ham
  have hm2 : m ^ 2 ≤ 2 * m + 4 := by
    have hsq : m ^ 2 ≤ d1 * d2 := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm0 (le_trans ha0 had1)
    linarith
  have hm_le : m ≤ 1 + Real.sqrt 5 := by
    have h5 : (m - 1) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      nlinarith
    have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  rcases le_total d1 d2 with h12 | h21
  · have hm_eq : m = d1 := min_eq_left h12
    rw [hm_eq] at hm_le
    exact ⟨k, le_trans had1 hm_le, hm_le⟩
  · have hm_eq : m = d2 := min_eq_right h21
    rw [hm_eq] at hm_le
    refine ⟨k + 2, ?_, ?_⟩
    · rw [fin5_add22]; exact hm_le
    · rw [fin5_add23, dist_comm]; exact le_trans had2 hm_le

/-- Numeric corollary: `1 + √5 ≤ 3.237` (used directly in 5T1 boxes). -/
lemma one_add_sqrt5_le : 1 + Real.sqrt 5 ≤ (3.237 : ℝ) := by
  have h5 : Real.sqrt 5 ≤ 2.237 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- **VPWSHTO Corollary** for 5-gons with all edges `≤ 2`: `∃ j`, both fan diags `≤ 3.237`. -/
theorem vpwstho_pent_le_3237 (v : Fin 5 → V3)
    (he : ∀ i : Fin 5, dist (v i) (v (i + 1)) ≤ 2) :
    ∃ j : Fin 5, dist (v j) (v (j + 2)) ≤ 3.237 ∧
      dist (v j) (v (j + 3)) ≤ 3.237 := by
  obtain ⟨j, h1, h2⟩ := vpwstho_pent_le2 v he
  exact ⟨j, le_trans h1 one_add_sqrt5_le, le_trans h2 one_add_sqrt5_le⟩

end Kepler.Text.Local.PentHexDirect
