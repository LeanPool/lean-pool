/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.GridMaximum
public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Directions
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law

/-! The two central grid sites and the slope gaps of the clipped Gaussian direction. -/

@[expose] public section

namespace FPPCurvature

open scoped NNReal BigOperators

/-- The unit vector supported on the edges between the central sites at `±⌊W⌋`. -/
noncomputable def smoothCentralDirection (K : ℕ) (W : ℝ) (j : GridEdge K) : ℝ :=
  (Real.sqrt (2 * (⌊W⌋₊ : ℝ)))⁻¹ * smoothCentralEdges ⌊W⌋₊ j

theorem smooth_grid_floor_bounds {W : ℝ} (hW : 4 ≤ W) :
    3 * W / 4 ≤ (⌊W⌋₊ : ℝ) ∧ (⌊W⌋₊ : ℝ) ≤ W := by
  have hw : 0 ≤ W := by linarith
  exact ⟨by linarith only [Nat.lt_floor_add_one W, hW], Nat.floor_le hw⟩

theorem smooth_centralDirection_unit {K : ℕ} {W : ℝ} (hW : 4 ≤ W) (hK : ⌊W⌋₊ ≤ K) :
    ∑ j : GridEdge K, smoothCentralDirection K W j ^ 2 = 1 := by
  have hL := (smooth_grid_floor_bounds hW).1
  have hQ : 0 < 2 * (⌊W⌋₊ : ℝ) := by linarith
  simp only [smoothCentralDirection, mul_pow, ← Finset.mul_sum, smooth_sum_centralEdges_sq hK,
    inv_pow, Real.sq_sqrt hQ.le, inv_mul_cancel₀ hQ.ne']

theorem smooth_centralDirection_nonneg (K : ℕ) (W : ℝ) (j : GridEdge K) :
    0 ≤ smoothCentralDirection K W j :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (smooth_centralEdges_nonneg _ _)

theorem smooth_gridWalk_centralDirection {K : ℕ} {W : ℝ} (hK : ⌊W⌋₊ ≤ K) (i : ℤ) :
    gridWalk (smoothCentralDirection K W) i =
      (Real.sqrt (2 * (⌊W⌋₊ : ℝ)))⁻¹ * (max (-(⌊W⌋₊ : ℤ)) (min (⌊W⌋₊ : ℤ) i) : ℤ) := by
  change gridWalk ((Real.sqrt (2 * (⌊W⌋₊ : ℝ)))⁻¹ • smoothCentralEdges (K := K) ⌊W⌋₊) i = _
  rw [gridWalk_smul, smooth_gridWalk_centralEdges hK]

theorem smooth_centralSites_mem {W R : ℝ} (hW : 4 ≤ W) (hR : 2 ≤ R) :
    ((⌊W⌋₊ : ℝ) / W) ∈ smoothGridSites W R ∧
      (-(⌊W⌋₊ : ℝ) / W) ∈ smoothGridSites W R := by
  have hW' : 0 < W := by linarith
  have hl := (smooth_grid_floor_bounds hW).2
  have hRW : W ≤ R * W := by nlinarith only [mul_nonneg hW'.le (show 0 ≤ R - 1 by linarith)]
  constructor
  · exact Finset.mem_image.mpr ⟨(⌊W⌋₊ : ℤ), (smooth_mem_gridIndices _ _).mpr (by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact hl.trans hRW), by push_cast; rfl⟩
  · exact Finset.mem_image.mpr ⟨-(⌊W⌋₊ : ℤ), (smooth_mem_gridIndices _ _).mpr (by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact hl.trans hRW), by push_cast; rfl⟩

theorem smooth_centralBounds {K : ℕ} {W σ : ℝ} (hW : 4 ≤ W) (hK : ⌊W⌋₊ ≤ K)
    (hσ : 0 < σ) :
    let L := (⌊W⌋₊ : ℝ)
    let Q := Real.sqrt (2 * L)
    let v := Real.toNNReal (σ ^ 2 / W)
    let β := Real.sqrt v / Q
    0 < Q ∧ Q ^ 2 = 2 * L ∧ 0 < β ∧ σ / 2 ≤ β * W ∧
      Q * Real.sqrt v / (W * (v : ℝ)) ≥ 1 / σ ∧
      (L / Q) ^ 2 * (v : ℝ) ≤ σ ^ 2 ∧
      ∀ i : ℤ, |gridWalk (smoothCentralDirection K W) i| ≤ L / Q := by
  intro L Q v β
  obtain ⟨hLo, hHi⟩ := smooth_grid_floor_bounds hW
  have hW' : 0 < W := by linarith
  have hL : 0 < L := by linarith
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hQsq : Q ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  have hv : (v : ℝ) = σ ^ 2 / W := Real.coe_toNNReal _ (by positivity)
  have hsW := Real.sqrt_pos.mpr hW'
  have hvS : Real.sqrt v = σ / Real.sqrt W := by
    rw [hv, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ.le]
  have hqlo : Real.sqrt W ≤ Q := by
    apply Real.sqrt_le_sqrt
    linarith
  have hqhi : Q ≤ 2 * Real.sqrt W := by
    rw [show 2 * Real.sqrt W = Real.sqrt (4 * W) by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    linarith
  have hβ : 0 < β := by dsimp only [β]; rw [hvS]; positivity
  have hS : Real.sqrt W * Real.sqrt W = W := by rw [← pow_two, Real.sq_sqrt hW'.le]
  refine ⟨hQ, hQsq, hβ, ?_, ?_, ?_, ?_⟩
  · dsimp only [β]
    rw [hvS, div_div, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hqhi (show 0 ≤ σ / 2 * Real.sqrt W by positivity)
    calc
      _ ≤ (σ / 2 * Real.sqrt W) * (2 * Real.sqrt W) := by rw [← mul_assoc]; exact hh
      _ = _ := by linear_combination σ * hS
  · rw [hvS, hv, show W * (σ ^ 2 / W) = σ ^ 2 by field_simp]
    apply (le_div_iff₀ (sq_pos_of_pos hσ)).mpr
    have hh := mul_le_mul_of_nonneg_right hqlo (show 0 ≤ σ / Real.sqrt W by positivity)
    have h₁ : Real.sqrt W * (σ / Real.sqrt W) = σ := by field_simp
    calc
      _ = σ := by field_simp
      _ ≤ _ := (le_of_eq h₁.symm).trans hh
  · rw [div_pow, hv, hQsq, div_mul_div_comm]
    apply (div_le_iff₀ (by positivity)).mpr
    have hp := mul_le_mul_of_nonneg_left (show L ≤ 2 * W by linarith)
      (show 0 ≤ L * σ ^ 2 by positivity)
    nlinarith only [hp]
  · intro i
    rw [smooth_gridWalk_centralDirection hK, abs_mul, abs_of_nonneg (inv_nonneg.mpr hQ.le)]
    have hi : |max (-(⌊W⌋₊ : ℤ)) (min (⌊W⌋₊ : ℤ) i)| ≤ (⌊W⌋₊ : ℤ) := by
      apply abs_le.mpr
      have hh : (0 : ℤ) ≤ ⌊W⌋₊ := Int.natCast_nonneg _
      omega
    have hi' : |((max (-(⌊W⌋₊ : ℤ)) (min (⌊W⌋₊ : ℤ) i) : ℤ) : ℝ)| ≤ L := by
      change _ ≤ (⌊W⌋₊ : ℝ)
      exact_mod_cast hi
    exact (mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr hQ.le)).trans_eq (by ring)

theorem smooth_central_gaps {K : ℕ} {W σ R : ℝ} (hW : 4 ≤ W) (hK : ⌊W⌋₊ ≤ K)
    (hσ : 0 < σ) (hR : 2 ≤ R) :
    let L := (⌊W⌋₊ : ℝ)
    let v := Real.toNNReal (σ ^ 2 / W)
    let a (y : ℝ) := Real.sqrt v * gridWalk (smoothCentralDirection K W) (round (y * W))
    ∀ y ∈ smoothGridSites W R,
      (y ≤ 1 / 2 → σ / 8 ≤ a (L / W) - a y) ∧
      (-1 / 2 ≤ y → σ / 8 ≤ a y - a (-L / W)) := by
  intro L v a
  let Q := Real.sqrt (2 * L)
  let β := Real.sqrt v / Q
  have hW' : 0 < W := by linarith
  obtain ⟨hLo, _⟩ := smooth_grid_floor_bounds hW
  have hL : 0 ≤ L := by positivity
  obtain ⟨_, _, hβ, hbW, _, _, _⟩ := smooth_centralBounds hW hK hσ
  change 0 < β at hβ
  change σ / 2 ≤ β * W at hbW
  let clip (r : ℝ) := max (-L) (min L r)
  have he (y : ℝ) (hy : y ∈ smoothGridSites W R) : a y = β * clip (y * W) := by
    have hei : (round (y * W) : ℤ) = y * W :=
      (div_eq_iff hW'.ne').mp (smooth_gridSite_index hW' hy).2
    dsimp only [a]
    rw [smooth_gridWalk_centralDirection hK]
    push_cast
    rw [hei]
    dsimp only [β, Q, clip, L]
    ring
  have hs := smooth_centralSites_mem hW hR
  have hp : a (L / W) = β * L := by
    rw [he _ hs.1, div_mul_cancel₀ _ hW'.ne']
    change β * clip L = β * L
    simp only [clip, min_self, max_eq_right (neg_le_self hL)]
  have hn : a (-L / W) = β * -L := by
    rw [he _ hs.2, div_mul_cancel₀ _ hW'.ne']
    change β * clip (-L) = β * -L
    simp only [clip, min_eq_right (neg_le_self hL), max_self]
  have hmargin : σ / 8 ≤ β * (L - W / 2) := by
    have hmul := mul_le_mul_of_nonneg_left (show W / 4 ≤ L - W / 2 by linarith) hβ.le
    linarith only [hmul, hbW]
  intro y hy
  rw [hp, hn, he y hy]
  constructor
  · intro h
    have hclip : clip (y * W) ≤ W / 2 := max_le (by linarith)
      ((min_le_right _ _).trans ((mul_le_mul_of_nonneg_right h hW'.le).trans_eq (by ring)))
    have hh := mul_le_mul_of_nonneg_left hclip hβ.le
    linarith only [hh, hmargin]
  · intro h
    have hclip : -W / 2 ≤ clip (y * W) := le_max_of_le_right (le_min (by linarith) (by
      have hh := mul_le_mul_of_nonneg_right h hW'.le
      linarith only [hh]))
    have hh := mul_le_mul_of_nonneg_left hclip hβ.le
    linarith only [hh, hmargin]

end FPPCurvature
