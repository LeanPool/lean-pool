/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! A fixed mesh for near pairs and the error allowed by its extension bound. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem upper_local_mesh_cover {e : ℝ} (he : 0 < e) (x : ℝ) :
    ∃ i : ℤ, |x - e * i| ≤ e := by
  let i := ⌊x / e⌋
  have hlo := (le_div_iff₀ he).1 (Int.floor_le (x / e))
  have hhi := (div_lt_iff₀ he).1 (Int.lt_floor_add_one (x / e))
  refine ⟨i, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlo, he, mul_comm (i : ℝ) e]
  · linarith only [hhi, show ((i : ℝ) + 1) * e = e * i + e by ring]

theorem upper_local_mesh_index {e x : ℝ} {i : ℤ} (he : 0 < e) (hi : |x - e * i| ≤ e) :
    e * |(i : ℝ)| ≤ |x| + e := by
  have h := abs_sub x (x - e * i)
  rw [sub_sub_cancel, abs_mul, abs_of_pos he] at h
  linarith only [h, hi]

theorem upper_local_mesh_delta {a b x y e : ℝ} (ha : |x - a| ≤ e) (hb : |y - b| ≤ e) :
    |(y - x) - (b - a)| ≤ 2 * e := by
  rw [show (y - x) - (b - a) = (y - b) - (x - a) by ring]
  exact (abs_sub _ _).trans (by linarith only [ha, hb])

theorem upper_local_mesh_geometry {H Cw T n w t a e : ℝ}
    (_hH : 0 < H) (hCw : 0 < Cw) (hT : 1 ≤ T) (hn : 0 < n) (hw : 0 < w)
    (ht : |t| ≤ 1) (ha : a = T + Cw + 2) (he : 0 < e) (he' : e ≤ 1) (hwn : w ≤ Cw * n)
    {σ : ℤ} (hσ : |(σ : ℝ)| ≤ 1) (hlam : 1 ≤ 1 + σ * t) (hlam' : 1 + σ * t ≤ 2)
    {q₁ q₂ : Vertex 1}
    (h₁ : -H ≤ upperAdaptedR σ n t q₁)
    (h₁₂ : upperAdaptedR σ n t q₁ ≤ upperAdaptedR σ n t q₂)
    (h₂ : upperAdaptedR σ n t q₂ ≤ H)
    (hnear : (w / (1 + σ * t)) * |upperAdaptedY σ n t w q₂ - upperAdaptedY σ n t w q₁| ≤ T * n)
    {r₁ y₁ r₂ y₂ : ℝ}
    (hr₁ : |scCoordR n q₁ - r₁| ≤ e) (hy₁ : |upperAdaptedY σ n t w q₁ - y₁| ≤ e)
    (hr₂ : |scCoordR n q₂ - r₂| ≤ e) (hy₂ : |upperAdaptedY σ n t w q₂ - y₂| ≤ e) :
    let r := r₂ - r₁ + 2 * a
    a ≤ r ∧ r ≤ 2 * H + T + 2 + 2 * a ∧ |t + w / n * ((y₂ - y₁) / r)| ≤ 3 := by
  intro r
  let w' := w / (1 + (σ : ℝ) * t)
  have hlam₀ := zero_lt_one.trans_le hlam
  have hw' : 0 < w' := div_pos hw hlam₀
  let D := upperAdaptedY σ n t w q₂ - upperAdaptedY σ n t w q₁
  have hdiff : scCoordR n q₂ - scCoordR n q₁ =
      (upperAdaptedR σ n t q₂ - upperAdaptedR σ n t q₁) - σ * (w' / n * D) := by
    rw [upper_local_coordR σ hn.ne' hw.ne' hlam₀.ne' q₁,
      upper_local_coordR σ hn.ne' hw.ne' hlam₀.ne' q₂]
    dsimp [w', D]
    ring
  have hT' : w' / n * |D| ≤ T := by
    rw [mul_comm (w' / n), ← mul_div_assoc, mul_comm |D|]
    exact (div_le_iff₀ hn).2 hnear
  have hA : |(σ : ℝ) * (w' / n * D)| ≤ T := by
    rw [abs_mul, abs_mul (w' / n) D, abs_of_pos (div_pos hw' hn)]
    simpa only [one_mul] using mul_le_mul hσ hT' (by positivity) zero_le_one
  have hmesh := abs_le.mp (upper_local_mesh_delta hr₁ hr₂)
  rw [hdiff] at hmesh
  have hA' := abs_le.mp hA
  have hr : a ≤ r := by dsimp [r]; linarith only [ha, hCw, hmesh.2, hA'.2, h₁₂, he']
  have hr' : r ≤ 2 * H + T + 2 + 2 * a := by
    dsimp [r]
    linarith only [h₁, h₂, hmesh.1, hA'.1, he']
  refine ⟨hr, hr', ?_⟩
  have hr₀ : 0 < r := by linarith only [hr, ha, hT, hCw]
  have hw₂ : w ≤ 2 * w' := by
    have hh := mul_le_mul_of_nonneg_left hlam' hw'.le
    change w' * (1 + (σ : ℝ) * t) ≤ _ at hh
    simpa only [w', div_mul_cancel₀ _ hlam₀.ne', mul_comm _ (2 : ℝ)] using hh
  have hdy : w / n * |y₂ - y₁| ≤ 2 * a := by
    have hh := abs_sub D (D - (y₂ - y₁))
    rw [sub_sub_cancel] at hh
    have heD : |D - (y₂ - y₁)| ≤ 2 * e := upper_local_mesh_delta hy₁ hy₂
    have hsplit := mul_le_mul_of_nonneg_left (hh.trans (add_le_add (le_refl _) heD))
      (div_pos hw hn).le
    have hW : w / n ≤ Cw := (div_le_iff₀ hn).2 hwn
    have hW₂ : w / n ≤ 2 * (w' / n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hw₂ hn.le
    have hP := mul_le_mul_of_nonneg_right hW₂ (abs_nonneg D)
    have hE := mul_le_mul hW he' he.le hCw.le
    linarith only [hsplit, hP, hE, hT', ha, show w / n * (|D| + 2 * e) =
      w / n * |D| + 2 * (w / n * e) by ring, show 2 * (w' / n) * |D| = 2 * (w' / n * |D|) by ring]
  have hs : |w / n * ((y₂ - y₁) / r)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (div_pos hw hn), abs_div, abs_of_pos hr₀, ← mul_div_assoc]
    exact (div_le_iff₀ hr₀).2 (hdy.trans (by linarith only [hr]))
  exact (abs_add_le _ _).trans (by linarith only [ht, hs])

theorem upper_local_mesh_shape (μ : PtNorm 1) {t u r d : ℝ} (hu : 0 < u)
    (hd : 0 < secondDiff μ t u) (hr : 0 < r) :
    |d| - 2 * r ≤ r * reducedSlopeCost μ t u (d / r) := by
  have h := mul_le_mul_of_nonneg_left ((reducedSlopeCost_bounds μ hu hd).2.2.2.2.2 (d / r)) hr.le
  rwa [mul_sub, abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne', mul_comm r 2] at h

theorem upper_local_pairWeight_le {ρ a r y U Rmax : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (ha : 1 ≤ a) (har : a ≤ r) (hr : r ≤ Rmax) (hU : 1 ≤ U) (hy : |y| ≤ U) :
    a ^ ρ + scPairWeight ρ r y ≤ (3 * Rmax) * Real.sqrt U := by
  have hr₁ := ha.trans har
  have hrpow {b : ℝ} (hb : b ≤ 1) : r ^ b ≤ Rmax :=
    (Real.rpow_le_rpow_of_exponent_le hr₁ hb).trans (by simpa only [Real.rpow_one] using hr)
  have haρ : a ^ ρ ≤ Rmax := (Real.rpow_le_rpow (zero_le_one.trans ha) har hρ.le).trans
    (hrpow (by linarith only [hρ']))
  have hm : max 1 (r ^ ((1 - ρ) / 4)) ≤ Rmax :=
    max_le (hr₁.trans hr) (hrpow (by linarith only [hρ]))
  have hroot : 1 ≤ Real.sqrt U := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hU
  have ht : scTimeFactor ρ r ≤ Rmax := by
    unfold scTimeFactor
    split
    · exact hrpow (by linarith only [hρ, hρ'])
    · exact hrpow (by linarith only [hρ, hρ'])
  have hs := mul_le_mul hm (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _) (zero_le_one.trans
    (hr₁.trans hr))
  have hc := mul_le_mul_of_nonneg_left hroot (zero_le_one.trans (hr₁.trans hr))
  unfold scPairWeight
  linarith only [haρ, ht, hs, hc, show 3 * Rmax * Real.sqrt U = 3 * (Rmax * Real.sqrt U) by ring]

theorem upper_local_mesh_error {C K b x U W : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hx : 1 ≤ x) (hb : 0 < b) (hb' : b ≤ 1) (hU : 1 ≤ U) (hv : 1 ≤ b * U ^ (1 / 4 : ℝ))
    (hW : W ≤ K * Real.sqrt U) :
    C * max (b * U ^ (1 / 4 : ℝ) / x) ((b * U ^ (1 / 4 : ℝ) / x) ^ 2) * W ≤ C * K * b * U := by
  let v := b * U ^ (1 / 4 : ℝ)
  have hv₀ := zero_lt_one.trans_le hv
  have hxv : v / x ≤ v := div_le_self hv₀.le hx
  have hvv : v ≤ v ^ 2 := by nlinarith only [hv, mul_nonneg hv₀.le (sub_nonneg.mpr hv)]
  have hmax : max (v / x) ((v / x) ^ 2) ≤ v ^ 2 :=
    max_le (hxv.trans hvv) (pow_le_pow_left₀ (div_nonneg hv₀.le (zero_le_one.trans hx)) hxv 2)
  have hmax₀ : 0 ≤ max (v / x) ((v / x) ^ 2) := (sq_nonneg _).trans (le_max_right _ _)
  have hroot : (U ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt U := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hU), Real.sqrt_eq_rpow]
    norm_num
  have hb_sq : b ^ 2 ≤ b := by nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hb')]
  calc
    _ ≤ C * max (v / x) ((v / x) ^ 2) * (K * Real.sqrt U) :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg hC.le hmax₀)
    _ ≤ C * v ^ 2 * (K * Real.sqrt U) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hC.le) (by positivity)
    _ = C * K * b ^ 2 * U := by
      dsimp only [v]
      rw [mul_pow, hroot]
      calc
        _ = C * K * b ^ 2 * (Real.sqrt U ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans hU)]
    _ ≤ _ := by gcongr

end FPPCurvature
