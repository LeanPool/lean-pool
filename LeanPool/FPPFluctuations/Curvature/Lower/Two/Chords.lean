/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Algebra.Order.Round

/-! Rounding the two chords in the proof of `f:two` (pl:1675). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- The two rounded chords have macroscopic lengths and bounded height errors. -/
theorem two_exists_rounded_chords (n : ℕ) (hn : 12 ≤ n) (t w C₀ : ℝ)
    (hw : 0 < w) (hwn : w ≤ C₀ * n) (i a : ℤ)
    (hi : |(i : ℝ)| ≤ w / 8) (ha : |(a : ℝ) - n * t| ≤ w / 8) :
    ∃ (m l : ℕ) (j : ℤ), m + l = n ∧ (n : ℝ) / 8 ≤ m ∧ (n : ℝ) / 8 ≤ l ∧
      2 ≤ m ∧ 2 ≤ l ∧
      |(j : ℝ) - i - m * (t - w / (2 * n))| ≤ 1 / 2 ∧
      |(a : ℝ) - j - l * (t + w / (2 * n))| ≤ (1 + C₀) / 2 := by
  let d : ℝ := (a : ℝ) - i - n * t
  let θ := 1 / 2 - d / w
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hnR]
  have hd : |d| ≤ w / 4 := by
    change |(a : ℝ) - i - n * t| ≤ _
    rw [show (a : ℝ) - i - n * t = ((a : ℝ) - n * t) + -(i : ℝ) by ring]
    exact (abs_add_le ..).trans (by rw [abs_neg]; linarith only [ha, hi])
  have hdθ : |d / w| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    linarith only [hd]
  have hθ₁ : 1 / 4 ≤ θ := by dsimp [θ]; linarith only [(abs_le.mp hdθ).2]
  have hθ₂ : θ ≤ 3 / 4 := by dsimp [θ]; linarith only [(abs_le.mp hdθ).1]
  let x := θ * n
  let b := round x
  have hx : |(b : ℝ) - x| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hx₁ : (n : ℝ) / 4 ≤ x := by dsimp [x]; nlinarith only [hθ₁, hn₀]
  have hx₂ : x ≤ 3 * n / 4 := by dsimp [x]; nlinarith only [hθ₂, hn₀]
  have hb₁ : (2 : ℝ) ≤ b := by linarith only [hnR, hx₁, (abs_le.mp hx).1]
  have hb₂ : (b : ℝ) ≤ n - 2 := by linarith only [hnR, hx₂, (abs_le.mp hx).2]
  have hbZ₁ : (2 : ℤ) ≤ b := by exact_mod_cast hb₁
  have hbZ₂ : b ≤ (n : ℤ) - 2 := by exact_mod_cast hb₂
  let m := b.toNat
  let l := n - m
  have hmZ : (m : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hmR : (m : ℝ) = b := by exact_mod_cast hmZ
  have hml : m + l = n := by dsimp [l]; omega
  have hmlR : (m : ℝ) + l = n := by exact_mod_cast hml
  let t₁ := t - w / (2 * n)
  let t₂ := t + w / (2 * n)
  let j := i + round ((m : ℝ) * t₁)
  have he₁ : |(j : ℝ) - i - m * t₁| ≤ 1 / 2 := by
    simpa only [j, Int.cast_add, add_sub_cancel_left, abs_sub_comm] using
      abs_sub_round ((m : ℝ) * t₁)
  have hspan : t₂ - t₁ = w / n := by dsimp [t₁, t₂]; ring
  have hsplit : (a : ℝ) - i = x * t₁ + ((n : ℝ) - x) * t₂ := by
    dsimp [x, θ, t₁, t₂, d]
    field_simp
    ring
  have he₂ : |(a : ℝ) - j - l * t₂| ≤ (1 + C₀) / 2 := by
    have he : (a : ℝ) - j - l * t₂ =
        ((m : ℝ) - x) * (t₂ - t₁) + -((j : ℝ) - i - m * t₁) := by
      linear_combination hsplit - t₂ * hmlR
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg, abs_mul, hspan, abs_of_nonneg (div_nonneg hw.le hn₀.le)]
    have hdiv := (div_le_iff₀ hn₀).mpr hwn
    have hmerr : |(m : ℝ) - x| ≤ 1 / 2 := by rwa [hmR]
    linarith only [he₁, mul_le_mul hmerr hdiv (div_nonneg hw.le hn₀.le)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
  refine ⟨m, l, j, hml, ?_, ?_, by omega, by omega, he₁, he₂⟩
  · rw [hmR]
    linarith only [hx₁, (abs_le.mp hx).1, hnR]
  · linarith only [hmR, hmlR, hx₂, (abs_le.mp hx).2, hnR]

/-- The sum of the two rounded chord costs is compared with the tangent price
using the larger of the two ideal tangent excesses. -/
theorem two_rounded_norms_sub_tangent_le (μ : PtNorm 1) {m l t u v y z R : ℝ}
    (hm : 0 < m) (hl : 0 < l) (hy : |y - m * u| ≤ R) (hz : |z - l * v| ≤ R) :
    m * slopeCost μ (y / m) + l * slopeCost μ (z / l) -
        ((m + l) * slopeCost μ t + deriv (slopeCost μ) t * (y + z - (m + l) * t)) ≤
      (m + l) * max (slopeCost μ u - slopeCost μ t - deriv (slopeCost μ) t * (u - t))
        (slopeCost μ v - slopeCost μ t - deriv (slopeCost μ) t * (v - t)) +
        4 * μ.val (pt2 0 1) * R := by
  let M := μ.val (pt2 0 1)
  let p := deriv (slopeCost μ) t
  let e (s : ℝ) := slopeCost μ s - slopeCost μ t - p * (s - t)
  have hM : 0 ≤ M := apply_nonneg _ _
  have hb (x b s : ℝ) (hx : 0 < x) (hb : |b - x * s| ≤ R) :
      x * slopeCost μ (b / x) - (x * slopeCost μ t + p * (b - x * t)) ≤
        x * e s + 2 * M * R := by
    have he : x * (b / x - s) = b - x * s := by field_simp
    have hs := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_slopeCost_sub_le μ (b / x) s)) hx.le
    rw [mul_left_comm x M, show x * |b / x - s| = |b - x * s| by
      rw [← he, abs_mul, abs_of_pos hx]] at hs
    have hn := hs.trans (mul_le_mul_of_nonneg_left hb hM)
    have hp : -(p * (b - x * s)) ≤ M * R := (neg_le_abs (p * (b - x * s))).trans (by
      rw [abs_mul]
      exact mul_le_mul (powTree_abs_deriv_le μ t) hb (abs_nonneg _) hM)
    dsimp only [e]
    linarith only [hn, hp]
  have h₁ := (hb m y u hm hy).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left (e u) (e v)) hm.le) _)
  have h₂ := (hb l z v hl hz).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right (e u) (e v)) hl.le) _)
  change _ ≤ (m + l) * max (e u) (e v) + 4 * M * R
  linarith only [h₁, h₂]

end FPPCurvature
