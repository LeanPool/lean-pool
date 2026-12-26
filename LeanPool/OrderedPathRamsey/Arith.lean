/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.OrderedPathRamsey.Defs
public import LeanPool.OrderedPathRamsey.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-exponent arithmetic used by the two inductions
-/

@[expose] public section

namespace GJJ2401

lemma rpow_le_lin {e ρ c x : ℝ} (he : 1 ≤ e) (hρ : 0 < ρ) (hc : ρ ^ e ≤ c * ρ) (hx0 : 0 ≤ x)
    (hx : x ≤ ρ) : x ^ e ≤ c * x := by
  rcases eq_or_lt_of_le hx0 with h | h
  · rw [← h, Real.zero_rpow (by linarith), mul_zero]
  · have h1 : x = ρ * (x / ρ) := by field_simp
    have h2 : 0 < x / ρ := div_pos h hρ
    have h3 : x / ρ ≤ 1 := (div_le_one hρ).mpr hx
    have h4 : (x / ρ) ^ e ≤ x / ρ := by
      calc (x / ρ) ^ e ≤ (x / ρ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h2 h3 he
        _ = x / ρ := Real.rpow_one _
    have h5 : 0 ≤ c * ρ := (Real.rpow_nonneg hρ.le e).trans hc
    calc x ^ e = (ρ * (x / ρ)) ^ e := by rw [← h1]
      _ = ρ ^ e * (x / ρ) ^ e := Real.mul_rpow hρ.le h2.le
      _ ≤ (c * ρ) * (x / ρ) := mul_le_mul hc h4 (Real.rpow_nonneg h2.le _) h5
      _ = c * x := by field_simp

lemma exists_nat_rpow (e : ℝ) (he : 1 < e) (c : ℝ) : ∃ R : ℕ, 2 ≤ R ∧ c * R ≤ (R : ℝ) ^ e := by
  have hd : 0 < e - 1 := by linarith
  obtain ⟨c', hc'⟩ : ∃ c', c' = max c 1 := ⟨_, rfl⟩
  have hc'1 : 1 ≤ c' := hc' ▸ le_max_right _ _
  have hc'c : c ≤ c' := hc' ▸ le_max_left _ _
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = max 2 ⌈c' ^ (1 / (e - 1))⌉₊ := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := hR ▸ le_max_left _ _
  have hRc : c' ^ (1 / (e - 1)) ≤ (R : ℝ) := by
    have h : ⌈c' ^ (1 / (e - 1))⌉₊ ≤ R := hR ▸ le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hRpos : (0 : ℝ) < R := by
    have h : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    linarith
  have h1 : c' ≤ (R : ℝ) ^ (e - 1) := by
    calc c' = (c' ^ (1 / (e - 1))) ^ (e - 1) := by
          rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
      _ ≤ (R : ℝ) ^ (e - 1) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hRc hd.le
  refine ⟨R, hR2, ?_⟩
  calc c * R ≤ c' * R := mul_le_mul_of_nonneg_right hc'c hRpos.le
    _ ≤ (R : ℝ) ^ (e - 1) * R := mul_le_mul_of_nonneg_right h1 hRpos.le
    _ = (R : ℝ) ^ e := by
        rw [← Real.rpow_add_one hRpos.ne' (e - 1)]; congr 1; ring

lemma small_part {e : ℝ} (he : 1 ≤ e) {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 < c)
    (hRc : c * R ≤ (R : ℝ) ^ e) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x * R ≤ y) :
    x ^ e ≤ (x / y) / c * y ^ e := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hρ : (0 : ℝ) < 1 / R := by positivity
  have hρe : (1 / (R : ℝ)) ^ e ≤ (1 / c) * (1 / R) := by
    rw [Real.div_rpow zero_le_one hRpos.le, Real.one_rpow]
    have h1 : 1 / (R : ℝ) ^ e ≤ 1 / (c * R) := one_div_le_one_div_of_le (by positivity) hRc
    have h2 : 1 / (c * (R : ℝ)) = 1 / c * (1 / R) := by field_simp
    linarith
  have h0 : x / y ≤ 1 / R := by
    rw [div_le_div_iff₀ hy hRpos]; linarith
  have h1 := rpow_le_lin he hρ hρe (div_nonneg hx hy.le) h0
  calc x ^ e = (y * (x / y)) ^ e := by congr 1; field_simp
    _ = y ^ e * (x / y) ^ e := Real.mul_rpow hy.le (div_nonneg hx hy.le)
    _ ≤ y ^ e * (1 / c * (x / y)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le _)
    _ = (x / y) / c * y ^ e := by ring

lemma large_part {e : ℝ} (he : 1 ≤ e) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) :
    (y - x) ^ e ≤ (1 - x / y) * y ^ e := by
  have h0 : 0 ≤ 1 - x / y := by rw [sub_nonneg, div_le_one hy]; exact hxy
  have h1 : 1 - x / y ≤ 1 := by have := div_nonneg hx hy.le; linarith
  have h2 := rpow_le_lin (c := 1) he one_pos (by rw [Real.one_rpow]; norm_num) h0 h1
  calc (y - x) ^ e = (y * (1 - x / y)) ^ e := by congr 1; field_simp
    _ = y ^ e * (1 - x / y) ^ e := Real.mul_rpow hy.le h0
    _ ≤ y ^ e * (1 * (1 - x / y)) := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hy.le _)
    _ = (1 - x / y) * y ^ e := by ring

/-- the final contradiction of both inductions -/
lemma fin_arith (R H : ℕ) (hR : 1 ≤ R) (hH : 64 * R ≤ H) (G N z a' σ Kr θ : ℝ)
    (hG : 0 < G) (hNG : G ≤ N) (hN2 : N ≤ 2 * G) (hz : z ≤ θ / 4 * G) (ha : a' ≤ (1 - θ) * G)
    (hθ : 1 ≤ 2 * R * θ) (hσK : (σ + Kr) * (128 * R) ≤ 3 * G)
    (hsk : 2 * H * N ≤ 2 * H * (2 * z + a' + σ + Kr) + N) : False := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hHR : (64 : ℝ) * R ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have s1 : G ≤ 2 * R * θ * G := by
    have h := mul_le_mul_of_nonneg_right hθ hG.le
    linarith
  have hza : 2 * z + a' ≤ G - θ / 2 * G := by linarith
  have s2 := mul_le_mul_of_nonneg_left hza (by positivity : (0 : ℝ) ≤ 128 * R)
  have s3 : 128 * R * (2 * z + a' + σ + Kr) ≤ 128 * R * G - 29 * G := by linarith
  have s4 := mul_le_mul_of_nonneg_left s3 (by positivity : (0 : ℝ) ≤ 2 * H)
  have s5 := mul_le_mul_of_nonneg_left hsk (by positivity : (0 : ℝ) ≤ 128 * R)
  have s6 : 0 ≤ H * R * (N - G) := mul_nonneg (mul_nonneg hH0.le hR0.le) (by linarith)
  have s7 : 64 * R * G ≤ H * G := mul_le_mul_of_nonneg_right hHR hG.le
  have s8 : 0 < R * G := mul_pos hR0 hG
  have s9 : R * N ≤ R * (2 * G) := mul_le_mul_of_nonneg_left hN2 hR0.le
  linarith

end GJJ2401
