/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdDigitCert

/-! # A polynomial factor times 2^-b bounds the actual cold Gaussian missing mass
The physical parameters are fixed; interval access is to parameters only. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset C200.Entropy.Pulse
/-- Four rational endpoints for a fixed offset/temperature name at one precision. -/
structure Box where
  /-- The lower rational endpoint of the offset cell. -/
  low : ℚ
  /-- The upper rational endpoint of the offset cell. -/
  high : ℚ
  /-- The lower rational endpoint of the temperature cell. -/
  cold : ℚ
  /-- The upper rational endpoint of the temperature cell. -/
  hot : ℚ
/-- The original two closed rational cells, each at most eps wide. A coarse
temperature cell may cross zero; downstream numerical work requires a resolved cell. -/
structure Box.Valid (B : Box) (u T : ℝ) (eps : ℚ) : Prop where
  lo : (B.low : ℝ) ≤ u
  hi : u ≤ B.high
  lower : (B.cold : ℝ) ≤ T
  upper : T ≤ B.hot
  dx : B.high - B.low ≤ eps
  dT : B.hot - B.cold ≤ eps
/-- Computed likelihood brackets in every cell at cutoff m and b-bit precision. -/
def nativeCell (B : Box) (m b : ℕ) (i : Sites m) :=
  weightEnds (site i) B.low B.high B.cold B.hot b
theorem nativeCell_valid {B : Box} {u T : ℝ} {eps : ℚ} (V : B.Valid u T eps) (p : 0 < B.cold)
    (m b : ℕ) (i : Sites m) :
    ((nativeCell B m b i).1 : ℝ) ≤ gWeight (1 / (2 * T)) u (site i) ∧
      gWeight (1 / (2 * T)) u (site i) ≤ ((nativeCell B m b i).2 : ℝ) :=
  by
  have h := weight_true (site i) V.lo V.hi p V.lower V.upper b
  simpa only [nativeCell, ← sameBoltz, C200.Physical.boltzmann] using h
private theorem abs_site {m : ℕ} (i : Sites m) : |(site i : ℚ)| ≤ m := by
  cases i with
  | none => simp [site]
  | some v =>
    obtain ⟨j, b⟩ := v
    have hh : (j.val : ℚ) + 1 ≤ m := by exact_mod_cast j.isLt
    cases b
    · change |((-((j.val : ℤ) + 1) : ℤ) : ℚ)| ≤ _
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; exact hh
    · change |(((j.val : ℤ) + 1 : ℤ) : ℚ)| ≤ _
      push_cast; rw [abs_of_nonneg (by positivity)]; exact hh
/-- Coordinate distance budget for the two-endpoint Gaussian computation. -/
theorem native_dist_bound {B : Box} {U : ℚ} (h₀ : |B.low| ≤ U) (h₁ : |B.high| ≤ U) {m : ℕ}
    (i : Sites m) : (distEnds (site i) B.low B.high).2 ≤ (m : ℚ) + U :=
  by
  apply max_le
  · exact (abs_sub _ _).trans (add_le_add (abs_site i) h₀)
  · exact (abs_sub _ _).trans (add_le_add (abs_site i) h₁)
/-- Computable coefficient for the parameter error, using only fixed compactness
constants, the word cutoff m, and a positive lower bound on temperature. -/
def widthPoly (m : ℕ) (U t : ℚ) :=
  2 + 2 * (m + U) / (2 * t) + (m + U) ^ 2 / (2 * t * t)
theorem native_width {B : Box} {u T : ℝ} (b m : ℕ) (V : B.Valid u T ((1 / 2 : ℚ) ^ b))
    {t U : ℚ} (tp : 0 < t) (ct : t ≤ B.cold) (u₀ : |B.low| ≤ U) (u₁ : |B.high| ≤ U)
    (i : Sites m) :
    (nativeCell B m b i).2 - (nativeCell B m b i).1 ≤ (1 / 2 : ℚ) ^ b * widthPoly m U t :=
  by
  let e := (1 / 2 : ℚ) ^ b
  let D := (m : ℚ) + U
  have d0 : 0 ≤ D := by dsimp [D]; linarith [abs_nonneg B.low, Nat.cast_nonneg m (α := ℚ)]
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have c0 := tp.trans_le ct
  have h :=
    weight_width (site i) (by exact_mod_cast V.lo.trans V.hi) V.dx c0
      (by exact_mod_cast V.lower.trans V.upper) V.dT (native_dist_bound u₀ u₁ i) b
  apply h.trans
  change
    2 / (2 : ℚ) ^ b + e * (2 * D) / (2 * B.cold) + D ^ 2 * e / (2 * B.cold * B.cold) ≤
      e * (2 + 2 * D / (2 * t) + D ^ 2 / (2 * t * t))
  have h1 : e * (2 * D) / (2 * B.cold) ≤ e * (2 * D) / (2 * t) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : D ^ 2 * e / (2 * B.cold * B.cold) ≤ D ^ 2 * e / (2 * t * t) :=
    by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul (by linarith) ct tp.le (by positivity)
  have ee : 2 / (2 : ℚ) ^ b = 2 * e := by dsimp [e]; rw [div_pow]; simp [div_eq_mul_inv]
  rw [ee]
  calc
    _ ≤ 2 * e + e * (2 * D) / (2 * t) + D ^ 2 * e / (2 * t * t) :=
      add_le_add (add_le_add_right h1 _) h2
    _ = _ := by ring
/-- Bound the observable deficit using only fixed constants controlling the cells and a
positive partition lower bound Z0, without knowing the mass of any omitted history. -/
theorem native_missing {B : Box} {u T : ℝ} (b : ℕ) (V : B.Valid u T ((1 / 2 : ℚ) ^ b))
    {t U Z0 : ℚ} (tp : 0 < t) (ct : t ≤ B.cold) (u₀ : |B.low| ≤ U) (u₁ : |B.high| ≤ U)
    (z0 : 0 < Z0) (zpart : (Z0 : ℝ) ≤ ∑' z : ℤ, gWeight (1 / (2 * T)) u z) (hu : 2 * |u| ≤ b)
    (ht : 8 * T ≤ b) :
    missing (nativeCell B b b) (2 ^ b) ≤
      (1 / 2 : ℚ) ^ b * ((2 + (2 * b + 1 : ℕ) * widthPoly b U t) / Z0 + (2 * b + 1 : ℕ)) :=
  by
  let c := nativeCell B b b
  have ct0 := tp.trans_le ct
  have Tpos : (0 : ℝ) < T := (show (0 : ℝ) < B.cold by exact_mod_cast ct0).trans_le V.lower
  have zcov := partition_covers Tpos b hu ht c (fun i => (nativeCell_valid V ct0 b b i).2)
  have zp : Z0 ≤ partitionUp b c := by exact_mod_cast zpart.trans zcov
  have ww := sum_le_sum (s := univ) (fun i _ => native_width b b V tp ct u₀ u₁ i)
  have dim : Fintype.card (Sites b) = 2 * b + 1 := by simp [Nat.mul_comm]
  simp only [sum_const, card_univ, dim, nsmul_eq_mul] at ww
  have wpos : 0 ≤ widthPoly b U t :=
    by
    have su : (0 : ℚ) ≤ b + U := by linarith [abs_nonneg B.low, Nat.cast_nonneg b (α := ℚ)]
    dsimp [widthPoly]; positivity
  let e := (1 / 2 : ℚ) ^ b
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have W :
    (2 * e + ∑ i, ((c i).2 - (c i).1)) / partitionUp b c ≤
      (2 * e + (2 * b + 1 : ℕ) * (e * widthPoly b U t)) / Z0 :=
    div_le_div₀ (by positivity) (add_le_add_right ww _) z0 zp
  change _ + (2 * b + 1 : ℕ) / (↑(2 ^ b : ℕ) : ℚ) ≤ _
  push_cast
  have re : ((2 : ℚ) ^ b)⁻¹ = e := by simp [e, div_pow]
  simp only [div_eq_mul_inv, re] at W ⊢
  push_cast at W
  dsimp only [c, e] at W
  linarith only [W]
end C200.Coding.Resource
