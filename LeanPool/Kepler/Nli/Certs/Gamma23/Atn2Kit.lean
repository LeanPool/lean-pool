/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Trig.SphereKit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Atn2Kit

Kepler.Nli.Gamma23.Atn2Kit — the **parametric dihedral (solid-angle) enclosure kit**
(lane `gamma23-solidangle-w1`).

Background.  The TXQTPVC bank's first disjunct is a lower bound on
`yOfX (gamma23Full8X (h0cut y1))`, and on the "pocket" of `txqtpvc-6d-w1`
(`DELIVERY.md` §2) only that disjunct survives.  Via `mi_gamma3_x_gamma3f`
(PackingAuto21/Part01.lean:3846) the whole `gamma23` expression reduces to a
finite linear combination of `dihXf` values (see `Cell3.lean`), so a lower
bound needs a **rigorous numerical enclosure of `dihXf`**.

This module supplies exactly that, in fully parametric form.  For
`0 < x1` and `0 < deltaX x1 … x6` the `atn2` branches of `dihXf` collapse to a
single arctangent (HOL `Trigonometry1.ATN2_BREAKDOWN`, trig1.hl:341-353):
`dihXf = π/2 + arctan (−deltaX4 / √(4·x1·Δ))`, so any pair of rational bounds
`p ≤ −deltaX4/√(4x1Δ) ≤ q` gives `dihXf ∈ [π/2 + arctan p, π/2 + arctan q]`.
The hypotheses of the four one-sided lemmas are stated as **polynomial**
inequalities `q²·(4x1Δ) ≤ (deltaX4)²` resp. `(deltaX4)² ≤ q²·(4x1Δ)` plus the
sign of `deltaX4`, i.e. exactly what a rational tangent certificate can
discharge (this is the shape used by `txqtpvc-6d-w1`'s `dihXf_gt_of_mirror` /
`dihXf_lt_of_mirror`, generalized from the fixed angles 0.5183 / 0.3752 to an
arbitrary rational angle).

No `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Gamma23

open Kepler.Text

/-! ## 0. Positivity of the `4·x1·Δ` radicand -/

/-- `4·x1·Δ > 0` from `x1 > 0`, `Δ > 0`. -/
theorem dihRadicand_pos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
  have h4 : (0 : ℝ) < 4 * x1 := by linarith
  exact mul_pos h4 hΔ

/-! ## 1. `atn2` on the positive half-plane is a plain arctangent -/

/-- HOL `Trigonometry1.ATN2_BREAKDOWN` (trig1.hl:341-353), positive-argument
half-plane: `atn2 x y = arctan (y / x)` for `0 < x`.  (Proof pattern: the
`Kepler.Nli.Kernels.Ztg` module `ztg_atn2_eq_arctan_div`, which is outside the
4.36 Text cone and therefore re-proved here.) -/
theorem atn2_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  unfold atn2
  by_cases h : |y| < x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h
      linarith
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte]
      have hpos : 0 < y / x := div_pos hy hx
      have hinv : x / y = (y / x)⁻¹ := by field_simp
      rw [hinv, Real.arctan_inv_of_pos hpos]
      ring
    · simp only [hy, ↓reduceIte]
      have hyn : y < 0 := lt_of_le_of_ne (not_lt.mp hy) hy0
      simp only [hyn, ↓reduceIte]
      have hneg : y / x < 0 := div_neg_of_neg_of_pos hyn hx
      have hinv : x / y = (y / x)⁻¹ := by field_simp
      rw [hinv, Real.arctan_inv_of_neg hneg]
      ring

/-- The `atn2`/`arctan` **comparison bridge** (upper side): for `0 < x`,
`atn2 x y ≤ arctan s` is equivalent to `y ≤ s·x`. -/
theorem atn2_le_arctan_iff {x y s : ℝ} (hx : 0 < x) :
    atn2 x y ≤ Real.arctan s ↔ y ≤ s * x := by
  rw [atn2_eq_arctan hx]
  exact (Real.arctan_le_arctan_iff (x := y / x) (y := s)).trans (div_le_iff₀ hx)

/-- The `atn2`/`arctan` **comparison bridge** (lower side): for `0 < x`,
`arctan s ≤ atn2 x y` is equivalent to `s·x ≤ y`. -/
theorem arctan_le_atn2_iff {x y s : ℝ} (hx : 0 < x) :
    Real.arctan s ≤ atn2 x y ↔ s * x ≤ y := by
  rw [atn2_eq_arctan hx]
  exact (Real.arctan_le_arctan_iff (x := s) (y := y / x)).trans (le_div_iff₀ hx)

/-- Rational angle ↔ tangent bridge (upper side): for `a` in the open
`(−π/2, π/2)` window, `arctan c ≤ a ↔ c ≤ tan a`. -/
theorem arctan_le_iff_tan {c a : ℝ}
    (ha : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.arctan c ≤ a ↔ c ≤ Real.tan a := by
  have h := (Real.strictMonoOn_tan.le_iff_le (Real.arctan_mem_Ioo c) ha).symm
  rwa [Real.tan_arctan] at h

/-- Rational angle ↔ tangent bridge (lower side). -/
theorem le_arctan_iff_tan {c a : ℝ}
    (ha : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    a ≤ Real.arctan c ↔ Real.tan a ≤ c := by
  have h := (Real.strictMonoOn_tan.le_iff_le ha (Real.arctan_mem_Ioo c)).symm
  rwa [Real.tan_arctan] at h

/-! ## 2. The `dihXf` enclosure (squared / polynomial form) -/

/-- Squaring bridge: `B² ≤ s²·A` with `A ≥ 0`, `s ≥ 0` gives
`|B| ≤ s·√A`. -/
theorem abs_le_sqrt_of_sq_le {A B s : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (h : B ^ 2 ≤ s ^ 2 * A) : |B| ≤ s * Real.sqrt A := by
  let _ := hA
  have hB : |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
  rw [hB]
  calc Real.sqrt (B ^ 2) ≤ Real.sqrt (s ^ 2 * A) := Real.sqrt_le_sqrt h
    _ = s * Real.sqrt A := by
        rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ s ^ 2), Real.sqrt_sq hs]

/-- **Two-sided `dihXf` enclosure** from one polynomial inequality.  If
`(deltaX4)² ≤ s²·(4·x1·Δ)` with `s ≥ 0`, `x1 > 0`, `Δ > 0`, then
`π/2 − arctan s ≤ dihXf ≤ π/2 + arctan s`.

This is the workhorse: a single rational tangent certificate (a polynomial
inequality) yields both sides of the dihedral enclosure. -/
theorem dihXf_abs_le_of_sq {s x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < x1) (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) (hs : 0 ≤ s)
    (h : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      ≤ s ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) :
    Real.pi / 2 - Real.arctan s ≤ dihXf x1 x2 x3 x4 x5 x6 ∧
      dihXf x1 x2 x3 x4 x5 x6 ≤ Real.pi / 2 + Real.arctan s := by
  have hAp := dihRadicand_pos h1 hΔ
  have hA : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := hAp.le
  have habs := abs_le_sqrt_of_sq_le hs hA h
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr hAp
  have hub : -(deltaX4 x1 x2 x3 x4 x5 x6)
      ≤ s * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
    have := neg_abs_le (deltaX4 x1 x2 x3 x4 x5 x6)
    linarith
  have hlb : -s * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ -(deltaX4 x1 x2 x3 x4 x5 x6) := by
    have := le_abs_self (deltaX4 x1 x2 x3 x4 x5 x6)
    linarith
  have hup : atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) ≤ Real.arctan s :=
    (atn2_le_arctan_iff hx).mpr hub
  have hlo : Real.arctan (-s) ≤ atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) :=
    (arctan_le_atn2_iff (s := -s) hx).mpr hlb
  rw [Real.arctan_neg] at hlo
  unfold dihXf
  constructor <;> linarith

/-- **Upper `dihXf` bound, negative-ratio side.**  With `Δ4 ≥ 0` and
`q²·(4x1Δ) ≤ (Δ4)²` for `q ≤ 0` we get `dihXf ≤ π/2 + arctan q`
(the ratio `−Δ4/√(4x1Δ)` is at most the negative `q`). -/
theorem dihXf_le_of_sq_ge {q x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < x1) (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) (hq : q ≤ 0)
    (h4 : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6)
    (h : q ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ deltaX4 x1 x2 x3 x4 x5 x6 ^ 2) :
    dihXf x1 x2 x3 x4 x5 x6 ≤ Real.pi / 2 + Real.arctan q := by
  have hAp := dihRadicand_pos h1 hΔ
  have hA : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := hAp.le
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr hAp
  have hY0 : q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hq (Real.sqrt_nonneg _)
  have hsq : (q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
      ≤ (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 := by
    have hA' : (q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
        = q ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      rw [mul_pow, Real.sq_sqrt hA]
    rw [hA']
    exact h
  have hkey : -(deltaX4 x1 x2 x3 x4 x5 x6)
      ≤ q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
    have hy : |q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)|
        ≤ |deltaX4 x1 x2 x3 x4 x5 x6| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_of_nonpos hY0, abs_of_nonneg h4] at hy
    linarith
  have hup := (atn2_le_arctan_iff hx).mpr hkey
  unfold dihXf
  linarith

/-- **Lower `dihXf` bound, positive-ratio side.**  With `Δ4 ≤ 0` and
`p²·(4x1Δ) ≤ (Δ4)²` for `p ≥ 0` we get `π/2 + arctan p ≤ dihXf`. -/
theorem dihXf_ge_of_sq_le {p x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < x1) (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) (hp : 0 ≤ p)
    (h4 : deltaX4 x1 x2 x3 x4 x5 x6 ≤ 0)
    (h : p ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ deltaX4 x1 x2 x3 x4 x5 x6 ^ 2) :
    Real.pi / 2 + Real.arctan p ≤ dihXf x1 x2 x3 x4 x5 x6 := by
  have hAp := dihRadicand_pos h1 hΔ
  have hA : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := hAp.le
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr hAp
  have hsq : (p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
      ≤ (-(deltaX4 x1 x2 x3 x4 x5 x6)) ^ 2 := by
    have hA' : (p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
        = p ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      rw [mul_pow, Real.sq_sqrt hA]
    rw [hA', neg_sq]
    exact h
  have hkey : p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ -(deltaX4 x1 x2 x3 x4 x5 x6) := by
    have hy : |p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)|
        ≤ |-(deltaX4 x1 x2 x3 x4 x5 x6)| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_of_nonneg (mul_nonneg hp (Real.sqrt_nonneg _)),
      abs_of_nonneg (by linarith)] at hy
    linarith
  have hlo := (arctan_le_atn2_iff hx).mpr hkey
  unfold dihXf
  linarith

/-! ## 3. The `dihXf` envelope at a *single* rational angle (the
`txqtpvc-6d-w1` mirror forms, generalized) -/

/-- **`dihXf` upper bound at a rational angle** (the generalized
`dihXf_lt_of_mirror` of `txqtpvc-6d-w1`): for `Δ4 ≥ 0`, `q < 0` and
`q²·(4x1Δ) < (Δ4)²` we get `dihXf < π/2 + arctan q` (strict). -/
theorem dihXf_lt_of_sq_gt {q x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < x1) (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) (hq : q < 0)
    (h4 : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6)
    (h : q ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      < deltaX4 x1 x2 x3 x4 x5 x6 ^ 2) :
    dihXf x1 x2 x3 x4 x5 x6 < Real.pi / 2 + Real.arctan q := by
  have hAp := dihRadicand_pos h1 hΔ
  have hA : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := hAp.le
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr hAp
  have hY0 : q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hq.le (Real.sqrt_nonneg _)
  have hsq : (q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
      < (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 := by
    have hA' : (q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
        = q ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      rw [mul_pow, Real.sq_sqrt hA]
    rw [hA']
    exact h
  have hkey : -(deltaX4 x1 x2 x3 x4 x5 x6)
      < q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
    have hy : |q * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)|
        < |deltaX4 x1 x2 x3 x4 x5 x6| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [abs_of_nonpos hY0, abs_of_nonneg h4] at hy
    linarith
  have hratio : -(deltaX4 x1 x2 x3 x4 x5 x6)
        / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) < q := by
    rw [div_lt_iff₀ hx]
    linarith
  have hstrict : atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) < Real.arctan q := by
    rw [atn2_eq_arctan hx]
    exact Real.arctan_lt_arctan_iff.mpr hratio
  unfold dihXf
  linarith

/-- **`dihXf` lower bound at a rational angle** (the generalized
`dihXf_gt_of_mirror`): for `Δ4 ≤ 0`, `p > 0` and `p²·(4x1Δ) < (Δ4)²` we get
`π/2 + arctan p < dihXf`. -/
theorem dihXf_gt_of_sq_lt {p x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < x1) (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) (hp : 0 < p)
    (h4 : deltaX4 x1 x2 x3 x4 x5 x6 ≤ 0)
    (h : p ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      < deltaX4 x1 x2 x3 x4 x5 x6 ^ 2) :
    Real.pi / 2 + Real.arctan p < dihXf x1 x2 x3 x4 x5 x6 := by
  have hAp := dihRadicand_pos h1 hΔ
  have hA : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := hAp.le
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr hAp
  have hsq : (p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
      < (-(deltaX4 x1 x2 x3 x4 x5 x6)) ^ 2 := by
    have hA' : (p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
        = p ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      rw [mul_pow, Real.sq_sqrt hA]
    rw [hA', neg_sq]
    exact h
  have hkey : p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      < -(deltaX4 x1 x2 x3 x4 x5 x6) := by
    have hy : |p * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)|
        < |-(deltaX4 x1 x2 x3 x4 x5 x6)| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [abs_of_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg _)),
      abs_of_nonneg (by linarith)] at hy
    linarith
  have hratio : p < -(deltaX4 x1 x2 x3 x4 x5 x6)
      / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
    rw [lt_div_iff₀ hx]
    linarith
  have hstrict : Real.arctan p < atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    rw [atn2_eq_arctan hx]
    exact Real.arctan_lt_arctan_iff.mpr hratio
  unfold dihXf
  linarith

/-! ## 4. Axiom audit -/

end Kepler.Nli.Gamma23
