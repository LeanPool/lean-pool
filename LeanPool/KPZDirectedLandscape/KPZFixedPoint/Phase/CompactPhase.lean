/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.ComplexLog
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.CubicTaylor
import Mathlib.Probability.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control on compact sets of physical coordinates and contour arguments. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem airy_scaled_exponent_bounds
    (δ r R A B X H s : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r)
    (hs : |s| = 1) (hX : |X| ≤ R) (hH : |H| ≤ R)
    (hodd : δ ^ 3 * (A - B) = r + δ ^ 2 * H + δ ^ 3 * s)
    (heven : δ ^ 2 * (A + B) = -2 * s * X - δ ^ 2) :
    δ ^ 3 * (|A| + |B|) ≤ r + 3 * R + 2 := by
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ hδ1
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ hδ1
  have habs : |A| + |B| ≤ |A - B| + |A + B| := by
    have ha := abs_add_le (A - B) (A + B)
    have hb := abs_sub (A + B) (A - B)
    rw [show A - B + (A + B) = 2 * A by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at
      ha
    rw [show A + B - (A - B) = 2 * B by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at
      hb
    linarith only [ha, hb]
  have ho : |δ ^ 3 * (A - B)| ≤ r + R + 1 := by
    rw [hodd]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_of_eq rfl)) |>.trans ?_
    rw [abs_of_nonneg hr, abs_mul, abs_mul, hs, mul_one, abs_of_nonneg (pow_nonneg hδ 2),
      abs_of_nonneg (pow_nonneg hδ 3)]
    have := mul_le_mul hδ2 hH (abs_nonneg H) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have he : |δ ^ 2 * (A + B)| ≤ 2 * R + 1 := by
    rw [heven]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hδ 2), hs]
    norm_num
    linarith
  calc
    _ ≤ δ ^ 3 * (|A - B| + |A + B|) := mul_le_mul_of_nonneg_left habs (pow_nonneg hδ 3)
    _ = |δ ^ 3 * (A - B)| + δ * |δ ^ 2 * (A + B)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hδ 3), abs_of_nonneg (pow_nonneg hδ 2)]
      ring
    _ ≤ (r + R + 1) + 1 * (2 * R + 1) :=
      add_le_add ho (mul_le_mul hδ1 he (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem airy_cubic_coefficient_error
    (δ R H s : ℝ) (ζ : ℂ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (hs : |s| = 1) (hH : |H| ≤ R) (hζ : ‖ζ‖ ≤ R) :
    ‖((δ * s : ℝ) : ℂ) * ζ + ((δ ^ 2 : ℝ) : ℂ) * ζ ^ 2 / 2 +
      ((δ ^ 2 * H + δ ^ 3 * s : ℝ) : ℂ) * ζ ^ 3 / 3‖ ≤
        δ * (R + R ^ 2 + (R + 1) * R ^ 3) := by
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have hδ3 : δ ^ 3 ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hδ2 hδ
    exact (by simpa only [pow_succ', pow_zero, mul_one] using h : δ ^ 3 ≤ δ ^ 2).trans hδ2
  have hnum : |δ ^ 2 * H + δ ^ 3 * s| ≤ δ * (R + 1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hδ 2), abs_of_nonneg (pow_nonneg hδ 3),
      hs, mul_one, mul_add, mul_one]
    exact add_le_add (mul_le_mul hδ2 hH (abs_nonneg H) hδ) hδ3
  have hl : ‖((δ * s : ℝ) : ℂ) * ζ‖ ≤ δ * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, mul_one, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left hζ hδ
  have hq : ‖((δ ^ 2 : ℝ) : ℂ) * ζ ^ 2 / 2‖ ≤ δ * R ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hδ 2), show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul hδ2 (pow_le_pow_left₀ (norm_nonneg ζ) hζ 2) (by positivity) hδ)
  have hc : ‖((δ ^ 2 * H + δ ^ 3 * s : ℝ) : ℂ) * ζ ^ 3 / 3‖ ≤ δ * (R + 1) * R ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show ‖(3 : ℂ)‖ = 3 by norm_num]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul hnum (pow_le_pow_left₀ (norm_nonneg ζ) hζ 3) (by positivity) (by positivity))
  calc
    _ ≤ (‖((δ * s : ℝ) : ℂ) * ζ‖ + ‖((δ ^ 2 : ℝ) : ℂ) * ζ ^ 2 / 2‖) +
        ‖((δ ^ 2 * H + δ ^ 3 * s : ℝ) : ℂ) * ζ ^ 3 / 3‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (δ * R + δ * R ^ 2) + δ * (R + 1) * R ^ 3 := add_le_add (add_le_add hl hq) hc
    _ = _ := by ring

private theorem airy_phase_error_at_mesh (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) (ζ : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hδ1 : Real.sqrt ε.val ≤ 1) (hδR : Real.sqrt ε.val * R ≤ 1 / 2)
    (hX : |airySpatialCoord ε y p| ≤ R) (hH : |airyHeightCoord ε r n y p| ≤ R)
    (hζ : ‖ζ‖ ≤ R) :
    ‖discreteAiryPhase bar ε r n y p ζ -
      ((r.val : ℂ) * ζ ^ 3 / 3 +
        ((if bar then -1 else 1 : ℝ) * airySpatialCoord ε y p : ℝ) * ζ ^ 2 +
          (airyHeightCoord ε r n y p : ℂ) * ζ)‖ ≤
    (2 * (r.val + 3 * R + 2) * R ^ 4 + (R + R ^ 2 + (R + 1) * R ^ 3)) * Real.sqrt ε.val := by
  let δ := Real.sqrt ε.val
  let X := airySpatialCoord ε y p
  let H := airyHeightCoord ε r n y p
  let s : ℝ := if bar then -1 else 1
  let A : ℝ := airyPlusExponent bar n y p
  let B : ℝ := airyMinusExponent bar n y p
  let z : ℂ := (δ : ℂ) * ζ
  have hδ : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hδsq : δ ^ 2 = ε.val := Real.sq_sqrt ε.property.le
  have hs : |s| = 1 := by cases bar <;> norm_num [s]
  have hlin : δ * (A - B) - r.val / ε.val = H + δ * s := by
    have hdrift : δ * (r.val / (ε.val * δ)) = r.val / ε.val := by
      field_simp [hδ.ne', ε.property.ne']
    have hdiff : A - B = 2 * (n.val : ℝ) + ((p - y : ℤ) : ℝ) + s := by
      cases bar <;> simp only [A, B, s, airyPlusExponent, airyMinusExponent, Bool.false_eq_true,
        ↓reduceIte] <;> push_cast <;> ring
    change δ * (A - B) - r.val / ε.val = _
    rw [hdiff, show H = δ * (2 * (n.val : ℝ) + ((p - y : ℤ) : ℝ) -
        r.val / (ε.val * δ)) by rfl, mul_sub, hdrift]
    ring
  have hodd : δ ^ 3 * (A - B) = r.val + δ ^ 2 * H + δ ^ 3 * s := by
    have hm := congrArg (fun u : ℝ => δ ^ 2 * u) hlin
    rw [mul_sub, hδsq, mul_div_cancel₀ _ ε.property.ne', ← hδsq] at hm
    linarith only [hm, show δ ^ 3 * (A - B) = δ ^ 2 * (δ * (A - B)) by ring,
      show δ ^ 2 * (H + δ * s) = δ ^ 2 * H + δ ^ 3 * s by ring]
  have heven : δ ^ 2 * (A + B) = -2 * s * X - δ ^ 2 := by
    rw [hδsq]
    cases bar <;> simp only [A, B, s, X, airySpatialCoord, airyPlusExponent, airyMinusExponent,
      Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  have hzn : ‖z‖ = δ * ‖ζ‖ := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ.le]
  have hz : ‖z‖ ≤ 1 / 2 := by
    rw [hzn]
    exact (mul_le_mul_of_nonneg_left hζ hδ.le).trans hδR
  let P : ℂ := ((A : ℂ) - B) * z - ((A : ℂ) + B) * z ^ 2 / 2 + ((A : ℂ) - B) * z ^ 3 / 3
  have htail : ‖(A : ℂ) * Complex.log (1 + z) + (B : ℂ) * Complex.log (1 - z) - P‖ ≤
      2 * (r.val + 3 * R + 2) * R ^ 4 * δ := by
    refine (airy_log_pair_cubic_bound (A : ℂ) (B : ℂ) z hz).trans ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hzn]
    have hAB := airy_scaled_exponent_bounds δ r.val R A B X H s hδ.le hδ1 r.property.le
      hs hX hH hodd heven
    calc
      _ = 2 * (δ ^ 3 * (|A| + |B|)) * ‖ζ‖ ^ 4 * δ := by ring
      _ ≤ _ := by
        have hr : 0 ≤ r.val := r.property.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hAB (by norm_num))
            (pow_le_pow_left₀ (norm_nonneg ζ) hζ 4) (by positivity) (by positivity)) hδ.le
  let Q : ℂ := (r.val : ℂ) * ζ ^ 3 / 3 + ((s * X : ℝ) : ℂ) * ζ ^ 2 + (H : ℂ) * ζ
  have hcoef : -(r.val / ε.val : ℝ) * ζ + P - Q =
      ((δ * s : ℝ) : ℂ) * ζ + ((δ ^ 2 : ℝ) : ℂ) * ζ ^ 2 / 2 +
        ((δ ^ 2 * H + δ ^ 3 * s : ℝ) : ℂ) * ζ ^ 3 / 3 := by
    have hlinC := congrArg Complex.ofReal hlin
    have hoddC := congrArg Complex.ofReal hodd
    have hevenC := congrArg Complex.ofReal heven
    push_cast at hlinC hoddC hevenC
    dsimp only [P, Q, z]
    calc
      _ = ((δ : ℂ) * ((A : ℂ) - B) - (↑(r.val / ε.val) : ℂ)) * ζ -
          ((δ : ℂ) ^ 2 * ((A : ℂ) + B)) * ζ ^ 2 / 2 +
          ((δ : ℂ) ^ 3 * ((A : ℂ) - B)) * ζ ^ 3 / 3 -
          ((r.val : ℂ) * ζ ^ 3 / 3 + ((s * X : ℝ) : ℂ) * ζ ^ 2 + (H : ℂ) * ζ) := by ring
      _ = _ := by
        push_cast
        rw [hlinC, hevenC, hoddC]
        ring
  change ‖discreteAiryPhase bar ε r n y p ζ - Q‖ ≤ _
  rw [show discreteAiryPhase bar ε r n y p ζ - Q =
        ((A : ℂ) * Complex.log (1 + z) + (B : ℂ) * Complex.log (1 - z) - P) +
          (-(r.val / ε.val : ℝ) * ζ + P - Q) by
    simp only [discreteAiryPhase, A, B, z, Complex.ofReal_intCast]
    ring, hcoef]
  refine (norm_add_le _ _).trans ((add_le_add htail
    (airy_cubic_coefficient_error δ R H s ζ hδ.le hδ1 hR hs hH hζ)).trans ?_)
  exact le_of_eq (by ring)

theorem discreteAiryPhase_compact_error (r : TASEP.Positive) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero,
      ∀ (bar : Bool) (n : ℕ+) (y p : ℤ) (ζ : ℂ),
        |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R → ‖ζ‖ ≤ R →
        ‖discreteAiryPhase bar ε r n y p ζ -
          ((r.val : ℂ) * ζ ^ 3 / 3 +
            ((if bar then -1 else 1 : ℝ) * airySpatialCoord ε y p : ℝ) * ζ ^ 2 +
              (airyHeightCoord ε r n y p : ℂ) * ζ)‖ ≤ C * Real.sqrt ε.val := by
  have hr : 0 < r.val := r.property
  refine ⟨2 * (r.val + 3 * R + 2) * R ^ 4 + (R + R ^ 2 + (R + 1) * R ^ 3), by positivity, ?_⟩
  have hmesh : Tendsto (fun ε : TASEP.Positive => Real.sqrt ε.val) positiveAtZero (𝓝 0) := by
    have h : Tendsto (Subtype.val : TASEP.Positive → ℝ) positiveAtZero (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero] using h.sqrt
  filter_upwards [hmesh.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (hmesh.mul_const R).eventually_le_const (by norm_num : (0 : ℝ) * R < 1 / 2)] with ε hδ1 hδR
  intro bar n y p ζ hX hH hζ
  exact airy_phase_error_at_mesh bar ε r n y p ζ R hR hδ1 hδR hX hH hζ

end KPZDirectedLandscape.KPZFixedPoint
