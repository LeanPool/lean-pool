/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# C19 prepared-background stability — stationary obstruction

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib. Builds on `Potential`:
`c19w`, `compFpp`, `no_common_freq`, compensation.

The common-frequency aligned rotating ansatz needs
`c19w y = y`. `Potential` showed this is impossible for
`0 < y ≤ 361`. This module sharpens that obstruction
exactly, over `Rat`:

* `c19w` is strictly increasing everywhere, negative
  below `361`, zero at `361`, positive above; no two
  distinct densities share the same `c19w` value.
* The mismatch `freqMismatch y = y - c19w y` is strictly
  positive for every `y ≤ 690` and strictly negative for
  every `y ≥ 691`. Hence any rational root of the aligned
  ansatz lies in the open bracket `(690, 691)`, and there
  is at most one. Existence over `Rat` is not proved:
  the bracket endpoints straddle, `c19w 690 < 690` and
  `691 < c19w 691`, but no rational root is exhibited.
* Derivative sign, checked rather than assumed: for
  `g(y) = c19w y - y` the secant slope of `c19w` exceeds
  `1` when both densities are `≤ 177` or both `≥ 545`,
  and is below `1` when both lie in the band
  `178 ≤ y ≤ 544`. So `g` rises, falls, then rises;
  global monotonicity of `g` is false and not claimed.
  The algebraic derivative `15*(y-361)^4/19^8` satisfies
  `wDeriv y - 1 = 2 * compFpp y`, same sign regions.
* On `(0, 361]` the mismatch exceeds `211` everywhere
  (tangent-line bound at `y = 177`, where the mismatch
  is between `214` and `215`): the obstruction there is
  not marginal.
* Compensation plus stationarity: a compensated
  stationary density forces `690 < rho < 691` and
  `690 < S0`. If `S0 ≤ 690` no compensated stationary
  state exists in this ansatz at all, and two distinct
  densities can never both be compensated stationary.

The obstruction applies to the aligned common-frequency
ansatz. The module does not address existence of a root
in a completion, non-aligned or quasiperiodic states, or
full C19 dynamics.
-/

namespace LeanPool.PreparedStability

public section

private theorem sq_eq_zero_obs {x : Rat} (h : x * x = 0) :
    x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have := sq_pos' hx
    grind

private theorem lt_of_not_le_obs {a b : Rat}
    (h : ¬ a ≤ b) : b < a := by
  rcases (Rat.le_total (a := a) (b := b)) with h1 | h1
  · exact absurd h1 h
  · by_cases he : b = a
    · subst he
      exact absurd Rat.le_refl h
    · exact Rat.lt_of_le_of_ne h1 he

private theorem le_of_not_lt_obs {a b : Rat}
    (h : ¬ a < b) : b ≤ a := by
  rcases (Rat.le_total (a := a) (b := b)) with h1 | h1
  · by_cases he : a = b
    · subst he
      exact Rat.le_refl
    · exact absurd (Rat.lt_of_le_of_ne h1 he) h
  · exact h1

private theorem pow3_mono_obs {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have h2 := sq_mono' ha h
  have hb : 0 ≤ b := Rat.le_trans ha h
  have h3 := Rat.mul_le_mul_of_nonneg_left h (sq_nonneg' b)
  have h4 := Rat.mul_le_mul_of_nonneg_right h2 ha
  have e1 : a ^ 3 = (a * a) * a := by grind
  have e2 : b ^ 3 = (b * b) * b := by grind
  rw [e1, e2]
  exact Rat.le_trans h4 h3

private theorem pow4_mono_obs {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h2 := sq_mono' ha h
  have h4 := sq_mono' (sq_nonneg' a) h2
  grind

private theorem pow4_le_of_abs_obs {x c : Rat}
    (_hc : 0 ≤ c) (h1 : -c ≤ x) (h2 : x ≤ c) :
    x ^ 4 ≤ c ^ 4 := by
  by_cases hx : 0 ≤ x
  · exact pow4_mono_obs hx h2
  · have h' : -x ≤ c := by grind
    have := pow4_mono_obs (by grind : (0 : Rat) ≤ -x) h'
    grind

/-! ## Secant slope of `c19w` -/

/-- Quartic secant factor: `v^5 - u^5 = (v - u) * factor`. -/
@[expose] def wSecantFactor (u v : Rat) : Rat :=
  u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4

/-- Secant slope of `c19w` between densities `a` and `b`:
`c19w b - c19w a = (b - a) * wSecantSlope a b`. -/
@[expose] def wSecantSlope (a b : Rat) : Rat :=
  3 * wSecantFactor (a - 361) (b - 361) / 19 ^ 8

/-- Algebraic derivative of `c19w`. No analysis is used;
this is the polynomial whose sign regions are proved. -/
@[expose] def wDeriv (y : Rat) : Rat :=
  15 * (y - 361) ^ 4 / 19 ^ 8

theorem wSecantFactor_nonneg (u v : Rat) :
    0 ≤ wSecantFactor u v := by
  unfold wSecantFactor
  have hsos : u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3
        + v ^ 4
      = ((u * u - v * v) * (u * u - v * v)
        + (u * u + u * v) * (u * u + u * v)
        + (v * v + u * v) * (v * v + u * v)) / 2
        + (u * v) * (u * v) := by grind
  have h1 := sq_nonneg' (u * u - v * v)
  have h2 := sq_nonneg' (u * u + u * v)
  have h3 := sq_nonneg' (v * v + u * v)
  have h4 := sq_nonneg' (u * v)
  grind

theorem wSecantFactor_pos {u v : Rat}
    (h : ¬ (u = 0 ∧ v = 0)) :
    0 < wSecantFactor u v := by
  have hnn := wSecantFactor_nonneg u v
  by_cases hS : wSecantFactor u v = 0
  · exfalso
    apply h
    unfold wSecantFactor at hS
    have hsos : u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2
          + u * v ^ 3 + v ^ 4
        = ((u * u - v * v) * (u * u - v * v)
          + (u * u + u * v) * (u * u + u * v)
          + (v * v + u * v) * (v * v + u * v)) / 2
          + (u * v) * (u * v) := by grind
    have h1 := sq_nonneg' (u * u - v * v)
    have h2 := sq_nonneg' (u * u + u * v)
    have h3 := sq_nonneg' (v * v + u * v)
    have h4 := sq_nonneg' (u * v)
    have hab : (u * v) * (u * v) = 0 := by grind
    have hdiff : (u * u - v * v) * (u * u - v * v) = 0 := by
      grind
    have huv : u * v = 0 := sq_eq_zero_obs hab
    have hd : u * u - v * v = 0 := sq_eq_zero_obs hdiff
    by_cases hu : u = 0
    · refine ⟨hu, ?_⟩
      have hv : v * v = 0 := by grind
      exact sq_eq_zero_obs hv
    · have hv : v = 0 := by
        by_cases hv : v = 0
        · exact hv
        · have := Rat.mul_pos (sq_pos' hu)
            (sq_pos' hv)
          grind
      have huu : u * u = 0 := by grind
      exact ⟨sq_eq_zero_obs huu, hv⟩
  · exact Rat.lt_of_le_of_ne hnn (Ne.symm hS)

theorem c19w_sub_eq (a b : Rat) :
    c19w b - c19w a = (b - a) * wSecantSlope a b := by
  unfold c19w wSecantSlope wSecantFactor LeanPool.DensityGradient.c19w
  grind

/-- Secant slope on the diagonal is the algebraic
derivative. -/
theorem wSecantSlope_self (y : Rat) :
    wSecantSlope y y = wDeriv y := by
  unfold wSecantSlope wSecantFactor wDeriv
  grind

/-- `wDeriv y - 1 = 2 * compFpp y`: the derivative-sign
threshold for `c19w y - y` is exactly the compensated
convexity threshold of `Potential`. -/
theorem wDeriv_sub_one (y : Rat) :
    wDeriv y - 1 = 2 * compFpp y := by
  unfold wDeriv compFpp LeanPool.DensityGradient.compFpp
  grind

theorem wDeriv_gt_one_low {y : Rat} (h : y ≤ 177) :
    1 < wDeriv y := by
  have h1 := wDeriv_sub_one y
  have h2 := compFpp_pos_low h
  grind

theorem wDeriv_gt_one_high {y : Rat} (h : 545 ≤ y) :
    1 < wDeriv y := by
  have h1 := wDeriv_sub_one y
  have h2 := compFpp_pos_high h
  grind

theorem wDeriv_lt_one_band {y : Rat}
    (h1 : 178 ≤ y) (h2 : y ≤ 544) :
    wDeriv y < 1 := by
  have h3 := wDeriv_sub_one y
  have h4 := compFpp_neg_band h1 h2
  grind

theorem wDeriv_361 : wDeriv 361 = 0 := by
  unfold wDeriv
  grind

private theorem wSecantFactor_ge_of_ge {u v : Rat}
    (hu : 184 ≤ u) (hv : 184 ≤ v) :
    5 * 184 ^ 4 ≤ wSecantFactor u v := by
  unfold wSecantFactor
  have hu4 : (184 : Rat) ^ 4 ≤ u ^ 4 :=
    pow4_mono_obs (by grind) hu
  have hv4 : (184 : Rat) ^ 4 ≤ v ^ 4 :=
    pow4_mono_obs (by grind) hv
  have hu3 : (184 : Rat) ^ 3 ≤ u ^ 3 :=
    pow3_mono_obs (by grind) hu
  have hv3 : (184 : Rat) ^ 3 ≤ v ^ 3 :=
    pow3_mono_obs (by grind) hv
  have hu2 : (184 : Rat) * 184 ≤ u * u :=
    sq_mono' (by grind) hu
  have hv2 : (184 : Rat) * 184 ≤ v * v :=
    sq_mono' (by grind) hv
  have m1 : (184 : Rat) ^ 4 ≤ u ^ 3 * v := by
    have s1 := Rat.mul_le_mul_of_nonneg_right hu3
      (by grind : (0 : Rat) ≤ 184)
    have s2 := Rat.mul_le_mul_of_nonneg_left hv
      (by grind : (0 : Rat) ≤ u ^ 3)
    grind
  have m2 : (184 : Rat) ^ 4 ≤ u ^ 2 * v ^ 2 := by
    have s1 := Rat.mul_le_mul_of_nonneg_right hu2
      (by grind : (0 : Rat) ≤ 184 * 184)
    have s2 := Rat.mul_le_mul_of_nonneg_left hv2
      (by grind : (0 : Rat) ≤ u * u)
    grind
  have m3 : (184 : Rat) ^ 4 ≤ u * v ^ 3 := by
    have s1 := Rat.mul_le_mul_of_nonneg_left hv3
      (by grind : (0 : Rat) ≤ 184)
    have s2 := Rat.mul_le_mul_of_nonneg_right hu
      (by grind : (0 : Rat) ≤ v ^ 3)
    grind
  grind

private theorem wSecantFactor_ge_of_le_neg {u v : Rat}
    (hu : u ≤ -184) (hv : v ≤ -184) :
    5 * 184 ^ 4 ≤ wSecantFactor u v := by
  have h := wSecantFactor_ge_of_ge
    (u := -u) (v := -v) (by grind) (by grind)
  unfold wSecantFactor at h ⊢
  grind

private theorem wSecantFactor_le_of_abs {u v : Rat}
    (hu1 : -183 ≤ u) (hu2 : u ≤ 183)
    (hv1 : -183 ≤ v) (hv2 : v ≤ 183) :
    wSecantFactor u v ≤ 5 * 183 ^ 4 := by
  unfold wSecantFactor
  have hu4 : u ^ 4 ≤ (183 : Rat) ^ 4 :=
    pow4_le_of_abs_obs (by grind) hu1 hu2
  have hv4 : v ^ 4 ≤ (183 : Rat) ^ 4 :=
    pow4_le_of_abs_obs (by grind) hv1 hv2
  have e1 : 3 * u ^ 4 + v ^ 4 - 4 * (u ^ 3 * v)
      = (u - v) * (u - v)
        * (2 * (u * u) + (u + v) * (u + v)) := by grind
  have e2 : u ^ 4 + 3 * v ^ 4 - 4 * (u * v ^ 3)
      = (u - v) * (u - v)
        * (2 * (v * v) + (u + v) * (u + v)) := by grind
  have e3 : u ^ 4 + v ^ 4 - 2 * (u ^ 2 * v ^ 2)
      = (u * u - v * v) * (u * u - v * v) := by grind
  have h1 : 0 ≤ (u - v) * (u - v)
      * (2 * (u * u) + (u + v) * (u + v)) :=
    Rat.mul_nonneg (sq_nonneg' _) (by
      have a := sq_nonneg' u
      have b := sq_nonneg' (u + v)
      grind)
  have h2 : 0 ≤ (u - v) * (u - v)
      * (2 * (v * v) + (u + v) * (u + v)) :=
    Rat.mul_nonneg (sq_nonneg' _) (by
      have a := sq_nonneg' v
      have b := sq_nonneg' (u + v)
      grind)
  have h3 := sq_nonneg' (u * u - v * v)
  grind

/-- Secant slope exceeds `1` above the band: there
`c19w y - y` is strictly increasing. -/
theorem wSecantSlope_gt_one_high {a b : Rat}
    (ha : 545 ≤ a) (hb : 545 ≤ b) :
    1 < wSecantSlope a b := by
  unfold wSecantSlope
  have h := wSecantFactor_ge_of_ge
    (u := a - 361) (v := b - 361) (by grind) (by grind)
  grind

/-- Secant slope exceeds `1` below the band: there
`c19w y - y` is strictly increasing too. -/
theorem wSecantSlope_gt_one_low {a b : Rat}
    (ha : a ≤ 177) (hb : b ≤ 177) :
    1 < wSecantSlope a b := by
  unfold wSecantSlope
  have h := wSecantFactor_ge_of_le_neg
    (u := a - 361) (v := b - 361) (by grind) (by grind)
  grind

/-- Secant slope is below `1` inside the band: there
`c19w y - y` is strictly decreasing. Global monotonicity
of `c19w y - y` therefore fails; only these three
regional statements are claimed. -/
theorem wSecantSlope_lt_one_band {a b : Rat}
    (ha1 : 178 ≤ a) (ha2 : a ≤ 544)
    (hb1 : 178 ≤ b) (hb2 : b ≤ 544) :
    wSecantSlope a b < 1 := by
  unfold wSecantSlope
  have h := wSecantFactor_le_of_abs
    (u := a - 361) (v := b - 361)
    (by grind) (by grind) (by grind) (by grind)
  grind

theorem wSecantSlope_nonneg (a b : Rat) :
    0 ≤ wSecantSlope a b := by
  unfold wSecantSlope
  have h := wSecantFactor_nonneg (a - 361) (b - 361)
  grind

theorem wSecantSlope_pos {a b : Rat}
    (h : ¬ (a = 361 ∧ b = 361)) :
    0 < wSecantSlope a b := by
  unfold wSecantSlope
  have hpos := wSecantFactor_pos
    (u := a - 361) (v := b - 361) (by
      intro hc
      apply h
      constructor <;> grind)
  grind

/-! ## Monotonicity and sign of `c19w` -/

/-- `c19w` is strictly increasing on all of `Rat`. -/
theorem c19w_strict_mono {a b : Rat} (h : a < b) :
    c19w a < c19w b := by
  have hsub := c19w_sub_eq a b
  have hslope := wSecantSlope_pos (a := a) (b := b) (by
    intro hc
    grind)
  have hprod := Rat.mul_pos (by grind : (0 : Rat) < b - a)
    hslope
  grind

theorem c19w_mono {a b : Rat} (h : a ≤ b) :
    c19w a ≤ c19w b := by
  by_cases he : a = b
  · subst he
    exact Rat.le_refl
  · have hlt := Rat.lt_of_le_of_ne h he
    have := c19w_strict_mono hlt
    grind

/-- No two distinct densities share a restoring
coefficient: a common `c19w` value forces equal
densities. -/
theorem c19w_injective {a b : Rat}
    (h : c19w a = c19w b) : a = b := by
  rcases (Rat.le_total (a := a) (b := b)) with h1 | h1
  · by_cases he : a = b
    · exact he
    · have hlt := Rat.lt_of_le_of_ne h1 he
      have := c19w_strict_mono hlt
      grind
  · by_cases he : b = a
    · exact he.symm
    · have hlt := Rat.lt_of_le_of_ne h1 he
      have := c19w_strict_mono hlt
      grind

theorem c19w_361 : c19w 361 = 0 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

/-- At zero density the restoring coefficient is exactly
`-1083`, since `361 = 19^2`. -/
theorem c19w_zero : c19w 0 = -1083 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

theorem c19w_neg_of_lt {y : Rat} (h : y < 361) :
    c19w y < 0 := by
  have := c19w_strict_mono h
  rw [c19w_361] at this
  exact this

theorem c19w_pos_of_gt {y : Rat} (h : 361 < y) :
    0 < c19w y := by
  have := c19w_strict_mono h
  rw [c19w_361] at this
  exact this

theorem c19w_nonneg_of_ge {y : Rat} (h : 361 ≤ y) :
    0 ≤ c19w y := by
  have := c19w_mono h
  rw [c19w_361] at this
  exact this

theorem c19w_neg_iff {y : Rat} :
    c19w y < 0 ↔ y < 361 := by
  constructor
  · intro h
    by_cases hc : y < 361
    · exact hc
    · have hge : 361 ≤ y := by
        rcases (Rat.le_total (a := y) (b := 361)) with h1 | h1
        · by_cases he : y = 361
          · subst he; exact Rat.le_refl
          · exact absurd (Rat.lt_of_le_of_ne h1 he) hc
        · exact h1
      have := c19w_nonneg_of_ge hge
      grind
  · exact c19w_neg_of_lt

theorem c19w_pos_iff {y : Rat} :
    0 < c19w y ↔ 361 < y := by
  constructor
  · intro h
    by_cases hc : 361 < y
    · exact hc
    · have hle : y ≤ 361 := by
        rcases (Rat.le_total (a := y) (b := 361)) with h1 | h1
        · exact h1
        · by_cases he : 361 = y
          · subst he; exact Rat.le_refl
          · exact absurd (Rat.lt_of_le_of_ne h1 he) hc
      have := c19w_nonpos hle
      grind
  · exact c19w_pos_of_gt

theorem c19w_eq_zero_iff {y : Rat} :
    c19w y = 0 ↔ y = 361 := by
  constructor
  · intro h
    have := c19w_injective (a := y) (b := 361) (by
      rw [h, c19w_361])
    exact this
  · intro h
    subst h
    exact c19w_361

/-! ## Exact evaluations near the bracket -/

theorem c19w_177_exact :
    c19w 177 = -632718262272 / 16983563041 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

theorem c19w_177_bounds :
    -38 < c19w 177 ∧ c19w 177 < -37 := by
  rw [c19w_177_exact]
  constructor <;> grind

theorem c19w_545_exact :
    c19w 545 = 632718262272 / 16983563041 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

theorem c19w_545_bounds :
    37 < c19w 545 ∧ c19w 545 < 38 := by
  rw [c19w_545_exact]
  constructor <;> grind

/-- Just below the root bracket: `c19w 690` is between
`680` and `681`, still below `690`. -/
theorem c19w_690_exact :
    c19w 690 = 11563804597947 / 16983563041 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

theorem c19w_690_bounds :
    680 < c19w 690 ∧ c19w 690 < 681 := by
  rw [c19w_690_exact]
  constructor <;> grind

theorem c19w_690_lt : c19w 690 < 690 := by
  have h := c19w_690_bounds
  grind

/-- Just above the root bracket: `c19w 691` is between
`691` and `692`, already above `691`. The common-
frequency equation straddles between `690` and `691`. -/
theorem c19w_691_exact :
    c19w 691 = 11740617900000 / 16983563041 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

theorem c19w_691_bounds :
    691 < c19w 691 ∧ c19w 691 < 692 := by
  rw [c19w_691_exact]
  constructor <;> grind

theorem c19w_691_gt : 691 < c19w 691 :=
  c19w_691_bounds.1

/-! ## Frequency mismatch -/

/-- Frequency mismatch `y - c19w y`: zero exactly at a
common-frequency root, positive where the density
exceeds its restoring coefficient. -/
@[expose] def freqMismatch (y : Rat) : Rat :=
  y - c19w y

theorem freqMismatch_eq_zero_iff {y : Rat} :
    freqMismatch y = 0 ↔ c19w y = y := by
  unfold freqMismatch
  constructor <;> intro h <;> grind

theorem freqMismatch_sub (a b : Rat) :
    freqMismatch b - freqMismatch a
      = (b - a) * (1 - wSecantSlope a b) := by
  unfold freqMismatch
  have h := c19w_sub_eq a b
  grind

/-- Mismatch strictly decreases above the band. -/
theorem freqMismatch_anti_high {a b : Rat}
    (ha : 545 ≤ a) (h : a < b) :
    freqMismatch b < freqMismatch a := by
  have hsub := freqMismatch_sub a b
  have hslope := wSecantSlope_gt_one_high ha
    (Rat.le_trans ha (Rat.le_of_lt h))
  have hprod := Rat.mul_pos (by grind : (0 : Rat) < b - a)
    (by grind : (0 : Rat) < wSecantSlope a b - 1)
  grind

/-- Mismatch strictly decreases below the band as well:
it falls from `1083` at `y = 0` toward its minimum near
the band edge. -/
theorem freqMismatch_anti_low {a b : Rat}
    (hb : b ≤ 177) (h : a < b) :
    freqMismatch b < freqMismatch a := by
  have hsub := freqMismatch_sub a b
  have hslope := wSecantSlope_gt_one_low
    (Rat.le_trans (Rat.le_of_lt h) hb) hb
  have hprod := Rat.mul_pos (by grind : (0 : Rat) < b - a)
    (by grind : (0 : Rat) < wSecantSlope a b - 1)
  grind

/-- Mismatch strictly increases inside the band. This
sign change of the mismatch slope is exactly why global
monotonicity of `c19w y - y` cannot be claimed. -/
theorem freqMismatch_mono_band {a b : Rat}
    (ha1 : 178 ≤ a) (hb2 : b ≤ 544) (h : a < b) :
    freqMismatch a < freqMismatch b := by
  have hsub := freqMismatch_sub a b
  have hslope := wSecantSlope_lt_one_band ha1
    (Rat.le_trans (Rat.le_of_lt h) hb2)
    (Rat.le_trans ha1 (Rat.le_of_lt h)) hb2
  have hprod := Rat.mul_pos (by grind : (0 : Rat) < b - a)
    (by grind : (0 : Rat) < 1 - wSecantSlope a b)
  grind

theorem freqMismatch_361 : freqMismatch 361 = 361 := by
  unfold freqMismatch
  rw [c19w_361]
  grind

theorem freqMismatch_zero : freqMismatch 0 = 1083 := by
  unfold freqMismatch
  rw [c19w_zero]
  grind

theorem freqMismatch_177_bounds :
    214 < freqMismatch 177 ∧ freqMismatch 177 < 215 := by
  unfold freqMismatch
  rw [c19w_177_exact]
  constructor <;> grind

theorem freqMismatch_690_bounds :
    9 < freqMismatch 690 ∧ freqMismatch 690 < 10 := by
  unfold freqMismatch
  rw [c19w_690_exact]
  constructor <;> grind

theorem freqMismatch_691_bounds :
    -1 < freqMismatch 691 ∧ freqMismatch 691 < 0 := by
  unfold freqMismatch
  rw [c19w_691_exact]
  constructor <;> grind

/-- Mismatch at the clock density exceeds `236`. -/
theorem c19w_clock_exact :
    c19w (2289 / 10)
      = -12068001147331803 / 1698356304100000 := by
  unfold c19w LeanPool.DensityGradient.c19w
  grind

theorem freqMismatch_clock_bounds :
    236 < freqMismatch (2289 / 10)
      ∧ freqMismatch (2289 / 10) < 237 := by
  unfold freqMismatch
  rw [c19w_clock_exact]
  constructor <;> grind

/-- Mismatch is positive at every density up to `361`,
including nonpositive densities: for `y < 0` the
sixth-order term dominates and `c19w y` falls faster
than `y`. -/
theorem freqMismatch_pos_of_le_361 {y : Rat}
    (h : y ≤ 361) : 0 < freqMismatch y := by
  by_cases hy : 0 < y
  · unfold freqMismatch
    have hw := c19w_nonpos h
    grind
  · -- `t = 361 - y ≥ 361`, and `3*t^5/19^8 ≥ 3*t`, so the
    -- mismatch `361 - t + 3*t^5/19^8 ≥ 361 + 2*t > 0`.
    have hy0 : y ≤ 0 := le_of_not_lt_obs hy
    have ht : 361 ≤ 361 - y := by grind
    have htpos : (0 : Rat) < 361 - y := by grind
    have hsq : (361 : Rat) * 361
        ≤ (361 - y) * (361 - y) :=
      sq_mono' (by grind) ht
    have h4 : (19 : Rat) ^ 8 ≤ (361 - y) ^ 4 := by
      have h44 := sq_mono' (sq_nonneg' (361 : Rat)) hsq
      grind
    have hdom : 0 ≤ (361 - y) * ((361 - y) ^ 4 - 19 ^ 8) :=
      Rat.mul_nonneg (by grind) (by grind)
    unfold freqMismatch c19w LeanPool.DensityGradient.c19w
    grind

/-- Mismatch is positive at every density up to `690`:
below `361` by the previous theorem, up to `545`
because `c19w` is still below `38` there, and from
`545` to `690` because the mismatch strictly decreases
to its still-positive value at `690`. -/
theorem freqMismatch_pos_of_le_690 {y : Rat}
    (h : y ≤ 690) : 0 < freqMismatch y := by
  by_cases h1 : y ≤ 361
  · exact freqMismatch_pos_of_le_361 h1
  · by_cases h2 : y ≤ 545
    · unfold freqMismatch
      have hw : c19w y ≤ c19w 545 := c19w_mono h2
      have hb := c19w_545_bounds
      grind
    · by_cases h3 : y = 690
      · subst h3
        have hb := freqMismatch_690_bounds
        grind
      · have hlt : y < 690 := Rat.lt_of_le_of_ne h h3
        have hanti := freqMismatch_anti_high
          (a := y) (b := 690) (by grind) hlt
        have hb := freqMismatch_690_bounds
        grind

/-- Mismatch is negative at every density from `691`
up: it strictly decreases from its negative value at
`691`. -/
theorem freqMismatch_neg_of_ge_691 {y : Rat}
    (h : 691 ≤ y) : freqMismatch y < 0 := by
  by_cases h3 : y = 691
  · subst h3
    have hb := freqMismatch_691_bounds
    grind
  · have hlt : 691 < y := by
      rcases (Rat.le_total (a := 691) (b := y)) with h1 | h1
      · exact Rat.lt_of_le_of_ne h1 (Ne.symm h3)
      · grind
    have hanti := freqMismatch_anti_high
      (a := 691) (b := y) (by grind) hlt
    have hb := freqMismatch_691_bounds
    grind

/-- Uniform mismatch lower bound on `(0, 361]`: the
mismatch exceeds `211` everywhere there. Proof is the
tangent line at `t = 184` (density `177`) for the convex
term `3*t^5/19^8`, with an exact square remainder. -/
theorem freqMismatch_gt_211 {y : Rat}
    (_h1 : 0 < y) (_h2 : y ≤ 361) :
    211 < freqMismatch y := by
  have ht : (0 : Rat) ≤ 361 - y := by grind
  have hrem : 0 ≤ (3 / 19 ^ 8)
      * ((361 - y - 184) * (361 - y - 184))
      * ((361 - y) ^ 3 + 2 * 184 * (361 - y) ^ 2
        + 3 * 184 ^ 2 * (361 - y) + 4 * 184 ^ 3) := by
    apply Rat.mul_nonneg
    · apply Rat.mul_nonneg (by grind)
      exact sq_nonneg' _
    · have a1 : 0 ≤ (361 - y) ^ 3 := by
        have hsq := sq_nonneg' (361 - y)
        have := Rat.mul_nonneg ht hsq
        grind
      have a2 : 0 ≤ (361 - y) ^ 2 := by
        have := sq_nonneg' (361 - y)
        grind
      grind
  have hlin : 0 ≤ (361 - y)
      * (15 * 184 ^ 4 / 19 ^ 8 - 1) :=
    Rat.mul_nonneg ht (by grind)
  unfold freqMismatch c19w LeanPool.DensityGradient.c19w
  grind

/-- Pointwise mismatch bound on `(0, 361]`: mismatch is
at least the density itself, since `c19w y ≤ 0` there. -/
theorem freqMismatch_ge_self {y : Rat} (h : y ≤ 361) :
    y ≤ freqMismatch y := by
  unfold freqMismatch
  have hw := c19w_nonpos h
  grind

/-! ## Root bracket and uniqueness -/

/-- Any common-frequency root exceeds `690`. This
strengthens `no_common_freq` from `(0, 361]` to all
densities up to `690`, negative ones included. -/
theorem common_freq_gt_690 {y : Rat}
    (h : c19w y = y) : 690 < y := by
  by_cases hc : 690 < y
  · exact hc
  · have hle : y ≤ 690 := by
      rcases (Rat.le_total (a := y) (b := 690)) with h1 | h1
      · exact h1
      · by_cases he : 690 = y
        · subst he; exact Rat.le_refl
        · exact absurd (Rat.lt_of_le_of_ne h1 he) hc
    have hpos := freqMismatch_pos_of_le_690 hle
    unfold freqMismatch at hpos
    grind

/-- Any common-frequency root is below `691`. -/
theorem common_freq_lt_691 {y : Rat}
    (h : c19w y = y) : y < 691 := by
  by_cases hc : y < 691
  · exact hc
  · have hge : 691 ≤ y := by
      rcases (Rat.le_total (a := 691) (b := y)) with h1 | h1
      · exact h1
      · by_cases he : y = 691
        · subst he; exact Rat.le_refl
        · exact absurd (Rat.lt_of_le_of_ne h1 he) hc
    have hneg := freqMismatch_neg_of_ge_691 hge
    unfold freqMismatch at hneg
    grind

/-- Root bracket: any common-frequency root lies in
`(690, 691)`. Existence is not claimed. -/
theorem common_freq_bracket {y : Rat}
    (h : c19w y = y) : 690 < y ∧ y < 691 :=
  ⟨common_freq_gt_690 h, common_freq_lt_691 h⟩

theorem no_common_freq_of_le_690 {y : Rat}
    (h : y ≤ 690) : c19w y ≠ y := by
  intro he
  have := common_freq_gt_690 he
  grind

theorem no_common_freq_of_ge_691 {y : Rat}
    (h : 691 ≤ y) : c19w y ≠ y := by
  intro he
  have := common_freq_lt_691 he
  grind

/-- At most one common-frequency root anywhere: two
roots both lie above `545`, where the mismatch strictly
decreases, so they cannot both have mismatch zero. -/
theorem common_freq_unique {a b : Rat}
    (ha : c19w a = a) (hb : c19w b = b) : a = b := by
  have ha690 := common_freq_gt_690 ha
  have hb690 := common_freq_gt_690 hb
  rcases (Rat.le_total (a := a) (b := b)) with h1 | h1
  · by_cases he : a = b
    · exact he
    · have hlt := Rat.lt_of_le_of_ne h1 he
      have hanti := freqMismatch_anti_high
        (a := a) (b := b) (by grind) hlt
      unfold freqMismatch at hanti
      grind
  · by_cases he : b = a
    · exact he.symm
    · have hlt := Rat.lt_of_le_of_ne h1 he
      have hanti := freqMismatch_anti_high
        (a := b) (b := a) (by grind) hlt
      unfold freqMismatch at hanti
      grind

/-! ## Two-density step obstruction, strengthened -/

/-- Two distinct densities can never both satisfy the
common-frequency condition, at any densities whatsoever.
A two-density step background in this ansatz is
impossible unless the step is trivial. -/
theorem no_two_common_freq {a b : Rat} (h : a ≠ b) :
    ¬ (c19w a = a ∧ c19w b = b) := by
  intro hc
  exact h (common_freq_unique hc.1 hc.2)

/-- Both densities of a step inside `(0, 361]` miss the
common frequency by more than `211` each, `422` total:
the step obstruction there is quantitatively large. -/
theorem two_density_mismatch_sum {y1 y2 : Rat}
    (h1 : 0 < y1) (h2 : y1 ≤ 361)
    (h3 : 0 < y2) (h4 : y2 ≤ 361) :
    422 < freqMismatch y1 + freqMismatch y2 := by
  have a := freqMismatch_gt_211 h1 h2
  have b := freqMismatch_gt_211 h3 h4
  grind

/-- A step straddling `361`, with the upper density at
most `690`, still has positive mismatch on both sides:
neither side can be common-frequency stationary. -/
theorem step_across_361_mismatch {y1 y2 : Rat}
    (h1 : y1 ≤ 361) (_h2 : 361 < y2) (h3 : y2 ≤ 690) :
    0 < freqMismatch y1 ∧ 0 < freqMismatch y2
      ∧ c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 := by
  refine ⟨freqMismatch_pos_of_le_361 h1,
    freqMismatch_pos_of_le_690 h3, ?_, ?_⟩
  · exact no_common_freq_of_le_690 (by grind)
  · exact no_common_freq_of_le_690 h3

/-- If two densities both were common-frequency roots,
both would lie in `(690, 691)` and be equal: the step
collapses to a single density in the bracket. -/
theorem two_common_freq_collapse {a b : Rat}
    (ha : c19w a = a) (hb : c19w b = b) :
    a = b ∧ 690 < a ∧ a < 691 ∧ 690 < b ∧ b < 691 := by
  have hba := common_freq_bracket ha
  have hbb := common_freq_bracket hb
  exact ⟨common_freq_unique ha hb, hba.1, hba.2,
    hbb.1, hbb.2⟩

/-! ## Compensation plus stationarity -/

/-- Compensation plus stationarity is impossible at any
density in `(0, 361]`, whatever the compensation level
and compensating population. -/
theorem compensated_stationary_impossible_low
    {S0 rho p : Rat}
    (_hcomp : rho + p = S0) (_hp : 0 ≤ p)
    (h1 : 0 < rho) (h2 : rho ≤ 361)
    (hstat : c19w rho = rho) : False :=
  no_common_freq h1 h2 hstat

/-- Compensation plus stationarity forces the density
into the bracket `(690, 691)`, forces `S0 > 690`, and
bounds the compensating population by `S0 - 690`. -/
theorem compensated_stationary_forces {S0 rho p : Rat}
    (hcomp : rho + p = S0) (hp : 0 ≤ p)
    (hstat : c19w rho = rho) :
    690 < rho ∧ rho < 691 ∧ 690 < S0
      ∧ p < S0 - 690 := by
  have hb := common_freq_bracket hstat
  refine ⟨hb.1, hb.2, by grind, by grind⟩

/-- If the compensation level is at most `690`, no
compensated stationary state exists in this ansatz. -/
theorem no_compensated_stationary_of_S0_le
    {S0 rho p : Rat}
    (hS : S0 ≤ 690) (hcomp : rho + p = S0) (hp : 0 ≤ p) :
    c19w rho ≠ rho := by
  intro hstat
  have h := compensated_stationary_forces hcomp hp hstat
  grind

/-- Splitting-stable and stationary at once is
impossible at low density: the convex region `rho ≤ 177`
admits no common-frequency root. Stability and
stationarity pull to opposite ends of the density axis
in this ansatz. -/
theorem stable_and_stationary_impossible_low
    {rho : Rat} (h1 : 0 < rho) (h2 : rho ≤ 177) :
    c19w rho ≠ rho :=
  no_common_freq h1 (by grind)

/-- Two distinct compensated densities, sharing a
compensation level or not, can never both be
common-frequency stationary. -/
theorem no_two_compensated_stationary
    {S0 T0 y1 y2 p1 p2 : Rat}
    (_h1 : y1 + p1 = S0) (_hp1 : 0 ≤ p1)
    (_h2 : y2 + p2 = T0) (_hp2 : 0 ≤ p2)
    (hne : y1 ≠ y2) :
    ¬ (c19w y1 = y1 ∧ c19w y2 = y2) :=
  no_two_common_freq hne

/-- A compensated stationary pair collapses: equal
densities, both in the bracket, both compensation
levels above `690`. -/
theorem compensated_stationary_pair_collapse
    {S0 T0 y1 y2 p1 p2 : Rat}
    (h1 : y1 + p1 = S0) (hp1 : 0 ≤ p1)
    (h2 : y2 + p2 = T0) (hp2 : 0 ≤ p2)
    (hs1 : c19w y1 = y1) (hs2 : c19w y2 = y2) :
    y1 = y2 ∧ 690 < y1 ∧ y1 < 691
      ∧ 690 < S0 ∧ 690 < T0 := by
  have f1 := compensated_stationary_forces h1 hp1 hs1
  have f2 := compensated_stationary_forces h2 hp2 hs2
  exact ⟨common_freq_unique hs1 hs2, f1.1, f1.2.1,
    f1.2.2.1, f2.2.2.1⟩

end

end LeanPool.PreparedStability
