/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The action to a point, as a function of the point

`lowerAction f y x` is the action of the lower parabola from `F = (0, f)` to the point `(y, x)`:
Hamilton's characteristic function of the problem. Inside the bounding parabola `y² = 4fx` its
gradient has the length `√x` (`slope_le`), so that it calibrates the lower parabola. The file also
gives the closed forms of the actions of the two parabolas, and compares the upper one with the
broken line.
-/

@[expose] public section

open Real Set

namespace LeastActionProjectile

/-- The distance from `F`, at the depth `f`, to the point at the distance `y` and the depth `x`. -/
noncomputable def chord (f y x : ℝ) : ℝ := √(y ^ 2 + (x - f) ^ 2)

/-- The action of the lower parabola from `F` to the point `(y, x)`. -/
noncomputable def lowerAction (f y x : ℝ) : ℝ :=
  ((f + x + chord f y x) ^ (3 / 2 : ℝ) - (f + x - chord f y x) ^ (3 / 2 : ℝ)) / (3 * √2)

/-- The action of the upper parabola from `F` to the point `(y, x)`. -/
noncomputable def upperAction (f y x : ℝ) : ℝ :=
  ((f + x + chord f y x) ^ (3 / 2 : ℝ) + (f + x - chord f y x) ^ (3 / 2 : ℝ)) / (3 * √2)

/-- The action of the broken line: up, along the horizontal, down. -/
noncomputable def brokenAction (f h : ℝ) : ℝ := 2 / 3 * (f ^ (3 / 2 : ℝ) + h ^ (3 / 2 : ℝ))

theorem chord_sq (f y x : ℝ) : chord f y x ^ 2 = y ^ 2 + (x - f) ^ 2 := sq_sqrt (by positivity)

theorem chord_nonneg (f y x : ℝ) : 0 ≤ chord f y x := sqrt_nonneg _

/-- Inside the bounding parabola, or on it, the chord is at most `f + x`. -/
theorem chord_le {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 ≤ 4 * f * x) :
    chord f y x ≤ f + x := by
  refine sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

theorem chord_lt {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 < 4 * f * x) :
    chord f y x < f + x := by
  refine (sqrt_lt' (by positivity)).2 (by nlinarith)

theorem chord_boundary {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 = 4 * f * x) :
    chord f y x = f + x := by
  rw [chord, show y ^ 2 + (x - f) ^ 2 = (f + x) ^ 2 by rw [hD]; ring, sqrt_sq (by positivity)]

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]; norm_num

/-- `√(fh - gg)` is half the product of `√(s + c)` and `√(s - c)`. -/
theorem sqrt_mul {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) :
    √(f + h + chord f (2 * g) h) * √(f + h - chord f (2 * g) h) = 2 * √(f * h - g ^ 2) := by
  have hc := chord_nonneg f (2 * g) h
  rw [← Real.sqrt_mul (by positivity), show (f + h + chord f (2 * g) h) *
    (f + h - chord f (2 * g) h) = 2 ^ 2 * (f * h - g ^ 2) by
      linear_combination -chord_sq f (2 * g) h, Real.sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

/-- The action of the upper parabola in closed form, with `√(fh - gg)`. -/
theorem upperAction_eq {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : g ^ 2 ≤ f * h) :
    upperAction f (2 * g) h =
      2 / 3 * (f + h - √(f * h - g ^ 2)) * √(f + h + 2 * √(f * h - g ^ 2)) := by
  have hc := chord_nonneg f (2 * g) h
  have hle := chord_le (y := 2 * g) hf hh.le (by nlinarith)
  have hm := sqrt_mul (g := g) hf hh
  have hp : 0 ≤ f + h + chord f (2 * g) h := by positivity
  have hq : 0 ≤ f + h - chord f (2 * g) h := by linarith
  rw [upperAction, rpow_three_halves hp, rpow_three_halves hq]
  have hu := sq_sqrt hp
  have hw := sq_sqrt hq
  have hu0 := sqrt_nonneg (f + h + chord f (2 * g) h)
  have hw0 := sqrt_nonneg (f + h - chord f (2 * g) h)
  generalize √(f + h + chord f (2 * g) h) = u at *
  generalize √(f + h - chord f (2 * g) h) = w at *
  generalize √(f * h - g ^ 2) = r at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have hs : √(f + h + 2 * r) = (u + w) / √2 := by
    rw [show f + h + 2 * r = ((u + w) / √2) ^ 2 by
      rw [div_pow, h2]; linear_combination -(1 / 2) * hu - (1 / 2) * hw - hm]
    exact sqrt_sq (by positivity)
  rw [hs]
  field_simp
  linear_combination (u + w) * (hu + hw - hm)

/-- The action of the lower parabola in closed form, with `√(fh - gg)`. -/
theorem lowerAction_eq {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : g ^ 2 ≤ f * h) :
    lowerAction f (2 * g) h =
      2 / 3 * (f + h + √(f * h - g ^ 2)) * √(f + h - 2 * √(f * h - g ^ 2)) := by
  have hc := chord_nonneg f (2 * g) h
  have hle := chord_le (y := 2 * g) hf hh.le (by nlinarith)
  have hm := sqrt_mul (g := g) hf hh
  have hp : 0 ≤ f + h + chord f (2 * g) h := by positivity
  have hq : 0 ≤ f + h - chord f (2 * g) h := by linarith
  rw [lowerAction, rpow_three_halves hp, rpow_three_halves hq]
  have hu := sq_sqrt hp
  have hw := sq_sqrt hq
  have huw : √(f + h - chord f (2 * g) h) ≤ √(f + h + chord f (2 * g) h) :=
    sqrt_le_sqrt (by linarith)
  generalize √(f + h + chord f (2 * g) h) = u at *
  generalize √(f + h - chord f (2 * g) h) = w at *
  generalize √(f * h - g ^ 2) = r at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have hs : √(f + h - 2 * r) = (u - w) / √2 := by
    rw [show f + h - 2 * r = ((u - w) / √2) ^ 2 by
      rw [div_pow, h2]; linear_combination -(1 / 2) * hu - (1 / 2) * hw + hm]
    exact sqrt_sq (div_nonneg (by linarith) (by positivity))
  rw [hs]
  field_simp
  linear_combination (u - w) * (hu + hw + hm)

/-- On the bounding parabola the two parabolas coincide, with the action `2/3 (f + x)^(3/2)`. -/
theorem lowerAction_boundary {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 = 4 * f * x) :
    lowerAction f y x = 2 / 3 * (f + x) ^ (3 / 2 : ℝ) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  rw [lowerAction, chord_boundary hf hx hD, sub_self, zero_rpow (by norm_num), sub_zero,
    show f + x + (f + x) = 2 * (f + x) by ring, mul_rpow (by norm_num) (by positivity),
    rpow_three_halves (x := 2) (by norm_num)]
  field_simp
  linear_combination h2

theorem lowerAction_start {f : ℝ} : lowerAction f 0 f = 0 := by simp [lowerAction, chord]

/-- The derivative of `lowerAction` at the point `(y, x)`, in the direction `(y', x')`. -/
noncomputable def slope (f y x y' x' : ℝ) : ℝ :=
  (√(f + x + chord f y x) * (x' + (y * y' + (x - f) * x') / chord f y x) -
    √(f + x - chord f y x) * (x' - (y * y' + (x - f) * x') / chord f y x)) / (2 * √2)

/-- The derivative of `lowerAction` along a curve. -/
theorem hasDerivWithinAt_lowerAction {f : ℝ} {y x : ℝ → ℝ} {y' x' t : ℝ} {s : Set ℝ}
    (hf : 0 < f) (hx : 0 < x t)
    (hD : y t ^ 2 < 4 * f * x t) (hF : 0 < chord f (y t) (x t))
    (hy : HasDerivWithinAt y y' s t) (hx' : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun s ↦ lowerAction f (y s) (x s)) (slope f (y t) (x t) y' x') s t := by
  have hpos : y t ^ 2 + (x t - f) ^ 2 ≠ 0 := by
    intro h0
    rw [chord, h0, sqrt_zero] at hF
    exact lt_irrefl _ hF
  have hc : HasDerivWithinAt (fun s ↦ chord f (y s) (x s))
      ((y t * y' + (x t - f) * x') / chord f (y t) (x t)) s t := by
    have := ((hy.pow 2).add ((hx'.sub_const f).pow 2)).sqrt hpos
    refine this.congr_deriv ?_
    simp only [chord, Pi.add_apply, Pi.pow_apply] at hF ⊢
    field_simp
    push_cast
    simp only [pow_one]
    ring
  have hlt := chord_lt hf hx.le hD
  have h1 := ((hx'.const_add f).add hc).rpow_const (p := 3 / 2) (Or.inr (by norm_num))
  have h2 := ((hx'.const_add f).sub hc).rpow_const (p := 3 / 2) (Or.inr (by norm_num))
  refine ((h1.sub h2).div_const (3 * √2)).congr_deriv ?_
  simp only [slope, Pi.add_apply, Pi.sub_apply, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    ← sqrt_eq_rpow]
  have h20 : √2 ≠ 0 := by positivity
  generalize (y t * y' + (x t - f) * x') / chord f (y t) (x t) = z
  field_simp

/-- The gradient of `lowerAction` has the length `√x` (the eikonal equation of the problem): along a
curve its derivative is at most `√x` times the speed. -/
theorem slope_le {f y x y' x' : ℝ} (hf : 0 < f) (hx : 0 < x) (hD : y ^ 2 < 4 * f * x)
    (hF : 0 < chord f y x) :
    slope f y x y' x' ≤ √x * √(y' ^ 2 + x' ^ 2) := by
  unfold slope
  have hlt := chord_lt hf hx.le hD
  have hsq := chord_sq f y x
  rw [← Real.sqrt_mul hx.le]
  refine le_sqrt_of_sq_le ?_
  have hu := sq_sqrt (show 0 ≤ f + x + chord f y x by positivity)
  have hw := sq_sqrt (show 0 ≤ f + x - chord f y x by linarith)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  generalize chord f y x = c at *
  generalize √(f + x + c) = u at *
  generalize √(f + x - c) = w at *
  -- the gradient `(p, q)`, along `x` and `y`
  obtain ⟨p, hp⟩ : ∃ p, p = ((u - w) + (u + w) * ((x - f) / c)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (u + w) * (y / c) := ⟨_, rfl⟩
  have hn : (y / c) ^ 2 + ((x - f) / c) ^ 2 = 1 := by
    field_simp; linear_combination -hsq
  have hgrad : p ^ 2 + q ^ 2 = 8 * x := by
    have hcc : c * ((x - f) / c) = x - f := by field_simp
    rw [hp, hq]
    linear_combination (u + w) ^ 2 * hn + (2 + 2 * ((x - f) / c)) * hu +
      (2 - 2 * ((x - f) / c)) * hw + 4 * hcc
  have hval : (u * (x' + (y * y' + (x - f) * x') / c) -
      w * (x' - (y * y' + (x - f) * x') / c)) = p * x' + q * y' := by
    rw [hp, hq]; field_simp; ring
  rw [hval, div_pow, mul_pow, h2, div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (p * y' - q * x')]

theorem continuousOn_lowerAction_comp {f : ℝ} {y x : ℝ → ℝ} {s : Set ℝ} (hy : ContinuousOn y s)
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ lowerAction f (y t) (x t)) s := by
  have hc : ContinuousOn (fun t ↦ chord f (y t) (x t)) s :=
    ((hy.pow 2).add ((hx.sub continuousOn_const).pow 2)).sqrt
  have hs : ContinuousOn (fun t ↦ f + x t) s := continuousOn_const.add hx
  exact (((hs.add hc).rpow_const fun _ _ ↦ Or.inr (by norm_num)).sub
    ((hs.sub hc).rpow_const fun _ _ ↦ Or.inr (by norm_num))).div_const _

/-- **The upper parabola is never the least**: the broken line has a smaller action. -/
theorem brokenAction_lt_upperAction {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg0 : g ≠ 0)
    (hg : g ^ 2 ≤ f * h) :
    brokenAction f h < upperAction f (2 * g) h := by
  have hc := chord_nonneg f (2 * g) h
  have hle := chord_le (y := 2 * g) hf hh.le (by nlinarith)
  have hsq := chord_sq f (2 * g) h
  have hg2 : 0 < g ^ 2 := by positivity
  have hm := sqrt_mul (g := g) hf hh
  have hp : 0 ≤ f + h + chord f (2 * g) h := by positivity
  have hq : 0 ≤ f + h - chord f (2 * g) h := by linarith
  have hr : √(f * h - g ^ 2) < √f * √h := by
    rw [← Real.sqrt_mul hf.le]
    exact sqrt_lt_sqrt (by linarith) (by linarith)
  have hr0 := sqrt_nonneg (f * h - g ^ 2)
  rw [brokenAction, upperAction, rpow_three_halves hp, rpow_three_halves hq,
    rpow_three_halves hf.le,
    rpow_three_halves hh.le]
  have hu := sq_sqrt hp
  have hw := sq_sqrt hq
  have hu0 := sqrt_nonneg (f + h + chord f (2 * g) h)
  have hw0 := sqrt_nonneg (f + h - chord f (2 * g) h)
  have ha := sq_sqrt hf.le
  have hb := sq_sqrt hh.le
  have ha0 := sqrt_pos.2 hf
  have hb0 := sqrt_pos.2 hh
  generalize √(f + h + chord f (2 * g) h) = u at *
  generalize √(f + h - chord f (2 * g) h) = w at *
  generalize √(f * h - g ^ 2) = r at *
  generalize √f = a at *
  generalize √h = b at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : 0 < √2 := by positivity
  rw [lt_div_iff₀ (by positivity)]
  -- both sides are positive: compare the squares
  have hsum : u ^ 2 + w ^ 2 = 2 * (a ^ 2 + b ^ 2) := by rw [hu, hw, ha, hb]; ring
  have hR : (u ^ 3 + w ^ 3) ^ 2 = 8 * (a ^ 2 + b ^ 2 + 2 * r) * (a ^ 2 + b ^ 2 - r) ^ 2 := by
    have e1 : (u + w) ^ 2 = 2 * (a ^ 2 + b ^ 2) + 4 * r := by linear_combination hsum + 2 * hm
    have e2 : u ^ 2 - u * w + w ^ 2 = 2 * (a ^ 2 + b ^ 2) - 2 * r := by
      linear_combination hsum - hm
    calc (u ^ 3 + w ^ 3) ^ 2 = (u + w) ^ 2 * (u ^ 2 - u * w + w ^ 2) ^ 2 := by ring
      _ = _ := by rw [e1, e2]; ring
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [hR, show (2 / 3 * (a ^ 3 + b ^ 3) * (3 * √2)) ^ 2 =
    4 * √2 ^ 2 * (a ^ 3 + b ^ 3) ^ 2 by ring, h2]
  have hk : (a ^ 2 + b ^ 2 + 2 * r) * (a ^ 2 + b ^ 2 - r) ^ 2 - (a ^ 3 + b ^ 3) ^ 2 =
      (a * b - r) * (3 * (a ^ 2 + b ^ 2) * (a * b + r) -
        2 * ((a * b) ^ 2 + a * b * r + r ^ 2)) := by ring
  have hpos : 0 < (a * b - r) * (3 * (a ^ 2 + b ^ 2) * (a * b + r) -
      2 * ((a * b) ^ 2 + a * b * r + r ^ 2)) := by
    refine mul_pos (by linarith) ?_
    have hab : 0 < a * b := by positivity
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (add_nonneg hab.le hr0), mul_nonneg hab.le hr0,
      mul_nonneg hr0 (sub_nonneg.2 hr.le)]
  linarith

end LeastActionProjectile
