/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Rate comparisons for the Brownian wrong-exit estimate

Brownian tail route, step 3: adjacent rate intervals on either side of the
characteristic rate give a negative cubic bound. We write `n = T * α ^ 2`
directly in the rate formula and use only positive rate intervals.
-/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory Set

/-- The rate integrand in Brownian tail route, step 3, is integrable between
any two positive rates. -/
theorem brownian_rate_intervalIntegrable (T n : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => T * u + n / u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.add (continuous_const.mul continuous_id).continuousOn
  exact continuousOn_const.div continuousOn_id (fun u hu =>
    ne_of_gt (lt_of_lt_of_le (lt_min ha hb) hu.1))

private theorem rate_difference (T α u ℓ : ℝ) (hu : u ≠ 0) (huℓ : u + ℓ ≠ 0) :
    (T * (u + ℓ) + T * α ^ 2 / (u + ℓ)) - (T * u + T * α ^ 2 / u) =
      ℓ * T * (1 - α ^ 2 / (u * (u + ℓ))) := by
  field_simp [hu, huℓ]
  ring

private theorem rate_difference_below {T α δ u : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ)
    (hu : 0 < u) (huδ : u + δ / 4 ≤ α - δ / 2) :
    (T * (u + δ / 4) + T * α ^ 2 / (u + δ / 4)) -
        (T * u + T * α ^ 2 / u) ≤ -T * δ ^ 2 / (16 * α) := by
  -- Both endpoints lie below α - δ/2, so their product is separated from α².
  have huℓ : 0 < u + δ / 4 := by linarith only [hu, hδ]
  have hp : 0 < u * (u + δ / 4) := mul_pos hu huℓ
  have hprod : u * (u + δ / 4) ≤ α * (α - δ / 2) :=
    mul_le_mul (by linarith only [huδ, hδ]) huδ huℓ.le hα.le
  have hfactor : 0 ≤ 1 + δ / (4 * α) := by positivity
  have hratio : 1 + δ / (4 * α) ≤ α ^ 2 / (u * (u + δ / 4)) := by
    apply (le_div_iff₀ hp).2
    calc
      _ ≤ (1 + δ / (4 * α)) * (α * (α - δ / 2)) :=
        mul_le_mul_of_nonneg_left hprod hfactor
      _ = α ^ 2 - α * δ / 4 - δ ^ 2 / 8 := by field_simp; ring
      _ ≤ α ^ 2 := by nlinarith only [mul_nonneg hα.le hδ.le, sq_nonneg δ]
  -- Apply the exact translated difference to this product bound.
  calc
    _ = (δ / 4 * T) * (1 - α ^ 2 / (u * (u + δ / 4))) :=
      rate_difference T α u (δ / 4) hu.ne' huℓ.ne'
    _ ≤ (δ / 4 * T) * (-δ / (4 * α)) :=
      mul_le_mul_of_nonneg_left (by rw [neg_div]; linarith only [hratio]) (by positivity)
    _ = -T * δ ^ 2 / (16 * α) := by ring

private theorem rate_difference_above {T α δ u : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ) (hδα : δ ≤ α / 2)
    (hu : α + δ / 2 ≤ u) :
    (T * u + T * α ^ 2 / u) -
        (T * (u + δ / 4) + T * α ^ 2 / (u + δ / 4)) ≤
      -T * δ ^ 2 / (16 * α) := by
  -- Both endpoints lie above α + δ/2; use a lower bound for their product.
  have hu0 : 0 < u := by linarith only [hu, hα, hδ]
  have huℓ : 0 < u + δ / 4 := by linarith only [hu0, hδ]
  have hp : 0 < u * (u + δ / 4) := mul_pos hu0 huℓ
  have hprod : α * (α + δ / 2) ≤ u * (u + δ / 4) :=
    mul_le_mul (by linarith only [hu, hδ]) (by linarith only [hu, hδ])
      (by positivity) hu0.le
  have hfactor : 0 ≤ 1 - δ / (4 * α) := by
    have : δ / (4 * α) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith only [this]
  have hratio : α ^ 2 / (u * (u + δ / 4)) ≤ 1 - δ / (4 * α) := by
    apply (div_le_iff₀ hp).2
    calc
      α ^ 2 ≤ α ^ 2 + α * δ / 4 - δ ^ 2 / 8 := by
        nlinarith only [mul_nonneg hδ.le (show 0 ≤ 2 * α - δ by linarith)]
      _ = (1 - δ / (4 * α)) * (α * (α + δ / 2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hfactor
  -- Reverse the exact translated difference on the upper side.
  have hd := rate_difference T α u (δ / 4) hu0.ne' huℓ.ne'
  calc
    _ = (δ / 4 * T) * (α ^ 2 / (u * (u + δ / 4)) - 1) := by linarith only [hd]
    _ ≤ (δ / 4 * T) * (-δ / (4 * α)) :=
      mul_le_mul_of_nonneg_left (by rw [neg_div]; linarith only [hratio]) (by positivity)
    _ = -T * δ ^ 2 / (16 * α) := by ring

/-- Below the characteristic rate, the adjacent-interval comparison in
Brownian tail route, step 3, has constant `1/64`, including integrability. -/
theorem brownian_wrong_exit_rate_below {T α δ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ) (hδα : δ ≤ α / 2) :
    let r := α - δ
    let ℓ := δ / 4
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u) volume r (r + ℓ) ∧
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u)
      volume (r + ℓ) (r + 2 * ℓ) ∧
    (∫ u in (r + ℓ)..(r + 2 * ℓ), T * u + T * α ^ 2 / u) -
        (∫ u in r..(r + ℓ), T * u + T * α ^ 2 / u) ≤
      -T * δ ^ 3 / (64 * α) := by
  dsimp only
  set r := α - δ
  set ℓ := δ / 4
  have hr : 0 < r := by dsimp [r]; linarith only [hα, hδα]
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  -- Positivity supplies integrability on both adjacent intervals.
  have hi := brownian_rate_intervalIntegrable T (T * α ^ 2) hr (by linarith : 0 < r + ℓ)
  have hj := brownian_rate_intervalIntegrable T (T * α ^ 2)
    (by linarith : 0 < r + ℓ) (by linarith : 0 < r + 2 * ℓ)
  refine ⟨hi, hj, ?_⟩
  have ht : IntervalIntegrable
      (fun u : ℝ => T * (u + ℓ) + T * α ^ 2 / (u + ℓ)) volume r (r + ℓ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    apply ContinuousOn.add (by fun_prop)
    exact continuousOn_const.div (by fun_prop)
      (fun u hu => ne_of_gt (by linarith only [hu.1, hr, hℓ]))
  -- Translate the right interval to the left and integrate the pointwise loss.
  have htranslate :
      (∫ u in r..(r + ℓ), T * (u + ℓ) + T * α ^ 2 / (u + ℓ)) =
        ∫ u in (r + ℓ)..(r + 2 * ℓ), T * u + T * α ^ 2 / u := by
    have hend : r + ℓ + ℓ = r + 2 * ℓ := by ring
    simpa only [hend] using intervalIntegral.integral_comp_add_right
      (a := r) (b := r + ℓ) (fun u : ℝ => T * u + T * α ^ 2 / u) ℓ
  have hm := intervalIntegral.integral_mono_on (by linarith : r ≤ r + ℓ)
    (ht.sub hi) (intervalIntegrable_const (c := -T * δ ^ 2 / (16 * α)))
    (fun u hu => rate_difference_below hT hα hδ
      (by linarith only [hu.1, hr]) (by dsimp [r, ℓ] at hu ⊢; linarith only [hu.2]))
  rw [intervalIntegral.integral_sub ht hi, htranslate,
    intervalIntegral.integral_const] at hm
  calc
    _ ≤ ℓ * (-T * δ ^ 2 / (16 * α)) := by
      simpa only [add_sub_cancel_left, smul_eq_mul] using hm
    _ = -T * δ ^ 3 / (64 * α) := by dsimp [ℓ]; ring

/-- Above the characteristic rate, the reversed adjacent-interval comparison
in Brownian tail route, step 3, has constant `1/64`, including integrability. -/
theorem brownian_wrong_exit_rate_above {T α δ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ) (hδα : δ ≤ α / 2) :
    let r := α + δ
    let ℓ := δ / 4
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u)
      volume (r - 2 * ℓ) (r - ℓ) ∧
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u) volume (r - ℓ) r ∧
    (∫ u in (r - 2 * ℓ)..(r - ℓ), T * u + T * α ^ 2 / u) -
        (∫ u in (r - ℓ)..r, T * u + T * α ^ 2 / u) ≤
      -T * δ ^ 3 / (64 * α) := by
  dsimp only
  set r := α + δ
  set ℓ := δ / 4
  have hr : 0 < r - 2 * ℓ := by dsimp [r, ℓ]; linarith only [hα, hδ]
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  -- All three endpoints are positive, so both integrals are genuine integrals.
  have hi := brownian_rate_intervalIntegrable T (T * α ^ 2) hr
    (by linarith : 0 < r - ℓ)
  have hj := brownian_rate_intervalIntegrable T (T * α ^ 2)
    (by linarith : 0 < r - ℓ) (by linarith : 0 < r)
  refine ⟨hi, hj, ?_⟩
  have ht : IntervalIntegrable
      (fun u : ℝ => T * (u + ℓ) + T * α ^ 2 / (u + ℓ))
      volume (r - 2 * ℓ) (r - ℓ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    apply ContinuousOn.add (by fun_prop)
    exact continuousOn_const.div (by fun_prop)
      (fun u hu => ne_of_gt (by linarith only [hu.1, hr, hℓ]))
  -- Translate the upper interval leftward, keeping the reversed difference.
  have htranslate :
      (∫ u in (r - 2 * ℓ)..(r - ℓ), T * (u + ℓ) + T * α ^ 2 / (u + ℓ)) =
        ∫ u in (r - ℓ)..r, T * u + T * α ^ 2 / u := by
    have hleft : r - 2 * ℓ + ℓ = r - ℓ := by ring
    simpa only [hleft, sub_add_cancel] using intervalIntegral.integral_comp_add_right
      (a := r - 2 * ℓ) (b := r - ℓ) (fun u : ℝ => T * u + T * α ^ 2 / u) ℓ
  have hm := intervalIntegral.integral_mono_on (by linarith : r - 2 * ℓ ≤ r - ℓ)
    (hi.sub ht) (intervalIntegrable_const (c := -T * δ ^ 2 / (16 * α)))
    (fun u hu => rate_difference_above hT hα hδ hδα
      (by dsimp [r, ℓ] at hu; linarith only [hu.1]))
  rw [intervalIntegral.integral_sub hi ht, htranslate,
    intervalIntegral.integral_const] at hm
  have hlength : r - ℓ - (r - 2 * ℓ) = ℓ := by ring
  calc
    _ ≤ ℓ * (-T * δ ^ 2 / (16 * α)) := by
      simpa only [hlength, smul_eq_mul] using hm
    _ = -T * δ ^ 3 / (64 * α) := by dsimp [ℓ]; ring

end PathLaws.LastPassage
