/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Basic
public import LeanPool.LocalClockInterface.Evolution

/-! # Local clock interface: regimes

Candidate model only. Claims only what Lean proves.
No added numbers: gains, depths, widths, scales, and
scalings are declared inputs. Gain regimes are exact,
joint scaling of scale and width leaves every readout
invariant, hesitance saturates below one and is half
at width equal to scale, and the horizon threshold
separates positive, zero, and negative squared rate.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.LocalClockInterface

public section

theorem deviation_one_abs (target gain x : Rat) :
    absR (relaxIter target gain x 1 - target)
      = absR (1 - gain) * absR (x - target) := by
  have h := deviation_abs target gain x 1
  have e : powR (absR (1 - gain)) 1
      = absR (1 - gain) := by grind [powR]
  rw [e] at h
  exact h

theorem deviation_one_sign {target gain x : Rat}
    (hx : x ≠ target) :
    (0 < gain ∧ gain < 1 →
      (relaxIter target gain x 1 - target)
          * (x - target) > 0)
    ∧ (gain = 1 → relaxIter target gain x 1 = target)
    ∧ (1 < gain ∧ gain < 2 →
      (relaxIter target gain x 1 - target)
          * (x - target) < 0)
    ∧ (gain = 0 → relaxIter target gain x 1 = x)
    ∧ (gain = 2 →
      relaxIter target gain x 1 - target
        = -(x - target)) := by
  have hdev : relaxIter target gain x 1 - target
      = (1 - gain) * (x - target) := by
    have h := relaxIter_deviation target gain x 1
    have e : powR (1 - gain) 1 = 1 - gain := by
      grind [powR]
    rw [e] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    rw [hdev]
    have hsq : (0 : Rat)
        < (x - target) * (x - target) := by
      have hne : x - target ≠ 0 := by grind
      by_cases hpos : 0 < x - target
      · exact Rat.mul_pos hpos hpos
      · have hneg : x - target < 0 := by grind
        have h := Rat.mul_pos
          (show (0 : Rat) < -(x - target) by grind)
          (show (0 : Rat) < -(x - target) by grind)
        grind
    have hmul := Rat.mul_pos
      (show (0 : Rat) < 1 - gain by grind) hsq
    grind
  · intro hg
    rw [hg]
    exact relaxIter_gain_one target x
  · intro hg
    rw [hdev]
    have hsq : (0 : Rat)
        < (x - target) * (x - target) := by
      have hne : x - target ≠ 0 := by grind
      by_cases hpos : 0 < x - target
      · exact Rat.mul_pos hpos hpos
      · have hneg : x - target < 0 := by grind
        have h := Rat.mul_pos
          (show (0 : Rat) < -(x - target) by grind)
          (show (0 : Rat) < -(x - target) by grind)
        grind
    have hmul := Rat.mul_pos
      (show (0 : Rat) < gain - 1 by grind) hsq
    grind
  · intro hg
    rw [hg]
    exact relaxIter_gain_zero target x 1
  · intro hg
    rw [hdev, hg]
    grind

theorem deviation_growth_outside {target gain x : Rat}
    (hx : x ≠ target)
    (hg : gain < 0 ∨ 2 < gain) :
    absR (x - target)
      < absR (relaxIter target gain x 1 - target) := by
  rw [deviation_one_abs]
  have hfactor : 1 < absR (1 - gain) := by
    cases hg with
    | inl h1 =>
      rw [absR_of_nonneg (by grind)]
      grind
    | inr h1 =>
      rw [absR_of_nonpos (by grind)]
      grind
  have hpos : 0 < absR (x - target) :=
    absR_pos_of_ne (by grind)
  have hmul := Rat.mul_lt_mul_of_pos_right hfactor
    hpos
  grind

theorem deviation_shrink_inside {target gain x : Rat}
    (hx : x ≠ target) (h0 : 0 < gain) (h2 : gain < 2) :
    absR (relaxIter target gain x 1 - target)
      < absR (x - target) := by
  rw [deviation_one_abs]
  have hfactor : absR (1 - gain) < 1 := by
    by_cases h : (0 : Rat) ≤ 1 - gain
    · rw [absR_of_nonneg h]; grind
    · rw [absR_of_nonpos (by grind)]; grind
  have hpos : 0 < absR (x - target) :=
    absR_pos_of_ne (by grind)
  have hmul := Rat.mul_lt_mul_of_pos_right hfactor
    hpos
  grind

/-- Main: exact gain regimes for the one-step depth
deviation: freeze at zero gain, sign-preserved shrink
below unit gain, exact arrival at unit gain,
sign-flipped shrink between one and two, negation at
two, strict growth outside the stable band. -/
theorem gain_regimes
    {target gain x : Rat} (hx : x ≠ target) :
    (gain = 0 → relaxIter target gain x 1 = x)
      ∧ (0 < gain ∧ gain < 1 →
        (relaxIter target gain x 1 - target)
            * (x - target) > 0
        ∧ absR (relaxIter target gain x 1 - target)
          < absR (x - target))
      ∧ (gain = 1 →
        relaxIter target gain x 1 = target)
      ∧ (1 < gain ∧ gain < 2 →
        (relaxIter target gain x 1 - target)
            * (x - target) < 0
        ∧ absR (relaxIter target gain x 1 - target)
          < absR (x - target))
      ∧ (gain = 2 →
        relaxIter target gain x 1 - target
          = -(x - target))
      ∧ (gain < 0 ∨ 2 < gain →
        absR (x - target)
          < absR (relaxIter target gain x 1
            - target)) := by
  have hsign := deviation_one_sign (target := target)
    (gain := gain) (x := x) hx
  refine ⟨hsign.2.2.2.1, ?_, hsign.2.1, ?_,
    hsign.2.2.2.2, fun hg =>
      deviation_growth_outside hx hg⟩
  · intro hg
    exact ⟨hsign.1 hg,
      deviation_shrink_inside hx hg.1 (by grind)⟩
  · intro hg
    exact ⟨hsign.2.2.1 hg,
      deviation_shrink_inside hx (by grind) hg.2⟩

theorem rateSq_scaling {u H sigma t : Rat}
    (ht : 0 < t) (hH : 0 < H) (hs : 0 ≤ sigma) :
    rateSq u (t * H) (t * sigma) = rateSq u H sigma := by
  unfold rateSq
  rw [effDepth_scaling ht hH hs]

theorem rateSq_width_depth_trade (u H sigma : Rat) :
    rateSq u H sigma
      = sharpRateSq (effDepth u H sigma) := rfl

theorem deficit_double_depth {u H sigma : Rat} :
    effDepth (2 * u) H sigma
      = 2 * effDepth u H sigma := by
  unfold effDepth
  grind

theorem hesitance_saturation {H s1 s2 : Rat}
    (hH : 0 < H) (hs1 : 0 ≤ s1) (h : s1 < s2) :
    hesitance H s1 < hesitance H s2
      ∧ hesitance H s2 < 1 := by
  exact ⟨hesitance_mono_sigma hH hs1 h,
    hesitance_lt_one hH (by grind)⟩

theorem effDepth_at_scale {u H : Rat} (hH : 0 < H) :
    effDepth u H H = u / 2
      ∧ rateSq u H H = 1 - u / 2
      ∧ hesitance H H = 1 / 2 := by
  refine ⟨effDepth_half_width hH, ?_,
    hesitance_half hH⟩
  unfold rateSq
  rw [effDepth_half_width hH]

theorem horizon_regimes {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    (H * (u - 1) < sigma → 0 < rateSq u H sigma)
      ∧ (sigma = H * (u - 1) → rateSq u H sigma = 0)
      ∧ (sigma < H * (u - 1) → rateSq u H sigma < 0)
      ∧ (u ≤ 1 → 0 ≤ rateSq u H sigma) := by
  refine ⟨fun h => (rateSq_pos_iff hH hs).mpr h,
    fun h => (rateSq_eq_zero_iff hH hs).mpr h,
    fun h => (rateSq_neg_iff hH hs).mpr h, ?_⟩
  intro hu
  by_cases he : sigma = H * (u - 1)
  · rw [(rateSq_eq_zero_iff hH hs).mpr he]
    grind
  · have hlt : H * (u - 1) < sigma ∨
        sigma < H * (u - 1) := by grind
    cases hlt with
    | inl h1 =>
      have := (rateSq_pos_iff hH hs).mpr h1
      grind
    | inr h1 =>
      have h2 : H * (u - 1) ≤ 0 := by
        have h := Rat.mul_nonneg
          (show (0 : Rat) ≤ H by grind)
          (show (0 : Rat) ≤ 1 - u by grind)
        grind
      grind

/-- Main: width and scaling regimes. Joint scaling
of scale and width leaves hesitance, effective depth,
and squared rate invariant; at width equal to scale
half the depth is held back; hesitance saturates
strictly below one; doubling depth doubles the
deficit; horizon regimes are exact. -/
theorem width_scaling_regimes
    {u H sigma t s2 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (ht : 0 < t) (hwidth : sigma < s2) :
    hesitance (t * H) (t * sigma) = hesitance H sigma
      ∧ effDepth u (t * H) (t * sigma)
        = effDepth u H sigma
      ∧ rateSq u (t * H) (t * sigma)
        = rateSq u H sigma
      ∧ hesitance H H = 1 / 2
      ∧ effDepth u H H = u / 2
      ∧ hesitance H sigma < hesitance H s2
      ∧ hesitance H s2 < 1
      ∧ effDepth (2 * u) H sigma
        = 2 * effDepth u H sigma
      ∧ (H * (u - 1) < sigma → 0 < rateSq u H sigma)
      ∧ (sigma < H * (u - 1) → rateSq u H sigma < 0) := by
  refine ⟨hesitance_scaling ht hH hs,
    effDepth_scaling ht hH hs,
    rateSq_scaling ht hH hs,
    hesitance_half hH, effDepth_half_width hH,
    hesitance_mono_sigma hH hs hwidth,
    hesitance_lt_one hH (by grind),
    deficit_double_depth,
    fun h => (rateSq_pos_iff hH hs).mpr h,
    fun h => (rateSq_neg_iff hH hs).mpr h⟩
