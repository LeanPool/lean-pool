/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Basic
public import LeanPool.AcousticRulerInterface.Evolution

/-! # Acoustic ruler interface: regimes

Gain regimes are exact: freeze, sign-preserved shrink, unit arrival, negation at two, growth outside the stable band. Joint scaling leaves the angle invariant, width trades against ruler exactly, bias is half at width equal to ruler and saturates below one.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known ruler
relation and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no root or floating point.
-/

namespace LeanPool.AcousticRulerInterface

public section

theorem deviation_one_abs (target gain x : Rat) :
    absR (widthIter target gain x 1 - target)
      = absR (1 - gain) * absR (x - target) := by
  have h := deviation_abs target gain x 1
  have e : powR (absR (1 - gain)) 1
      = absR (1 - gain) := by grind [powR]
  rw [e] at h
  exact h

theorem deviation_one_sign {target gain x : Rat}
    (hx : x ≠ target) :
    (0 < gain ∧ gain < 1 →
      (widthIter target gain x 1 - target)
          * (x - target) > 0)
    ∧ (gain = 1 → widthIter target gain x 1 = target)
    ∧ (1 < gain ∧ gain < 2 →
      (widthIter target gain x 1 - target)
          * (x - target) < 0)
    ∧ (gain = 0 → widthIter target gain x 1 = x)
    ∧ (gain = 2 →
      widthIter target gain x 1 - target
        = -(x - target)) := by
  have hdev : widthIter target gain x 1 - target
      = (1 - gain) * (x - target) := by
    have h := widthIter_deviation target gain x 1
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
    exact widthIter_gain_one target x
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
    exact widthIter_gain_zero target x 1
  · intro hg
    rw [hdev, hg]
    grind

theorem deviation_growth_outside {target gain x : Rat}
    (hx : x ≠ target)
    (hg : gain < 0 ∨ 2 < gain) :
    absR (x - target)
      < absR (widthIter target gain x 1 - target) := by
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
    absR (widthIter target gain x 1 - target)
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

/-- Main: exact gain regimes for the one-step width
deviation: freeze at zero gain, sign-preserved shrink
below unit gain, exact arrival at unit gain,
sign-flipped shrink between one and two, negation at
two, strict growth outside the stable band. -/

theorem angle_scaling_regime {r sigma d t : Rat}
    (ht : 0 < t) :
    angle (t * r) (t * sigma) (t * d) = angle r sigma d :=
  angle_scaling ht

theorem bias_at_ruler {r : Rat} (hr : 0 < r) :
    biasFrac r r = 1 / 2 := bias_half hr

theorem bias_saturation {r s1 s2 : Rat}
    (hr : 0 < r) (h1 : 0 ≤ s1) (h : s1 < s2) :
    biasFrac r s1 < biasFrac r s2 ∧ biasFrac r s2 < 1 :=
  ⟨bias_mono_width hr h1 h, bias_lt_one hr (by grind)⟩

theorem angle_double_regime {r d : Rat}
    (hr : 0 < r) (hd : 0 < d) :
    angle r r d = 2 * sharpAngle r d :=
  angle_width_eq_ruler hr hd

/-- Main: exact gain regimes: freeze, unit arrival, negation at two, shrink inside the stable band, growth outside. -/
theorem gain_regimes {target gain x : Rat}  :
    widthIter target 0 x 1 = x ∧ widthIter target 1 x 1 = target ∧ widthIter target 2 x 1 - target = -(x - target) ∧ (0 < gain → gain < 1 → x ≠ target → absR (widthIter target gain x 1 - target) < absR (x - target)) ∧ (gain < 0 ∨ 2 < gain → x ≠ target → absR (x - target) < absR (widthIter target gain x 1 - target)) := by
  refine ⟨?_, widthIter_gain_one target x, ?_, ?_, ?_⟩
  · rw [widthIter_one]; grind
  · rw [widthIter_one]; grind
  · intro h0 h1 hx
    have h := deviation_shrink_inside (target := target)
      (gain := gain) (x := x) hx h0 (by grind)
    exact h
  · intro hg hx
    have h := deviation_growth_outside (target := target)
      (gain := gain) (x := x) hx hg
    exact h
/-- Main: joint scaling invariance, width-ruler trade, half bias at width equal ruler, bias saturation below one, doubled angle. -/
theorem width_scaling_regimes {r sigma d t : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) (ht : 0 < t) :
    angle (t * r) (t * sigma) (t * d) = angle r sigma d ∧ angle r sigma d = angle (r + sigma) 0 d ∧ biasFrac r r = 1 / 2 ∧ biasFrac r sigma < 1 ∧ angle r r d = 2 * sharpAngle r d := by
  exact ⟨angle_scaling ht, angle_trade, bias_half hr,
    bias_lt_one hr (by grind), angle_width_eq_ruler hr hd⟩

