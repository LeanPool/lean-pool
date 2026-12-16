/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.FiveSupports
public import LeanPool.BellmanForest.Chord.Matching

/-!
# Supports of a plan matched to Gibbs' path

Seen from its chord, a copy of Gibbs' path is the `model`: from `0` down to
the corner `e^{-i60°}`, then up to `1`. Tilting this frame by an angle of sine
`sine` (`|sine| ≤ 21/200`, about 6°), a direction's height along the model,
its `profile`, is affine on each leg, with slopes `descent` and `ascent`.

A plan within `radius` of the copy passes within `radius` of each vertex, so
a support of the plan is matched to a point of the model at most `2·radius`
below every vertex (`support_profile`). With `2·radius ≤ 1/10`, the slopes
confine that point (`zone190`, `zone250`, `zone290`, `zone350`, `zoneUp`):
`[0, 1/2]` at 190°, `[3/4, 5/4]` at 250° and 290°, `[3/2, 2]` at 350°, either
end along the chord.
-/

@[expose] public section


open Real Set

noncomputable section

namespace BellmanForest.Chord

/-! ## The model and the tilted frame -/

/-- Largest sine of the chord's tilt. -/
def tiltLimit : ℝ := 21 / 200

/-- The frame tilted by the angle of sine `sine`. -/
def tiltFrame (sine : ℝ) : ℂ := ⟨√(1 - sine ^ 2), sine⟩

/-- Corner of the model, below its chord. -/
def lowCorner : ℂ := ⟨1 / 2, -(√3 / 2)⟩

/-- Direction of the model's second leg. -/
def rise : ℂ := ⟨1 / 2, √3 / 2⟩

/-- Gibbs' path seen from its chord: from `0` to `lowCorner`, then to `1`. -/
def model (arc : ℝ) : ℂ := (leg arc : ℂ) * lowCorner + (leg (arc - 1) : ℂ) * rise

/-- The frame laying the chord of `gibbsCopy rotation _` along the real axis. -/
def chordBase (rotation : ℂ) : ℂ := starRingEnd ℂ (rotation * sixth)

/-- Height of the model along `direction`, in the frame tilted by `sine`. -/
def profile (direction : ℂ) (sine arc : ℝ) : ℝ := pair direction (tiltFrame sine * model arc)

/-- Slope of the profile on the first leg. -/
def descent (direction : ℂ) (sine : ℝ) : ℝ := pair direction (tiltFrame sine * lowCorner)

/-- Slope of the profile on the second leg. -/
def ascent (direction : ℂ) (sine : ℝ) : ℝ := pair direction (tiltFrame sine * rise)

theorem norm_sixth : ‖sixth‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem conj_mul_unit {unit : ℂ} (norm_one : ‖unit‖ = 1) : starRingEnd ℂ unit * unit = 1 := by
  rw [Complex.conj_mul', norm_one]
  simp

theorem conj_sixth : starRingEnd ℂ sixth = lowCorner :=
  Complex.ext (by simp [sixth_re, lowCorner]) (by simp [sixth_im, lowCorner])

theorem conj_sixth_turn : starRingEnd ℂ sixth * turn = rise := by
  have turnSum : turn = sixth - 1 := by rw [← one_add_turn]; ring
  rw [turnSum, mul_sub, conj_mul_unit norm_sixth, mul_one, conj_sixth]
  apply Complex.ext <;> simp [lowCorner, rise]; norm_num

theorem conj_sixth_gibbsPath (arc : ℝ) : starRingEnd ℂ sixth * gibbsPath arc = model arc := by
  unfold gibbsPath model
  rw [← conj_sixth_turn, ← conj_sixth]
  ring

theorem chordBase_copy {rotation : ℂ} (unit : ‖rotation‖ = 1) (shift : ℂ) (arc : ℝ) :
    chordBase rotation * gibbsCopy rotation shift arc = model arc + chordBase rotation * shift := by
  unfold chordBase gibbsCopy
  rw [map_mul, ← conj_sixth_gibbsPath]
  have cancel := conj_mul_unit unit
  linear_combination (starRingEnd ℂ sixth * gibbsPath arc) * cancel

theorem norm_chordBase {rotation : ℂ} (unit : ‖rotation‖ = 1) : ‖chordBase rotation‖ = 1 := by
  rw [chordBase, Complex.norm_conj, norm_mul, unit, norm_sixth, one_mul]

theorem tilt_cosine {sine : ℝ} (small : |sine| ≤ tiltLimit) :
    99 / 100 ≤ √(1 - sine ^ 2) ∧ √(1 - sine ^ 2) ≤ 1 := by
  have square : sine ^ 2 ≤ tiltLimit ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) small 2
  unfold tiltLimit at square
  constructor
  · have lower := Real.sqrt_le_sqrt (show (99 / 100 : ℝ) ^ 2 ≤ 1 - sine ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at lower
  · have upper := Real.sqrt_le_sqrt (show 1 - sine ^ 2 ≤ 1 by nlinarith)
    rwa [Real.sqrt_one] at upper

theorem norm_tiltFrame {sine : ℝ} (small : |sine| ≤ tiltLimit) : ‖tiltFrame sine‖ = 1 := by
  have square : sine ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have := abs_nonneg sine
    unfold tiltLimit at small
    nlinarith
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [tiltFrame]
  rw [Real.mul_self_sqrt (by linarith)]
  have total : 1 - sine ^ 2 + sine * sine = 1 := by ring
  simp [total]

/-! ## Profiles -/

theorem leg_of_mem {arc : ℝ} (within : arc ∈ Icc (0 : ℝ) 1) : leg arc = arc := by
  unfold leg
  rw [min_eq_right within.2, max_eq_right within.1]

theorem leg_of_le_zero {arc : ℝ} (nonpos : arc ≤ 0) : leg arc = 0 := by
  unfold leg
  exact max_eq_left (min_le_of_right_le nonpos)

theorem leg_of_one_le {arc : ℝ} (large : 1 ≤ arc) : leg arc = 1 := by
  unfold leg
  rw [min_eq_left large, max_eq_right zero_le_one]

theorem profile_eq (direction : ℂ) (sine arc : ℝ) :
    profile direction sine arc =
      leg arc * descent direction sine + leg (arc - 1) * ascent direction sine := by
  simp only [profile, descent, ascent, model, pair, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem profile_first {direction : ℂ} {sine arc : ℝ} (within : arc ∈ Icc (0 : ℝ) 1) :
    profile direction sine arc = arc * descent direction sine := by
  rw [profile_eq, leg_of_mem within, leg_of_le_zero (by linarith [within.2])]
  ring

theorem profile_second {direction : ℂ} {sine arc : ℝ} (within : arc ∈ Icc (1 : ℝ) 2) :
    profile direction sine arc = descent direction sine + (arc - 1) * ascent direction sine := by
  rw [profile_eq, leg_of_one_le within.1,
    leg_of_mem ⟨by linarith [within.1], by linarith [within.2]⟩]
  ring

theorem profile_zero (direction : ℂ) (sine : ℝ) : profile direction sine 0 = 0 := by
  rw [profile_first ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem profile_one (direction : ℂ) (sine : ℝ) :
    profile direction sine 1 = descent direction sine := by
  rw [profile_first ⟨zero_le_one, le_rfl⟩, one_mul]

theorem profile_two (direction : ℂ) (sine : ℝ) :
    profile direction sine 2 = descent direction sine + ascent direction sine := by
  rw [profile_second ⟨one_le_two, le_rfl⟩]
  ring

/-! ## A support is matched near the top of the profile -/

/-- Two points within `radius`, seen through a unit frame, differ by at most
`radius` along a direction of norm at most `1`. -/
theorem pair_le_of_close {frame direction near far : ℂ} {radius : ℝ} (frameUnit : ‖frame‖ = 1)
    (inside : InDisc direction) (close : ‖near - far‖ ≤ radius) :
    pair direction (frame * near) ≤ pair direction (frame * far) + radius := by
  have split := pair_add direction (frame * far) (frame * (near - far))
  rw [← mul_add, add_sub_cancel] at split
  have bound := pair_le_norm inside (frame * (near - far))
  rw [norm_mul, frameUnit, one_mul] at bound
  linarith

theorem inDisc_up : InDisc up := by simp [InDisc, up]

theorem inDisc_dir190 : InDisc dir190 := by
  simp only [InDisc, dir190]
  nlinarith [pythagoras]

theorem inDisc_dir350 : InDisc dir350 := by
  simp only [InDisc, dir350]
  nlinarith [pythagoras]

theorem inDisc_dir250 : InDisc dir250 := by
  simp only [InDisc, dir250]
  exact le_of_eq (by linear_combination (4 * cos10 ^ 2) * pythagoras)

theorem inDisc_dir290 : InDisc dir290 := by
  simp only [InDisc, dir290]
  exact le_of_eq (by linear_combination (4 * cos10 ^ 2) * pythagoras)

variable {γ : ℝ → ℂ} {length radius : ℝ} {rotation shift : ℂ} {along gibbs : ℝ → ℝ}

theorem pair_copy {rotation : ℂ} (unit : ‖rotation‖ = 1) (shift direction : ℂ) (sine arc : ℝ) :
    pair direction (tiltFrame sine * chordBase rotation * gibbsCopy rotation shift arc) =
      profile direction sine arc +
        pair direction (tiltFrame sine * (chordBase rotation * shift)) := by
  rw [mul_assoc, chordBase_copy unit, mul_add, pair_add]
  rfl

/-- A support of the plan, in the tilted chord frame of the copy, is matched to
a point of the model at most `2·radius` below each vertex. -/
theorem GibbsMatching.support_profile
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {sine : ℝ} (small : |sine| ≤ tiltLimit) {direction : ℂ} (inside : InDisc direction)
    {step : ℝ} (stepWithin : step ∈ Icc (0 : ℝ) 1)
    (support : ∀ other ∈ Icc 0 length,
      pair direction (tiltFrame sine * chordBase rotation * γ other) ≤
        pair direction (tiltFrame sine * chordBase rotation * γ (along step)))
    {vertex : ℝ} (vertexWithin : vertex ∈ Icc (0 : ℝ) 2) :
    profile direction sine vertex - 2 * radius ≤ profile direction sine (gibbs step) := by
  have frameUnit : ‖tiltFrame sine * chordBase rotation‖ = 1 := by
    rw [norm_mul, norm_tiltFrame small, norm_chordBase matching.unit, one_mul]
  obtain ⟨time, timeWithin, near⟩ := matching.passes_near vertexWithin
  rw [norm_sub_rev] at near
  have fromVertex := pair_le_of_close frameUnit inside near
  have toPlan := support time timeWithin
  have toCopy := pair_le_of_close frameUnit inside (matching.close step stepWithin)
  rw [pair_copy matching.unit] at fromVertex toCopy
  linarith

/-! ## Slopes in the tilted frame -/

theorem tilted_lower {cosine sine across sideways low bound : ℝ}
    (cosineLarge : 99 / 100 ≤ cosine) (small : |sine| ≤ tiltLimit) (lowNonneg : 0 ≤ low)
    (acrossLarge : low ≤ across) (sidewaysSmall : |sideways| ≤ bound) :
    99 / 100 * low - tiltLimit * bound ≤ cosine * across + sine * sideways := by
  have main := mul_le_mul cosineLarge acrossLarge lowNonneg (by linarith)
  have side : |sine * sideways| ≤ tiltLimit * bound := by
    rw [abs_mul]
    exact mul_le_mul small sidewaysSmall (abs_nonneg _) (by unfold tiltLimit; norm_num)
  have := neg_abs_le (sine * sideways)
  linarith

theorem double_cos_gt : 23 / 25 < 2 * cos10 ^ 2 - 1 := by nlinarith [cos10_gt]

theorem double_cos_le_one : 2 * cos10 ^ 2 - 1 ≤ 1 := by nlinarith [cos10_le_one, cos10_pos]

theorem double_sin_nonneg : 0 ≤ 2 * sin10 * cos10 := by
  have := mul_pos sin10_pos cos10_pos
  linarith

theorem double_sin_lt : 2 * sin10 * cos10 < 7 / 20 := by
  nlinarith [sin10_lt, sin10_pos, cos10_le_one, cos10_pos]

theorem sqrt3_mul_sin10_le : √3 * sin10 ≤ 1733 / 1000 * (7 / 40) :=
  mul_le_mul sqrt3_lt.le sin10_lt.le sin10_pos.le (by norm_num)

theorem sqrt3_mul_cos10_le : √3 * cos10 ≤ 1733 / 1000 :=
  by nlinarith [sqrt3_lt, cos10_le_one, cos10_pos, Real.sqrt_nonneg 3]

theorem sqrt3_mul_double_sin_le : √3 * (2 * sin10 * cos10) ≤ 1733 / 1000 * (7 / 20) :=
  mul_le_mul sqrt3_lt.le double_sin_lt.le double_sin_nonneg (by norm_num)

theorem sqrt3_mul_double_cos_ge : 1732 / 1000 * (23 / 25) ≤ √3 * (2 * cos10 ^ 2 - 1) :=
  mul_le_mul sqrt3_gt.le double_cos_gt.le (by norm_num) (Real.sqrt_nonneg 3)

theorem sqrt3_mul_double_cos_le : √3 * (2 * cos10 ^ 2 - 1) ≤ 1733 / 1000 :=
  by nlinarith [sqrt3_lt, double_cos_le_one, double_cos_gt, Real.sqrt_nonneg 3]

section Slopes

variable {sine : ℝ} (small : |sine| ≤ tiltLimit)

include small

theorem descent190 : descent dir190 sine ≤ -(1 / 5) := by
  have expand : -descent dir190 sine = √(1 - sine ^ 2) * (cos10 / 2 - √3 / 2 * sin10) +
      sine * (√3 / 2 * cos10 + sin10 / 2) := by
    simp only [descent, pair, tiltFrame, lowCorner, dir190, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := cos10 / 2 - √3 / 2 * sin10)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 33 / 100)
    (by linarith [cos10_gt, sqrt3_mul_sin10_le])
    (abs_le.mpr ⟨by nlinarith [sin10_pos, cos10_pos, Real.sqrt_nonneg 3],
      by linarith [sqrt3_mul_cos10_le, sin10_lt]⟩ : |√3 / 2 * cos10 + sin10 / 2| ≤ 24 / 25)
  unfold tiltLimit at bound
  linarith

theorem ascent190 : ascent dir190 sine ≤ 0 := by
  have expand : -ascent dir190 sine = √(1 - sine ^ 2) * (cos10 / 2 + √3 / 2 * sin10) +
      sine * (-(√3 / 2 * cos10 - sin10 / 2)) := by
    simp only [ascent, pair, tiltFrame, rise, dir190, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := cos10 / 2 + √3 / 2 * sin10)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 49 / 100)
    (by nlinarith [cos10_gt, sin10_pos, Real.sqrt_nonneg 3])
    (abs_le.mpr ⟨by linarith [sqrt3_mul_cos10_le, sin10_pos],
      by nlinarith [sin10_lt, cos10_gt, sqrt3_gt]⟩ : |-(√3 / 2 * cos10 - sin10 / 2)| ≤ 9 / 10)
  unfold tiltLimit at bound
  linarith

theorem descent350 : 0 ≤ descent dir350 sine := by
  have expand : descent dir350 sine = √(1 - sine ^ 2) * (cos10 / 2 + √3 / 2 * sin10) +
      sine * (√3 / 2 * cos10 - sin10 / 2) := by
    simp only [descent, pair, tiltFrame, lowCorner, dir350, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := cos10 / 2 + √3 / 2 * sin10)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 49 / 100)
    (by nlinarith [cos10_gt, sin10_pos, Real.sqrt_nonneg 3])
    (abs_le.mpr ⟨by nlinarith [sin10_lt, cos10_gt, sqrt3_gt],
      by linarith [sqrt3_mul_cos10_le, sin10_pos]⟩ : |√3 / 2 * cos10 - sin10 / 2| ≤ 9 / 10)
  unfold tiltLimit at bound
  linarith

theorem ascent350 : 1 / 5 ≤ ascent dir350 sine := by
  have expand : ascent dir350 sine = √(1 - sine ^ 2) * (cos10 / 2 - √3 / 2 * sin10) +
      sine * (-(√3 / 2 * cos10 + sin10 / 2)) := by
    simp only [ascent, pair, tiltFrame, rise, dir350, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := cos10 / 2 - √3 / 2 * sin10)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 33 / 100)
    (by linarith [cos10_gt, sqrt3_mul_sin10_le])
    (abs_le.mpr ⟨by linarith [sqrt3_mul_cos10_le, sin10_lt],
      by nlinarith [sin10_pos, cos10_pos, Real.sqrt_nonneg 3]⟩ :
        |-(√3 / 2 * cos10 + sin10 / 2)| ≤ 24 / 25)
  unfold tiltLimit at bound
  linarith

theorem descent250 : 2 / 5 ≤ descent dir250 sine := by
  have expand : descent dir250 sine =
      √(1 - sine ^ 2) * (√3 / 2 * (2 * cos10 ^ 2 - 1) - 2 * sin10 * cos10 / 2) +
        sine * (-(√3 / 2 * (2 * sin10 * cos10) + (2 * cos10 ^ 2 - 1) / 2)) := by
    simp only [descent, pair, tiltFrame, lowCorner, dir250, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := √3 / 2 * (2 * cos10 ^ 2 - 1) - 2 * sin10 * cos10 / 2)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by linarith [sqrt3_mul_double_cos_ge, double_sin_lt])
    (abs_le.mpr ⟨by linarith [sqrt3_mul_double_sin_le, double_cos_le_one],
      by nlinarith [double_sin_nonneg, double_cos_gt, Real.sqrt_nonneg 3]⟩ :
        |-(√3 / 2 * (2 * sin10 * cos10) + (2 * cos10 ^ 2 - 1) / 2)| ≤ 9 / 10)
  unfold tiltLimit at bound
  linarith

theorem ascent250 : ascent dir250 sine ≤ -(2 / 5) := by
  have expand : -ascent dir250 sine =
      √(1 - sine ^ 2) * (2 * sin10 * cos10 / 2 + √3 / 2 * (2 * cos10 ^ 2 - 1)) +
        sine * ((2 * cos10 ^ 2 - 1) / 2 - √3 / 2 * (2 * sin10 * cos10)) := by
    simp only [ascent, pair, tiltFrame, rise, dir250, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := 2 * sin10 * cos10 / 2 + √3 / 2 * (2 * cos10 ^ 2 - 1))
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by linarith [sqrt3_mul_double_cos_ge, double_sin_nonneg])
    (abs_le.mpr ⟨by linarith [sqrt3_mul_double_sin_le, double_cos_gt],
      by nlinarith [double_sin_nonneg, double_cos_le_one, Real.sqrt_nonneg 3]⟩ :
        |(2 * cos10 ^ 2 - 1) / 2 - √3 / 2 * (2 * sin10 * cos10)| ≤ 9 / 10)
  unfold tiltLimit at bound
  linarith

theorem descent290 : 2 / 5 ≤ descent dir290 sine := by
  have expand : descent dir290 sine =
      √(1 - sine ^ 2) * (2 * sin10 * cos10 / 2 + √3 / 2 * (2 * cos10 ^ 2 - 1)) +
        sine * (√3 / 2 * (2 * sin10 * cos10) - (2 * cos10 ^ 2 - 1) / 2) := by
    simp only [descent, pair, tiltFrame, lowCorner, dir290, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := 2 * sin10 * cos10 / 2 + √3 / 2 * (2 * cos10 ^ 2 - 1))
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by linarith [sqrt3_mul_double_cos_ge, double_sin_nonneg])
    (abs_le.mpr ⟨by nlinarith [double_sin_nonneg, double_cos_le_one, Real.sqrt_nonneg 3],
      by linarith [sqrt3_mul_double_sin_le, double_cos_gt]⟩ :
        |√3 / 2 * (2 * sin10 * cos10) - (2 * cos10 ^ 2 - 1) / 2| ≤ 9 / 10)
  unfold tiltLimit at bound
  linarith

theorem ascent290 : ascent dir290 sine ≤ -(2 / 5) := by
  have expand : -ascent dir290 sine =
      √(1 - sine ^ 2) * (√3 / 2 * (2 * cos10 ^ 2 - 1) - 2 * sin10 * cos10 / 2) +
        sine * (√3 / 2 * (2 * sin10 * cos10) + (2 * cos10 ^ 2 - 1) / 2) := by
    simp only [ascent, pair, tiltFrame, rise, dir290, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := √3 / 2 * (2 * cos10 ^ 2 - 1) - 2 * sin10 * cos10 / 2)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by linarith [sqrt3_mul_double_cos_ge, double_sin_lt])
    (abs_le.mpr ⟨by nlinarith [double_sin_nonneg, double_cos_gt, Real.sqrt_nonneg 3],
      by linarith [sqrt3_mul_double_sin_le, double_cos_le_one]⟩ :
        |√3 / 2 * (2 * sin10 * cos10) + (2 * cos10 ^ 2 - 1) / 2| ≤ 9 / 10)
  unfold tiltLimit at bound
  linarith

theorem descentUp : descent up sine ≤ -(1 / 5) := by
  have expand : -descent up sine = √(1 - sine ^ 2) * (√3 / 2) + sine * (-(1 / 2)) := by
    simp only [descent, pair, tiltFrame, lowCorner, up, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := √3 / 2)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (by linarith [sqrt3_gt]) (by norm_num [abs_of_neg] : |(-(1 / 2) : ℝ)| ≤ 1 / 2)
  unfold tiltLimit at bound
  linarith

theorem ascentUp : 1 / 5 ≤ ascent up sine := by
  have expand : ascent up sine = √(1 - sine ^ 2) * (√3 / 2) + sine * (1 / 2) := by
    simp only [ascent, pair, tiltFrame, rise, up, Complex.mul_re, Complex.mul_im]
    ring
  have bound := tilted_lower (across := √3 / 2)
    (tilt_cosine small).1
    small (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (by linarith [sqrt3_gt]) (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)
  unfold tiltLimit at bound
  linarith

end Slopes

theorem profile_two_up (sine : ℝ) : profile up sine 2 = sine := by
  rw [profile_two]
  simp only [descent, ascent, pair, tiltFrame, lowCorner, rise, up, Complex.mul_re, Complex.mul_im]
  ring

/-! ## Zones -/

section Zones

variable {direction : ℂ} {sine slack arc : ℝ} (slackSmall : slack ≤ 1 / 10)

include slackSmall

/-- On the first leg, a point at most `slack` below the start is in its first half. -/
theorem first_half (steep : descent direction sine ≤ -(1 / 5)) (within : arc ∈ Icc (0 : ℝ) 1)
    (high : profile direction sine 0 - slack ≤ profile direction sine arc) : arc ≤ 1 / 2 := by
  rw [profile_zero, profile_first within] at high
  nlinarith [within.1]

/-- On the second leg, a point at most `slack` below the end is in its second half. -/
theorem second_half (steep : 1 / 5 ≤ ascent direction sine) (within : arc ∈ Icc (1 : ℝ) 2)
    (high : profile direction sine 2 - slack ≤ profile direction sine arc) : 3 / 2 ≤ arc := by
  rw [profile_two, profile_second within] at high
  nlinarith [within.2]

/-- Away from the start, a falling profile stays more than `slack` below it. -/
theorem not_second_of_start (steep : descent direction sine ≤ -(1 / 5))
    (falling : ascent direction sine ≤ 0) (within : arc ∈ Icc (1 : ℝ) 2) :
    profile direction sine arc < profile direction sine 0 - slack := by
  rw [profile_zero, profile_second within]
  nlinarith [within.1]

/-- Away from the end, a rising profile stays more than `slack` below it. -/
theorem not_first_of_end (steep : 1 / 5 ≤ ascent direction sine)
    (rising : 0 ≤ descent direction sine) (within : arc ∈ Icc (0 : ℝ) 1) :
    profile direction sine arc < profile direction sine 2 - slack := by
  rw [profile_two, profile_first within]
  nlinarith [within.2]

/-- A profile peaking at the corner keeps points at most `slack` below the
corner within `1/4` of it. -/
theorem near_corner (falling : 2 / 5 ≤ descent direction sine)
    (rising : ascent direction sine ≤ -(2 / 5)) (within : arc ∈ Icc (0 : ℝ) 2)
    (high : profile direction sine 1 - slack ≤ profile direction sine arc) :
    arc ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  rw [profile_one] at high
  rcases le_total arc 1 with first | second
  · rw [profile_first ⟨within.1, first⟩] at high
    exact ⟨by nlinarith, by linarith⟩
  · rw [profile_second ⟨second, within.2⟩] at high
    exact ⟨by linarith, by nlinarith⟩

theorem zone190 (small : |sine| ≤ tiltLimit) (within : arc ∈ Icc (0 : ℝ) 2)
    (high : profile dir190 sine 0 - slack ≤ profile dir190 sine arc) : arc ≤ 1 / 2 := by
  rcases le_total arc 1 with first | second
  · exact first_half slackSmall (descent190 small) ⟨within.1, first⟩ high
  · exact absurd high (not_le.mpr
      (not_second_of_start slackSmall (descent190 small) (ascent190 small) ⟨second, within.2⟩))

theorem zone350 (small : |sine| ≤ tiltLimit) (within : arc ∈ Icc (0 : ℝ) 2)
    (high : profile dir350 sine 2 - slack ≤ profile dir350 sine arc) : 3 / 2 ≤ arc := by
  rcases le_total arc 1 with first | second
  · exact absurd high (not_le.mpr
      (not_first_of_end slackSmall (ascent350 small) (descent350 small) ⟨within.1, first⟩))
  · exact second_half slackSmall (ascent350 small) ⟨second, within.2⟩ high

theorem zone250 (small : |sine| ≤ tiltLimit) (within : arc ∈ Icc (0 : ℝ) 2)
    (high : profile dir250 sine 1 - slack ≤ profile dir250 sine arc) :
    arc ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
  near_corner slackSmall (descent250 small) (ascent250 small) within high

theorem zone290 (small : |sine| ≤ tiltLimit) (within : arc ∈ Icc (0 : ℝ) 2)
    (high : profile dir290 sine 1 - slack ≤ profile dir290 sine arc) :
    arc ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
  near_corner slackSmall (descent290 small) (ascent290 small) within high

theorem zoneUp (small : |sine| ≤ tiltLimit) (within : arc ∈ Icc (0 : ℝ) 2)
    (highStart : profile up sine 0 - slack ≤ profile up sine arc)
    (highEnd : profile up sine 2 - slack ≤ profile up sine arc) :
    arc ≤ 1 / 2 ∨ 3 / 2 ≤ arc := by
  rcases le_total arc 1 with first | second
  · exact Or.inl (first_half slackSmall (descentUp small) ⟨within.1, first⟩ highStart)
  · exact Or.inr (second_half slackSmall (ascentUp small) ⟨second, within.2⟩ highEnd)

omit slackSmall in
/-- Tilted down by more than `slack`, the chord's supports avoid the second leg. -/
theorem up_below_start (small : |sine| ≤ tiltLimit) (tilted : sine < -slack)
    (within : arc ∈ Icc (1 : ℝ) 2) : profile up sine arc < profile up sine 0 - slack := by
  rw [profile_zero, profile_second within]
  have := profile_two_up sine
  rw [profile_two] at this
  nlinarith [within.2, ascentUp small]

omit slackSmall in
/-- Tilted up by more than `slack`, the chord's supports avoid the first leg. -/
theorem up_below_end (small : |sine| ≤ tiltLimit) (tilted : slack < sine)
    (within : arc ∈ Icc (0 : ℝ) 1) : profile up sine arc < profile up sine 2 - slack := by
  rw [profile_two_up, profile_first within]
  nlinarith [within.1, descentUp small]

end Zones

end BellmanForest.Chord
