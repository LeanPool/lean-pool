/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Corner

/-!
# Two segments

A plan made of two segments, start `S`, corner `C`, end `E`, escapes only if
its length is at least `2`. Turn it so that `E - S` lies along the real axis
and `C` below it: `S`, `C`, `E` span a chord over a corner (`CornerChord`),
since a direction's support over a segment is reached at one of its ends. The
chord's contacts are then met in an admissible order (`corner_chord`), and the
chord theorem applies.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- Distance walked on a segment of length `limit` by time `time`. -/
def clampTo (limit time : ℝ) : ℝ := max 0 (min limit time)

/-- `firstLength` along `first`, then `secondLength` along `second`. -/
def twoSegments (first second : ℂ) (firstLength secondLength time : ℝ) : ℂ :=
  (clampTo firstLength time : ℂ) * first +
    (clampTo secondLength (time - firstLength) : ℂ) * second

theorem clampTo_mono (limit : ℝ) : Monotone (clampTo limit) :=
  fun _ _ earlier => max_le_max le_rfl (min_le_min le_rfl earlier)

/-- Both segments together never advance faster than time. -/
theorem clamps_le {firstLength secondLength earlier later : ℝ} (nonneg : 0 ≤ firstLength)
    (ordered : earlier ≤ later) :
    (clampTo firstLength later - clampTo firstLength earlier) +
        (clampTo secondLength (later - firstLength) -
          clampTo secondLength (earlier - firstLength)) ≤
      later - earlier := by
  unfold clampTo
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem twoSegments_dist_le {first second : ℂ} (unitFirst : ‖first‖ = 1)
    (unitSecond : ‖second‖ = 1) {firstLength secondLength earlier later : ℝ}
    (nonneg : 0 ≤ firstLength) (ordered : earlier ≤ later) :
    dist (twoSegments first second firstLength secondLength earlier)
        (twoSegments first second firstLength secondLength later) ≤ dist earlier later := by
  have firstStep := clampTo_mono firstLength ordered
  have secondStep := clampTo_mono secondLength (sub_le_sub_right ordered firstLength)
  rw [dist_comm, Complex.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
  calc ‖twoSegments first second firstLength secondLength later -
          twoSegments first second firstLength secondLength earlier‖
      = ‖((clampTo firstLength later - clampTo firstLength earlier : ℝ) : ℂ) * first +
          ((clampTo secondLength (later - firstLength) -
            clampTo secondLength (earlier - firstLength) : ℝ) : ℂ) * second‖ := by
        unfold twoSegments
        push_cast
        ring_nf
    _ ≤ ‖((clampTo firstLength later - clampTo firstLength earlier : ℝ) : ℂ) * first‖ +
          ‖((clampTo secondLength (later - firstLength) -
            clampTo secondLength (earlier - firstLength) : ℝ) : ℂ) * second‖ :=
        norm_add_le _ _
    _ = (clampTo firstLength later - clampTo firstLength earlier) +
          (clampTo secondLength (later - firstLength) -
            clampTo secondLength (earlier - firstLength)) := by
        rw [norm_mul, norm_mul, unitFirst, unitSecond, mul_one, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith)]
    _ ≤ later - earlier := clamps_le nonneg ordered
    _ = -(earlier - later) := by ring

theorem twoSegments_lipschitz {first second : ℂ} (unitFirst : ‖first‖ = 1)
    (unitSecond : ‖second‖ = 1) {firstLength secondLength : ℝ} (nonneg : 0 ≤ firstLength) :
    LipschitzWith 1 (twoSegments first second firstLength secondLength) := by
  refine LipschitzWith.of_dist_le_mul fun earlier later => ?_
  rw [NNReal.coe_one, one_mul]
  rcases le_total earlier later with ordered | ordered
  · exact twoSegments_dist_le unitFirst unitSecond nonneg ordered
  · rw [dist_comm, dist_comm earlier]
    exact twoSegments_dist_le unitFirst unitSecond nonneg ordered

theorem pair_twoSegments (direction frame first second : ℂ)
    (firstLength secondLength time : ℝ) :
    pair direction (frame * twoSegments first second firstLength secondLength time) =
      clampTo firstLength time * pair direction (frame * first) +
        clampTo secondLength (time - firstLength) * pair direction (frame * second) := by
  simp only [pair, twoSegments, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- On a broken line, a linear form is largest at a vertex. -/
theorem broken_line_le {firstLength secondLength firstSlope secondSlope time : ℝ}
    (firstNonneg : 0 ≤ firstLength) (within : time ∈ Set.Icc 0 (firstLength + secondLength)) :
    clampTo firstLength time * firstSlope +
        clampTo secondLength (time - firstLength) * secondSlope ≤
      max 0 (max (firstLength * firstSlope)
        (firstLength * firstSlope + secondLength * secondSlope)) := by
  obtain ⟨started, finished⟩ := within
  rcases le_total time firstLength with onFirst | onSecond
  · have firstWalked : clampTo firstLength time = time := by
      unfold clampTo
      rw [min_eq_right onFirst, max_eq_right started]
    have secondWalked : clampTo secondLength (time - firstLength) = 0 := by
      unfold clampTo
      exact max_eq_left (min_le_of_right_le (by linarith))
    rw [firstWalked, secondWalked, zero_mul, add_zero]
    rcases le_total 0 firstSlope with rising | falling
    · exact le_max_of_le_right (le_max_of_le_left
        (mul_le_mul_of_nonneg_right onFirst rising))
    · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos started falling)
  · have firstWalked : clampTo firstLength time = firstLength := by
      unfold clampTo
      rw [min_eq_left onSecond, max_eq_right firstNonneg]
    have secondWalked : clampTo secondLength (time - firstLength) = time - firstLength := by
      unfold clampTo
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [firstWalked, secondWalked]
    rcases le_total 0 secondSlope with rising | falling
    · refine le_max_of_le_right (le_max_of_le_right ?_)
      nlinarith
    · refine le_max_of_le_right (le_max_of_le_left ?_)
      nlinarith

theorem clampTo_zero_of_nonpos {limit time : ℝ} (nonpos : time ≤ 0) : clampTo limit time = 0 :=
  max_eq_left (min_le_of_right_le nonpos)

theorem clampTo_self {limit : ℝ} (nonneg : 0 ≤ limit) : clampTo limit limit = limit := by
  unfold clampTo
  rw [min_self, max_eq_right nonneg]

theorem clampTo_of_le {limit time : ℝ} (nonneg : 0 ≤ limit) (beyond : limit ≤ time) :
    clampTo limit time = limit := by
  unfold clampTo
  rw [min_eq_left beyond, max_eq_right nonneg]

/-- A unit frame laying `finish` on the real axis and `corner` on or below it. -/
theorem exists_frame (corner finish : ℂ) :
    ∃ frame : ℂ, ‖frame‖ = 1 ∧ (frame * finish).im = 0 ∧ (frame * corner).im ≤ 0 := by
  obtain ⟨base, baseUnit, baseLevel⟩ : ∃ base : ℂ, ‖base‖ = 1 ∧ (base * finish).im = 0 := by
    by_cases vanishing : finish = 0
    · exact ⟨1, norm_one, by simp [vanishing]⟩
    · have positive : 0 < ‖finish‖ := norm_pos_iff.mpr vanishing
      refine ⟨⟨finish.re / ‖finish‖, -finish.im / ‖finish‖⟩, ?_, ?_⟩
      · have squared : ‖(⟨finish.re / ‖finish‖, -finish.im / ‖finish‖⟩ : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have normSquared : ‖finish‖ ^ 2 = finish.re * finish.re + finish.im * finish.im := by
            rw [Complex.sq_norm, Complex.normSq_apply]
          field_simp
          linarith
        nlinarith [norm_nonneg (⟨finish.re / ‖finish‖, -finish.im / ‖finish‖⟩ : ℂ)]
      · simp only [Complex.mul_im]
        ring
  by_cases downward : (base * corner).im ≤ 0
  · exact ⟨base, baseUnit, baseLevel, downward⟩
  · refine ⟨-base, by rw [norm_neg, baseUnit], ?_, ?_⟩
    · rw [neg_mul, Complex.neg_im, baseLevel, neg_zero]
    · rw [neg_mul, Complex.neg_im]
      linarith [not_le.mp downward]

/-- Two-segment theorem: a plan made of two unit-speed segments that escapes
has length at least `2`. -/
theorem two_segment_bound {first second : ℂ} (unitFirst : ‖first‖ = 1)
    (unitSecond : ‖second‖ = 1) {firstLength secondLength : ℝ} (firstNonneg : 0 ≤ firstLength)
    (secondNonneg : 0 ≤ secondLength)
    (escapes : Escapes (twoSegments first second firstLength secondLength)
      (firstLength + secondLength)) :
    2 ≤ firstLength + secondLength := by
  set path := twoSegments first second firstLength secondLength with path_def
  have lipschitz : LipschitzWith 1 path := twoSegments_lipschitz unitFirst unitSecond firstNonneg
  have origin : path 0 = 0 := by
    simp only [path_def, twoSegments, clampTo_zero_of_nonpos le_rfl,
      clampTo_zero_of_nonpos (by linarith : (0 : ℝ) - firstLength ≤ 0)]
    simp
  obtain ⟨frame, unit, level, below⟩ :=
    exists_frame (path firstLength) (path (firstLength + secondLength))
  have startWithin : (0 : ℝ) ∈ Set.Icc 0 (firstLength + secondLength) := ⟨le_rfl, by linarith⟩
  have cornerWithin : firstLength ∈ Set.Icc 0 (firstLength + secondLength) :=
    ⟨firstNonneg, by linarith⟩
  have endWithin : firstLength + secondLength ∈ Set.Icc 0 (firstLength + secondLength) :=
    ⟨by linarith, le_rfl⟩
  have atStart : frame * path 0 = 0 := by rw [origin, mul_zero]
  have value (direction : ℂ) (time : ℝ) :
      pair direction (frame * path time) =
        clampTo firstLength time * pair direction (frame * first) +
          clampTo secondLength (time - firstLength) * pair direction (frame * second) :=
    pair_twoSegments direction frame first second firstLength secondLength time
  have hull : ∀ direction, ∀ other ∈ Set.Icc 0 (firstLength + secondLength), ∀ bound,
      pair direction (frame * path 0) ≤ bound →
        pair direction (frame * path firstLength) ≤ bound →
          pair direction (frame * path (firstLength + secondLength)) ≤ bound →
            pair direction (frame * path other) ≤ bound := by
    intro direction other within bound startBound cornerBound endBound
    rw [value] at startBound cornerBound endBound ⊢
    rw [clampTo_zero_of_nonpos le_rfl, clampTo_zero_of_nonpos (by linarith)] at startBound
    rw [clampTo_self firstNonneg, sub_self, clampTo_zero_of_nonpos le_rfl] at cornerBound
    rw [clampTo_of_le firstNonneg (by linarith), add_sub_cancel_left,
      clampTo_self secondNonneg] at endBound
    refine (broken_line_le firstNonneg within).trans ?_
    simp only [zero_mul, add_zero] at startBound cornerBound
    exact max_le startBound (max_le cornerBound endBound)
  have startLevel : (frame * path 0).im = 0 := by rw [atStart, Complex.zero_im]
  rcases le_total 0 (frame * path (firstLength + secondLength)).re with rightward | leftward
  · obtain ⟨times, chord⟩ := corner_chord (γ := path) (frame := frame)
      (atLeft := 0) (atCorner := firstLength) (atRight := firstLength + secondLength)
      { unit := unit
        leftWithin := startWithin
        cornerWithin := cornerWithin
        rightWithin := endWithin
        level := by rw [level, startLevel]
        below := by rw [startLevel]; exact below
        leftOfRight := by rw [atStart, Complex.zero_re]; exact rightward
        hull := hull
        visits := Or.inl ⟨firstNonneg, by linarith⟩ }
    exact chord_bound lipschitz origin escapes chord
  · obtain ⟨times, chord⟩ := corner_chord (γ := path) (frame := frame)
      (atLeft := firstLength + secondLength) (atCorner := firstLength) (atRight := 0)
      { unit := unit
        leftWithin := endWithin
        cornerWithin := cornerWithin
        rightWithin := startWithin
        level := by rw [level, startLevel]
        below := by rw [level]; exact below
        leftOfRight := by rw [atStart, Complex.zero_re]; exact leftward
        hull := fun direction other within bound endBound cornerBound startBound =>
          hull direction other within bound startBound cornerBound endBound
        visits := Or.inr ⟨firstNonneg, by linarith⟩ }
    exact chord_bound lipschitz origin escapes chord

end BellmanForest.Chord
