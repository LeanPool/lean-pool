/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.NearSupport

/-!
# The tilted chord of a plan matched to Gibbs' path

Cut the plan at the time matched to the copy's corner: an early and a late
portion. For each tilt, take the highest point of each portion along the
chord's normal. Tilted down by `tiltLimit`, every support of the plan is
matched before the corner, so the early portion is at least as high; tilted
up, the late one is. By the intermediate value theorem some tilt makes both
equally high: their highest points are two supports of the whole plan, a
chord, one matched within `1/2` of the start, the other within `1/2` of the end.
-/

@[expose] public section


open Real Set

noncomputable section

namespace BellmanForest.Chord

/-- The chord frame of the copy, tilted by the angle of sine `sine`. -/
def frameAt (rotation : ℂ) (sine : ℝ) : ℂ := tiltFrame sine * chordBase rotation

/-- Height of the plan at `time` along the tilted chord's normal. -/
def chordHeight (γ : ℝ → ℂ) (rotation : ℂ) (sine time : ℝ) : ℝ :=
  pair up (frameAt rotation sine * γ time)

/-- Highest height over `portion`. -/
def portionTop (γ : ℝ → ℂ) (rotation : ℂ) (portion : Set ℝ) (sine : ℝ) : ℝ :=
  sSup ((fun time => chordHeight γ rotation sine time) '' portion)

theorem tiltFrame_eq (sine : ℝ) : tiltFrame sine = (√(1 - sine ^ 2) : ℂ) + (sine : ℂ) * Complex.I :=
  Complex.ext (by simp [tiltFrame]) (by simp [tiltFrame])

theorem continuous_tiltFrame : Continuous tiltFrame := by
  rw [funext tiltFrame_eq]
  fun_prop

theorem continuous_chordHeight {γ : ℝ → ℂ} (continuous : Continuous γ) (rotation : ℂ) :
    Continuous fun point : ℝ × ℝ => chordHeight γ rotation point.1 point.2 := by
  have expand : (fun point : ℝ × ℝ => chordHeight γ rotation point.1 point.2) =
      fun point => (tiltFrame point.1 * chordBase rotation * γ point.2).im := by
    funext point
    simp [chordHeight, frameAt, pair, up]
  rw [expand]
  exact Complex.continuous_im.comp
    (((continuous_tiltFrame.comp continuous_fst).mul continuous_const).mul
      (continuous.comp continuous_snd))

theorem continuous_chordHeight_at {γ : ℝ → ℂ} (continuous : Continuous γ) (rotation : ℂ)
    (sine : ℝ) : Continuous (chordHeight γ rotation sine) := by
  have expand : chordHeight γ rotation sine =
      fun time => (tiltFrame sine * chordBase rotation * γ time).im := by
    funext time
    simp [chordHeight, frameAt, pair, up]
  rw [expand]
  exact Complex.continuous_im.comp (continuous_const.mul continuous)

theorem exists_top {height : ℝ → ℝ} (continuous : Continuous height) {low high : ℝ}
    (ordered : low ≤ high) :
    ∃ best ∈ Icc low high, ∀ other ∈ Icc low high, height other ≤ height best :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ordered) continuous.continuousOn

theorem sSup_eq_of_top {height : ℝ → ℝ} {portion : Set ℝ} {best : ℝ} (mem : best ∈ portion)
    (top : ∀ other ∈ portion, height other ≤ height best) :
    sSup (height '' portion) = height best :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem height mem, by
    rintro _ ⟨other, within, rfl⟩
    exact top other within⟩

variable {γ : ℝ → ℂ} {length radius : ℝ} {rotation shift : ℂ} {along gibbs : ℝ → ℝ}

/-- How much higher the portion before `split` is than the one after. -/
def tiltGap (γ : ℝ → ℂ) (rotation : ℂ) (split length sine : ℝ) : ℝ :=
  portionTop γ rotation (Icc 0 split) sine - portionTop γ rotation (Icc split length) sine

/-- Every time between two matched times is matched in between. -/
theorem GibbsMatching.step_between
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {early late : ℝ} (earlyWithin : early ∈ Icc (0 : ℝ) 1) (lateWithin : late ∈ Icc (0 : ℝ) 1)
    (ordered : early ≤ late) {time : ℝ} (between : time ∈ Icc (along early) (along late)) :
    ∃ step ∈ Icc early late, along step = time :=
  intermediate_value_Icc ordered
    (matching.alongContinuous.mono (Icc_subset_Icc earlyWithin.1 lateWithin.2)) between

/-- A support along the tilted chord's normal is matched within `1/2` of an
end of the copy. -/
theorem GibbsMatching.support_ends
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    (radiusSmall : radius ≤ 1 / 20) {sine : ℝ} (small : |sine| ≤ tiltLimit)
    {step : ℝ} (stepWithin : step ∈ Icc (0 : ℝ) 1)
    (support : ∀ other ∈ Icc 0 length,
      chordHeight γ rotation sine other ≤ chordHeight γ rotation sine (along step)) :
    gibbs step ≤ 1 / 2 ∨ 3 / 2 ≤ gibbs step :=
  zoneUp (by linarith) small (matching.gibbs_mem stepWithin)
    (matching.support_profile small inDisc_up stepWithin support ⟨le_rfl, zero_le_two⟩)
    (matching.support_profile small inDisc_up stepWithin support ⟨zero_le_two, le_rfl⟩)

/-- Tilted down by `tiltLimit`, a support is matched before the corner. -/
theorem GibbsMatching.support_before_corner
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    (radiusSmall : radius ≤ 1 / 20) {step : ℝ} (stepWithin : step ∈ Icc (0 : ℝ) 1)
    (support : ∀ other ∈ Icc 0 length,
      chordHeight γ rotation (-tiltLimit) other ≤
        chordHeight γ rotation (-tiltLimit) (along step)) :
    gibbs step < 1 := by
  have small : |-tiltLimit| ≤ tiltLimit := by unfold tiltLimit; norm_num
  have high := matching.support_profile small inDisc_up stepWithin support
    ⟨le_rfl, zero_le_two⟩
  by_contra! late
  exact absurd high (not_le.mpr (up_below_start small (by unfold tiltLimit; linarith)
    ⟨late, (matching.gibbs_mem stepWithin).2⟩))

/-- Tilted up by `tiltLimit`, a support is matched after the corner. -/
theorem GibbsMatching.support_after_corner
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    (radiusSmall : radius ≤ 1 / 20) {step : ℝ} (stepWithin : step ∈ Icc (0 : ℝ) 1)
    (support : ∀ other ∈ Icc 0 length,
      chordHeight γ rotation tiltLimit other ≤ chordHeight γ rotation tiltLimit (along step)) :
    1 < gibbs step := by
  have small : |tiltLimit| ≤ tiltLimit := by unfold tiltLimit; norm_num
  have high := matching.support_profile small inDisc_up stepWithin support
    ⟨zero_le_two, le_rfl⟩
  by_contra! early
  exact absurd high (not_le.mpr (up_below_end small (by unfold tiltLimit; linarith)
    ⟨(matching.gibbs_mem stepWithin).1, early⟩))

/-- The chord: a tilt and two supports along its normal, matched within `1/2`
of the start and of the end of the copy. -/
theorem GibbsMatching.exists_chord
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    (continuous : Continuous γ) (radiusSmall : radius ≤ 1 / 20) :
    ∃ sine, |sine| ≤ tiltLimit ∧
      ∃ startStep ∈ Icc (0 : ℝ) 1, ∃ endStep ∈ Icc (0 : ℝ) 1,
        gibbs startStep ≤ 1 / 2 ∧ 3 / 2 ≤ gibbs endStep ∧
        (∀ other ∈ Icc 0 length,
          chordHeight γ rotation sine other ≤ chordHeight γ rotation sine (along startStep)) ∧
        ∀ other ∈ Icc 0 length,
          chordHeight γ rotation sine other ≤ chordHeight γ rotation sine (along endStep) := by
  obtain ⟨corner, cornerWithin, cornerArc⟩ :=
    matching.gibbs_onto (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num)
  set split := along corner with split_def
  have splitWithin := matching.along_mem cornerWithin
  have lengthNonneg : 0 ≤ length := splitWithin.1.trans splitWithin.2
  have height := continuous_chordHeight continuous rotation
  have heightAt := continuous_chordHeight_at continuous rotation
  have tops (sine : ℝ) : ∃ early ∈ Icc 0 split, ∃ late ∈ Icc split length,
      (∀ other ∈ Icc 0 split,
        chordHeight γ rotation sine other ≤ chordHeight γ rotation sine early) ∧
      (∀ other ∈ Icc split length,
        chordHeight γ rotation sine other ≤ chordHeight γ rotation sine late) ∧
      portionTop γ rotation (Icc 0 split) sine = chordHeight γ rotation sine early ∧
      portionTop γ rotation (Icc split length) sine = chordHeight γ rotation sine late := by
    obtain ⟨early, earlyWithin, earlyTop⟩ := exists_top (heightAt sine) splitWithin.1
    obtain ⟨late, lateWithin, lateTop⟩ := exists_top (heightAt sine) splitWithin.2
    exact ⟨early, earlyWithin, late, lateWithin, earlyTop, lateTop,
      sSup_eq_of_top earlyWithin earlyTop, sSup_eq_of_top lateWithin lateTop⟩
  have lateInside {late : ℝ} (lateWithin : late ∈ Icc split length) : late ∈ Icc 0 length :=
    ⟨splitWithin.1.trans lateWithin.1, lateWithin.2⟩
  have earlyInside {early : ℝ} (earlyWithin : early ∈ Icc 0 split) : early ∈ Icc 0 length :=
    ⟨earlyWithin.1, earlyWithin.2.trans splitWithin.2⟩
  have gapContinuous : Continuous (tiltGap γ rotation split length) :=
    (isCompact_Icc.continuous_sSup height).sub (isCompact_Icc.continuous_sSup height)
  have gapLow : 0 ≤ tiltGap γ rotation split length (-tiltLimit) := by
    obtain ⟨early, earlyWithin, late, lateWithin, earlyTop, -, earlyEq, lateEq⟩ :=
      tops (-tiltLimit)
    obtain ⟨best, bestWithin, bestTop⟩ := exists_top (heightAt (-tiltLimit)) lengthNonneg
    obtain ⟨step, stepWithin, rfl⟩ := matching.along_onto bestWithin
    have before := matching.support_before_corner radiusSmall stepWithin bestTop
    have bestEarly : along step ∈ Icc 0 split :=
      ⟨bestWithin.1, matching.along_le stepWithin cornerWithin (by rwa [cornerArc])⟩
    have := earlyTop _ bestEarly
    have := bestTop late (lateInside lateWithin)
    simp only [tiltGap, earlyEq, lateEq]
    linarith
  have gapHigh : tiltGap γ rotation split length tiltLimit ≤ 0 := by
    obtain ⟨early, earlyWithin, late, lateWithin, -, lateTop, earlyEq, lateEq⟩ := tops tiltLimit
    obtain ⟨best, bestWithin, bestTop⟩ := exists_top (heightAt tiltLimit) lengthNonneg
    obtain ⟨step, stepWithin, rfl⟩ := matching.along_onto bestWithin
    have after := matching.support_after_corner radiusSmall stepWithin bestTop
    have bestLate : along step ∈ Icc split length :=
      ⟨matching.along_le cornerWithin stepWithin (by rwa [cornerArc]), bestWithin.2⟩
    have := lateTop _ bestLate
    have := bestTop early (earlyInside earlyWithin)
    simp only [tiltGap, earlyEq, lateEq]
    linarith
  obtain ⟨sine, sineWithin, balanced⟩ :=
    intermediate_value_Icc' (show -tiltLimit ≤ tiltLimit by unfold tiltLimit; norm_num)
      gapContinuous.continuousOn ⟨gapHigh, gapLow⟩
  have small : |sine| ≤ tiltLimit := abs_le.mpr sineWithin
  obtain ⟨early, earlyWithin, late, lateWithin, earlyTop, lateTop, earlyEq, lateEq⟩ := tops sine
  have level : chordHeight γ rotation sine early = chordHeight γ rotation sine late := by
    simp only [tiltGap, earlyEq, lateEq] at balanced
    linarith
  have whole {best : ℝ}
      (earlyBelow : chordHeight γ rotation sine early ≤ chordHeight γ rotation sine best)
      (lateBelow : chordHeight γ rotation sine late ≤ chordHeight γ rotation sine best) :
      ∀ other ∈ Icc 0 length,
        chordHeight γ rotation sine other ≤ chordHeight γ rotation sine best := by
    intro other within
    rcases le_total other split with before | after
    · exact (earlyTop other ⟨within.1, before⟩).trans earlyBelow
    · exact (lateTop other ⟨after, within.2⟩).trans lateBelow
  have earlyBetween : early ∈ Icc (along 0) (along corner) := by
    rw [matching.alongStart]
    exact earlyWithin
  have lateBetween : late ∈ Icc (along corner) (along 1) := by
    rw [matching.alongEnd]
    exact lateWithin
  have zeroWithin : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have oneWithin : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨startStep, startRange, startAlong⟩ :=
    matching.step_between zeroWithin cornerWithin cornerWithin.1 earlyBetween
  obtain ⟨endStep, endRange, endAlong⟩ :=
    matching.step_between cornerWithin oneWithin cornerWithin.2 lateBetween
  have startWithin : startStep ∈ Icc (0 : ℝ) 1 := ⟨startRange.1, startRange.2.trans cornerWithin.2⟩
  have endWithin : endStep ∈ Icc (0 : ℝ) 1 := ⟨cornerWithin.1.trans endRange.1, endRange.2⟩
  have startSupport :=
    whole (best := along startStep) (by rw [startAlong]) (by rw [startAlong, level])
  have endSupport := whole (best := along endStep) (by rw [endAlong, level]) (by rw [endAlong])
  have startBeforeCorner : gibbs startStep ≤ 1 := by
    rw [← cornerArc]
    exact matching.gibbsMonotone startWithin cornerWithin startRange.2
  have endAfterCorner : 1 ≤ gibbs endStep := by
    rw [← cornerArc]
    exact matching.gibbsMonotone cornerWithin endWithin endRange.1
  refine ⟨sine, small, startStep, startWithin, endStep, endWithin, ?_, ?_, startSupport, endSupport⟩
  · rcases matching.support_ends radiusSmall small startWithin startSupport with near | far
    · exact near
    · linarith
  · rcases matching.support_ends radiusSmall small endWithin endSupport with near | far
    · linarith
    · exact far

end BellmanForest.Chord
