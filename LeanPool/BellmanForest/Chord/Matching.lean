/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Basic

/-!
# A plan matched to a copy of Gibbs' path

A common parametrisation over `[0, 1]`: `along` runs through the plan's times
`[0, length]`, `gibbs` through the copy's arc length `[0, 2]`, both continuous
and monotone, and the two points they reach stay within `radius`. This is the
Fréchet distance for one given matching.

Every time of the plan and every point of the copy is reached. Contacts of the
plan inherit the order of the copy: if a time of the plan is matched to an
arc length strictly before one matched to another time, it comes no later.
-/

@[expose] public section


open Set

noncomputable section

namespace BellmanForest.Chord

/-- Gibbs' path turned by `rotation` and moved by `shift`. -/
def gibbsCopy (rotation shift : ℂ) (arc : ℝ) : ℂ := rotation * gibbsPath arc + shift

/-- The plan `γ` and the copy of Gibbs' path, walked together over `[0, 1]`
without going back, stay within `radius`. -/
structure GibbsMatching (γ : ℝ → ℂ) (length radius : ℝ) (rotation shift : ℂ)
    (along gibbs : ℝ → ℝ) : Prop where
  unit : ‖rotation‖ = 1
  alongContinuous : ContinuousOn along (Icc 0 1)
  alongMonotone : MonotoneOn along (Icc 0 1)
  gibbsContinuous : ContinuousOn gibbs (Icc 0 1)
  gibbsMonotone : MonotoneOn gibbs (Icc 0 1)
  alongStart : along 0 = 0
  alongEnd : along 1 = length
  gibbsStart : gibbs 0 = 0
  gibbsEnd : gibbs 1 = 2
  close : ∀ step ∈ Icc (0 : ℝ) 1,
    ‖γ (along step) - gibbsCopy rotation shift (gibbs step)‖ ≤ radius

variable {γ : ℝ → ℂ} {length radius : ℝ} {rotation shift : ℂ} {along gibbs : ℝ → ℝ}

theorem GibbsMatching.along_mem
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {step : ℝ} (within : step ∈ Icc (0 : ℝ) 1) : along step ∈ Icc 0 length := by
  have lower := matching.alongMonotone (left_mem_Icc.mpr zero_le_one) within within.1
  have upper := matching.alongMonotone within (right_mem_Icc.mpr zero_le_one) within.2
  rw [matching.alongStart] at lower
  rw [matching.alongEnd] at upper
  exact ⟨lower, upper⟩

theorem GibbsMatching.gibbs_mem
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {step : ℝ} (within : step ∈ Icc (0 : ℝ) 1) : gibbs step ∈ Icc 0 2 := by
  have lower := matching.gibbsMonotone (left_mem_Icc.mpr zero_le_one) within within.1
  have upper := matching.gibbsMonotone within (right_mem_Icc.mpr zero_le_one) within.2
  rw [matching.gibbsStart] at lower
  rw [matching.gibbsEnd] at upper
  exact ⟨lower, upper⟩

/-- Every time of the plan is matched. -/
theorem GibbsMatching.along_onto
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {time : ℝ} (within : time ∈ Icc 0 length) : ∃ step ∈ Icc (0 : ℝ) 1, along step = time := by
  have reached := intermediate_value_Icc zero_le_one matching.alongContinuous
  rw [matching.alongStart, matching.alongEnd] at reached
  exact reached within

/-- Every point of the copy is matched. -/
theorem GibbsMatching.gibbs_onto
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {arc : ℝ} (within : arc ∈ Icc (0 : ℝ) 2) : ∃ step ∈ Icc (0 : ℝ) 1, gibbs step = arc := by
  have reached := intermediate_value_Icc zero_le_one matching.gibbsContinuous
  rw [matching.gibbsStart, matching.gibbsEnd] at reached
  exact reached within

/-- The plan passes within `radius` of every point of the copy. -/
theorem GibbsMatching.passes_near
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {arc : ℝ} (within : arc ∈ Icc (0 : ℝ) 2) :
    ∃ time ∈ Icc 0 length, ‖γ time - gibbsCopy rotation shift arc‖ ≤ radius := by
  obtain ⟨step, stepWithin, reached⟩ := matching.gibbs_onto within
  refine ⟨along step, matching.along_mem stepWithin, ?_⟩
  rw [← reached]
  exact matching.close step stepWithin

/-- Matched times follow the copy: a time matched strictly earlier on the
copy comes no later on the plan. -/
theorem GibbsMatching.along_le
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {early late : ℝ} (earlyWithin : early ∈ Icc (0 : ℝ) 1) (lateWithin : late ∈ Icc (0 : ℝ) 1)
    (before : gibbs early < gibbs late) : along early ≤ along late := by
  rcases le_or_gt early late with ordered | reversed
  · exact matching.alongMonotone earlyWithin lateWithin ordered
  · exact absurd (matching.gibbsMonotone lateWithin earlyWithin reversed.le) (not_le.mpr before)

/-- Two times of the plan, each matched to some arc length, the first one's
strictly before the second one's, come in the same order. -/
theorem GibbsMatching.time_le
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    {earlyTime lateTime earlyArc lateArc : ℝ}
    (earlyMatched : ∃ step ∈ Icc (0 : ℝ) 1, along step = earlyTime ∧ gibbs step = earlyArc)
    (lateMatched : ∃ step ∈ Icc (0 : ℝ) 1, along step = lateTime ∧ gibbs step = lateArc)
    (before : earlyArc < lateArc) : earlyTime ≤ lateTime := by
  obtain ⟨early, earlyWithin, earlyAlong, earlyGibbs⟩ := earlyMatched
  obtain ⟨late, lateWithin, lateAlong, lateGibbs⟩ := lateMatched
  rw [← earlyAlong, ← lateAlong]
  exact matching.along_le earlyWithin lateWithin (by rwa [earlyGibbs, lateGibbs])

end BellmanForest.Chord
