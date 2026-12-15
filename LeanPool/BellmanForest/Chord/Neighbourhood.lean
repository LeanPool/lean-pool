/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Theorem
public import LeanPool.BellmanForest.Chord.Tilt

/-!
# Near Gibbs' path, the order is forced

A plan matched within `1/20` to a copy of Gibbs' path (`GibbsMatching`) has a
chord (`GibbsMatching.exists_chord`), tilted by at most about 6° from the
copy's. Its four other supports, at 190°, 250°, 290°, 350°, are matched in the
zones `[0, 1/2]`, `[3/4, 5/4]`, `[3/4, 5/4]`, `[3/2, 2]` of the copy, the chord's
ends in `[0, 1/2]` and `[3/2, 2]`. The zones are disjoint and the matching never
goes back, so the plan meets the six contacts in an admissible order: if it
escapes, its length is at least `2` by the chord theorem.
-/

@[expose] public section


open Real Set

noncomputable section

namespace BellmanForest.Chord

variable {γ : ℝ → ℂ} {length radius : ℝ} {rotation shift : ℂ} {along gibbs : ℝ → ℝ}

theorem continuous_pair_frame {γ : ℝ → ℂ} (continuous : Continuous γ) (direction frame : ℂ) :
    Continuous fun time => pair direction (frame * γ time) := by
  have product : Continuous fun time => frame * γ time := continuous_const.mul continuous
  exact (continuous_const.mul (Complex.continuous_re.comp product)).add
    (continuous_const.mul (Complex.continuous_im.comp product))

/-- Every direction has a support, at a matched time. -/
theorem GibbsMatching.exists_support
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    (continuous : Continuous γ) (direction frame : ℂ) :
    ∃ step ∈ Icc (0 : ℝ) 1, ∀ other ∈ Icc 0 length,
      pair direction (frame * γ other) ≤ pair direction (frame * γ (along step)) := by
  have startWithin := matching.along_mem (left_mem_Icc.mpr zero_le_one)
  obtain ⟨best, bestWithin, bestTop⟩ :=
    exists_top (continuous_pair_frame continuous direction frame)
      (startWithin.1.trans startWithin.2)
  obtain ⟨step, stepWithin, rfl⟩ := matching.along_onto bestWithin
  exact ⟨step, stepWithin, bestTop⟩

/-- Local half of Gibbs' conjecture: a plan within `1/20` of a copy of Gibbs'
path, for a common parametrisation, that escapes has length at least `2`. -/
theorem gibbs_neighbourhood_bound (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    (escapes : Escapes γ length)
    (matching : GibbsMatching γ length radius rotation shift along gibbs)
    (radiusSmall : radius ≤ 1 / 20) : 2 ≤ length := by
  have continuous := lipschitz.continuous
  obtain ⟨sine, small, startStep, startWithin, endStep, endWithin, startArc, endArc,
    startSupport, endSupport⟩ := matching.exists_chord continuous radiusSmall
  set frame := frameAt rotation sine with frame_def
  have slackSmall : 2 * radius ≤ 1 / 10 := by linarith
  have zeroArc : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, zero_le_two⟩
  have oneArc : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_one, one_le_two⟩
  have twoArc : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_two, le_rfl⟩
  obtain ⟨step190, within190, support190⟩ := matching.exists_support continuous dir190 frame
  obtain ⟨step250, within250, support250⟩ := matching.exists_support continuous dir250 frame
  obtain ⟨step290, within290, support290⟩ := matching.exists_support continuous dir290 frame
  obtain ⟨step350, within350, support350⟩ := matching.exists_support continuous dir350 frame
  have arc190 := zone190 slackSmall small (matching.gibbs_mem within190)
    (matching.support_profile small inDisc_dir190 within190 support190 zeroArc)
  have arc250 := zone250 slackSmall small (matching.gibbs_mem within250)
    (matching.support_profile small inDisc_dir250 within250 support250 oneArc)
  have arc290 := zone290 slackSmall small (matching.gibbs_mem within290)
    (matching.support_profile small inDisc_dir290 within290 support290 oneArc)
  have arc350 := zone350 slackSmall small (matching.gibbs_mem within350)
    (matching.support_profile small inDisc_dir350 within350 support350 twoArc)
  have startTo250 := matching.along_le startWithin within250 (by linarith [arc250.1])
  have startTo290 := matching.along_le startWithin within290 (by linarith [arc290.1])
  have from190To250 := matching.along_le within190 within250 (by linarith [arc250.1])
  have from190To290 := matching.along_le within190 within290 (by linarith [arc290.1])
  have from250ToEnd := matching.along_le within250 endWithin (by linarith [arc250.2])
  have from250To350 := matching.along_le within250 within350 (by linarith [arc250.2])
  have from290ToEnd := matching.along_le within290 endWithin (by linarith [arc290.2])
  have from290To350 := matching.along_le within290 within350 (by linarith [arc290.2])
  have chord : AdmissibleChord γ frame length
      ![along startStep, along step190, along step250, along step290, along endStep,
        along step350] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [frame_def, frameAt, norm_mul, norm_tiltFrame small, norm_chordBase matching.unit,
        one_mul]
    · intro index
      fin_cases index
      · exact matching.along_mem startWithin
      · exact matching.along_mem within190
      · exact matching.along_mem within250
      · exact matching.along_mem within290
      · exact matching.along_mem endWithin
      · exact matching.along_mem within350
    · intro index
      fin_cases index
      · exact startSupport
      · exact support190
      · exact support250
      · exact support290
      · exact endSupport
      · exact support350
    · left
      change max (along startStep) (along step190) ≤ min (along step250) (along step290) ∧
        max (along step250) (along step290) ≤ min (along endStep) (along step350)
      exact ⟨max_le (le_min startTo250 startTo290) (le_min from190To250 from190To290),
        max_le (le_min from250ToEnd from250To350) (le_min from290ToEnd from290To350)⟩
  exact chord_bound lipschitz origin escapes chord

end BellmanForest.Chord
