/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.PartialSums

/-!
# Support times of a plan, direction by direction

For a continuous plan over `[0, length]`, every direction `heading angle` has
support times, where `⟨heading angle, γ time⟩` is largest (`exists_isTop`).
They depend on the angle with a closed graph, so the angles where some
support time in one direction comes no later than some support time in
another form a closed set (`isClosed_ordered`): this is what the rotation
argument needs, with no polygon and no general position.
-/

@[expose] public section


open Real Set

noncomputable section

namespace BellmanForest.Chord

variable {γ : ℝ → ℂ} {length : ℝ}

/-- The unit vector at `angle`. -/
def heading (angle : ℝ) : ℂ := ⟨Real.cos angle, Real.sin angle⟩

/-- `time` is a support time of the plan in direction `heading angle`. -/
def IsTop (γ : ℝ → ℂ) (length angle time : ℝ) : Prop :=
  time ∈ Icc 0 length ∧
    ∀ other ∈ Icc 0 length, pair (heading angle) (γ other) ≤ pair (heading angle) (γ time)

theorem continuous_pair_heading (continuous : Continuous γ) :
    Continuous fun point : ℝ × ℝ => pair (heading point.1) (γ point.2) := by
  simp only [pair, heading]
  have path : Continuous fun point : ℝ × ℝ => γ point.2 := continuous.comp continuous_snd
  exact ((Real.continuous_cos.comp continuous_fst).mul (Complex.continuous_re.comp path)).add
    ((Real.continuous_sin.comp continuous_fst).mul (Complex.continuous_im.comp path))

theorem exists_isTop (continuous : Continuous γ) (nonneg : 0 ≤ length) (angle : ℝ) :
    ∃ time, IsTop γ length angle time := by
  have along : Continuous fun time => pair (heading angle) (γ time) := by
    simp only [pair]
    exact (continuous_const.mul (Complex.continuous_re.comp continuous)).add
      (continuous_const.mul (Complex.continuous_im.comp continuous))
  obtain ⟨best, within, top⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr nonneg) along.continuousOn
  exact ⟨best, within, top⟩

theorem heading_add_turns (angle : ℝ) (turns : ℤ) :
    heading (angle + turns * (2 * π)) = heading angle := by
  simp only [heading, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem isTop_add_turns {angle time : ℝ} (turns : ℤ) :
    IsTop γ length (angle + turns * (2 * π)) time ↔ IsTop γ length angle time := by
  unfold IsTop
  rw [heading_add_turns]

/-- Angles where a support time in direction `first angle` comes no later
than one in direction `second angle`: a closed set. -/
theorem isClosed_ordered (continuous : Continuous γ) {first second : ℝ → ℝ}
    (firstContinuous : Continuous first) (secondContinuous : Continuous second) :
    IsClosed {angle | ∃ early late, IsTop γ length (first angle) early ∧
      IsTop γ length (second angle) late ∧ early ≤ late} := by
  set span := Icc (0 : ℝ) length
  have value (direction : ℝ → ℝ) (directionContinuous : Continuous direction)
      (time : ℝ × (span × span) → ℝ) (timeContinuous : Continuous time) :
      Continuous fun point : ℝ × (span × span) =>
        pair (heading (direction point.1)) (γ (time point)) := by
    simp only [pair, heading]
    have pathContinuous : Continuous fun point : ℝ × (span × span) => γ (time point) :=
      continuous.comp timeContinuous
    have angleContinuous : Continuous fun point : ℝ × (span × span) => direction point.1 :=
      directionContinuous.comp continuous_fst
    exact ((Real.continuous_cos.comp angleContinuous).mul
      (Complex.continuous_re.comp pathContinuous)).add
      ((Real.continuous_sin.comp angleContinuous).mul (Complex.continuous_im.comp pathContinuous))
  have earlyContinuous : Continuous fun point : ℝ × (span × span) => (point.2.1 : ℝ) :=
    (continuous_fst.comp continuous_snd).subtype_val
  have lateContinuous : Continuous fun point : ℝ × (span × span) => (point.2.2 : ℝ) :=
    (continuous_snd.comp continuous_snd).subtype_val
  set graph : Set (ℝ × (span × span)) :=
    (⋂ other ∈ span, {point | pair (heading (first point.1)) (γ other) ≤
        pair (heading (first point.1)) (γ point.2.1)}) ∩
      ((⋂ other ∈ span, {point | pair (heading (second point.1)) (γ other) ≤
        pair (heading (second point.1)) (γ point.2.2)}) ∩
      {point | (point.2.1 : ℝ) ≤ point.2.2}) with graph_def
  have closed : IsClosed graph :=
    (isClosed_biInter fun other _ => isClosed_le (value first firstContinuous _ continuous_const)
      (value first firstContinuous _ earlyContinuous)).inter
      ((isClosed_biInter fun other _ => isClosed_le
        (value second secondContinuous _ continuous_const)
        (value second secondContinuous _ lateContinuous)).inter
        (isClosed_le earlyContinuous lateContinuous))
  have image : Prod.fst '' graph = {angle | ∃ early late, IsTop γ length (first angle) early ∧
      IsTop γ length (second angle) late ∧ early ≤ late} := by
    ext angle
    simp only [graph_def, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      IsTop]
    constructor
    · rintro ⟨⟨angle, early, late⟩, ⟨earlyTop, lateTop, ordered⟩, rfl⟩
      exact ⟨early, late, ⟨early.property, earlyTop⟩, ⟨late.property, lateTop⟩, ordered⟩
    · rintro ⟨early, late, ⟨earlyWithin, earlyTop⟩, ⟨lateWithin, lateTop⟩, ordered⟩
      exact ⟨⟨angle, ⟨early, earlyWithin⟩, ⟨late, lateWithin⟩⟩, ⟨earlyTop, lateTop, ordered⟩,
        rfl⟩
  rw [← image]
  exact isClosedMap_fst_of_compactSpace graph closed

end BellmanForest.Chord
