/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Maximizers

/-!
# The rotation argument

Lemma 2 of `docs/zone-lointaine.md`, on the continuous plan directly. Some
direction has two support times (the chord's ends, possibly equal) with,
between them, a support time 160° further on or 160° back.

Otherwise, for every angle, support times at the angle and at the angle
plus 160° never interleave: all of one set come before all of the other. The
angles where the first set comes first, and those where it comes last, are
both closed (`isClosed_ordered`) and cover the line, so one of them is
everything. Nine steps of 160° make four turns: a support time would come
strictly before itself.

The cone of at least 160° in the polygonal proof is the case of a support
time at both directions; ties need no perturbation, since the ends and the
far support may share a time.
-/

@[expose] public section


open Real Set

noncomputable section

namespace BellmanForest.Chord

variable {γ : ℝ → ℂ} {length : ℝ}

/-- 160°. -/
def farTurn : ℝ := 8 * π / 9

/-- Support times strictly increasing by steps of `step`, with nine steps a
whole number of turns, are impossible. -/
theorem no_strict_chain (continuous : Continuous γ) (nonneg : 0 ≤ length) {step : ℝ} (turns : ℤ)
    (period : 9 * step = turns * (2 * π))
    (strict : ∀ angle early late, IsTop γ length angle early →
      IsTop γ length (angle + step) late → early < late) : False := by
  have later : ∀ steps : ℕ, ∀ angle early late, IsTop γ length angle early →
      IsTop γ length (angle + (steps + 1) * step) late → early < late := by
    intro steps
    induction steps with
    | zero =>
      intro angle early late earlyTop lateTop
      refine strict angle early late earlyTop ?_
      simpa using lateTop
    | succ steps previous =>
      intro angle early late earlyTop lateTop
      obtain ⟨middle, middleTop⟩ := exists_isTop continuous nonneg (angle + (steps + 1) * step)
      have first := previous angle early middle earlyTop middleTop
      have second := strict _ middle late middleTop (by
        have angleEq :
            angle + (steps + 1) * step + step = angle + ((steps + 1 : ℕ) + 1) * step := by
          push_cast
          ring
        rw [angleEq]
        exact lateTop)
      exact first.trans second
  obtain ⟨time, top⟩ := exists_isTop continuous nonneg 0
  have back : IsTop γ length (0 + ((8 : ℕ) + 1) * step) time := by
    have angleEq : (0 : ℝ) + ((8 : ℕ) + 1) * step = 0 + turns * (2 * π) := by
      push_cast
      linarith
    rw [angleEq]
    exact (isTop_add_turns turns).mpr top
  exact lt_irrefl time (later 8 0 time time top back)

/-- Lemma 2: some direction has a support time 160° away between two of its
own support times. -/
theorem far_support_between (continuous : Continuous γ) (nonneg : 0 ≤ length) :
    ∃ angle start finish time, IsTop γ length angle start ∧ IsTop γ length angle finish ∧
      (IsTop γ length (angle + farTurn) time ∨ IsTop γ length (angle - farTurn) time) ∧
      start ≤ time ∧ time ≤ finish := by
  by_contra none
  have avoid : ∀ angle start finish time, IsTop γ length angle start →
      IsTop γ length angle finish →
      (IsTop γ length (angle + farTurn) time ∨ IsTop γ length (angle - farTurn) time) →
      start ≤ time → time ≤ finish → False :=
    fun angle start finish time startTop finishTop timeTop early late =>
      none ⟨angle, start, finish, time, startTop, finishTop, timeTop, early, late⟩
  set before := {angle | ∃ early late, IsTop γ length angle early ∧
    IsTop γ length (angle + farTurn) late ∧ early ≤ late} with before_def
  set after := {angle | ∃ early late, IsTop γ length (angle + farTurn) early ∧
    IsTop γ length angle late ∧ early ≤ late} with after_def
  have beforeClosed : IsClosed before :=
    isClosed_ordered continuous (first := fun angle => angle)
      (second := fun angle => angle + farTurn) continuous_id
      (continuous_id.add continuous_const)
  have afterClosed : IsClosed after :=
    isClosed_ordered continuous (first := fun angle => angle + farTurn)
      (second := fun angle => angle) (continuous_id.add continuous_const) continuous_id
  have cover (angle : ℝ) : angle ∈ before ∨ angle ∈ after := by
    obtain ⟨here, hereTop⟩ := exists_isTop continuous nonneg angle
    obtain ⟨there, thereTop⟩ := exists_isTop continuous nonneg (angle + farTurn)
    rcases le_total here there with ordered | ordered
    · exact Or.inl ⟨here, there, hereTop, thereTop, ordered⟩
    · exact Or.inr ⟨there, here, thereTop, hereTop, ordered⟩
  have disjoint (angle : ℝ) (inBefore : angle ∈ before) (inAfter : angle ∈ after) : False := by
    obtain ⟨here, there, hereTop, thereTop, ordered⟩ := inBefore
    obtain ⟨there', here', thereTop', hereTop', ordered'⟩ := inAfter
    rcases le_or_gt there here' with inside | outside
    · exact avoid angle here here' there hereTop hereTop' (Or.inl thereTop) ordered inside
    · refine avoid (angle + farTurn) there' there here' thereTop' thereTop (Or.inr ?_) ordered'
        outside.le
      rwa [add_sub_cancel_right]
  have complement : beforeᶜ = after := by
    ext angle
    constructor
    · intro outside
      exact (cover angle).resolve_left outside
    · intro inAfter inBefore
      exact disjoint angle inBefore inAfter
  have clopen : IsClopen before := ⟨beforeClosed, by
    rw [← isClosed_compl_iff, complement]
    exact afterClosed⟩
  rcases isClopen_iff.mp clopen with empty | everything
  · refine no_strict_chain continuous nonneg (step := -farTurn) (-4)
      (by unfold farTurn; push_cast; ring) fun angle early late earlyTop lateTop => ?_
    have shifted : IsTop γ length (angle + -farTurn + farTurn) early := by
      rwa [neg_add_cancel_right]
    by_contra! notBefore
    have inBefore : angle + -farTurn ∈ before := ⟨late, early, lateTop, shifted, notBefore⟩
    rw [empty] at inBefore
    exact inBefore
  · refine no_strict_chain continuous nonneg (step := farTurn) 4
      (by unfold farTurn; push_cast; ring) fun angle early late earlyTop lateTop => ?_
    by_contra! notBefore
    exact disjoint angle (everything ▸ mem_univ angle) ⟨late, early, lateTop, earlyTop, notBefore⟩

end BellmanForest.Chord
