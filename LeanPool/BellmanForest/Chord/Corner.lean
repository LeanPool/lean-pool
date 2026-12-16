/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Theorem

/-!
# A chord over a corner

Three points of the plan turned by `frame`: `left` and `right` on a horizontal
chord, `left` not to the right of `right`, and `corner` below the chord. If
these three points support at least as far as any point of the plan, in every
direction, and the plan visits them in the order left, corner, right or in the
reverse one, then it meets the six contacts of the chord in an admissible order.

Each support is taken at one of the three points, preferring the chord's end
on its own side for 190°, 350° and the corner for 250°, 290°. The order can only
break if the corner supports strictly further at 190° while the left end
supports strictly further at 250° (or the mirror clash at 290°, 350°). Both
would put the offset `left - corner` in an empty cone: their combination is
`-(√3/2)·(left - corner).im ≤ 0`.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- The preferred time, unless the other one supports strictly further. -/
def best (value : ℝ → ℝ) (preferred other : ℝ) : ℝ :=
  if value other ≤ value preferred then preferred else other

theorem preferred_le_best (value : ℝ → ℝ) (preferred other : ℝ) :
    value preferred ≤ value (best value preferred other) := by
  unfold best
  split_ifs with closer
  · exact le_rfl
  · exact (not_le.mp closer).le

theorem other_le_best (value : ℝ → ℝ) (preferred other : ℝ) :
    value other ≤ value (best value preferred other) := by
  unfold best
  split_ifs with closer
  · exact closer
  · exact le_rfl

theorem best_mem (value : ℝ → ℝ) (preferred other : ℝ) :
    best value preferred other = preferred ∨ best value preferred other = other := by
  unfold best
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem double_sin_pos : 0 < 2 * sin10 * cos10 := by
  have := mul_pos sin10_pos cos10_pos
  linarith

theorem tilt_identity (across down : ℝ) :
    2 * sin10 * cos10 * (cos10 * across + sin10 * down) -
        cos10 * (2 * sin10 * cos10 * across + (2 * cos10 ^ 2 - 1) * down) =
      -(√3 / 2) * down := by
  linear_combination (2 * cos10 * down) * pythagoras - down * triple_cos

/-- At the chord's left end: a corner supporting strictly further at 190°
supports at least as far at 250°. -/
theorem left_clash {left corner : ℂ} (below : corner.im ≤ left.im)
    (further : pair dir190 left < pair dir190 corner) :
    pair dir250 left ≤ pair dir250 corner := by
  simp only [pair, dir190, dir250] at further ⊢
  by_contra! closer
  have key := tilt_identity (left.re - corner.re) (left.im - corner.im)
  nlinarith [mul_pos double_sin_pos (sub_pos.mpr further), mul_pos cos10_pos (sub_pos.mpr closer),
    mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr below)]

/-- At the chord's right end: a right end supporting strictly further at 290°
supports at least as far at 350°. -/
theorem right_clash {corner right : ℂ} (below : corner.im ≤ right.im)
    (further : pair dir290 corner < pair dir290 right) :
    pair dir350 corner ≤ pair dir350 right := by
  simp only [pair, dir290, dir350] at further ⊢
  by_contra! closer
  have key := tilt_identity (corner.re - right.re) (right.im - corner.im)
  nlinarith [mul_pos cos10_pos (sub_pos.mpr further), mul_pos double_sin_pos (sub_pos.mpr closer),
    mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr below)]

private theorem corner_contact_order {α : Type*} [LinearOrder α]
    {left corner right first nearLeft nearRight last : α}
    (leftCorner : left ≤ corner) (cornerRight : corner ≤ right)
    (firstMem : first = left ∨ first = corner)
    (nearLeftMem : nearLeft = corner ∨ nearLeft = left)
    (nearRightMem : nearRight = corner ∨ nearRight = right)
    (lastMem : last = right ∨ last = corner)
    (leftCases : first = left ∨ nearLeft = corner)
    (rightCases : nearRight = corner ∨ last = right) :
    max left first ≤ min nearLeft nearRight ∧ max nearLeft nearRight ≤ min right last := by
  have leftNear : left ≤ nearLeft := nearLeftMem.elim
    (fun h => h.symm ▸ leftCorner) (fun h => h.symm ▸ le_rfl)
  have nearCorner : nearLeft ≤ corner := nearLeftMem.elim
    (fun h => h.symm ▸ le_rfl) (fun h => h.symm ▸ leftCorner)
  have firstCorner : first ≤ corner := firstMem.elim
    (fun h => h.symm ▸ leftCorner) (fun h => h.symm ▸ le_rfl)
  have cornerNear : corner ≤ nearRight := nearRightMem.elim
    (fun h => h.symm ▸ le_rfl) (fun h => h.symm ▸ cornerRight)
  have nearRightBound : nearRight ≤ right := nearRightMem.elim
    (fun h => h.symm ▸ cornerRight) (fun h => h.symm ▸ le_rfl)
  have cornerLast : corner ≤ last := lastMem.elim
    (fun h => h.symm ▸ cornerRight) (fun h => h.symm ▸ le_rfl)
  have firstNear : first ≤ nearLeft := leftCases.elim
    (fun h => h.symm ▸ leftNear) (fun h => h.symm ▸ firstCorner)
  have nearLast : nearRight ≤ last := rightCases.elim
    (fun h => h.symm ▸ cornerLast) (fun h => h.symm ▸ nearRightBound)
  exact ⟨le_min (max_le leftNear firstNear)
      (max_le (leftCorner.trans cornerNear) (firstCorner.trans cornerNear)),
    le_min (max_le (nearCorner.trans cornerRight) nearRightBound)
      (max_le (nearCorner.trans cornerLast) nearLast)⟩


/-- A plan turned by `frame` whose points at `atLeft`, `atCorner`, `atRight`
span a chord over a corner and dominate every support. -/
structure CornerChord (γ : ℝ → ℂ) (frame : ℂ) (length atLeft atCorner atRight : ℝ) : Prop where
  unit : ‖frame‖ = 1
  leftWithin : atLeft ∈ Set.Icc 0 length
  cornerWithin : atCorner ∈ Set.Icc 0 length
  rightWithin : atRight ∈ Set.Icc 0 length
  level : (frame * γ atRight).im = (frame * γ atLeft).im
  below : (frame * γ atCorner).im ≤ (frame * γ atLeft).im
  leftOfRight : (frame * γ atLeft).re ≤ (frame * γ atRight).re
  hull : ∀ direction, ∀ other ∈ Set.Icc 0 length, ∀ bound,
    pair direction (frame * γ atLeft) ≤ bound → pair direction (frame * γ atCorner) ≤ bound →
      pair direction (frame * γ atRight) ≤ bound → pair direction (frame * γ other) ≤ bound
  visits : atLeft ≤ atCorner ∧ atCorner ≤ atRight ∨ atRight ≤ atCorner ∧ atCorner ≤ atLeft

theorem best_within {value : ℝ → ℝ} {preferred other length : ℝ}
    (preferredWithin : preferred ∈ Set.Icc 0 length) (otherWithin : other ∈ Set.Icc 0 length) :
    best value preferred other ∈ Set.Icc 0 length := by
  rcases best_mem value preferred other with chosen | chosen <;> rw [chosen] <;> assumption

theorem corner_chord {γ : ℝ → ℂ} {frame : ℂ} {length atLeft atCorner atRight : ℝ}
    (corner : CornerChord γ frame length atLeft atCorner atRight) :
    ∃ times, AdmissibleChord γ frame length times := by
  have level := corner.level
  have below := corner.below
  have leftOfRight := corner.leftOfRight
  have shift := sub_nonneg.mpr leftOfRight
  set left := frame * γ atLeft
  set middle := frame * γ atCorner
  set right := frame * γ atRight
  set value := fun (direction : ℂ) (time : ℝ) => pair direction (frame * γ time) with value_def
  set first190 := best (value dir190) atLeft atCorner
  set mid250 := best (value dir250) atCorner atLeft
  set mid290 := best (value dir290) atCorner atRight
  set last350 := best (value dir350) atRight atCorner
  have dropped190 : pair dir190 right ≤ pair dir190 left := by
    simp only [pair, dir190]
    rw [level]
    nlinarith [mul_nonneg cos10_pos.le shift]
  have dropped250 : pair dir250 right ≤ pair dir250 left := by
    simp only [pair, dir250]
    nlinarith [mul_nonneg double_sin_pos.le shift]
  have dropped290 : pair dir290 left ≤ pair dir290 right := by
    simp only [pair, dir290]
    nlinarith [mul_nonneg double_sin_pos.le shift]
  have dropped350 : pair dir350 left ≤ pair dir350 right := by
    simp only [pair, dir350]
    rw [level]
    nlinarith [mul_nonneg cos10_pos.le shift]
  have upCorner : pair up middle ≤ pair up left := by
    simp only [pair, up]
    linarith
  have upRight : pair up right = pair up left := by
    simp only [pair, up]
    linarith
  have leftCases : first190 = atLeft ∨ mid250 = atCorner := by
    by_cases closer190 : value dir190 atCorner ≤ value dir190 atLeft
    · left
      simp only [first190, best, ite_eq_left closer190]
    · right
      simp only [mid250, best]
      rw [ite_eq_left (left_clash below (not_le.mp closer190))]
  have rightCases : mid290 = atCorner ∨ last350 = atRight := by
    by_cases closer290 : value dir290 atRight ≤ value dir290 atCorner
    · left
      simp only [mid290, best, ite_eq_left closer290]
    · right
      simp only [last350, best]
      rw [ite_eq_left (right_clash (below.trans_eq level.symm) (not_le.mp closer290))]
  refine ⟨![atLeft, first190, mid250, mid290, atRight, last350], corner.unit, ?_, ?_, ?_⟩
  · intro index
    fin_cases index
    · exact corner.leftWithin
    · exact best_within corner.leftWithin corner.cornerWithin
    · exact best_within corner.cornerWithin corner.leftWithin
    · exact best_within corner.cornerWithin corner.rightWithin
    · exact corner.rightWithin
    · exact best_within corner.rightWithin corner.cornerWithin
  · intro index other within
    fin_cases index
    · exact corner.hull up other within _ le_rfl upCorner upRight.le
    · exact corner.hull dir190 other within _ (preferred_le_best (value dir190) _ _)
        (other_le_best (value dir190) _ _)
        (dropped190.trans (preferred_le_best (value dir190) _ _))
    · exact corner.hull dir250 other within _ (other_le_best (value dir250) _ _)
        (preferred_le_best (value dir250) _ _)
        (dropped250.trans (other_le_best (value dir250) _ _))
    · exact corner.hull dir290 other within _
        (dropped290.trans (other_le_best (value dir290) _ _))
        (preferred_le_best (value dir290) _ _) (other_le_best (value dir290) _ _)
    · exact corner.hull up other within _ upRight.symm.le (upCorner.trans upRight.symm.le) le_rfl
    · exact corner.hull dir350 other within _
        (dropped350.trans (preferred_le_best (value dir350) _ _))
        (other_le_best (value dir350) _ _) (preferred_le_best (value dir350) _ _)
  · have mem190 := best_mem (value dir190) atLeft atCorner
    have mem250 := best_mem (value dir250) atCorner atLeft
    have mem290 := best_mem (value dir290) atCorner atRight
    have mem350 := best_mem (value dir350) atRight atCorner
    rcases corner.visits with ⟨leftCorner, cornerRight⟩ | ⟨rightCorner, cornerLeft⟩
    · left
      change max atLeft first190 ≤ min mid250 mid290 ∧ max mid250 mid290 ≤ min atRight last350
      exact corner_contact_order leftCorner cornerRight mem190 mem250 mem290 mem350
        leftCases rightCases
    · right
      change max (-atLeft) (-first190) ≤ min (-mid250) (-mid290) ∧
        max (-mid250) (-mid290) ≤ min (-atRight) (-last350)
      exact corner_contact_order (neg_le_neg cornerLeft) (neg_le_neg rightCorner)
        (mem190.imp (congrArg Neg.neg) (congrArg Neg.neg))
        (mem250.imp (congrArg Neg.neg) (congrArg Neg.neg))
        (mem290.imp (congrArg Neg.neg) (congrArg Neg.neg))
        (mem350.imp (congrArg Neg.neg) (congrArg Neg.neg))
        (leftCases.imp (congrArg Neg.neg) (congrArg Neg.neg))
        (rightCases.imp (congrArg Neg.neg) (congrArg Neg.neg))

end BellmanForest.Chord
