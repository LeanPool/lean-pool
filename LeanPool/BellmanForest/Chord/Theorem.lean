/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.FiveSupports

/-!
# The chord theorem

A plan turned by `frame` has a chord along 0°, the plan below it: two points,
the chord's start and end, both of largest height. It also has a support
point at each of 190°, 250°, 290°, 350°. If the plan meets these six contacts
in an admissible order (chord start and 190° first, then 250° and 290°, then
chord end and 350°, free within each pair) or in the reverse one, and it
escapes, then its length is at least `2`.

Proof: the three rotations laying the chord along an edge give, by escape,
three inequalities on the five supports (`rotation20`, `rotation120`,
`rotation220`). Their combination is the chord certificate (`collect`), which
summation by parts bounds by the length (`admissible_le`).
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- Direction of each contact: chord start, 190°, 250°, 290°, chord end, 350°. -/
def directions : Fin 6 → ℂ := ![up, dir190, dir250, dir290, up, dir350]

/-- A chord of the plan `γ` turned by `frame`, whose six contacts, met at
`times`, are met in an admissible order or in the reverse one. -/
structure AdmissibleChord (γ : ℝ → ℂ) (frame : ℂ) (length : ℝ) (times : Fin 6 → ℝ) : Prop where
  unit : ‖frame‖ = 1
  within : ∀ index, times index ∈ Set.Icc 0 length
  supports : ∀ index, ∀ other ∈ Set.Icc 0 length,
    pair (directions index) (frame * γ other) ≤ pair (directions index) (frame * γ (times index))
  order : Admissible times ∨ Admissible fun index => -times index

theorem turned_lipschitz {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) {frame : ℂ}
    (unit : ‖frame‖ = 1) : LipschitzWith 1 fun time => frame * γ time := by
  refine LipschitzWith.of_dist_le_mul fun first second => ?_
  rw [dist_eq_norm, ← mul_sub, norm_mul, unit, one_mul, ← dist_eq_norm]
  simpa using lipschitz.dist_le_mul first second

/-- Escape with heading `turn · frame`, read on the plan turned by `frame`. -/
theorem turned_contacts {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    {length : ℝ} (escapes : Escapes γ length) {frame turn : ℂ} (unit : ‖frame‖ = 1)
    (turn_unit : ‖turn‖ = 1) :
    ∃ times : ℕ → ℝ, (∀ edge, times edge ∈ Set.Icc 0 length) ∧
      2 * height ≤ pair (edgeNormal 0) (turn * (frame * γ (times 0))) +
        pair (edgeNormal 1) (turn * (frame * γ (times 1))) +
        pair (edgeNormal 2) (turn * (frame * γ (times 2))) := by
  obtain ⟨times, within, bound⟩ := escape_contacts_real lipschitz.continuous origin escapes
    (heading := turn * frame) (by rw [norm_mul, turn_unit, unit, one_mul])
  refine ⟨times, within, ?_⟩
  simpa [Finset.sum_range_succ, mul_assoc] using bound

theorem directions_zero : directions 0 = up := rfl
theorem directions_one : directions 1 = dir190 := rfl
theorem directions_two : directions 2 = dir250 := rfl
theorem directions_three : directions 3 = dir290 := rfl
theorem directions_four : directions 4 = up := rfl
theorem directions_five : directions 5 = dir350 := rfl

/-- The three rotations laying the chord along an edge: escape gives three
inequalities on the six contacts' support values. -/
theorem chord_rotations {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    {length : ℝ} (escapes : Escapes γ length) {frame : ℂ} {times : Fin 6 → ℝ}
    (unit : ‖frame‖ = 1)
    (supports : ∀ index, ∀ other ∈ Set.Icc 0 length,
      pair (directions index) (frame * γ other) ≤
        pair (directions index) (frame * γ (times index))) :
    cos10 ≤ 2 * sin10 * pair dir190 (frame * γ (times 1)) + pair dir290 (frame * γ (times 3)) +
        (pair up (frame * γ (times 0)) + pair up (frame * γ (times 4))) / 2 ∧
      cos10 ≤ sin10 * (pair up (frame * γ (times 0)) + pair up (frame * γ (times 4))) +
        pair dir190 (frame * γ (times 1)) + pair dir350 (frame * γ (times 5)) ∧
      cos10 ≤ 2 * sin10 * pair dir350 (frame * γ (times 5)) +
        (pair up (frame * γ (times 0)) + pair up (frame * γ (times 4))) / 2 +
        pair dir250 (frame * γ (times 2)) := by
  have support0 := supports 0
  have support1 := supports 1
  have support2 := supports 2
  have support3 := supports 3
  have support4 := supports 4
  have support5 := supports 5
  rw [directions_zero] at support0
  rw [directions_one] at support1
  rw [directions_two] at support2
  rw [directions_three] at support3
  rw [directions_four] at support4
  rw [directions_five] at support5
  have lift := fun {small large : ℝ} (below : small ≤ large) =>
    mul_le_mul_of_nonneg_left below sin10_pos.le
  have height_sin := two_height_mul
  obtain ⟨at20, within20, escape20⟩ :=
    turned_contacts lipschitz origin escapes unit norm_turn20
  have scaled20 := lift escape20
  rw [rotation20] at scaled20
  obtain ⟨at120, within120, escape120⟩ :=
    turned_contacts lipschitz origin escapes unit norm_turn120
  have scaled120 := lift escape120
  rw [rotation120] at scaled120
  obtain ⟨at220, within220, escape220⟩ :=
    turned_contacts lipschitz origin escapes unit norm_turn220
  have scaled220 := lift escape220
  rw [rotation220] at scaled220
  refine ⟨?_, ?_, ?_⟩
  · have := lift (support1 (at20 0) (within20 0))
    have := support3 (at20 1) (within20 1)
    have := support0 (at20 2) (within20 2)
    have := support4 (at20 2) (within20 2)
    linarith
  · have := lift (support0 (at120 0) (within120 0))
    have := lift (support4 (at120 0) (within120 0))
    have := support1 (at120 1) (within120 1)
    have := support5 (at120 2) (within120 2)
    linarith
  · have := lift (support5 (at220 0) (within220 0))
    have := support0 (at220 1) (within220 1)
    have := support4 (at220 1) (within220 1)
    have := support2 (at220 2) (within220 2)
    linarith

/-- Chord theorem: a plan that escapes and meets the contacts of one of its
chords in an admissible order has length at least `2`. -/
theorem chord_bound {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    {length : ℝ} (escapes : Escapes γ length) {frame : ℂ} {times : Fin 6 → ℝ}
    (chord : AdmissibleChord γ frame length times) : 2 ≤ length := by
  obtain ⟨bound20, bound120, bound220⟩ :=
    chord_rotations lipschitz origin escapes chord.unit chord.supports
  have collected := collect fun index => frame * γ (times index)
  beta_reduce at collected
  have side_weight : 0 ≤ √3 * cos10 := mul_nonneg (Real.sqrt_nonneg 3) cos10_pos.le
  have combined20 := mul_le_mul_of_nonneg_left bound20 side_weight
  have combined120 := mul_le_mul_of_nonneg_left bound120 (by linarith [sin10_pos] : 0 ≤ 2 * sin10)
  have combined220 := mul_le_mul_of_nonneg_left bound220 side_weight
  have scaled : scale * 2 ≤ scale * ∑ index, pair (weights index) (frame * γ (times index)) := by
    rw [collected]
    unfold scale
    linarith
  have certificate := admissible_le (turned_lipschitz lipschitz chord.unit) chord.within
    chord.order
  exact (le_of_mul_le_mul_left scaled scale_pos).trans certificate

end BellmanForest.Chord
