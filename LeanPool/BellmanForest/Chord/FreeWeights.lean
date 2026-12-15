/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Theorem

/-!
# The chord theorem with free weights

The chord theorem weighs the three rotations laying the chord along an edge
(`chord_rotations`) with fixed irrational weights. Any weights `left`, `base`,
`right ≥ 0` (on the rotations by 20°, 120°, 220°) work as well: their sum is a
weighted sum of the six contacts' supports, with vectors summing to zero
(`FreeWeights.balanced`). The two chord ends have the same height, so the
chord's share may be split between them in any proportion `split`.

Summation by parts then bounds that sum by `radius · length` when every
partial sum, in the order the plan meets the contacts, has norm at most
`radius` (`FreeCertificate`, `free_path_le`).
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- Weights of the rotations by 20° (`left`), 120° (`base`), 220° (`right`),
and the chord's share given to its start (`split`). -/
structure FreeWeights where
  /-- The multiplier of the forest rotation by 20 degrees. -/
  left : ℝ
  /-- The multiplier of the forest rotation by 120 degrees. -/
  base : ℝ
  /-- The multiplier of the forest rotation by 220 degrees. -/
  right : ℝ
  /-- The fraction of the chord weight assigned to its starting point. -/
  split : ℝ

namespace FreeWeights

variable (weights : FreeWeights)

/-- The sum of the three rotation multipliers. -/
def total : ℝ := weights.left + weights.base + weights.right

/-- Weight of the chord, shared between its two ends. -/
def chordShare : ℝ := weights.left + weights.right + 2 * sin10 * weights.base

/-- The combined weight at the 190-degree contact. -/
def share190 : ℝ := 2 * sin10 * weights.left + weights.base

/-- The combined weight at the 350-degree contact. -/
def share350 : ℝ := 2 * sin10 * weights.right + weights.base

/-- Contacts by index, as in `directions`: chord start, 190°, 250°, 290°,
chord end, 350°. -/
def vectors : Fin 6 → ℂ :=
  ![⟨0, weights.split * weights.chordShare⟩,
    ⟨-(weights.share190 * cos10), -(weights.share190 * sin10)⟩,
    ⟨-(weights.right * (2 * sin10 * cos10)), -(weights.right * (2 * cos10 ^ 2 - 1))⟩,
    ⟨weights.left * (2 * sin10 * cos10), -(weights.left * (2 * cos10 ^ 2 - 1))⟩,
    ⟨0, (1 - weights.split) * weights.chordShare⟩,
    ⟨weights.share350 * cos10, -(weights.share350 * sin10)⟩]

theorem vectors_zero : weights.vectors 0 = ⟨0, weights.split * weights.chordShare⟩ := rfl
theorem vectors_one :
    weights.vectors 1 = ⟨-(weights.share190 * cos10), -(weights.share190 * sin10)⟩ := rfl
theorem vectors_two : weights.vectors 2 =
    ⟨-(weights.right * (2 * sin10 * cos10)), -(weights.right * (2 * cos10 ^ 2 - 1))⟩ := rfl
theorem vectors_three : weights.vectors 3 =
    ⟨weights.left * (2 * sin10 * cos10), -(weights.left * (2 * cos10 ^ 2 - 1))⟩ := rfl
theorem vectors_four : weights.vectors 4 = ⟨0, (1 - weights.split) * weights.chordShare⟩ := rfl
theorem vectors_five :
    weights.vectors 5 = ⟨weights.share350 * cos10, -(weights.share350 * sin10)⟩ := rfl

theorem balanced : ∑ index, weights.vectors index = 0 := by
  rw [Fin.sum_univ_six, vectors_zero, vectors_one, vectors_two, vectors_three, vectors_four,
    vectors_five]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.zero_re, share190, share350]
    ring
  · simp only [Complex.add_im, Complex.zero_im, share190, share350, chordShare]
    linear_combination (-2 * (weights.left + weights.right)) * pythagoras

end FreeWeights

/-- With free weights, escape bounds the weighted supports from below. -/
theorem free_lower {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    {length : ℝ} (escapes : Escapes γ length) {frame : ℂ} {times : Fin 6 → ℝ}
    (unit : ‖frame‖ = 1) (within : ∀ index, times index ∈ Set.Icc 0 length)
    (supports : ∀ index, ∀ other ∈ Set.Icc 0 length,
      pair (directions index) (frame * γ other) ≤
        pair (directions index) (frame * γ (times index)))
    (weights : FreeWeights) (left_nonneg : 0 ≤ weights.left) (base_nonneg : 0 ≤ weights.base)
    (right_nonneg : 0 ≤ weights.right) :
    weights.total * cos10 ≤ ∑ index, pair (weights.vectors index) (frame * γ (times index)) := by
  obtain ⟨bound20, bound120, bound220⟩ := chord_rotations lipschitz origin escapes unit supports
  have finish_le := supports 0 (times 4) (within 4)
  have start_le := supports 4 (times 0) (within 0)
  rw [directions_zero] at finish_le
  rw [directions_four] at start_le
  have heights := le_antisymm finish_le start_le
  have shifted := congrArg (fun height => (weights.split - 1 / 2) * weights.chordShare * height)
    heights
  have weighted20 := mul_le_mul_of_nonneg_left bound20 left_nonneg
  have weighted120 := mul_le_mul_of_nonneg_left bound120 base_nonneg
  have weighted220 := mul_le_mul_of_nonneg_left bound220 right_nonneg
  rw [Fin.sum_univ_six, weights.vectors_zero, weights.vectors_one, weights.vectors_two,
    weights.vectors_three, weights.vectors_four, weights.vectors_five]
  simp only [pair, up, dir190, dir250, dir290, dir350, FreeWeights.total,
    FreeWeights.chordShare, FreeWeights.share190, FreeWeights.share350] at *
  linarith

/-- The vector lies in the closed disc of the given radius. -/
def WithinRadius (radius : ℝ) (vector : ℂ) : Prop :=
  vector.re * vector.re + vector.im * vector.im ≤ radius * radius

/-- Six vectors summing to zero, with every partial sum within `radius`. -/
structure FreeCertificate (vectors : Fin 6 → ℂ) (radius : ℝ) : Prop where
  balanced : ∑ index, vectors index = 0
  first : WithinRadius radius (vectors 0)
  second : WithinRadius radius (vectors 0 + vectors 1)
  third : WithinRadius radius (vectors 0 + vectors 1 + vectors 2)
  fourth : WithinRadius radius (vectors 0 + vectors 1 + vectors 2 + vectors 3)
  fifth : WithinRadius radius (vectors 0 + vectors 1 + vectors 2 + vectors 3 + vectors 4)

/-- The vector divided by `radius`. -/
def shrink (radius : ℝ) (vector : ℂ) : ℂ := ⟨vector.re / radius, vector.im / radius⟩

theorem shrink_add (radius : ℝ) (first second : ℂ) :
    shrink radius (first + second) = shrink radius first + shrink radius second := by
  apply Complex.ext <;> simp [shrink, add_div]

theorem pair_shrink (radius : ℝ) (vector point : ℂ) :
    pair (shrink radius vector) point = pair vector point / radius := by
  simp only [pair, shrink]
  ring

theorem inDisc_shrink {radius : ℝ} (positive : 0 < radius) {vector : ℂ}
    (inside : WithinRadius radius vector) : InDisc (shrink radius vector) := by
  unfold InDisc shrink WithinRadius at *
  simp only
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_le_one (by positivity)]
  exact inside

theorem FreeCertificate.shrink {vectors : Fin 6 → ℂ} {radius : ℝ}
    (certificate : FreeCertificate vectors radius) (positive : 0 < radius) :
    Certificate fun index => shrink radius (vectors index) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have total := certificate.balanced
    rw [Fin.sum_univ_six] at total ⊢
    simp only [← shrink_add, total]
    apply Complex.ext <;> simp [BellmanForest.Chord.shrink]
  · exact inDisc_shrink positive certificate.first
  · rw [← shrink_add]
    exact inDisc_shrink positive certificate.second
  · rw [← shrink_add, ← shrink_add]
    exact inDisc_shrink positive certificate.third
  · rw [← shrink_add, ← shrink_add, ← shrink_add]
    exact inDisc_shrink positive certificate.fourth
  · rw [← shrink_add, ← shrink_add, ← shrink_add, ← shrink_add]
    exact inDisc_shrink positive certificate.fifth

/-- Summation by parts: a plan meeting six contacts in the order `order`,
each partial sum of their vectors in that order within `radius`, has
`Σ ⟨vector, contact⟩ ≤ radius · length`. -/
theorem free_path_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) {length radius : ℝ}
    (positive : 0 < radius) {vectors : Fin 6 → ℂ} {times : Fin 6 → ℝ}
    (within : ∀ index, times index ∈ Set.Icc 0 length) (order : Equiv.Perm (Fin 6))
    (certificate : FreeCertificate (vectors ∘ order) radius) (ordered : Monotone (times ∘ order)) :
    ∑ index, pair (vectors index) (γ (times index)) ≤ radius * length := by
  have parts := path_sum_le lipschitz (certificate.shrink positive) (Or.inl ordered)
  simp only [Function.comp_apply, pair_shrink] at parts
  simp_rw [div_eq_mul_inv] at parts
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ positive,
    Equiv.sum_comp order fun index => pair (vectors index) (γ (times index))] at parts
  obtain ⟨first_nonneg, first_le⟩ := within (order 0)
  obtain ⟨last_nonneg, last_le⟩ := within (order 5)
  have span : |times (order 5) - times (order 0)| ≤ length := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith

end BellmanForest.Chord
