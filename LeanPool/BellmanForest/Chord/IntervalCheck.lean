/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.FreeWeights
public import LeanPool.BellmanForest.Chord.SineBracket

/-!
# Checking a free-weight certificate by interval arithmetic

An `Entry` gives an order of the six contacts and rational weights. With
`sin 10°` and `cos 10°` enclosed in rational intervals (`SineBracket`), every
partial sum of the weighted vectors, in that order, lies in a rational box;
`Entry.check` asks each box to fit in the disc of radius
`cosineLow · total / 2`. It computes on rationals only, so the kernel can run
it (`decide`). `Entry.valid_of_check` turns a passed check into `Entry.Valid`, and
`Entry.Valid.bound` into the length bound.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- A closed interval with rational ends. -/
structure Box where
  /-- The lower endpoint of the rational interval. -/
  low : ℚ
  /-- The upper endpoint of the rational interval. -/
  high : ℚ

namespace Box

/-- A real number belongs to the closed interval with these rational endpoints. -/
def Mem (box : Box) (value : ℝ) : Prop := (box.low : ℝ) ≤ value ∧ value ≤ box.high

/-- The degenerate closed interval containing one rational number. -/
def point (value : ℚ) : Box := ⟨value, value⟩

/-- The interval enclosing all sums of a value from each input interval. -/
def add (first second : Box) : Box := ⟨first.low + second.low, first.high + second.high⟩

/-- The interval obtained by negating every value and reversing the endpoints. -/
def neg (box : Box) : Box := ⟨-box.high, -box.low⟩

/-- The enclosure of products, using extrema of the four endpoint products. -/
def mul (first second : Box) : Box :=
  ⟨min (min (first.low * second.low) (first.low * second.high))
      (min (first.high * second.low) (first.high * second.high)),
    max (max (first.low * second.low) (first.low * second.high))
      (max (first.high * second.low) (first.high * second.high))⟩

/-- A bound on the absolute value of every member. -/
def magnitude (box : Box) : ℚ := max (-box.low) box.high

theorem Mem.congr {box : Box} {value other : ℝ} (inside : box.Mem value) (same : value = other) :
    box.Mem other := same ▸ inside

theorem mem_point (value : ℚ) : (point value).Mem value := ⟨le_rfl, le_rfl⟩

theorem mem_add {first second : Box} {firstValue secondValue : ℝ}
    (firstInside : first.Mem firstValue) (secondInside : second.Mem secondValue) :
    (add first second).Mem (firstValue + secondValue) := by
  unfold Mem add at *
  push_cast
  constructor <;> linarith [firstInside.1, firstInside.2, secondInside.1, secondInside.2]

theorem mem_neg {box : Box} {value : ℝ} (inside : box.Mem value) : (neg box).Mem (-value) := by
  unfold Mem neg at *
  push_cast
  constructor <;> linarith [inside.1, inside.2]

theorem scale_between {low high value : ℝ} (inside : low ≤ value ∧ value ≤ high) (factor : ℝ) :
    min (factor * low) (factor * high) ≤ factor * value ∧
      factor * value ≤ max (factor * low) (factor * high) := by
  rcases le_total 0 factor with nonneg | nonpos
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left inside.1 nonneg),
      (mul_le_mul_of_nonneg_left inside.2 nonneg).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left inside.2 nonpos),
      (mul_le_mul_of_nonpos_left inside.1 nonpos).trans (le_max_left _ _)⟩

theorem product_between {firstLow firstHigh secondLow secondHigh first second : ℝ}
    (firstInside : firstLow ≤ first ∧ first ≤ firstHigh)
    (secondInside : secondLow ≤ second ∧ second ≤ secondHigh) :
    min (min (firstLow * secondLow) (firstLow * secondHigh))
        (min (firstHigh * secondLow) (firstHigh * secondHigh)) ≤ first * second ∧
      first * second ≤ max (max (firstLow * secondLow) (firstLow * secondHigh))
        (max (firstHigh * secondLow) (firstHigh * secondHigh)) := by
  have bySecond := scale_between firstInside second
  have atLow := scale_between secondInside firstLow
  have atHigh := scale_between secondInside firstHigh
  rw [mul_comm second, mul_comm second, mul_comm second] at bySecond
  exact ⟨(min_le_min atLow.1 atHigh.1).trans bySecond.1,
    bySecond.2.trans (max_le_max atLow.2 atHigh.2)⟩

theorem mem_mul {first second : Box} {firstValue secondValue : ℝ}
    (firstInside : first.Mem firstValue) (secondInside : second.Mem secondValue) :
    (mul first second).Mem (firstValue * secondValue) := by
  unfold Mem mul at *
  push_cast
  exact product_between firstInside secondInside

theorem sq_le_magnitude {box : Box} {value : ℝ} (inside : box.Mem value) :
    value * value ≤ (box.magnitude : ℝ) * box.magnitude := by
  have bound : |value| ≤ box.magnitude := by
    unfold magnitude
    push_cast
    rw [abs_le]
    constructor
    · linarith [le_max_left (-(box.low : ℝ)) box.high, inside.1]
    · linarith [le_max_right (-(box.low : ℝ)) box.high, inside.2]
  rw [← abs_mul_abs_self value]
  exact mul_self_le_mul_self (abs_nonneg value) bound

end Box

/-- Real and imaginary parts, each in a box. -/
abbrev BoxPair := Box × Box

/-- The real and imaginary coordinates belong to their respective intervals. -/
def BoxPair.Mem (boxes : BoxPair) (vector : ℂ) : Prop :=
  boxes.1.Mem vector.re ∧ boxes.2.Mem vector.im

/-- Add two rectangular enclosures coordinate by coordinate. -/
def BoxPair.add (first second : BoxPair) : BoxPair := (first.1.add second.1, first.2.add second.2)

theorem BoxPair.mem_add {first second : BoxPair} {firstVector secondVector : ℂ}
    (firstInside : first.Mem firstVector) (secondInside : second.Mem secondVector) :
    (first.add second).Mem (firstVector + secondVector) := by
  unfold BoxPair.Mem BoxPair.add at *
  rw [Complex.add_re, Complex.add_im]
  exact ⟨Box.mem_add firstInside.1 secondInside.1, Box.mem_add firstInside.2 secondInside.2⟩

/-- The certified rational interval containing the sine of 10 degrees. -/
def sineBox : Box := ⟨sineLow, sineHigh⟩

/-- The certified rational interval containing the cosine of 10 degrees. -/
def cosineBox : Box := ⟨cosineLow, cosineHigh⟩

theorem mem_sineBox : sineBox.Mem sin10 := ⟨sineLow_lt.le, sin10_lt_sineHigh.le⟩

theorem mem_cosineBox : cosineBox.Mem cos10 := ⟨cosineLow_lt.le, cos10_lt_cosineHigh.le⟩

/-- An order of the six contacts, `order position` being the contact met at
that position, and the weights of a free-weight certificate. -/
structure Entry where
  /-- The contact index visited at each of the six positions. -/
  order : Fin 6 → Fin 6
  /-- The rational multiplier of the forest rotation by 20 degrees. -/
  left : ℚ
  /-- The rational multiplier of the forest rotation by 120 degrees. -/
  base : ℚ
  /-- The rational multiplier of the forest rotation by 220 degrees. -/
  right : ℚ
  /-- The rational fraction of chord weight assigned to its beginning. -/
  split : ℚ

namespace Entry

open Box

variable (entry : Entry)

/-- The weights of this certificate interpreted as real numbers. -/
def weights : FreeWeights := ⟨entry.left, entry.base, entry.right, entry.split⟩

/-- The sum of the rational rotation multipliers. -/
def total : ℚ := entry.left + entry.base + entry.right

/-- An enclosure for twice the sine of 10 degrees. -/
def doubleSineBox : Box := mul (point 2) sineBox

/-- An enclosure for twice the sine times the cosine of 10 degrees. -/
def doubleSineCosineBox : Box := mul doubleSineBox cosineBox

/-- An enclosure for the cosine of 20 degrees via the double-angle identity. -/
def doubleCosineBox : Box := add (mul (point 2) (mul cosineBox cosineBox)) (point (-1))

/-- An interval enclosing the weight shared by the two chord endpoints. -/
def chordShareBox : Box :=
  add (add (point entry.left) (point entry.right)) (mul doubleSineBox (point entry.base))

/-- An enclosure for the combined weight at the 190-degree contact. -/
def share190Box : Box := add (mul doubleSineBox (point entry.left)) (point entry.base)

/-- An enclosure for the combined weight at the 350-degree contact. -/
def share350Box : Box := add (mul doubleSineBox (point entry.right)) (point entry.base)

/-- Rectangular enclosures for each of the six weighted contact vectors. -/
def vectorBoxes : Fin 6 → BoxPair :=
  ![(point 0, mul (point entry.split) entry.chordShareBox),
    (neg (mul entry.share190Box cosineBox), neg (mul entry.share190Box sineBox)),
    (neg (mul (point entry.right) doubleSineCosineBox),
      neg (mul (point entry.right) doubleCosineBox)),
    (mul (point entry.left) doubleSineCosineBox, neg (mul (point entry.left) doubleCosineBox)),
    (point 0, mul (point (1 - entry.split)) entry.chordShareBox),
    (mul entry.share350Box cosineBox, neg (mul entry.share350Box sineBox))]

theorem mem_doubleSineBox : doubleSineBox.Mem (2 * sin10) :=
  (mem_mul (mem_point 2) mem_sineBox).congr (by push_cast; ring)

theorem mem_doubleSineCosineBox : doubleSineCosineBox.Mem (2 * sin10 * cos10) :=
  mem_mul mem_doubleSineBox mem_cosineBox

theorem mem_doubleCosineBox : doubleCosineBox.Mem (2 * cos10 ^ 2 - 1) :=
  (mem_add (mem_mul (mem_point 2) (mem_mul mem_cosineBox mem_cosineBox)) (mem_point (-1))).congr
    (by push_cast; ring)

theorem mem_chordShareBox : entry.chordShareBox.Mem entry.weights.chordShare :=
  (mem_add (mem_add (mem_point entry.left) (mem_point entry.right))
    (mem_mul mem_doubleSineBox (mem_point entry.base))).congr
    (by simp only [FreeWeights.chordShare, weights])

theorem mem_share190Box : entry.share190Box.Mem entry.weights.share190 :=
  (mem_add (mem_mul mem_doubleSineBox (mem_point entry.left)) (mem_point entry.base)).congr
    (by simp only [FreeWeights.share190, weights])

theorem mem_share350Box : entry.share350Box.Mem entry.weights.share350 :=
  (mem_add (mem_mul mem_doubleSineBox (mem_point entry.right)) (mem_point entry.base)).congr
    (by simp only [FreeWeights.share350, weights])

theorem mem_vectorBoxes (index : Fin 6) :
    (entry.vectorBoxes index).Mem (entry.weights.vectors index) := by
  fin_cases index
  · exact ⟨(mem_point 0).congr (by simp [FreeWeights.vectors]),
      (mem_mul (mem_point entry.split) entry.mem_chordShareBox).congr rfl⟩
  · exact ⟨mem_neg (mem_mul entry.mem_share190Box mem_cosineBox),
      mem_neg (mem_mul entry.mem_share190Box mem_sineBox)⟩
  · exact ⟨mem_neg (mem_mul (mem_point entry.right) mem_doubleSineCosineBox),
      mem_neg (mem_mul (mem_point entry.right) mem_doubleCosineBox)⟩
  · exact ⟨mem_mul (mem_point entry.left) mem_doubleSineCosineBox,
      mem_neg (mem_mul (mem_point entry.left) mem_doubleCosineBox)⟩
  · exact ⟨(mem_point 0).congr (by simp [FreeWeights.vectors]),
      (mem_mul (mem_point (1 - entry.split)) entry.mem_chordShareBox).congr
        (by simp [FreeWeights.vectors, weights])⟩
  · exact ⟨mem_mul entry.mem_share350Box mem_cosineBox,
      mem_neg (mem_mul entry.mem_share350Box mem_sineBox)⟩

/-- Contact-vector enclosures arranged in the proposed visiting order. -/
def orderedBoxes : Fin 6 → BoxPair := fun position => entry.vectorBoxes (entry.order position)

/-- The enclosure for the first weighted contact vector. -/
def prefix1 : BoxPair := entry.orderedBoxes 0
/-- The enclosure for the sum of the first two weighted contact vectors. -/
def prefix2 : BoxPair := entry.prefix1.add (entry.orderedBoxes 1)
/-- The enclosure for the sum of the first three weighted contact vectors. -/
def prefix3 : BoxPair := entry.prefix2.add (entry.orderedBoxes 2)
/-- The enclosure for the sum of the first four weighted contact vectors. -/
def prefix4 : BoxPair := entry.prefix3.add (entry.orderedBoxes 3)
/-- The enclosure for the sum of the first five weighted contact vectors. -/
def prefix5 : BoxPair := entry.prefix4.add (entry.orderedBoxes 4)

/-- Square of the radius the partial sums must fit in, from below. -/
def allowed : ℚ := (cosineLow * entry.total / 2) * (cosineLow * entry.total / 2)

/-- Check that the whole rectangle fits inside the certified radius. -/
def fits (boxes : BoxPair) : Bool :=
  decide (boxes.1.magnitude * boxes.1.magnitude + boxes.2.magnitude * boxes.2.magnitude ≤
    entry.allowed)

/-- Every contact is met at some position. -/
def onto : Bool :=
  (List.finRange 6).all fun contact => (List.finRange 6).any fun position =>
    entry.order position == contact

/-- Check the weights, visiting order, and every required partial-sum enclosure. -/
def check : Bool :=
  decide (0 ≤ entry.left) && decide (0 ≤ entry.base) && decide (0 ≤ entry.right) &&
    decide (0 < entry.total) && entry.onto && entry.fits entry.prefix1 &&
    entry.fits entry.prefix2 && entry.fits entry.prefix3 && entry.fits entry.prefix4 &&
    entry.fits entry.prefix5

theorem bijective_of_onto (onto : entry.onto = true) : Function.Bijective entry.order := by
  have surjective : Function.Surjective entry.order := by
    intro contact
    simp only [Entry.onto, List.all_eq_true, List.any_eq_true, beq_iff_eq] at onto
    obtain ⟨position, _, reached⟩ := onto contact (List.mem_finRange contact)
    exact ⟨position, reached⟩
  exact ⟨Finite.injective_iff_surjective.mpr surjective, surjective⟩

/-- The real radius `cos 10° · total / 2`. -/
def radius : ℝ := cos10 * entry.total / 2

theorem within_of_fits {boxes : BoxPair} {vector : ℂ} (inside : boxes.Mem vector)
    (positive : (0 : ℚ) < entry.total) (fitting : entry.fits boxes = true) :
    WithinRadius entry.radius vector := by
  simp only [fits, decide_eq_true_eq] at fitting
  have fittingReal : ((boxes.1.magnitude : ℚ) : ℝ) * boxes.1.magnitude +
      (boxes.2.magnitude : ℝ) * boxes.2.magnitude ≤ (entry.allowed : ℝ) := by
    exact_mod_cast fitting
  have across := sq_le_magnitude inside.1
  have upward := sq_le_magnitude inside.2
  have totalPositive : (0 : ℝ) < entry.total := by exact_mod_cast positive
  have lowPositive : (0 : ℝ) < cosineLow := by norm_num [cosineLow]
  have lowRadius : (cosineLow : ℝ) * entry.total / 2 ≤ entry.radius := by
    unfold radius
    nlinarith [cosineLow_lt]
  have allowedReal : (entry.allowed : ℝ) =
      ((cosineLow : ℝ) * entry.total / 2) * ((cosineLow : ℝ) * entry.total / 2) := by
    unfold allowed
    push_cast
    ring
  unfold WithinRadius
  have squares := mul_self_le_mul_self (by positivity) lowRadius
  linarith

theorem certificate (passed : entry.check = true) (bijective : Function.Bijective entry.order) :
    FreeCertificate (entry.weights.vectors ∘ Equiv.ofBijective entry.order bijective)
      entry.radius := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, positive⟩, _⟩, fit1⟩, fit2⟩, fit3⟩, fit4⟩, fit5⟩ := passed
  have ordered (position : Fin 6) : (entry.orderedBoxes position).Mem
      ((entry.weights.vectors ∘ Equiv.ofBijective entry.order bijective) position) :=
    entry.mem_vectorBoxes (entry.order position)
  have inside1 := ordered 0
  have inside2 := BoxPair.mem_add inside1 (ordered 1)
  have inside3 := BoxPair.mem_add inside2 (ordered 2)
  have inside4 := BoxPair.mem_add inside3 (ordered 3)
  have inside5 := BoxPair.mem_add inside4 (ordered 4)
  refine ⟨?_, entry.within_of_fits inside1 positive fit1,
    entry.within_of_fits inside2 positive fit2, entry.within_of_fits inside3 positive fit3,
    entry.within_of_fits inside4 positive fit4, entry.within_of_fits inside5 positive fit5⟩
  exact (Equiv.sum_comp (Equiv.ofBijective entry.order bijective) entry.weights.vectors).trans
    entry.weights.balanced

/-- What a passed check guarantees, on the real weights: kept by the
symmetries of `Chord/Symmetry.lean`, which need no check of their own. -/
structure Valid (entry : Entry) : Prop where
  leftNonneg : 0 ≤ entry.left
  baseNonneg : 0 ≤ entry.base
  rightNonneg : 0 ≤ entry.right
  positive : 0 < entry.total
  bijective : Function.Bijective entry.order
  certificate : FreeCertificate (entry.weights.vectors ∘ entry.order) entry.radius

theorem valid_of_check (passed : entry.check = true) : entry.Valid := by
  have conditions := passed
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at conditions
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨leftNonneg, baseNonneg⟩, rightNonneg⟩, positive⟩, onto⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩ := conditions
  have bijective := entry.bijective_of_onto onto
  exact ⟨leftNonneg, baseNonneg, rightNonneg, positive, bijective,
    entry.certificate passed bijective⟩

/-- A valid entry: a plan that escapes and meets the six contacts of a chord
in the entry's order has length at least `2`. -/
theorem Valid.bound {entry : Entry} (valid : entry.Valid) {γ : ℝ → ℂ}
    (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0) {length : ℝ} (escapes : Escapes γ length)
    {frame : ℂ} {times : Fin 6 → ℝ} (unit : ‖frame‖ = 1)
    (within : ∀ index, times index ∈ Set.Icc 0 length)
    (supports : ∀ index, ∀ other ∈ Set.Icc 0 length,
      pair (directions index) (frame * γ other) ≤
        pair (directions index) (frame * γ (times index)))
    (ordered : Monotone (times ∘ entry.order)) : 2 ≤ length := by
  have totalPositive : (0 : ℝ) < entry.total := by exact_mod_cast valid.positive
  have radiusPositive : 0 < entry.radius := by
    unfold radius
    have := cos10_pos
    positivity
  have lower := free_lower lipschitz origin escapes unit within supports entry.weights
    (by simpa [weights] using valid.leftNonneg) (by simpa [weights] using valid.baseNonneg)
    (by simpa [weights] using valid.rightNonneg)
  have upper := free_path_le (turned_lipschitz lipschitz unit) radiusPositive within
    (Equiv.ofBijective entry.order valid.bijective) valid.certificate ordered
  have totalEq : entry.weights.total = entry.total := by
    simp [FreeWeights.total, weights, total]
  rw [totalEq] at lower
  unfold radius at upper
  have scaled : cos10 * entry.total * 2 ≤ cos10 * entry.total * length := by linarith
  exact le_of_mul_le_mul_left scaled (mul_pos cos10_pos totalPositive)

end Entry

end BellmanForest.Chord
