/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Trig
public import LeanPool.BellmanForest.Reaches

/-!
# Summation by parts for the chord certificate

Six contacts of a path, in the chord's frame: the two ends of the chord, then
the supports at 190°, 250°, 290°, 350°. Each carries a weight vector, and the
weights sum to zero. When the path meets the contacts in an admissible order,
every partial sum of the weights lies in the unit disc, so summation by parts
bounds `Σ ⟨weight, contact⟩` by the length of the path.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- `⟨vector, point⟩`. -/
def pair (vector point : ℂ) : ℝ := vector.re * point.re + vector.im * point.im

/-- The vector lies in the closed unit disc. -/
def InDisc (vector : ℂ) : Prop := vector.re * vector.re + vector.im * vector.im ≤ 1

theorem pair_le_norm {vector : ℂ} (inside : InDisc vector) (point : ℂ) :
    pair vector point ≤ ‖point‖ := by
  have bound := pairing_le_norm zero_le_one (by simpa [InDisc] using inside) point
  simpa [pair] using bound

/-- Six weights summing to zero, with every partial sum in the unit disc. -/
structure Certificate (vectors : Fin 6 → ℂ) : Prop where
  balanced : ∑ index, vectors index = 0
  first : InDisc (vectors 0)
  second : InDisc (vectors 0 + vectors 1)
  third : InDisc (vectors 0 + vectors 1 + vectors 2)
  fourth : InDisc (vectors 0 + vectors 1 + vectors 2 + vectors 3)
  fifth : InDisc (vectors 0 + vectors 1 + vectors 2 + vectors 3 + vectors 4)

theorem pair_sum_le {vectors : Fin 6 → ℂ} (certificate : Certificate vectors)
    (points : Fin 6 → ℂ) :
    ∑ index, pair (vectors index) (points index) ≤
      ‖points 0 - points 1‖ + ‖points 1 - points 2‖ + ‖points 2 - points 3‖ +
        ‖points 3 - points 4‖ + ‖points 4 - points 5‖ := by
  have balanced := certificate.balanced
  rw [Fin.sum_univ_six] at balanced ⊢
  have balanced_re := congrArg Complex.re balanced
  have balanced_im := congrArg Complex.im balanced
  simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im]
    at balanced_re balanced_im
  have by_parts :
      pair (vectors 0) (points 0) + pair (vectors 1) (points 1) +
          pair (vectors 2) (points 2) + pair (vectors 3) (points 3) +
          pair (vectors 4) (points 4) + pair (vectors 5) (points 5) =
        pair (vectors 0) (points 0 - points 1) +
          pair (vectors 0 + vectors 1) (points 1 - points 2) +
          pair (vectors 0 + vectors 1 + vectors 2) (points 2 - points 3) +
          pair (vectors 0 + vectors 1 + vectors 2 + vectors 3) (points 3 - points 4) +
          pair (vectors 0 + vectors 1 + vectors 2 + vectors 3 + vectors 4)
            (points 4 - points 5) := by
    simp only [pair, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    linear_combination (points 5).re * balanced_re + (points 5).im * balanced_im
  rw [by_parts]
  linarith [pair_le_norm certificate.first (points 0 - points 1),
    pair_le_norm certificate.second (points 1 - points 2),
    pair_le_norm certificate.third (points 2 - points 3),
    pair_le_norm certificate.fourth (points 3 - points 4),
    pair_le_norm certificate.fifth (points 4 - points 5)]

theorem norm_sub_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (early late : ℝ) :
    ‖γ early - γ late‖ ≤ |early - late| := by
  simpa [dist_eq_norm, Real.dist_eq] using lipschitz.dist_le_mul early late

/-- A path meeting six weighted points in order, forwards or backwards. -/
theorem path_sum_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) {vectors : Fin 6 → ℂ}
    (certificate : Certificate vectors) {times : Fin 6 → ℝ}
    (ordered : Monotone times ∨ Antitone times) :
    ∑ index, pair (vectors index) (γ (times index)) ≤ |times 5 - times 0| := by
  have bound := pair_sum_le certificate (fun index => γ (times index))
  have step0 := norm_sub_le lipschitz (times 0) (times 1)
  have step1 := norm_sub_le lipschitz (times 1) (times 2)
  have step2 := norm_sub_le lipschitz (times 2) (times 3)
  have step3 := norm_sub_le lipschitz (times 3) (times 4)
  have step4 := norm_sub_le lipschitz (times 4) (times 5)
  rcases ordered with up | down
  · rw [abs_of_nonpos (sub_nonpos.mpr (up (show (0 : Fin 6) ≤ 1 by decide)))] at step0
    rw [abs_of_nonpos (sub_nonpos.mpr (up (show (1 : Fin 6) ≤ 2 by decide)))] at step1
    rw [abs_of_nonpos (sub_nonpos.mpr (up (show (2 : Fin 6) ≤ 3 by decide)))] at step2
    rw [abs_of_nonpos (sub_nonpos.mpr (up (show (3 : Fin 6) ≤ 4 by decide)))] at step3
    rw [abs_of_nonpos (sub_nonpos.mpr (up (show (4 : Fin 6) ≤ 5 by decide)))] at step4
    linarith [le_abs_self (times 5 - times 0)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (down (show (0 : Fin 6) ≤ 1 by decide)))] at step0
    rw [abs_of_nonneg (sub_nonneg.mpr (down (show (1 : Fin 6) ≤ 2 by decide)))] at step1
    rw [abs_of_nonneg (sub_nonneg.mpr (down (show (2 : Fin 6) ≤ 3 by decide)))] at step2
    rw [abs_of_nonneg (sub_nonneg.mpr (down (show (3 : Fin 6) ≤ 4 by decide)))] at step3
    rw [abs_of_nonneg (sub_nonneg.mpr (down (show (4 : Fin 6) ≤ 5 by decide)))] at step4
    linarith [neg_le_abs (times 5 - times 0)]

/-! ## The chord certificate -/

/-- Weight of each end of the chord, the supports at 90°. -/
def chordWeight : ℂ := ⟨0, (√3 + tan10) / 2⟩

/-- The fixed chord certificate's weight at the 190-degree contact. -/
def weight190 : ℂ := ⟨-1 / 2, -tan10 / 2⟩

/-- The fixed chord certificate's weight at the 250-degree contact. -/
def weight250 : ℂ := ⟨-halfShift, -(√3 / 2)⟩

/-- The fixed chord certificate's weight at the 290-degree contact. -/
def weight290 : ℂ := ⟨halfShift, -(√3 / 2)⟩

/-- The fixed chord certificate's weight at the 350-degree contact. -/
def weight350 : ℂ := ⟨1 / 2, -tan10 / 2⟩

/-- Contacts by index: chord start, 190°, 250°, 290°, chord end, 350°. -/
def weights : Fin 6 → ℂ :=
  ![chordWeight, weight190, weight250, weight290, chordWeight, weight350]

/-- Times of the contacts: the chord start and 190° first, then 250° and
290°, then the chord end and 350°; free within each pair. -/
def Admissible (times : Fin 6 → ℝ) : Prop :=
  max (times 0) (times 1) ≤ min (times 2) (times 3) ∧
    max (times 2) (times 3) ≤ min (times 4) (times 5)

/-- Swaps within each pair so that the earlier contact comes first. -/
def reorder (times : Fin 6 → ℝ) : Equiv.Perm (Fin 6) :=
  (if times 1 < times 0 then Equiv.swap 0 1 else 1) *
    (if times 3 < times 2 then Equiv.swap 2 3 else 1) *
      (if times 5 < times 4 then Equiv.swap 4 5 else 1)

theorem weights_balanced : ∑ index, weights index = 0 := by
  rw [Fin.sum_univ_six]
  apply Complex.ext <;>
    simp [weights, chordWeight, weight190, weight250, weight290, weight350] <;> ring

theorem certificate_reorder (times : Fin 6 → ℝ) : Certificate (weights ∘ reorder times) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp (reorder times) weights]
    exact weights_balanced
  all_goals
    unfold reorder
    split_ifs <;>
      simp [InDisc, weights, chordWeight, weight190, weight250, weight290, weight350,
        Equiv.swap_apply_def] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3, sqrt3_lt,
        sqrt3_gt, tan10_nonneg, tan10_lt, halfShift_nonneg, halfShift_lt]

theorem monotone_reorder {times : Fin 6 → ℝ} (order : Admissible times) :
    Monotone (times ∘ reorder times) := by
  simp only [Admissible, max_le_iff, le_min_iff] at order
  obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := order
  rw [Fin.monotone_iff_le_succ]
  intro index
  unfold reorder
  split_ifs <;> fin_cases index <;> simp [Equiv.swap_apply_def] <;> linarith

theorem antitone_reorder {times : Fin 6 → ℝ} (order : Admissible fun index => -times index) :
    Antitone (times ∘ reorder fun index => -times index) := by
  simp only [Admissible, max_le_iff, le_min_iff, neg_le_neg_iff] at order
  obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := order
  rw [Fin.antitone_iff_succ_le]
  intro index
  unfold reorder
  split_ifs <;> fin_cases index <;> simp [Equiv.swap_apply_def] <;> linarith

theorem reordered_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) {times : Fin 6 → ℝ}
    (order : Equiv.Perm (Fin 6)) (certificate : Certificate (weights ∘ order))
    (ordered : Monotone (times ∘ order) ∨ Antitone (times ∘ order)) :
    ∑ index, pair (weights index) (γ (times index)) ≤ |times (order 5) - times (order 0)| := by
  rw [← Equiv.sum_comp order]
  exact path_sum_le lipschitz certificate ordered

/-- Summation by parts on the chord certificate: a path meeting the six
contacts in an admissible order, or in the reverse one, within `[0, length]`,
has `Σ ⟨weight, contact⟩ ≤ length`. -/
theorem admissible_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) {length : ℝ}
    {times : Fin 6 → ℝ} (within : ∀ index, times index ∈ Set.Icc 0 length)
    (order : Admissible times ∨ Admissible fun index => -times index) :
    ∑ index, pair (weights index) (γ (times index)) ≤ length := by
  have span (first last : Fin 6) : |times last - times first| ≤ length := by
    obtain ⟨first_nonneg, first_le⟩ := within first
    obtain ⟨last_nonneg, last_le⟩ := within last
    rw [abs_le]
    constructor <;> linarith
  rcases order with forwards | backwards
  · exact (reordered_le lipschitz _ (certificate_reorder times)
      (Or.inl (monotone_reorder forwards))).trans (span _ _)
  · exact (reordered_le lipschitz _ (certificate_reorder _)
      (Or.inr (antitone_reorder backwards))).trans (span _ _)

end BellmanForest.Chord
