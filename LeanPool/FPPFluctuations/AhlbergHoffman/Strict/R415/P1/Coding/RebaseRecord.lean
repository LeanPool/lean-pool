/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Rebase
import Mathlib.Data.List.Monad

/-! # Full records under occurrence rebasing

The integer rebase disappears from the record: only physical and nominal
translations remain.
-/

@[expose] public noncomputable section

open scoped Topology

namespace AhlbergHoffman.Strict.R415.P1

/-- Road entry translated spatially by `z` and shifted in its clock values by `c`. -/
def translateEntry (z : ℤ × ℤ) (c : ℝ) (e : RoadEntry) : RoadEntry :=
  ((e.1.1 + z, e.1.2 + z), e.2.1, e.2.2 + ContinuousMap.const _ c)

/-- Endpoint locations and all edge occurrences that meet the specified road interval. -/
def occurrenceRecord (R : ParametrizedWalk) (l r : ℝ) :
    (Plane × Plane) × List RoadEntry :=
  ((walkPoint R l, walkPoint R r),
    (List.range ((⌈r⌉ - ⌊l⌋).toNat + 1)).filterMap (occurrenceOption (R, l, r)))

theorem roadRecord_eq_occurrenceRecord (R : ParametrizedWalk) (a b : ℝ) (hab : a ≤ b) :
    roadRecord R a b hab = occurrenceRecord R (cutParameter R a) (lastParameter R b) := by
  dsimp only [roadRecord, occurrenceRecord, lastParameter]
  congr 1
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.filterMap_map]
  apply List.filterMap_congr rfl
  intro j hj
  dsimp only [Function.comp_apply, occurrenceOption, occurrenceEntry, occurrenceLeft,
    occurrenceRight, occurrenceIndex, segmentClock]
  simp only [Int.cast_add, Int.cast_natCast]

theorem occurrenceIndex_rebase (R S : ParametrizedWalk) (l r : ℝ) (k : ℤ) (j : ℕ) :
    occurrenceIndex (R, l + k, r + k) j = occurrenceIndex (S, l, r) j + k := by
  simp only [occurrenceIndex, Int.floor_add_intCast]
  omega

theorem occurrenceLeft_rebase (R S : ParametrizedWalk) (l r : ℝ) (k : ℤ) (j : ℕ) :
    occurrenceLeft (R, l + k, r + k) j = occurrenceLeft (S, l, r) j + k := by
  simp only [occurrenceLeft, occurrenceIndex_rebase R S, Int.cast_add, max_add_add_right]

theorem occurrenceRight_rebase (R S : ParametrizedWalk) (l r : ℝ) (k : ℤ) (j : ℕ) :
    occurrenceRight (R, l + k, r + k) j = occurrenceRight (S, l, r) j + k := by
  simp only [occurrenceRight, occurrenceIndex_rebase R S, Int.cast_add]
  rw [show (occurrenceIndex (S, l, r) j : ℝ) + k + 1 =
    occurrenceIndex (S, l, r) j + 1 + k by ring, min_add_add_right]

theorem occurrenceEntry_rebase (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (hv : ∀ i : ℤ, R.val.1 (i + k) = S.val.1 i + z)
    (hc : ∀ u : ℝ, R.val.2 (u + k) = S.val.2 u + c) (l r : ℝ) (j : ℕ) :
    occurrenceEntry (R, l + k, r + k) j = translateEntry z c (occurrenceEntry (S, l, r) j) := by
  simp only [occurrenceEntry, occurrenceIndex_rebase R S, occurrenceLeft_rebase R S,
    occurrenceRight_rebase R S, translateEntry]
  rw [hv, show occurrenceIndex (S, l, r) j + k + 1 =
    (occurrenceIndex (S, l, r) j + 1) + k by omega, hv]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [Int.cast_add, add_sub_add_right_eq_sub]
  apply ContinuousMap.ext
  intro t
  change R.val.2 (occurrenceLeft (S, l, r) j + k + (t : ℝ) *
    (occurrenceRight (S, l, r) j + k - (occurrenceLeft (S, l, r) j + k))) =
      S.val.2 (occurrenceLeft (S, l, r) j + (t : ℝ) *
        (occurrenceRight (S, l, r) j - occurrenceLeft (S, l, r) j)) + c
  rw [show occurrenceLeft (S, l, r) j + k + (t : ℝ) *
      (occurrenceRight (S, l, r) j + k - (occurrenceLeft (S, l, r) j + k)) =
    (occurrenceLeft (S, l, r) j + (t : ℝ) *
      (occurrenceRight (S, l, r) j - occurrenceLeft (S, l, r) j)) + k by ring, hc]

theorem occurrenceOption_rebase (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (hv : ∀ i : ℤ, R.val.1 (i + k) = S.val.1 i + z)
    (hc : ∀ u : ℝ, R.val.2 (u + k) = S.val.2 u + c) (l r : ℝ) (j : ℕ) :
    occurrenceOption (R, l + k, r + k) j =
      (occurrenceOption (S, l, r) j).map (translateEntry z c) := by
  simp only [occurrenceOption, occurrenceLeft_rebase R S, occurrenceRight_rebase R S,
    add_lt_add_iff_right]
  split <;> simp only [Option.map_some, Option.map_none,
    occurrenceEntry_rebase R S k z c hv hc]

/-- No global occurrence label appears in the translated record. -/
theorem roadRecord_rebase (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (hv : ∀ i : ℤ, R.val.1 (i + k) = S.val.1 i + z)
    (hc : ∀ u : ℝ, R.val.2 (u + k) = S.val.2 u + c) (a b : ℝ) (hab : a ≤ b) :
    roadRecord R (a + c) (b + c) (by linarith only [hab]) =
      (((roadRecord S a b hab).1.1 + toPlane z, (roadRecord S a b hab).1.2 + toPlane z),
        (roadRecord S a b hab).2.map (translateEntry z c)) := by
  rw [roadRecord_eq_occurrenceRecord, roadRecord_eq_occurrenceRecord,
    cutParameter_rebase R S k c hc, lastParameter_rebase R S k c hc]
  simp only [occurrenceRecord, walkPoint_rebase R S k z hv,
    Int.ceil_add_intCast, Int.floor_add_intCast, add_sub_add_right_eq_sub]
  congr 1
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  intro j hj
  exact occurrenceOption_rebase R S k z c hv hc _ _ j

end AhlbergHoffman.Strict.R415.P1
