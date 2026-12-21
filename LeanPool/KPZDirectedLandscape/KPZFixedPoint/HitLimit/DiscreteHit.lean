/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.Independent
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Particles2
import Mathlib.Order.Interval.Finset.Fin

/-!
# Discrete first hits of the packed prefix

The prefix uses decreasing particle order. The returned height is the reflected
position after subtracting the deterministic spatial drift in that reflection.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The starting height, time of the hit, and height at the hit. -/
abbrev HitPoint := ℝ × (ℝ × ℝ)

/-- The downward walk after `d` steps, with one plus the geometric label subtracted at each step.
The downward walk after `d` steps, with one plus the geometric label subtracted at each step. -/
def discreteWalkPosition {n : ℕ} (w : Fin n → ℕ) (z : ℤ) (d : ℕ) : ℤ :=
  z - ∑ j : Fin n, if j.val < d then (w j : ℤ) + 1 else 0

/-- The first time and height at which the discrete walk hits the packed-wedge boundary. -/
noncomputable def packedFirstHit {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (z : ℝ) (w : Fin (TASEP.packedSites h ε).card → ℕ) :
    Option (ℝ × ℝ) := by
  classical
  let y := TASEP.configOfSites (TASEP.packedSites h ε)
  let Y := fun d : Fin (TASEP.packedSites h ε).card =>
    discreteWalkPosition w (packedStart h ε z) d.val
  let hit := ((Finset.univ.filter fun d => y.val d < Y d).sort (· ≤ ·)).head?
  exact hit.map fun d => (ε.val * d.val,
    Real.sqrt ε.val * ((packedAnchor h ε - Y d - 2 * (d.val : ℤ) : ℤ) : ℝ))

theorem packed_sort_head_eq_some {ι : Type*} [LinearOrder ι] (s : Finset ι) (i : ι) :
    (s.sort (· ≤ ·)).head? = some i ↔ i ∈ s ∧ ∀ j ∈ s, i ≤ j := by
  have hs := s.pairwise_sort (· ≤ ·)
  cases hl : s.sort (· ≤ ·) with
  | nil =>
    have hempty (j : ι) : j ∉ s := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hl]
      simp
    simp [hempty]
  | cons a l =>
    have ha : a ∈ s := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hl]
      simp
    have hmin (j : ι) (hj : j ∈ s) : a ≤ j := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hl, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact le_rfl
      · rw [hl, List.pairwise_cons] at hs
        exact hs.1 j hj
    change some a = some i ↔ i ∈ s ∧ ∀ j ∈ s, i ≤ j
    constructor
    · intro he
      cases he
      exact ⟨ha, hmin⟩
    · rintro ⟨hi, hle⟩
      exact congrArg some (le_antisymm (hmin i hi) (hle a ha))

theorem packed_sort_head_eq_none {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    (s.sort (· ≤ ·)).head? = none ↔ s = ∅ := by
  rw [List.head?_eq_none_iff]
  simpa only [Finset.length_sort, List.length_nil, Finset.card_eq_zero] using
    (List.length_eq_zero_iff (l := s.sort (· ≤ ·))).symm

theorem packed_reflectedWalk_eq {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (z : ℝ) (w : Fin (TASEP.packedSites h ε).card → ℕ)
    (d : Fin (TASEP.packedSites h ε).card) :
    Real.sqrt ε.val *
        ((packedAnchor h ε - discreteWalkPosition w (packedStart h ε z) d.val -
          2 * (d.val : ℤ) : ℤ) : ℝ) =
      Real.sqrt ε.val * ((⌊z / Real.sqrt ε.val⌋ : ℤ) - geometricWalk w d.val) := by
  congr 1
  simp only [discreteWalkPosition, packedStart, geometricWalk, centeredStep]
  push_cast
  have hcount : (∑ j : Fin (TASEP.packedSites h ε).card, if j.val < d.val then (2 : ℝ)
      else 0) = 2 * d.val := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j : Fin (TASEP.packedSites h ε).card =>
        j.val < d.val).card = d.val := by
      have hf : (Finset.univ.filter fun j : Fin (TASEP.packedSites h ε).card =>
          j.val < d.val) = Finset.Iio d := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      rw [hf, Fin.card_Iio]
    rw [hc, mul_comm]
  have hsum : (∑ j : Fin (TASEP.packedSites h ε).card, if j.val < d.val then (w j : ℝ) + 1
      else 0) +
      (∑ j : Fin (TASEP.packedSites h ε).card, if j.val < d.val then 1 - (w j : ℝ)
        else 0) = 2 * d.val := by
    rw [← Finset.sum_add_distrib, ← hcount]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  linarith

end KPZDirectedLandscape.KPZFixedPoint
