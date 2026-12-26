/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic

/-!
# The order of consecutive primary nodes and the grid-world events

Source: Part V, Section 9.1 ("Consecutive `c_j`'s are ordered on `G`"). In a grid world `y` the node
of the column `j` is
`Good` if the canonical crossing vertex of `G` and the wall `W_j` at `j A` exists and the clock of
`G` at its occurrence
is within `6r` of `j`. Two good consecutive columns have increasing `G`-indices: the clock of `G` at
`c_j` is at most
`j + 6r < j + 1 - 6r` (`12 r < 1`, as `s < 1/4`), the clock at `c_{j+1}` is at least `j + 1 - 6r`,
and the clock is
monotone.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimaryNodeSpecAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The event that the node of the column `j` exists in the grid world `y`, with the clock of `G` at
its occurrence
within `6r` of `j`. -/
def Good (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) : Prop :=
  ∃ kA kB : ℤ, crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) y = some (kA,
  kB) ∧
    |(copyWalk π (longRoad g n) y).val.2 kA - j| ≤ 6 * ((g.s : ℝ) / 1000)

/-- The conclusion of the crossing-vertex theorem for `G` and `W_j` at `j A` is the event `Good`. -/
theorem good_of_spec (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ))
    (h : ∃ kA kB : ℤ,
      crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) y = some (kA, kB) ∧
      (copyWalk π (wall g n φ j) y).val.1 kB = (copyWalk π (longRoad g n) y).val.1 kA ∧
      |(copyWalk π (longRoad g n) y).val.2 kA -
        copyParameterAt g n (longRoad g n) ((j : ℝ) • directionA g)| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π (wall g n φ j) y).val.2 kB -
        copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g)| ≤ 6 * ((g.s : ℝ) / 1000)) :
    Good π φ j y := by
  obtain ⟨kA, kB, hv, -, hA, -⟩ := h
  refine ⟨kA, kB, hv, ?_⟩
  rwa [longRoad_param] at hA

/-- Two consecutive good columns have nodes with increasing `G`-indices. -/
theorem order_of_good (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ))
    (h0 : Good π φ j y) (h1 : Good π φ (j + 1) y) :
    ∃ gj wj gj' wj' : ℤ,
      crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) y = some (gj, wj) ∧
      crossingVertex π (longRoad g n) (wall g n φ (j + 1)) (((j + 1 : ℤ) : ℝ) • directionA g) y =
        some (gj', wj') ∧ gj < gj' := by
  obtain ⟨gj, wj, hv, hc⟩ := h0
  obtain ⟨gj', wj', hv', hc'⟩ := h1
  refine ⟨gj, wj, gj', wj', hv, hv', ?_⟩
  by_contra hcon
  have hm : ((gj' : ℤ) : ℝ) ≤ (gj : ℝ) := by exact_mod_cast not_lt.1 hcon
  have hmono := (copyWalk π (longRoad g n) y).property.2.1 hm
  have hs : (g.s : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.2 g.s_lt
  push_cast at hs
  have h2 := (abs_le.1 hc).2
  have h3 := (abs_le.1 hc').1
  push_cast at h3
  linarith

end AhlbergHoffman.Strict.Improvement.PrimaryNodeSpecAux
