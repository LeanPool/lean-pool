/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at fafdcd9bffcc3a0e0457168619d78bc5fb8c193c.
The MIT source notice is retained in LeanPool/C19StressEnergy.lean.
-/
module

public import LeanPool.C19StressEnergy.C19Cone

/-! # Coordinate bounds on sequences of C19 face and edge hops -/

@[expose] public section

namespace StressEnergy

open BigOperators LeanDirac

/-- Displacement of a finite sequence of literal C19 face/edge hops in one
integer cube coordinate. The path is geometry only; it is not a new field. -/
def pathCoord : List C19Neighbor → Fin 3 → ℤ
  | [], _ => 0
  | direction :: tail, axis => c19Coord axis direction + pathCoord tail axis

/-- Every native C19 bond changes each individual cube coordinate by at most
one. No corner step occurs in the canonical nineteen-point stencil. -/
theorem c19_coord_abs_le_one (axis : Fin 3) (direction : C19Neighbor) :
    |c19Coord axis direction| ≤ 1 := by
  fin_cases axis <;> fin_cases direction <;> decide

/-- A C19 face hop has one nonzero coordinate; an edge hop has two. -/
theorem c19_step_l1_le_two (direction : C19Neighbor) :
    (∑ axis : Fin 3, |c19Coord axis direction|) ≤ 2 := by
  fin_cases direction <;> decide

/-- Along any sequence of `n` permitted C19 hops, no single coordinate can
change by more than `n` cells. This is a discrete causal necessary bound. -/
theorem path_axis_bound (path : List C19Neighbor) (axis : Fin 3) :
    |pathCoord path axis| ≤ (path.length : ℤ) := by
  induction path with
  | nil => simp [pathCoord]
  | cons direction tail ih =>
      calc
        |pathCoord (direction :: tail) axis| =
            |c19Coord axis direction + pathCoord tail axis| := rfl
        _ ≤ |c19Coord axis direction| + |pathCoord tail axis| := abs_add_le _ _
        _ ≤ 1 + (tail.length : ℤ) :=
          add_le_add (c19_coord_abs_le_one axis direction) ih
        _ = ((direction :: tail).length : ℤ) := by simp; omega

/-- The sum of the absolute coordinate displacements of an entire C19 path. -/
def pathL1 (path : List C19Neighbor) : ℤ :=
  ∑ axis : Fin 3, |pathCoord path axis|

/-- Each tick covers at most two unit coordinate displacements in total.
This distinguishes C19 from a silently substituted 27-point corner stencil. -/
theorem path_l1_bound (path : List C19Neighbor) :
    pathL1 path ≤ 2 * (path.length : ℤ) := by
  induction path with
  | nil => simp [pathL1, pathCoord]
  | cons direction tail ih =>
      have hsum : pathL1 (direction :: tail) ≤
          (∑ axis : Fin 3, |c19Coord axis direction|) + pathL1 tail := by
        unfold pathL1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro axis _
        exact abs_add_le (c19Coord axis direction) (pathCoord tail axis)
      calc
        pathL1 (direction :: tail) ≤
            (∑ axis : Fin 3, |c19Coord axis direction|) + pathL1 tail := hsum
        _ ≤ 2 + 2 * (tail.length : ℤ) :=
          add_le_add (c19_step_l1_le_two direction) ih
        _ = 2 * ((direction :: tail).length : ℤ) := by simp; ring

/-- A path reaching coordinate displacement `x` needs at least `|x|` C19
hops, independently of its amplitudes and the native time increment. -/
theorem path_length_ge_axis (path : List C19Neighbor) (axis : Fin 3)
    (x : ℤ) (hx : pathCoord path axis = x) :
    |x| ≤ (path.length : ℤ) := by
  rw [← hx]
  exact path_axis_bound path axis

/-- A path with total Manhattan displacement `d` needs at least half as many
C19 hops. This is a geometric lower bound, not an equality for every target. -/
theorem path_twice_length_ge_l1 (path : List C19Neighbor) (d : ℤ)
    (hd : pathL1 path = d) :
    d ≤ 2 * (path.length : ℤ) := by
  rw [← hd]
  exact path_l1_bound path

end StressEnergy
