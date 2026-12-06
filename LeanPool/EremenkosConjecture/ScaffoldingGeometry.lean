/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ComplexApproximation.Topology.HorizontalSets
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Tactic.Linarith

/-! # The horizontal strips and return times of Section 4 -/

@[expose] public section

open Set Metric Complex ComplexApproximation
open scoped Topology

namespace EremenkosConjecture.Scaffolding

/-- The vertical scale used to place the source and return strips. -/
def height (j : ℕ) : ℝ := 5 ^ (j + 1)

/-- The open strip carrying one segment of the model orbit. -/
def sourceStrip (j : ℕ) : Set ℂ :=
  {z | height j - 1 < 4 * z.im ∧ 4 * z.im < height j + 3}

/-- The closed version of a source strip on which approximation is imposed. -/
def closedSourceStrip (j : ℕ) : Set ℂ :=
  {z | height j - 1 ≤ 4 * z.im ∧ 4 * z.im ≤ height j + 3}

/-- The horizontal strip in which the selected return lands. -/
def targetStrip (j : ℕ) : Set ℂ :=
  {z | height j + 7 < 4 * z.im ∧ 4 * z.im < height j + 11}

/-- A narrower closed region strictly inside the source strip. -/
def insetSourceStrip (j : ℕ) : Set ℂ :=
  {z | height j - 3 / 5 ≤ 4 * z.im ∧ 4 * z.im ≤ height j + 13 / 5}

/-- The union of the open strips of the orbit construction. -/
def sourceStrips : Set ℂ := ⋃ j, sourceStrip j
/-- The union of the closed source strips. -/
def closedSourceStrips : Set ℂ := ⋃ j, closedSourceStrip j
/-- The closed disk used to trap points with bounded forward orbits. -/
noncomputable def trappingDisk : Set ℂ := closedBall 0 (1 / 2)
/-- The two disjoint pieces on which the initial entire approximation is prescribed. -/
noncomputable def initialApproximationSet : Set ℂ := closedSourceStrips ∪ trappingDisk

/-- The iterate index of the return prescribed at the given stage. -/
def returnTime : ℕ → ℕ
  | 0 => 0
  | j + 1 => returnTime j + j + 2

@[simp] theorem returnTime_zero : returnTime 0 = 0 := rfl
@[simp] theorem returnTime_succ (j : ℕ) : returnTime (j + 1) = returnTime j + j + 2 := rfl

theorem two_mul_returnTime (j : ℕ) : 2 * returnTime j = j * (j + 3) := by
  induction j with
  | zero => simp
  | succ j hj => rw [returnTime_succ]; nlinarith

theorem returnTime_eq (j : ℕ) : returnTime j = j * (j + 3) / 2 := by
  have h := two_mul_returnTime j
  omega

theorem height_succ (j : ℕ) : height (j + 1) = 5 * height j := by
  simp only [height, pow_succ]
  ring

theorem five_le_height (j : ℕ) : 5 ≤ height j := by
  induction j with
  | zero => norm_num [height]
  | succ j hj => rw [height_succ]; linarith

theorem nat_le_height (j : ℕ) : (j : ℝ) ≤ height j := by
  induction j with
  | zero => norm_num [height]
  | succ j hj => rw [height_succ, Nat.cast_add, Nat.cast_one]; nlinarith [five_le_height j]

theorem isOpen_sourceStrip (j : ℕ) : IsOpen (sourceStrip j) :=
  (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const)

theorem isOpen_targetStrip (j : ℕ) : IsOpen (targetStrip j) :=
  (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const)

theorem isClosed_closedSourceStrip (j : ℕ) : IsClosed (closedSourceStrip j) :=
  (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)).inter
    (isClosed_le (continuous_const.mul Complex.continuous_im) continuous_const)

theorem sourceStrip_subset_closed (j : ℕ) : sourceStrip j ⊆ closedSourceStrip j :=
  fun _ h => ⟨h.1.le, h.2.le⟩

theorem insetSourceStrip_subset (j : ℕ) : insetSourceStrip j ⊆ sourceStrip j := by
  intro z hz
  constructor <;> dsimp [insetSourceStrip] at hz <;> linarith [hz.1, hz.2]

theorem one_le_im_of_mem_closedSourceStrips {z : ℂ} (hz : z ∈ closedSourceStrips) :
    1 ≤ z.im := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  have h := five_le_height j
  have hlo := hj.1
  linarith

/-- The real set of imaginary coordinates of all closed source strips. -/
noncomputable def horizontalLevels : Set ℝ :=
  ⋃ j : ℕ, Icc ((height j - 1) / 4) ((height j + 3) / 4)

theorem locallyFinite_levelIntervals :
    LocallyFinite (fun j : ℕ => Icc ((height j - 1) / 4) ((height j + 3) / 4)) := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * x + 5)
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (finite_Iio N).subset ?_⟩
  rintro j ⟨y, hy, hyx⟩
  have hj := nat_le_height j
  have hcast : (j : ℝ) < N := by
    have hlo := hy.1
    change y < x + 1 at hyx
    linarith
  exact_mod_cast hcast

theorem isClosed_horizontalLevels : IsClosed horizontalLevels :=
  locallyFinite_levelIntervals.isClosed_iUnion (fun _ => isClosed_Icc)

theorem closedSourceStrips_eq_horizontalLift : closedSourceStrips = horizontalLift
  horizontalLevels := by
  ext z
  simp only [closedSourceStrips, horizontalLift, horizontalLevels, mem_preimage, mem_iUnion,
    mem_Icc]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by constructor <;> linarith [hj.1, hj.2]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by constructor <;> linarith [hj.1, hj.2]⟩

theorem isArakelian_initialApproximationSet : IsArakelian initialApproximationSet := by
  rw [initialApproximationSet, closedSourceStrips_eq_horizontalLift]
  exact isArakelian_horizontalLift_union_closedBall isClosed_horizontalLevels (1 / 2)

theorem disjoint_trappingDisk_closedSourceStrips : Disjoint trappingDisk closedSourceStrips := by
  apply Set.disjoint_left.mpr
  intro z hzD hzS
  have hnorm : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hzD
  have him := one_le_im_of_mem_closedSourceStrips hzS
  have himnorm := le_trans (le_abs_self z.im) (abs_im_le_norm z)
  linarith

end EremenkosConjecture.Scaffolding
