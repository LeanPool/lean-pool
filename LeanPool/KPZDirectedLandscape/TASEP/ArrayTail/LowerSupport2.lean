/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.LowerSupport

/-! Adjacent-row inequalities propagate terminal bounds to the whole triangle. -/

public section

open Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- A common closed interval for the terminal coordinates contains the entire
interlacing triangle. -/
theorem array_mem_rectangle_of_top_bounds {N : ℕ} {A : ParticleArray N}
    (hA : arrayInterlaces A) {L U : ℤ} (htop : ∀ j, L ≤ arrayTop A j ∧ arrayTop A j ≤ U) :
    A ∈ rectangleArrays N L U := by
  rw [mem_rectangleArrays]
  cases N with
  | zero => intro n; exact Fin.elim0 n
  | succ N =>
    intro n
    induction n using Fin.reverseInduction with
    | last => intro j; exact htop j
    | cast j ih =>
      intro i
      exact ⟨(ih i.castSucc).1.trans (hA.2 j.castSucc j.succ.isLt i).le,
        (hA.1 j.castSucc j.succ.isLt i).trans (ih i.succ).2⟩

open Classical in
/-- Every interlacing array of nonzero weight lies above the common floor. -/
theorem array_bfps_le_coords_of_ne_zero {N : ℕ} (t : ℝ≥0) (y : Config N)
    {L : ℤ} (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ))
    {A : ParticleArray N} (hA : arrayInterlaces A)
    (hweight : arrayTerminalWeight (bfpsTerminal t y) A ≠ 0) :
    ∀ n i, L ≤ A n i := by
  obtain ⟨U, hU⟩ := ((Set.finite_range (arrayTop A)).bddAbove)
  have htop (j : Fin N) : L ≤ arrayTop A j ∧ arrayTop A j ≤ U :=
    ⟨le_of_not_gt (fun h => hweight (arrayTerminalWeight_bfps_eq_zero_below_floor
      t y hL A j h)), hU (Set.mem_range_self j)⟩
  intro n i
  exact (mem_rectangleArrays.mp (array_mem_rectangle_of_top_bounds hA htop) n i).1

end KPZDirectedLandscape.TASEP
