/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.NegativeMode

/-! A common floor for the terminal determinant in BFPS (3.18)–(3.19). -/

public section

open Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem bfpsTerminal_eq_zero_below_floor {N : ℕ} (t : ℝ≥0) (y : Config N)
    {L z : ℤ} (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) (hz : z < L)
    (j : Fin N) : bfpsTerminal t y z j = 0 := by
  have hj := j.isLt
  have hfloor := hL j
  rw [bfpsTerminal, schutzF_eq_zero_of_lt (by omega) (by omega), mul_zero]

open Classical in
/-- A terminal coordinate below the common floor gives a zero row. -/
theorem arrayTerminalWeight_bfps_eq_zero_below_floor {N : ℕ} (t : ℝ≥0) (y : Config N)
    {L : ℤ} (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ))
    (A : ParticleArray N) (i : Fin N) (hi : arrayTop A i < L) :
    arrayTerminalWeight (bfpsTerminal t y) A = 0 := by
  unfold arrayTerminalWeight
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact bfpsTerminal_eq_zero_below_floor t y hL hi j

open Classical in
/-- A finite configuration admits a common integer floor for every mode. -/
theorem exists_bfps_common_floor {N : ℕ} (y : Config N) :
    ∃ L : ℤ, ∀ j : Fin N, L ≤ y.val j - (N : ℤ) := by
  have hb : BddBelow (Set.range fun j : Fin N => y.val j - (N : ℤ)) :=
    (Set.finite_range _).bddBelow
  obtain ⟨L, hL⟩ := hb
  exact ⟨L, fun j => hL (Set.mem_range_self j)⟩

end KPZDirectedLandscape.TASEP
