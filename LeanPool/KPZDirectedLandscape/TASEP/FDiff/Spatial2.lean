/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.FactorialBound2
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Spatial
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The integrated spatial recurrence (BFPS (3.5)) follows by telescoping
the difference and using the decay at the right endpoint. -/

public section

open Filter
open scoped BigOperators NNReal Topology

namespace KPZDirectedLandscape.TASEP

private theorem summable_schutzF_spatial (n : ℤ) (t : ℝ≥0) (d : ℤ) :
    Summable (fun m : ℕ => schutzF n t (d + m)) := by
  obtain ⟨B, _, hB, h⟩ := schutzF_tail_majorant n d t
  have hsum : Summable B := by simpa only [pow_zero, one_mul] using hB 0
  exact hsum.of_norm_bounded fun m => (Real.norm_eq_abs _).trans_le (h t le_rfl m)

theorem hasSum_schutzF_tail (n : ℤ) (t : ℝ≥0) (d : ℤ) :
    HasSum (fun m : ℕ => schutzF n t (d + m)) (schutzF (n + 1) t d) := by
  apply (summable_schutzF_spatial n t d).hasSum_iff_tendsto_nat.mpr
  have h (m : ℕ) : schutzF n t (d + m) =
      schutzF (n + 1) t (d + m) - schutzF (n + 1) t (d + ((m + 1 : ℕ) : ℤ)) := by
    simpa only [add_sub_cancel_right, Int.natCast_add, Int.natCast_one, add_assoc] using
      (schutzF_sub_succ (n + 1) t (d + m)).symm
  have hsum (m : ℕ) :
      (∑ j ∈ Finset.range m, schutzF n t (d + j)) =
        schutzF (n + 1) t d - schutzF (n + 1) t (d + m) := by
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Int.natCast_zero, add_zero, sub_self]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, h m]
      abel
  simp_rw [hsum]
  simpa only [sub_zero] using tendsto_const_nhds.sub
    (summable_schutzF_spatial (n + 1) t d).tendsto_atTop_zero

end KPZDirectedLandscape.TASEP
