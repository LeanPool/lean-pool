/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Chains2
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.FactorialBound2
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Spatial2
import Mathlib.Algebra.BigOperators.Fin

/-! Iterated BFPS tails for one terminal mode. Absolute summability
for every diagonal length is obtained before the series is regrouped. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rowTail_schutzF_summable_norm (k : ℕ) (n : ℤ) (t : ℝ≥0) (z : ℤ) :
    Summable (fun d : Fin k → ℕ => ‖schutzF n t (z + (∑ j, d j : ℕ))‖) := by
  obtain ⟨B, hB, hs, hb⟩ := schutzF_tail_majorant n z t
  refine (rowTail_summable_increment_majorant k hB (hs k)).of_norm_bounded (fun d => ?_)
  rw [norm_norm, Real.norm_eq_abs]
  exact hb t le_rfl _

open Classical in
theorem rowTail_schutzF_hasSum (k : ℕ) (n : ℤ) (t : ℝ≥0) (z : ℤ) :
    HasSum (fun d : Fin k → ℕ => schutzF n t (z + (∑ j, d j : ℕ)))
      (schutzF (n + k) t z) := by
  induction k generalizing z with
  | zero =>
    simpa only [Fin.sum_univ_zero, Int.natCast_zero, add_zero] using
      (hasSum_unique fun _ : Fin 0 → ℕ => schutzF n t z)
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    have h := (e.hasSum_iff.mpr (rowTail_schutzF_summable_norm (k + 1) n t z).of_norm.hasSum)
    let S := ∑' d : Fin (k + 1) → ℕ, schutzF n t (z + (∑ j, d j : ℕ))
    have hh : HasSum
        (fun p : ℕ × (Fin k → ℕ) => schutzF n t (z + p.1 + (∑ j, p.2 j : ℕ))) S := by
      simpa only [S, e, Function.comp_def, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Int.natCast_add, add_assoc] using h
    have H : HasSum (fun a : ℕ => schutzF (n + k) t (z + a)) S :=
      hh.prod_fiberwise (fun a => ih (z + (a : ℤ)))
    have hS : S = schutzF (n + k + 1) t z :=
      H.unique (hasSum_schutzF_tail (n + k) t z)
    have he : n + ((k + 1 : ℕ) : ℤ) = n + k + 1 := by push_cast; ring
    rw [he, ← hS]
    exact (rowTail_schutzF_summable_norm (k + 1) n t z).of_norm.hasSum

end KPZDirectedLandscape.TASEP
