/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.PositiveTail
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! The positive Schütz mode as a Poisson tail with its spatial cutoff. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

private theorem schutzF_mem_range_cutoff_iff (d : ℤ) (m : ℕ) :
    m ∈ Finset.range d.toNat ↔ (m : ℤ) < d := by
  rw [Finset.mem_range]
  omega

theorem hasSum_schutzF_pos (n : ℕ+) (t : ℝ≥0) (d : ℤ) :
    HasSum (fun m : ℕ => if d ≤ (m : ℤ) then
      poissonCoeff t m * polyChoose ((m : ℤ) - d + n.val - 1) (n.val - 1) else 0)
      (schutzF (n.val : ℤ) t d) := by
  let p : ℤ → ℝ := fun m => polyChoose (m - d + n.val - 1) (n.val - 1)
  let f : ℕ → ℝ := fun m => poissonCoeff t m * p m
  have hp : (fun z : ℤ => polyChoose (z + (-d + n.val - 1)) (n.val - 1)) = p := by
    funext z
    dsimp only [p]
    congr 1
    omega
  have hfull : HasSum f (newtonPoisson (n.val - 1) t p 0) := by
    change HasSum (fun m : ℕ => poissonCoeff t m * p m) _
    rw [← hp]
    exact hasSum_schutzF_full_moment (n.val - 1) t (-d + n.val - 1)
  have hprefix : HasSum (fun m : ℕ => if m ∈ Finset.range d.toNat then f m else 0)
      (∑ m ∈ Finset.range d.toNat, f m) := by
    have hsum : (∑ m ∈ Finset.range d.toNat, if m ∈ Finset.range d.toNat then f m else 0) =
        ∑ m ∈ Finset.range d.toNat, f m :=
      Finset.sum_congr rfl (fun _ hm => ite_eq_left hm)
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero (fun _ hm => ite_eq_right hm)
  have hn : 0 < (n.val : ℤ) := by exact_mod_cast n.pos
  rw [schutzF_pos_def hn, Int.toNat_natCast]
  apply (hfull.sub hprefix).congr_fun
  intro m
  by_cases hm : d ≤ (m : ℤ)
  · rw [ite_eq_left hm]
    have hmem : m ∉ Finset.range d.toNat :=
      fun h => (not_lt_of_ge hm) ((schutzF_mem_range_cutoff_iff d m).mp h)
    change f m = f m - (if m ∈ Finset.range d.toNat then f m else 0)
    rw [ite_eq_right hmem, sub_zero]
  · rw [ite_eq_right hm]
    have hmem := (schutzF_mem_range_cutoff_iff d m).mpr (lt_of_not_ge hm)
    change 0 = f m - (if m ∈ Finset.range d.toNat then f m else 0)
    rw [ite_eq_left hmem, sub_self]

end KPZDirectedLandscape.TASEP
