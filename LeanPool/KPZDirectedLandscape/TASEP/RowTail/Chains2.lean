/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-! A diagonal with total increment `m` embeds into the vectors of length
`k` with entries in `Fin (m + 1)`. The polynomial count is used before
regrouping any signed series. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rowTail_summable_increment_majorant (k : ℕ) {B : ℕ → ℝ}
    (hB : ∀ m, 0 ≤ B m) (h : Summable (fun m : ℕ => (1 + (m : ℝ)) ^ k * B m)) :
    Summable (fun d : Fin k → ℕ => B (∑ j, d j)) := by
  let e (d : Fin k → ℕ) : Σ m : ℕ, Fin k → Fin (m + 1) :=
    ⟨∑ j, d j, fun j => ⟨d j, Nat.lt_succ_of_le (Finset.single_le_sum
      (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩⟩
  have he : Function.Injective e := by
    intro a b hab
    funext j
    exact congrArg (fun p : Σ m : ℕ, Fin k → Fin (m + 1) => (p.2 j).val) hab
  have hs : Summable (fun p : Σ m : ℕ, Fin k → Fin (m + 1) => B p.1) := by
    apply (summable_sigma_of_nonneg (fun p => hB p.1)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one, add_comm]
      using h
  exact hs.comp_injective he

end KPZDirectedLandscape.TASEP
