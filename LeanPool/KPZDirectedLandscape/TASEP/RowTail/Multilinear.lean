/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin

/-! Products of absolutely summable independent row weights. Each induction
step separates the first row and uses the absolutely convergent product sum. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rowTail_prod_hasSum {n : ℕ} {ι : Fin n → Type} (f : ∀ i, ι i → ℝ)
    (a : Fin n → ℝ) (hf : ∀ i, HasSum (f i) (a i))
    (hn : ∀ i, Summable (fun b => ‖f i b‖)) :
    HasSum (fun b : ∀ i, ι i => ∏ i, f i (b i)) (∏ i, a i) ∧
      Summable (fun b : ∀ i, ι i => ‖∏ i, f i (b i)‖) := by
  induction n with
  | zero =>
    have h : HasSum (fun _ : ∀ i, ι i => (1 : ℝ)) 1 := hasSum_unique _
    exact ⟨by simpa only [Fin.prod_univ_zero] using h,
      (hasSum_unique _).summable⟩
  | succ n ih =>
    obtain ⟨ht, ht'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hf i.succ) (fun i => hn i.succ)
    have hs := (hn 0).mul_norm ht'
    have hm := tsum_mul_tsum_of_summable_norm (hn 0) ht'
    rw [(hf 0).tsum_eq, ht.tsum_eq] at hm
    have hh := hs.of_norm.hasSum
    rw [← hm] at hh
    let e := Fin.consEquiv ι
    constructor
    · apply e.hasSum_iff.mp
      simpa only [e, Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ] using hh
    · apply e.summable_iff.mp
      simpa only [e, Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ] using hs

end KPZDirectedLandscape.TASEP
