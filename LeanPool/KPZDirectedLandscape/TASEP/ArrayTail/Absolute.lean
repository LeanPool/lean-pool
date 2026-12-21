/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.FactorialBound2
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Polynomially weighted products of terminal entries in the BFPS determinant. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem summable_bfps_entry_weighted {N : ℕ} (t : ℝ≥0) (y : Config N)
    (L : ℤ) (k : ℕ) (j : Fin N) :
    Summable (fun m : ℕ => (1 + (m : ℝ)) ^ k * |bfpsTerminal t y (L + m) j|) := by
  obtain ⟨B, _, hs, hb⟩ :=
    schutzF_tail_majorant ((j.val : ℤ) - (N - 1 : ℕ)) (L - y.val j) t
  refine (hs k).of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (abs_nonneg _)) ?_
  intro m
  have he : L + (m : ℤ) - y.val j = L - y.val j + (m : ℤ) := by omega
  rw [bfpsTerminal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, he]
  exact mul_le_mul_of_nonneg_left (hb t le_rfl m) (by positivity)

open Classical in
private theorem summable_arrayTail_prod (N : ℕ) (g : Fin N → ℕ → ℝ)
    (hg : ∀ i m, 0 ≤ g i m) (hs : ∀ i, Summable (g i)) :
    Summable (fun m : Fin N → ℕ => ∏ i, g i (m i)) := by
  induction N with
  | zero => exact (hasSum_unique _).summable
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => ℕ)
    apply e.summable_iff.mp
    have htail := ih (fun i => g i.succ) (fun i => hg i.succ) (fun i => hs i.succ)
    have h := (hs 0).mul_of_nonneg htail (hg 0)
      (fun m => Finset.prod_nonneg (fun i _ => hg i.succ (m i)))
    simpa only [e, Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ] using h

open Classical in
private theorem arrayTail_one_add_sum_le_prod {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) :
    1 + ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 + a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
    calc
      _ ≤ (1 + a j) * (1 + ∑ i ∈ s, a i) := by
        nlinarith only [mul_nonneg (ha j) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (ha j))

open Classical in
/-- Each Leibniz term is summable over terminal offsets with any polynomial
weight in the total offset. -/
theorem summable_bfps_terminal_product_weighted {N : ℕ} (t : ℝ≥0) (y : Config N)
    (L : ℤ) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    Summable (fun m : Fin N → ℕ =>
      (1 + (↑(∑ j, m j : ℕ) : ℝ)) ^ k * ∏ j, |bfpsTerminal t y (L + m j) (σ j)|) := by
  let g (j : Fin N) (m : ℕ) := (1 + (m : ℝ)) ^ k * |bfpsTerminal t y (L + m) (σ j)|
  have hg (j : Fin N) (m : ℕ) : 0 ≤ g j m := by dsimp [g]; positivity
  have hs := summable_arrayTail_prod N g hg
    (fun j => summable_bfps_entry_weighted t y L k (σ j))
  refine hs.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
  dsimp only [g]
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_sum]
  exact arrayTail_one_add_sum_le_prod Finset.univ (fun j => (m j : ℝ)) (fun _ => by positivity)

end KPZDirectedLandscape.TASEP
