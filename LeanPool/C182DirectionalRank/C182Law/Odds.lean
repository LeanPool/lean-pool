/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.NormNum

/-! The finite-occupied-mode law and its exponential envelope. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace C182Law
variable {I : Type*}
/-- Unnormalized weight of a finite occupied set, the product of its mode weights. -/
def monoWt (q : I → ℝ) (s : Finset I) := ∏ i ∈ s, q i
/-- Mode odds obtained by dividing its occupation value by one minus that value. -/
def odds (x : I → ℝ) (i : I) := x i/(1-x i)
theorem odds_summable (x : I → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hn : ∀ i, 0 ≤ x i) (hf : ∀ i, δ ≤ 1 - x i) (hs : Summable x) :
    Summable (odds x) := by
  refine Summable.of_nonneg_of_le (fun i => div_nonneg (hn i) (hd.le.trans (hf i))) (fun i =>
      ?_) (hs.div_const δ)
  exact div_le_div_of_nonneg_left (hn i) hd (hf i)
theorem wt_summable (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) :
    Summable (monoWt q) := by
  classical
  refine summable_of_sum_le (c := Real.exp (∑' i, q i))
    (fun s => Finset.prod_nonneg fun i _ => hn i) fun V => ?_
  calc
    ∑ s ∈ V, monoWt q s ≤ ∑ s ∈ (V.biUnion id).powerset, monoWt q s :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun s h => Finset.mem_powerset.mpr
        (Finset.subset_biUnion_of_mem id h)) (fun s _ _ => Finset.prod_nonneg fun i _ => hn i)
    _ = ∏ i ∈ V.biUnion id, (1+q i) := (Finset.prod_one_add _).symm
    _ ≤ _ := (Real.prod_one_add_le_exp_sum _ hn).trans (Real.exp_le_exp.mpr
      (hs.sum_le_tsum _ fun i _ => hn i))
theorem wt_scale (q : I → ℝ) (z : ℝ) (s : Finset I) :
    monoWt (fun i => z*q i) s = z^s.card * monoWt q s := by simp [monoWt, Finset.prod_mul_distrib]
theorem wt_exponential (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) (z : ℝ) :
    Summable (fun s : Finset I => z^s.card * monoWt q s) := by
  have h := wt_summable (fun i => |z| *q i) (fun i=>mul_nonneg (abs_nonneg _) (hn i)) (hs.mul_left
      _)
  refine h.of_norm_bounded (fun s => ?_)
  rw [wt_scale,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg (show 0 ≤ monoWt q s from Finset.prod_nonneg fun i _ => hn i)]
theorem wt_choose (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) (k : ℕ) :
    Summable (fun s : Finset I => (s.card.choose k : ℝ)*monoWt q s) := by
  apply Summable.of_nonneg_of_le (fun s => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun
      i _ => hn i)) _ (wt_exponential q hn hs 2)
  intro s
  have hchoose : ((Nat.choose s.card k : ℕ) : ℝ) ≤ (2 : ℝ) ^ s.card := by
    exact_mod_cast Nat.choose_le_two_pow s.card k
  exact mul_le_mul_of_nonneg_right hchoose (Finset.prod_nonneg fun i _ => hn i)
theorem wt_partition (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) :
    HasProd (fun i => 1+q i) (∑' s, monoWt q s) :=
  hasProd_one_add_of_hasSum_prod (wt_summable q hn hs).hasSum
theorem partition_pos (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) :
    0 < ∑' s, monoWt q s := by
  have h := (wt_summable q hn hs).sum_le_tsum {∅} fun s _ => Finset.prod_nonneg fun i _ => hn i
  simpa [monoWt] using (zero_lt_one.trans_le (by simpa [monoWt] using h) : 0 < ∑' s, monoWt q s)
end C182Law
