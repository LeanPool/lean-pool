/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeHighTupleCost
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ExactTupleOccupationTrace
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eq14 Native Tuple Moment Raw Error -/

public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace C181Broader

/-- Low tuples pay at most twice their actual contribution to the complete
Cartesian trace. The complement is in the full ordered-tuple index. -/
theorem eq14_native_low_tuple_cost_sum_bound {I : Type*}
    (ell : I → ℝ) (H : Finset I) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ i, 0 ≤ ell i) (hg : ∀ i, δ ≤ 1 - ell i) (hs : Summable ell)
    (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) :
    let S := eq14NativeHighTupleFinset H n
    let q (p : Fin (n + 1) → I) : ℝ := -Real.log (1 - ∏ j, ell (p j))
    let L := ∑' p : {p : Fin (n + 1) → I // p ∉ S}, q p.val
    0 ≤ L ∧ L ≤ 2 * (∑' i, ell i)^(n + 1) := by
  intro S q L
  let m (p : Fin (n + 1) → I) : ℝ := ∏ j, ell (p j)
  obtain ⟨hm, hm0, -, hTrace⟩ := eq14_tuple_occupation_trace_gap ell hδ h0 hg hs n
  have h1 (i : I) : ell i ≤ 1 := sub_nonneg.mp (hδ.le.trans (hg i))
  have hPoint (p : {p : Fin (n + 1) → I // p ∉ S}) : 0 ≤ q p.val ∧ q p.val ≤ 2 * m p.val := by
    have hN : ¬ ∀ j, p.val j ∈ H :=
      fun hp => p.property ((eq14_mem_native_high_tuples H n p.val).2 hp)
    obtain ⟨j, hj⟩ := not_forall.mp hN
    have hlt : ell (p.val j) < (1 : ℝ) / 2 := lt_of_not_ge (fun h => hj ((hH (p.val j)).2 h))
    exact eq14_native_low_tuple_charge ell h0 h1 p.val ⟨j, hlt⟩
  have hm2 : Summable (fun p : Fin (n + 1) → I => 2 * m p) := hm.mul_left 2
  have hmL : Summable (fun p : {p : Fin (n + 1) → I // p ∉ S} => 2 * m p.val) :=
    hm2.subtype (fun p => p ∉ S)
  have hqL : Summable (fun p : {p : Fin (n + 1) → I // p ∉ S} => q p.val) :=
    hmL.of_norm_bounded (fun p => by
      rw [Real.norm_of_nonneg (hPoint p).1]
      exact (hPoint p).2)
  refine ⟨tsum_nonneg (fun p => (hPoint p).1), ?_⟩
  calc
    _ ≤ ∑' p : {p : Fin (n + 1) → I // p ∉ S}, 2 * m p.val :=
      hqL.tsum_le_tsum (fun p => (hPoint p).2) hmL
    _ ≤ ∑' p : Fin (n + 1) → I, 2 * m p :=
      hm2.tsum_subtype_le (fun p : Fin (n + 1) → I => 2 * m p) {p : Fin (n + 1) → I | p ∉ S} (fun
        p =>
        mul_nonneg (by norm_num) (hm0 p))
    _ = _ := by
      rw [tsum_mul_left]
      exact congrArg (2 * ·) hTrace

/-- Raw Appendix B Eq. (47) bridge, on the complete occupation index.
The two one-sided errors distinguish the high log(n+1) loss and the
low-charge trace loss. The output is not an assumed asymptotic. -/
theorem eq14_native_tuple_moment_raw_bounds {I : Type*} (ell : I → ℝ) (H : Finset I)
    (n : ℕ) (R C : ℝ) (hR : 0 < R) (h0 : ∀ i, 0 ≤ ell i)
    (hg : ∀ i, Real.exp (-C * R) ≤ 1 - ell i) (hs : Summable ell)
    (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) :
    let a (i : ↥H) : ℝ := -Real.log (1 - ell i.val) / R
    let hard := ∑' p : Fin (n + 1) → I, -Real.log (1 - ∏ j, ell (p j))
    let Z := R * (∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1));
    (-((H.card : ℝ)^(n + 1) * Real.log (n + 1)) ≤ hard - Z ∧
      hard - Z ≤ 2 * (∑' i, ell i)^(n + 1)) := by
  intro a hard Z
  let S := eq14NativeHighTupleFinset H n
  let m (p : Fin (n + 1) → I) : ℝ := ∏ j, ell (p j)
  let q (p : Fin (n + 1) → I) : ℝ := -Real.log (1 - m p)
  let δ := Real.exp (-C * R)
  have hδ : 0 < δ := Real.exp_pos _
  obtain ⟨hm, hm0, hmg, -⟩ := eq14_tuple_occupation_trace_gap ell hδ h0 hg hs n
  have hLog : Summable (fun p : Fin (n + 1) → I => Real.log (1-m p)) :=
    (hm.div_const δ).of_norm_bounded (fun p => C182Fredholm.singleton_log_bound hδ (hm0 p) (hmg p))
  have hq : Summable q := hLog.neg
  have hSplit : (∑ p ∈ S, q p) + (∑' p : {p : Fin (n + 1) → I // p ∉ S}, q p.val) = hard :=
    hq.sum_add_tsum_subtype_compl S
  have hHigh : 0 ≤ Z - ∑ p ∈ S, q p ∧
      Z - ∑ p ∈ S, q p ≤ (H.card : ℝ)^(n + 1) * Real.log (n + 1) :=
    eq14_native_high_tuple_cost_difference ell H n R C hR h0 hg
  have hLow : 0 ≤ (∑' p : {p : Fin (n + 1) → I // p ∉ S}, q p.val) ∧
      (∑' p : {p : Fin (n + 1) → I // p ∉ S}, q p.val) ≤ 2 * (∑' i, ell i)^(n + 1) :=
    eq14_native_low_tuple_cost_sum_bound ell H n hδ h0 hg hs hH
  exact ⟨by linarith only [hSplit, hHigh.2, hLow.1],
    by linarith only [hSplit, hHigh.1, hLow.2]⟩

end C181Broader
