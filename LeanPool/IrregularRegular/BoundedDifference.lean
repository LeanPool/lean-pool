/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Threshold
import Mathlib.Tactic

/-! Deterministic bounded differences used in the proof of Lemma 5.1. -/

public section

open Finset
open scoped BigOperators

namespace IrregularRegular

private theorem card_erase_gap {V : Type*} [DecidableEq V] (s : Finset V) (v : V) :
    s.card ≤ (s.erase v).card + 1 := by
  by_cases h : v ∈ s
  · exact (card_erase_add_one h).symm.le
  · rw [erase_eq_of_notMem h]; omega

/-- Away from the modified vertex, the threshold degrees differ by at most one. -/
theorem neighbor_degree_diff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) (u v : V)
    (hxy : ∀ w, w ≠ u → x w = y w) (hv : v ≠ u) :
    |((thresholdGraph G x).degree v : ℤ) - ((thresholdGraph G y).degree v : ℤ)| ≤ 1 := by
  classical
  let S := (thresholdGraph G x).neighborFinset v
  let T := (thresholdGraph G y).neighborFinset v
  have hEq : S.erase u = T.erase u := by
    ext w
    simp only [S, T, mem_erase, SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun hw => threshold_adj_congr G (hxy v hv) (hxy w hw)
  have hS := card_erase_gap S u
  have hT := card_erase_gap T u
  have hS' := card_le_card (erase_subset u S)
  have hT' := card_le_card (erase_subset u T)
  rw [hEq] at hS hS'
  change |(S.card : ℤ) - (T.card : ℤ)| ≤ 1
  rw [abs_le]
  omega

/-- Outside the modified vertex and its neighbors, the degree does not change. -/
theorem nonneighbor_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) (u v : V)
    (hxy : ∀ w, w ≠ u → x w = y w) (hv : v ≠ u) (hvu : ¬G.Adj v u) :
    (thresholdGraph G x).degree v = (thresholdGraph G y).degree v := by
  have hEq : (thresholdGraph G x).neighborFinset v = (thresholdGraph G y).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    by_cases hw : w = u
    · subst w
      exact ⟨fun h => (hvu h.1).elim, fun h => (hvu h.1).elim⟩
    · exact threshold_adj_congr G (hxy v hv) (hxy w hw)
  exact congrArg Finset.card hEq

/-- A 1-Lipschitz weighted sum of all threshold degrees has oscillation at most
`2d` under resampling one vertex. This applies to both weights in Lemma 5.1. -/
theorem weighted_degree_bounded_difference {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (x y : V → ℝ) (u : V) (hxy : ∀ w, w ≠ u → x w = y w)
    (f : ℕ → ℤ) (hf : ∀ a b, |f a - f b| ≤ |(a : ℤ) - (b : ℤ)|) :
    |(∑ v, f ((thresholdGraph G x).degree v)) -
      ∑ v, f ((thresholdGraph G y).degree v)| ≤ 2 * (d : ℤ) := by
  classical
  let A v := (thresholdGraph G x).degree v
  let B v := (thresholdGraph G y).degree v
  have hu : |(A u : ℤ) - (B u : ℤ)| ≤ d := by
    have ha : A u ≤ d := degree_le_of_spanning hG (thresholdGraph_le G x) u
    have hb : B u ≤ d := degree_le_of_spanning hG (thresholdGraph_le G y) u
    rw [abs_le]
    omega
  have hpoint (v : V) : |f (A v) - f (B v)| ≤
      (if v = u then (d : ℤ) else 0) + if v ∈ G.neighborFinset u then 1 else 0 := by
    by_cases hv : v = u
    · subst v
      simpa using (hf (A u) (B u)).trans hu
    by_cases h : v ∈ G.neighborFinset u
    · simpa only [ite_eq_right hv, ite_eq_left h, zero_add] using
        (hf (A v) (B v)).trans (neighbor_degree_diff G x y u v hxy hv)
    · have hvu : ¬G.Adj v u := by
        intro h'
        apply h
        simpa only [SimpleGraph.mem_neighborFinset] using G.symm.symm v u h'
      have hAB : A v = B v := nonneighbor_degree_eq G x y u v hxy hv hvu
      simp [hv, h, hAB]
  change |(∑ v, f (A v)) - ∑ v, f (B v)| ≤ 2 * (d : ℤ)
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ v, |f (A v) - f (B v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : V, ((if v = u then (d : ℤ) else 0) + if v ∈ G.neighborFinset u then 1 else 0) :=
      sum_le_sum fun v _ => hpoint v
    _ = 2 * (d : ℤ) := by
      rw [sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one,
        G.card_neighborFinset_eq_degree, hG u, two_mul]

end IrregularRegular
