/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.RefinedNorm
import Mathlib.Tactic

/-! Identifies the norm used by the probabilistic estimate with the norm used by
the integer lattice correction. -/

public section

open Finset
open scoped BigOperators

namespace IrregularRegular

/-- On the range of a `Fin` vector, this is its difference from the initial histogram. -/
@[expose] noncomputable def degreeError {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (q : Fin (d + 1) → ℕ) (i : ℕ) : ℤ :=
  if hi : i < d + 1 then (q ⟨i, hi⟩ : ℤ) - degreeCount H i else 0

private theorem weighted_error {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (q : Fin (d + 1) → ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ range (d + 1), f k * degreeError H q k) =
      (∑ k : Fin (d + 1), f k.val * (q k : ℤ)) -
      ∑ k : Fin (d + 1), f k.val * (degreeCount H k.val : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f k * degreeError H q k), ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [degreeError, k.isLt, dite_eq_left, Fin.eta, mul_sub]

/-- The discrepancy has sum zero and even weighted sum; thus the anti-diagonal
lattice theorem applies to the actual discrepancy of any spanning subgraph. -/
theorem degreeError_conditions {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q) :
    (∑ k ∈ range (d + 1), degreeError H q k) = 0 ∧
      Even (∑ k ∈ range (d + 1), (k : ℤ) * degreeError H q k) := by
  constructor
  · have h := weighted_error H q (fun _ => 1)
    simp only [one_mul, ← Nat.cast_sum, hq.1, sum_degreeCount H d hdeg, sub_self] at h
    exact h
  · rw [weighted_error H q (fun k => (k : ℤ))]
    have heq : Even ((∑ k : Fin (d + 1), k.val * q k : ℕ) : ℤ) := by
      rcases hq.2.1 with ⟨a, ha⟩
      exact ⟨a, by exact_mod_cast ha⟩
    have heH : Even ((∑ k : Fin (d + 1), k.val * degreeCount H k.val : ℕ) : ℤ) := by
      rcases even_weighted_degreeCount H d hdeg with ⟨a, ha⟩
      exact ⟨a, by exact_mod_cast ha⟩
    push_cast at heq heH
    exact heq.sub heH

/-- Exact agreement of the weight and coordinate descriptions of the norm. -/
theorem refinedNorm_eq_coordinate_norm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (x : V → ℝ) :
    let z := degreeError (thresholdGraph G x) q
    refinedNorm G d q x =
      (∑ j ∈ range (d - 1), |(suffix d (prefixCoord z) (j + 1) : ℝ)|) +
      (d : ℝ) * |((∑ k ∈ range (d + 1), (k : ℤ) * z k : ℤ) : ℝ)| := by
  classical
  let H := thresholdGraph G x
  have hdeg := degree_le_of_spanning hG (thresholdGraph_le G x)
  have hh (f : ℕ → ℤ) :
      ((∑ k ∈ range (d + 1), f k * degreeError H q k : ℤ) : ℝ) =
        (∑ k : Fin (d + 1), (f k.val : ℝ) * (q k : ℝ)) - ∑ v, (f (H.degree v) : ℝ) := by
    rw [weighted_error H q f]
    push_cast
    rw [weighted_degree_eq_hist H hdeg (fun k => (f k : ℝ))]
  have hP (j : ℕ) :
      ((suffix d (prefixCoord (degreeError H q)) (j + 1) : ℤ) : ℝ) =
        -((∑ k : Fin (d + 1), (prefixWeight d (j + 1) k.val : ℝ) * (q k : ℝ)) -
          ∑ v, (prefixWeight d (j + 1) (H.degree v) : ℝ)) := by
    rw [suffix_prefix_eq_weight, Int.cast_neg, hh]
  unfold refinedNorm
  dsimp only
  change _ = (∑ j ∈ range (d - 1), |(suffix d (prefixCoord (degreeError H q)) (j + 1) : ℝ)|) +
    (d : ℝ) * |((∑ k ∈ range (d + 1), (k : ℤ) * degreeError H q k : ℤ) : ℝ)|
  simp_rw [hP, abs_neg]
  rw [hh (fun k => (k : ℤ))]
  push_cast
  rfl

end IrregularRegular
