/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Degree histograms of finite simple graphs on a fixed vertex set. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace IrregularRegular

/-- Number of vertices of degree `i` in `H`. Graphs on the same type have the same
vertex set, so `H ≤ G` expresses precisely that `H` is a spanning subgraph. -/
def degreeCount {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : ℕ) : ℕ := (univ.filter fun v => H.degree v = i).card

/-- The target has total size `n`, even degree sum, and error at most one in each class. -/
def Admissible (d n : ℕ) (q : Fin (d + 1) → ℕ) : Prop :=
  (∑ i, q i) = n ∧
  Even (∑ i, i.val * q i) ∧
  ∀ i, |(q i : ℝ) - (n : ℝ) / (d + 1 : ℕ)| ≤ 1

/-- Summing a weight against the histogram is the same as weighting each vertex. -/
theorem sum_mul_degreeCount {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (hdeg : ∀ v, H.degree v ≤ d) (w : ℕ → ℕ) :
    (∑ i : Fin (d + 1), w i.val * degreeCount H i.val) = ∑ v, w (H.degree v) := by
  classical
  simp only [degreeCount, card_eq_sum_ones, mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  let i : Fin (d + 1) := ⟨H.degree v, Nat.lt_succ_of_le (hdeg v)⟩
  simp_rw [show ∀ j : Fin (d + 1), H.degree v = j.val ↔ j = i from fun j =>
    ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩]
  simp [i]

/-- The degree class sizes partition the vertex set. -/
theorem sum_degreeCount {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (hdeg : ∀ v, H.degree v ≤ d) :
    (∑ i : Fin (d + 1), degreeCount H i.val) = Fintype.card V := by
  simpa using sum_mul_degreeCount H d hdeg (fun _ => 1)

/-- The histogram's weighted sum is even, by the handshake lemma. -/
theorem even_weighted_degreeCount {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (hdeg : ∀ v, H.degree v ≤ d) :
    Even (∑ i : Fin (d + 1), i.val * degreeCount H i.val) := by
  classical
  rw [sum_mul_degreeCount H d hdeg (fun k => k), SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact ⟨_, two_mul _⟩

/-- Degrees of every spanning subgraph of a `d`-regular graph lie in `0, …, d`. -/
theorem degree_le_of_spanning {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H ≤ G) (v : V) : H.degree v ≤ d :=
  (SimpleGraph.degree_le_of_le hH).trans_eq (hG v)

end IrregularRegular
