/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.TupleField
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd

/-! # Minimal box of monomials with a rational relation

A box is indexed by exponent vectors with every entry strictly below a common
integer. The first noninjective evaluation space is used just as the first
noninjective total-degree space in the manuscript. This choice gives a direct
product formula for the number of monomials.
-/

@[expose] public section

namespace ExponentialGraph

/-- Exponent vectors in a rectangular box of side length `k`. -/
abbrev BoxExponents (n k : ℕ) := Vars n → Fin k

/-- Evaluation of a box monomial at an algebraic tuple. -/
noncomputable def boxMonomial {n k : ℕ} (γ : AlgebraicTuple n) (e : BoxExponents n k) :
    tupleField γ := ∏ j, coordinate γ j ^ (e j : ℕ)

/-- The number of monomials in a box is the product of its side lengths. -/
theorem card_boxExponents (n k : ℕ) : Fintype.card (BoxExponents n k) = k ^ (2 * n) := by
  simp [two_mul]

private theorem one_box_independent {n : ℕ} (γ : AlgebraicTuple n) :
    LinearIndependent ℚ (boxMonomial (k := 1) γ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hmon : boxMonomial γ i = 1 := by
    unfold boxMonomial
    simp
  have hsum : ∑ j, g j • boxMonomial γ j = g i • boxMonomial γ i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      exact (hj (Subsingleton.elim _ _)).elim
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  rw [hsum, hmon, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap ℚ (tupleField
    γ)).injective] at hg
  exact hg

/-- If `n` is positive, there is a least box side past `1` whose monomials
are rationally dependent. For the preceding side `k`, `k^(2n) ≤ d`, while
for side `2k` the card is exactly `2^(2n) k^(2n)`. -/
theorem exists_first_box_relation {n : ℕ} (hn : 0 < n) (γ : AlgebraicTuple n) :
    ∃ k : ℕ, 1 ≤ k ∧
      LinearIndependent ℚ (boxMonomial (k := k) γ) ∧
      ¬LinearIndependent ℚ (boxMonomial (k := k + 1) γ) ∧
      k ^ (2 * n) ≤ tupleDegree γ ∧
      Fintype.card (BoxExponents n (2 * k)) = 2 ^ (2 * n) * k ^ (2 * n) := by
  classical
  let P := fun j : ℕ ↦ ¬LinearIndependent ℚ (boxMonomial (k := j + 1) γ)
  have hP : ∃ j, P j := by
    refine ⟨tupleDegree γ, fun h ↦ ?_⟩
    have hcard := h.fintype_card_le_finrank
    rw [card_boxExponents] at hcard
    change (tupleDegree γ + 1) ^ (2 * n) ≤ tupleDegree γ at hcard
    have hpow : tupleDegree γ + 1 ≤ (tupleDegree γ + 1) ^ (2 * n) := by
      conv_lhs => rw [← pow_one (tupleDegree γ + 1)]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let k := Nat.find hP
  have hk0 : k ≠ 0 := by
    intro h0
    have hbad := Nat.find_spec hP
    change P k at hbad
    rw [h0] at hbad
    exact hbad (one_box_independent γ)
  have hk1 : 1 ≤ k := by omega
  have hli : LinearIndependent ℚ (boxMonomial (k := k) γ) := by
    have nh := Nat.find_min hP (m := k - 1) (by change k - 1 < k; omega)
    change ¬ ¬ LinearIndependent ℚ (boxMonomial (k := k - 1 + 1) γ) at nh
    rwa [Nat.sub_add_cancel hk1, not_not] at nh
  refine ⟨k, hk1, hli, Nat.find_spec hP, ?_, ?_⟩
  · have hcard := hli.fintype_card_le_finrank
    rwa [card_boxExponents] at hcard
  · rw [card_boxExponents, mul_pow]

end ExponentialGraph
