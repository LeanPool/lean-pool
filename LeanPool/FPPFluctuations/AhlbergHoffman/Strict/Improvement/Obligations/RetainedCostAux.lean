/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundaryCuts

/-!
# Helper lemmas for `retainedCost`

Generic real arithmetic: a pointwise lower estimate of the raw excess, its sum over the removed set,
and the
bound of a gauge sum whose coefficients are bounded by one, by `λ n` per term plus the tail sum.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Strict.Improvement.RetainedCostAux

/-- Pointwise lower estimate of the raw excess `Q i` from the three hypotheses of the retained cost.
-/
lemma Q_lower (Q : ℕ → ℝ) (bad marked : Finset ℕ) (n en cs Ck : ℝ)
    (hn : 0 < n) (hen : 0 ≤ en) (hcs : 0 ≤ cs) (hCk : 0 ≤ Ck) (i : ℕ)
    (h1 : -(Ck * n) ≤ Q i) (h2 : i ∉ marked → -en ≤ Q i)
    (h3 : i ∉ marked → i ∈ bad → cs * n ≤ Q i) :
    (cs * n) * (if i ∈ bad then (1 : ℝ) else 0) - en
        - ((cs + Ck) * n) * (if i ∈ marked then (1 : ℝ) else 0) ≤ Q i := by
  have hcsn : 0 ≤ cs * n := by positivity
  have hCkn : 0 ≤ Ck * n := by positivity
  by_cases hm : i ∈ marked
  · simp only [hm, ite_true]
    split_ifs <;> nlinarith
  · simp only [hm, ite_false]
    by_cases hb : i ∈ bad
    · simp only [hb, ite_true]
      have := h3 hm hb
      linarith
    · simp only [hb, ite_false]
      have := h2 hm
      linarith

/-- The sum of the raw excess over the removed set `R ⊇ bad`. -/
lemma sum_removed_lower (Q : ℕ → ℝ) (bad R marked : Finset ℕ) (n en cs Ck Mk : ℝ)
    (hn : 0 < n) (hen : 0 ≤ en) (hcs : 0 ≤ cs) (hCk : 0 ≤ Ck) (hbad : bad ⊆ R)
    (hMk : (marked.card : ℝ) ≤ Mk)
    (hQ1 : ∀ i ∈ R, -(Ck * n) ≤ Q i) (hQ2 : ∀ i ∈ R, i ∉ marked → -en ≤ Q i)
    (hQ3 : ∀ i ∈ R, i ∉ marked → i ∈ bad → cs * n ≤ Q i) :
    (cs * n) * (bad.card : ℝ) - en * (R.card : ℝ) - ((cs + Ck) * n) * Mk ≤ ∑ i ∈ R, Q i := by
  have hpt : ∀ i ∈ R, (cs * n) * (if i ∈ bad then (1 : ℝ) else 0) - en
        - ((cs + Ck) * n) * (if i ∈ marked then (1 : ℝ) else 0) ≤ Q i :=
    fun i hi => Q_lower Q bad marked n en cs Ck hn hen hcs hCk i (hQ1 i hi) (hQ2 i hi) (hQ3 i hi)
  have hsum := Finset.sum_le_sum hpt
  have e1 : ∑ i ∈ R, (if i ∈ bad then (1 : ℝ) else 0) = (bad.card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hbad]
  have e2 : ∑ i ∈ R, (if i ∈ marked then (1 : ℝ) else 0) = ((R ∩ marked).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hRM : ((R ∩ marked).card : ℝ) ≤ Mk :=
    le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hMk
  have hcsCk : 0 ≤ (cs + Ck) * n := by positivity
  have hexp : ∑ i ∈ R, ((cs * n) * (if i ∈ bad then (1 : ℝ) else 0) - en
        - ((cs + Ck) * n) * (if i ∈ marked then (1 : ℝ) else 0)) =
      (cs * n) * (bad.card : ℝ) - en * (R.card : ℝ) - ((cs + Ck) * n) * ((R ∩ marked).card : ℝ) :=
        by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp] at hsum
  nlinarith

/-- A sum with coefficients of absolute value at most one against gauges `|ψ i| ≤ an E i`: each term
costs at most
`lam n` plus the tail contribution. -/
lemma gauge_le (T : Finset ℕ) (d ψ E : ℕ → ℝ) (an lam n Dt : ℝ) (hlam : 0 ≤ lam) (hn : 0 < n)
    (hd : ∀ i ∈ T, |d i| ≤ 1) (hψ : ∀ i ∈ T, |ψ i| ≤ an * E i)
    (hD : ∑ i ∈ T, (if lam * n < an * E i then an * E i else 0) ≤ Dt) :
    ∑ i ∈ T, d i * ψ i ≤ (T.card : ℝ) * (lam * n) + Dt := by
  have hln : 0 ≤ lam * n := by positivity
  have hpt : ∀ i ∈ T, d i * ψ i ≤ lam * n + (if lam * n < an * E i then an * E i else 0) := by
    intro i hi
    have h1 : d i * ψ i ≤ an * E i := by
      calc d i * ψ i ≤ |d i * ψ i| := le_abs_self _
        _ = |d i| * |ψ i| := abs_mul _ _
        _ ≤ 1 * |ψ i| := by gcongr; exact hd i hi
        _ ≤ an * E i := by rw [one_mul]; exact hψ i hi
    split_ifs with h
    · linarith
    · linarith [not_lt.mp h]
  calc ∑ i ∈ T, d i * ψ i
      ≤ ∑ i ∈ T, (lam * n + (if lam * n < an * E i then an * E i else 0)) := Finset.sum_le_sum hpt
    _ = (T.card : ℝ) * (lam * n) + ∑ i ∈ T, (if lam * n < an * E i then an * E i else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * (lam * n) + Dt := by linarith

end AhlbergHoffman.Strict.Improvement.RetainedCostAux
