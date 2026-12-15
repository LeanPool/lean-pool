/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.ComputeDegree

/-!
At most five Gram matrices, part 1: a real polynomial of degree at most five with explicit
coefficients, not all zero, has at most five real roots.
-/

@[expose] public section

namespace RareDistances.K35Gram

open Polynomial in
/-- If `a0 + a1 μ + ⋯ + a5 μ^5 = 0` for every `μ ∈ S` and the coefficients are not all zero,
then `S` is finite with at most five elements. -/
theorem roots_le_five (a0 a1 a2 a3 a4 a5 : ℝ)
    (hne : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0)) (S : Set ℝ)
    (h : ∀ μ ∈ S, a0 + a1 * μ + a2 * μ ^ 2 + a3 * μ ^ 3 + a4 * μ ^ 4 + a5 * μ ^ 5 = 0) :
    S.Finite ∧ S.ncard ≤ 5 := by
  set p : ℝ[X] :=
    C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 with hp
  have hp0 : p ≠ 0 := by
    intro h0
    apply hne
    have hc : ∀ n, p.coeff n = 0 := by simp [h0]
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    have c3 := hc 3
    have c4 := hc 4
    have c5 := hc 5
    norm_num [hp, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_X_pow] at c0 c1 c2 c3 c4 c5
    exact ⟨c0, c1, c2, c3, c4, c5⟩
  have hdeg : p.natDegree ≤ 5 := by
    rw [hp]
    compute_degree
  have hsub : S ⊆ ↑p.roots.toFinset := by
    intro μ hμ
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    simp only [hp, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    exact h μ hμ
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc S.ncard ≤ (↑p.roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 5 := hdeg

end RareDistances.K35Gram
