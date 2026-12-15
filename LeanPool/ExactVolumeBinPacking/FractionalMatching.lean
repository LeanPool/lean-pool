/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fractional Matching
-/

@[expose] public section

namespace FractionalMatching

open Finset

/-- A labelled double cover by zero-score triples induces a fractional perfect matching.
    Several labels may name the same triple. Their weights accumulate at that triple. -/
theorem half_matching {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    (score : A → ℝ) (triple : E → Finset A)
    (hcard : ∀ e, (triple e).card = 3)
    (hzero : ∀ e, ∑ a ∈ triple e, score a = 0)
    (htwice : ∀ a, (univ.filter fun e => a ∈ triple e).card = 2) :
    (∑ a, score a = 0) ∧
      ∃ weight : Finset A → ℝ, (∀ T, 0 ≤ weight T) ∧
        (∀ T, 0 < weight T → T.card = 3 ∧ ∑ a ∈ T, score a = 0) ∧
        ∀ a, ∑ T ∈ univ.filter (fun T => a ∈ T), weight T = 1 := by
  classical
  have hsum (a : A) (x : ℝ) :
      (∑ e : E, if a ∈ triple e then x else 0) = 2 * x := by
    rw [← sum_filter]
    simp [htwice, nsmul_eq_mul]
  constructor
  · have htot : (∑ e : E, ∑ a ∈ triple e, score a) = 0 := by simp [hzero]
    have hswap :
        (∑ e : E, ∑ a ∈ triple e, score a) = 2 * ∑ a, score a := by
      calc
        _ = ∑ e : E, ∑ a : A, if a ∈ triple e then score a else 0 := by
          apply sum_congr rfl
          intro e _
          rw [← sum_filter]
          simp
        _ = ∑ a : A, ∑ e : E, if a ∈ triple e then score a else 0 := sum_comm
        _ = 2 * ∑ a, score a := by simp_rw [hsum, mul_sum]
    linarith
  · let weight : Finset A → ℝ := fun T => ∑ e : E, if triple e = T then 1 / 2 else 0
    refine ⟨weight, ?_, ?_, ?_⟩
    · intro T
      apply sum_nonneg
      intro e _
      split_ifs <;> norm_num
    · intro T hT
      obtain ⟨e, rfl⟩ : ∃ e, triple e = T := by
        by_contra! he
        simp [weight, he] at hT
      exact ⟨hcard e, hzero e⟩
    · intro a
      calc
        _ = ∑ T ∈ univ.filter (fun T : Finset A => a ∈ T), ∑ e : E,
            if triple e = T then (1 : ℝ) / 2 else 0 := rfl
        _ = ∑ e : E, ∑ T ∈ univ.filter (fun T : Finset A => a ∈ T),
            if triple e = T then (1 : ℝ) / 2 else 0 := sum_comm
        _ = ∑ e : E, if a ∈ triple e then (1 : ℝ) / 2 else 0 := by
          apply sum_congr rfl
          intro e _
          rw [sum_filter]
          calc
            _ = ∑ T : Finset A, if T = triple e then
                  (if a ∈ triple e then (1 : ℝ) / 2 else 0) else 0 := by
              apply sum_congr rfl
              intro T _
              by_cases he : T = triple e
              · simp [he]
              · simp [he, Ne.symm he]
            _ = _ := by simp
        _ = 1 := by rw [hsum]; norm_num


end FractionalMatching
