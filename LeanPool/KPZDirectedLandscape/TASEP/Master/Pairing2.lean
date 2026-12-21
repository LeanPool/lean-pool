/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Attempt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Master.Pairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ConditionalProbability

/-! The sum over blocked left attempts equals the sum over blocked right
attempts, by matching the earlier and later labels of each occupied pair. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem tasep_sum_blocked_left_eq_right {N : ℕ} (x : Config N) (a : ℝ) :
    (∑ i : Fin N, if attemptLeft x i = x then a else 0) =
      ∑ i : Fin N, if attempt x i = x then a else 0 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : attemptLeft x (Fin.last N) ≠ x := by
      intro h
      obtain ⟨j, hj, _⟩ := (tasep_attemptLeft_blocked_iff _ _).mp h
      have hj_lt := j.isLt
      simp only [Fin.val_last] at hj
      omega
    have hzero : attempt x 0 ≠ x := by
      intro h
      obtain ⟨j, hj, _⟩ := (tasep_attempt_blocked_iff _ _).mp h
      simp only [Fin.val_zero] at hj
      omega
    simp only [hlast, hzero, ite_false, add_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    have hpair : attemptLeft x i.castSucc = x ↔ attempt x i.succ = x := by
      rw [tasep_attemptLeft_blocked_iff, tasep_attempt_blocked_iff]
      constructor
      · rintro ⟨j, hj, hgap⟩
        have h : j = i.succ := Fin.ext hj.symm
        exact ⟨i.castSucc, rfl, h ▸ hgap⟩
      · rintro ⟨j, hj, hgap⟩
        have h : j = i.castSucc := Fin.ext (Nat.succ.inj hj)
        exact ⟨i.succ, rfl, h ▸ hgap⟩
    simp only [hpair]

end KPZDirectedLandscape.TASEP
