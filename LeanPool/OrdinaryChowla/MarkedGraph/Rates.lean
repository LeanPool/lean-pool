/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Rescaling the threshold on each terminal edge -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem rate_width (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x k ≤ MarkedGraph.width D.h D.Q := by
  filter_upwards [window, rate_lt_Q hb k] with D hw ht
  have hq := hw.1.Q_pos
  refine (le_div_iff₀ hq).mpr ?_
  exact (mul_le_mul_of_nonneg_right ht.le hq.le).trans
    ((sq (D.Q : ℝ)).symm.le.trans
      ((pow_le_pow_right₀ (by linarith only [hw.1.Q_two] : 1 ≤ (D.Q : ℝ))
        (by decide : 2 ≤ 20)).trans hw.1.long))

/-- The cofactor width dominates all of the comparison losses. -/
theorem comparison_budget (hb : 0 < b) (A k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      2 ≤ log (rate D.x k) ∧ exp (-log (rate D.x k)) ≤ 1 / rate D.x k ∧
      exp ((log (rate D.x k) + A) ^ A) ≤ MarkedGraph.width D.h D.Q ∧
      (log (rate D.x k) + A) ^ A ≤ log (rate D.x ((k + 1) * A)) := by
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 2, large_x.eventually (rate_comp k A),
    rate_width hb ((k + 1) * A)] with D hr hc hw
  refine ⟨?_, ?_, ?_, hc⟩
  · rw [rate, Real.log_exp]
    exact hr.trans (le_self_pow₀ (by linarith only [hr]) (by omega))
  · rw [Real.exp_neg, Real.exp_log (rate_pos ..), one_div]
  · exact (Real.exp_le_exp.mpr hc).trans ((Real.exp_log (rate_pos ..)).le.trans hw)

end Chowla.Terminal
