/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PreparedClockBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The explicit state-count upper bound implied by the prepared ring. -/

@[expose] public section

open C153.FiniteSampleCH C153.FourierTV C153.NoisyTargetPMF C153.PhysicalTimeK

namespace C153.PreparedRing

/-- The printed all-time one-time-error coefficient for a fixed visible noise rate. -/
noncomputable def memoryUpperCoefficient (D : ℝ) : ℝ :=
  43 / (9 * Real.sqrt D) + 2 / D

private theorem all_time_bound_le {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 < D)
    (n : ℕ) (hn : 0 < n) :
    43 / (9 * (q : ℝ) * Real.sqrt (D * n)) + 2 / (D * q) ≤
      memoryUpperCoefficient D / q := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hs : Real.sqrt D ≤ Real.sqrt (D * n) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hD.le hn')
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb : 43 / (9 * (q : ℝ) * Real.sqrt (D * n)) ≤
      43 / (9 * (q : ℝ) * Real.sqrt D) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  calc
    _ ≤ 43 / (9 * (q : ℝ) * Real.sqrt D) + 2 / (D * q) := add_le_add_left hb _
    _ = _ := by
      unfold memoryUpperCoefficient
      rw [add_div, div_div, div_div]
      ring_nf

/-- One physical model with at most the printed `C_D / ε` scale plus an
absolute rounding cost suffices uniformly over all positive integer samples. -/
theorem exists_ring_with_memory_upper (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ q : ℕ, 3 ≤ q ∧ Odd q ∧ (q : ℝ) ≤ memoryUpperCoefficient D / ε + 5 ∧
      ∃ m : Model q 1, ∀ n : ℕ, 0 < n →
        tvDistance (physicalTimeLaw m n) (noisyShiftLaw D hD.le n) ≤ ε := by
  let C := memoryUpperCoefficient D
  have hC : 0 < C := by unfold C memoryUpperCoefficient; positivity
  let b : ℕ := ⌈(C / ε) / 2⌉₊
  let q : ℕ := 2 * b + 3
  have hq3 : 3 ≤ q := by omega
  have hq : 0 < q := by omega
  have hodd : Odd q := ⟨b + 1, by omega⟩
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlo : (C / ε) / 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hhi : (b : ℝ) < (C / ε) / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hq_cast : (q : ℝ) = 2 * (b : ℝ) + 3 := by push_cast [q]; rfl
  have hqUpper : (q : ℝ) ≤ C / ε + 5 := by rw [hq_cast]; linarith
  have hqLower : C / ε ≤ (q : ℝ) := by rw [hq_cast]; linarith
  have hgoal : C / (q : ℝ) ≤ ε := by
    apply (div_le_iff₀ hq').2
    rw [mul_comm]
    exact (div_le_iff₀ hε).1 hqLower
  refine ⟨q, hq3, hodd, hqUpper, model hq D hD.le, ?_⟩
  intro n hn
  exact (prepared_autonomous_ring hq hq3 hodd D hD n hn).trans
    ((all_time_bound_le hq D hD n hn).trans hgoal)

end C153.PreparedRing
