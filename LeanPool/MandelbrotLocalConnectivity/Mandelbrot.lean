/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-! # The Mandelbrot set: definitions and compactness (fully proved, no hypotheses) -/

@[expose] public section

open Set Filter Topology Metric

namespace MLC

/-- The quadratic polynomial `z ↦ z² + c`. -/
def f (c z : ℂ) : ℂ := z ^ 2 + c

/-- The Mandelbrot set: the critical orbit is bounded. -/
def M : Set ℂ := {c | Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0)}

/-- `f c` has an attracting cycle. -/
def HasAttractingCycle (c : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ z, (f c)^[n] z = z ∧ ‖deriv ((f c)^[n]) z‖ < 1

lemma escape {c z : ℂ} {r : ℝ} (hr : 1 ≤ r) (hc : ‖c‖ ≤ ‖z‖) (hz : r + 1 ≤ ‖z‖) (k : ℕ) :
    r ^ k * ‖z‖ ≤ ‖(f c)^[k] z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set w := (f c)^[k] z
    have h1 : ‖z‖ ≤ ‖w‖ := le_trans (by nlinarith [one_le_pow₀ hr (n := k), norm_nonneg z]) ih
    have h2 : ‖w‖ ^ 2 - ‖c‖ ≤ ‖f c w‖ := by
      have := norm_sub_le (w ^ 2 + c) c
      simp only [add_sub_cancel_right, norm_pow] at this
      unfold f; linarith
    have h3 : r * ‖w‖ ≤ ‖w‖ ^ 2 - ‖c‖ := by nlinarith [norm_nonneg w]
    calc r ^ (k + 1) * ‖z‖ = r * (r ^ k * ‖z‖) := by ring
      _ ≤ r * ‖w‖ := by gcongr
      _ ≤ _ := h3.trans h2

lemma not_mem_M_of_escape {c : ℂ} {n : ℕ} (hc : ‖c‖ ≤ ‖(f c)^[n] 0‖) (h2 : 2 < ‖(f c)^[n] 0‖) :
    c ∉ M := by
  intro hM
  have hM' : Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0) := hM
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hM'
  set z := (f c)^[n] 0
  have hr : 1 < ‖z‖ - 1 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hr
  have h := escape hr.le hc (by linarith) k
  have hb := hC ((f c)^[k + n] 0) ⟨k + n, rfl⟩
  rw [Function.iterate_add_apply] at hb
  nlinarith [pow_pos (by linarith : (0 : ℝ) < ‖z‖ - 1) k]

/-- `c ∈ M` iff the critical orbit never leaves the disk of radius 2. -/
theorem mem_M_iff {c : ℂ} : c ∈ M ↔ ∀ n : ℕ, ‖(f c)^[n] 0‖ ≤ 2 := by
  constructor
  · intro hM
    have hc : ‖c‖ ≤ 2 := by
      by_contra h
      push Not at h
      exact not_mem_M_of_escape (n := 1) (by simp [f]) (by simpa [f] using h) hM
    intro n
    by_contra h
    push Not at h
    exact not_mem_M_of_escape (by linarith) h hM
  · intro h
    change Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0)
    refine isBounded_iff_forall_norm_le.2 ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact h n

lemma continuous_orbit (n : ℕ) : Continuous fun c : ℂ => (f c)^[n] 0 := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    unfold f at ih ⊢
    exact (ih.pow 2).add continuous_id

theorem isClosed_M : IsClosed M := by
  have : M = ⋂ n : ℕ, {c | ‖(f c)^[n] 0‖ ≤ 2} := by
    ext c; simp [mem_M_iff]
  rw [this]
  exact isClosed_iInter fun n => isClosed_le (continuous_orbit n).norm continuous_const

theorem M_subset : M ⊆ closedBall 0 2 := fun c hc => by
  simpa [f] using mem_M_iff.1 hc 1

theorem isCompact_M : IsCompact M :=
  (isCompact_closedBall 0 2).of_isClosed_subset isClosed_M M_subset

lemma quarter_mem_M : (1 / 4 : ℂ) ∈ M := by
  rw [mem_M_iff]
  have : ∀ n : ℕ, ‖(f (1 / 4))^[n] 0‖ ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold f at ih ⊢
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [this]
      nlinarith [norm_nonneg ((fun z : ℂ => z ^ 2 + 1 / 4)^[n] 0)]
  exact fun n => (this n).trans (by norm_num)

end MLC
