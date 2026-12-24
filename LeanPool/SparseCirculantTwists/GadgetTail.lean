/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.GadgetLimit

/-! # Gadget Tail -/

@[expose] public section

noncomputable section
namespace Twist.Gadget

/-- The set of certified ratios beyond a prescribed cutoff. -/
def tail (N : ℕ) : Set ℝ :=
  {x | ∃ b ≥ N, (costs b).Nonempty ∧ x = (g b : ℝ) / Real.logb 2 b}

theorem cofinal (N : ℕ) {x : ℝ} (hx : x ∈ ratios) : ∃ y ∈ tail N, y ≤ x := by
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨r, B, J, hj, _⟩ := attained hb
  have hpow : N ≤ b ^ (N + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_self hj.base).le
  obtain ⟨h₁, h₂⟩ := power_le hb (show 0 < N + 1 by omega)
  refine ⟨_, ⟨_, hpow, h₁, rfl⟩, ?_⟩
  have hh : (1 : ℝ) < b := by exact_mod_cast hj.base
  have hl := Real.logb_pos (show (1 : ℝ) < 2 by norm_num) hh
  have hp : (0 : ℝ) < ↑(N + 1 : ℕ) := by positivity
  rw [Nat.cast_pow, Real.logb_pow, div_le_div_iff₀ (mul_pos hp hl) hl, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hl.le
  rw [mul_comm]
  exact_mod_cast h₂

/-- Repetition makes the infimum invariant under deletion of all small bases.
No compatibility of the minimizers at different bases is needed. -/
theorem tail_inf (N : ℕ) : sInf (tail N) = gamma := by
  have hr : ratios.Nonempty := ⟨_, 101, ⟨_, cost101⟩, rfl⟩
  have sub : tail N ⊆ ratios := by
    rintro _ ⟨b, _, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  have hb : BddBelow ratios := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, h, rfl⟩
    obtain ⟨_, _, _, hj, _⟩ := attained h
    exact div_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hj.base.le))
  have ht : (tail N).Nonempty := by
    obtain ⟨x, hx⟩ := hr
    obtain ⟨y, hy, _⟩ := cofinal N hx
    exact ⟨y, hy⟩
  apply le_antisymm
  · apply le_csInf hr
    intro x hx
    obtain ⟨y, hy, hle⟩ := cofinal N hx
    exact (csInf_le (hb.mono sub) hy).trans hle
  · exact le_csInf ht fun _ h => csInf_le hb (sub h)

end Twist.Gadget
