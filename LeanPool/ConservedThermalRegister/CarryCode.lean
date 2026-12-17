/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CarryBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A finite description of arbitrary integer carry distributions without cutoff
The reference is a fixed summable heavy-tailed code. Its expected log cost is controlled
by the first absolute moment, uniformly over the finite set of actually represented carries. -/

@[expose] public section

namespace C200.Entropy.Pulse

/-- The code reference mass for one signed integer. Two possible signs are budgeted, even at
zero. -/
noncomputable def frame (a : ℤ) : ℝ :=
  1 / (2 * ((a.natAbs : ℝ) + 1) * ((a.natAbs : ℝ) + 2))

theorem frame_pos (a : ℤ) : 0 < frame a := by unfold frame; positivity

private noncomputable def pf (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)

private theorem frame_pair (a : ℤ) : 2 * frame a = pf a.natAbs := by
  unfold frame pf; field_simp; ring

private theorem telesc (n : ℕ) : ∑ i ∈ Finset.range n, pf i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pf]
    push_cast; ring

/-- Exact Kraft bound on every finite signed alphabet; applies without finding a global cutoff. -/
theorem frame_budget (s : Finset ℤ) : ∑ a ∈ s, frame a ≤ 1 := by
  classical
  let B := ∑ a ∈ s, a.natAbs
  let T := Finset.univ (α := Bool) ×ˢ Finset.range (B + 1)
  let ix : ℤ → Bool × ℕ := fun a => (decide (a < 0), a.natAbs)
  let f : Bool × ℕ → ℝ := fun j => pf j.2 / 2
  have hf (a : ℤ) : f (ix a) = frame a := by dsimp [f, ix]; linarith [frame_pair a]
  have hi : Function.Injective ix := by
    intro a b hab
    have s := congrArg Prod.fst hab
    have t := congrArg Prod.snd hab
    change decide (a < 0) = decide (b < 0) at s
    change a.natAbs = b.natAbs at t
    cases a <;> cases b <;> simp_all <;> omega
  have hT : s.image ix ⊆ T := by
    intro j hj; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    have le := Finset.single_le_sum (f := fun a : ℤ => a.natAbs) (fun a _ => Nat.zero_le _) ha
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by dsimp [B, ix]; omega)⟩
  have hpos (j : Bool×ℕ) : 0 ≤ f j := by
    dsimp [f]; have h := frame_pair (j.2 : ℤ)
    simp only [Int.natAbs_natCast] at h
    linarith [frame_pos (j.2 : ℤ)]
  calc
    _ = ∑ j ∈ s.image ix, f j := by rw [Finset.sum_image hi.injOn]; simp only [hf]
    _ ≤ ∑ j ∈ T, f j := Finset.sum_le_sum_of_subset_of_nonneg hT (fun j _ _ => hpos j)
    _ ≤ 1 := by
      change (∑ j ∈ Finset.univ (α := Bool) ×ˢ Finset.range (B + 1), pf j.2 / 2) ≤ 1
      rw [Finset.sum_product]
      change (∑ _ : Bool, ∑ j ∈ Finset.range (B + 1), pf j / 2) ≤ 1
      rw [Fintype.sum_bool]; simp only [div_eq_mul_inv, ←Finset.sum_mul, telesc]
      have hn : 0 ≤ 1 / (((B + 1 : ℕ) : ℝ) + 1) := by positivity
      simp only [one_div, one_mul] at hn ⊢; linarith

/-- Pointwise code-length upper bound with a user-chosen block scale. Taking b proportional
to the block length makes the expectation O(log block length) whenever E|carry| = O(length). -/
theorem frame_length (a : ℤ) {b : ℝ} (hb : 0 < b) :
    -Real.log (frame a) ≤ Real.log 2 + 2 * Real.log b + 2 * (|(a : ℝ)| + 2) / b := by
  have e : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    rw [←Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h (k : ℝ) (hk : 0 < k) : Real.log k ≤ Real.log b + k / b := by
    have l := Real.log_le_sub_one_of_pos (div_pos hk hb)
    rw [Real.log_div hk.ne' hb.ne'] at l; linarith
  have e1 : 0 < |(a : ℝ)| + 1 := by positivity
  have e2 : 0 < |(a : ℝ)| + 2 := by positivity
  unfold frame
  rw [e, one_div, Real.log_inv, neg_neg, Real.log_mul (by positivity) e2.ne',
    Real.log_mul (by norm_num) e1.ne']
  have b1 : (|(a : ℝ)| + 1) / b ≤ (|(a : ℝ)| + 2) / b := by gcongr; linarith
  rw [mul_div_assoc]; linarith [h _ e1, h _ e2]
end C200.Entropy.Pulse
