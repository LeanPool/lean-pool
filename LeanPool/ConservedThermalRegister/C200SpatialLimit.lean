/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Common-multiple squeeze identifying the fixed-block coding threshold -/

@[expose] public section

namespace C200.Coding
open Real Filter Set
open scoped Topology

/-- A single bounded nest is not needed: the n- and m-block intervals both contain
the rate at depth n*m. A vanishing within-interval width therefore identifies the
unique global entropy rate at *all* fine block lengths. L,U refer to entropy per site. -/
theorem spatial_squeeze (L H U : ℕ → ℝ)
    (box : ∀ {n k : ℕ}, 0 < n → 0 < k → L n ≤ H (k * n) ∧ H (k * n) ≤ U n)
    (width : Tendsto (fun n => U n - L n) atTop (𝓝 0)) :
    ∃ h : ℝ, (∀ n : ℕ, 0 < n → L n ≤ h ∧ h ≤ U n) ∧
       Tendsto H atTop (𝓝 h) ∧ Tendsto L atTop (𝓝 h) ∧ Tendsto U atTop (𝓝 h) := by
  let S : Set ℝ := L '' Set.Ioi 0
  have cross {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : L n ≤ U m := by
    have a := box hn hm
    have b := box hm hn
    rw [Nat.mul_comm] at a
    exact a.1.trans b.2
  have ne : S.Nonempty := ⟨L 1, 1, by decide, rfl⟩
  have bd : BddAbove S := ⟨U 1, by rintro _ ⟨n, hn, rfl⟩; exact cross hn (by decide)⟩
  let h := sSup S
  have cover (n : ℕ) (hn : 0 < n) : L n ≤ h ∧ h ≤ U n := by
    exact ⟨le_csSup bd ⟨n, hn, rfl⟩, csSup_le ne (by rintro _ ⟨m, hm, rfl⟩; exact cross hm hn)⟩
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have T (x : ℕ → ℝ) (bounds : ∀ n, 0 < n → L n ≤ x n ∧ x n ≤ U n) :
      Tendsto x atTop (𝓝 h) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [width.eventually_lt_const hε, pos] with n thin hn
    have a := bounds n hn
    have b := cover n hn
    change U n - L n < ε at thin
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨h, cover, T H (fun n hn => ?_), T L (fun n hn => ?_), T U (fun n hn => ?_)⟩
  · simpa using box hn (show 0 < (1 : ℕ) by decide)
  · exact ⟨le_rfl, (cover n hn).1.trans (cover n hn).2⟩
  · exact ⟨(cover n hn).1.trans (cover n hn).2, le_rfl⟩

/-- Choosing *one* sufficiently long finite base block for joint and side rows still
leaves room below any strictly positive excess over the true conditional entropy
rate. The strictness is essential; this makes no boundary-rate assertion. -/
theorem finite_block_slack {J D : ℕ → ℝ} {hj hd B : ℝ}
    (j : Tendsto J atTop (𝓝 hj)) (d : Tendsto D atTop (𝓝 hd))
    (gap : hj - hd < B) :
    ∀ᶠ n : ℕ in atTop, ∃ A S : ℝ, J n < A ∧ S < D n ∧ A - S < B := by
  filter_upwards [(j.sub d).eventually_lt_const gap] with n h
  change J n - D n < B at h
  let e := (B - (J n - D n)) / 3
  refine ⟨J n + e, D n - e, ?_, ?_, ?_⟩ <;> dsimp [e] <;> linarith

end C200.Coding
