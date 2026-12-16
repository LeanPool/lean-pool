/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-! First exits and summation of direction errors at increasing radii. -/

public section

namespace FPPLattice

/-- A unit-step curve reaching radius `r` has a first exit between `r` and `r + 1`.
The exit may occur before a previously chosen point on the curve. -/
theorem pow_direct_exists_first_exit {E : Type*} [SeminormedAddCommGroup E]
    (v : ℕ → E) {N : ℕ} {r : ℝ} (hr : 0 < r) (h₀ : v 0 = 0)
    (hstep : ∀ i < N, ‖v (i + 1) - v i‖ ≤ 1) (hN : r ≤ ‖v N‖) :
    ∃ i ≤ N, r ≤ ‖v i‖ ∧ ‖v i‖ ≤ r + 1 := by
  classical
  have hex : ∃ i, r ≤ ‖v i‖ := ⟨N, hN⟩
  let i := Nat.find hex
  have hi : r ≤ ‖v i‖ := Nat.find_spec hex
  have hiN : i ≤ N := Nat.find_min' hex hN
  have hi₀ : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, h₀, norm_zero] at hi
    exact hr.not_ge hi
  have hprev : i - 1 + 1 = i := by omega
  have hlt : ‖v (i - 1)‖ < r := lt_of_not_ge (Nat.find_min hex (by omega))
  have hs := hstep (i - 1) (by omega)
  rw [hprev] at hs
  exact ⟨i, hiN, hi, by linarith only [hlt, hs, norm_le_norm_sub_add (v i) (v (i - 1))]⟩

/-- Track a function of displacement to a prescribed target. Each doubling spends the decrease
of the error bound, and the final displacement is large enough for a direct estimate. -/
theorem pow_direct_norm_sub_le_of_radial_budget
    {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (v : ℕ → E) (D : E → G) (d : G) {N : ℕ} {R H ε : ℝ}
    (hR : 1 ≤ R) (h₀ : v 0 = 0) (hN : H ≤ ‖v N‖)
    (hstep : ∀ i < N, ‖v (i + 1) - v i‖ ≤ 1)
    (budget : ℝ → ℝ) (hbudget : Antitone budget) (hbudget₀ : ∀ r, 0 ≤ budget r)
    (hcompare : ∀ i j, i ≤ N → j ≤ N → R ≤ ‖v i‖ →
      2 * ‖v i‖ ≤ ‖v j‖ → ‖v j‖ ≤ 3 * ‖v i‖ →
      ‖D (v i) - D (v j)‖ ≤ budget ‖v i‖ - budget (2 * ‖v i‖))
    (hlarge : ∀ i ≤ N, H / 2 ≤ ‖v i‖ → ‖D (v i) - d‖ ≤ ε) :
    ∀ i ≤ N, R ≤ ‖v i‖ → ‖D (v i) - d‖ ≤ budget ‖v i‖ + ε := by
  intro i hi hir
  induction hk : ⌈H - ‖v i‖⌉₊ using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases hlarge_i : H / 2 ≤ ‖v i‖
    · exact (hlarge i hi hlarge_i).trans (le_add_of_nonneg_left (hbudget₀ _))
    have hri : 1 ≤ ‖v i‖ := hR.trans hir
    have hr : 2 * ‖v i‖ ≤ ‖v N‖ := by linarith only [lt_of_not_ge hlarge_i, hN]
    obtain ⟨j, hj, hjr, hjr'⟩ :=
      pow_direct_exists_first_exit v (by linarith only [hri]) h₀ hstep hr
    have hjk : ⌈H - ‖v j‖⌉₊ < k := by
      have hkreal : H - ‖v i‖ ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
      have hk₀ : 0 < k := by
        by_contra! hk
        rw [Nat.eq_zero_of_le_zero hk, Nat.cast_zero] at hkreal
        linarith only [hkreal, lt_of_not_ge hlarge_i, hri]
      have hceil : ⌈H - ‖v j‖⌉₊ ≤ k - 1 := Nat.ceil_le.mpr (by
        rw [Nat.cast_sub hk₀, Nat.cast_one]
        linarith only [hkreal, hjr, hri])
      omega
    have hjR : R ≤ ‖v j‖ := by linarith only [hjr, hir, hri]
    have hbound := ih _ hjk j hj hjR rfl
    have hcost := hcompare i j hi hj hir hjr (by linarith only [hjr', hri])
    calc
      ‖D (v i) - d‖ ≤ ‖D (v i) - D (v j)‖ + ‖D (v j) - d‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ budget ‖v i‖ + ε := by linarith only [hcost, hbound, hbudget hjr]

end FPPLattice
