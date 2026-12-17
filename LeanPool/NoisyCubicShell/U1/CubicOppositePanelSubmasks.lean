/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelCommonKey
public import LeanPool.NoisyCubicShell.U1.CubicQuadrantProfile
public import Mathlib.Data.Nat.Choose.Lucas

/-! # Cubic Opposite Panel Submasks -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace Submodule
noncomputable section

/-- Lucas' binary criterion with the same bitwise mask used by the finite profile. -/
theorem binary_choose_eq_submask (n k : ℕ) :
    (n.choose k : ZMod 2) = if k &&& n = k then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      cases k <;> simp
    have hcast :
      (n.choose k : ZMod 2) =
        ((n % 2).choose (k % 2) : ZMod 2) * ((n / 2).choose (k / 2) : ZMod 2) :=
      by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hquot : (k &&& n) / 2 = k / 2 &&& n / 2 := Nat.and_div_two
    have hrem : (k &&& n) % 2 = k % 2 &&& n % 2 := Nat.and_mod_two_pow (n := 1)
    have heq : k &&& n = k ↔ (k / 2 &&& n / 2 = k / 2) ∧ (k % 2 &&& n % 2 = k % 2) :=
      by
      rw [← hquot, ← hrem]
      omega
    have hsmall :
      ∀ a b : ℕ, a < 2 → b < 2 → (a.choose b : ZMod 2) = if b &&& a = b then 1 else 0 :=
      by
      intro a b ha hb
      interval_cases a <;> interval_cases b <;> decide
    rw [hcast, ih (n / 2) (by omega), hsmall _ _ (by omega) (by omega)]
    simp only [heq]
    by_cases hq : k / 2 &&& n / 2 = k / 2 <;> by_cases hr : k % 2 &&& n % 2 = k % 2 <;>
      simp [hq, hr]

private theorem diagonalSite_label (l : ℕ) :
    siteM (diagonalSite l) = ((primeLabel .x * primeLabel .y)⁻¹) ^ l :=
  by
  rw [siteM_primeLabels]
  simp only [diagonalSite, zpow_zero, mul_one, zpow_neg, zpow_natCast, mul_inv, mul_pow,
    inv_pow]

private theorem ratio_eq_one_add_inverse :
    oppositePanelRatio = 1 + (primeLabel .x * primeLabel .y)⁻¹ :=
  by
  have hxy : primeLabel .x * primeLabel .y ≠ 0 :=
    mul_ne_zero (primeLabel_ne_zero .x) (primeLabel_ne_zero .y)
  have hz : primeLabel .z = primeLabel .x * primeLabel .y + 1 :=
    by
    simp [primeLabel, primePoly, RatFunc.algebraMap_X]
    ring
  rw [oppositePanelRatio, hz, add_div, div_self hxy, one_div]

/-- The native two-panel labels are literal finite sums of positive diagonal submasks. -/
theorem oppositePanelRatio_pow_add_one_eq_truncatedDiagonal (n L : ℕ) (h : n < L) :
    oppositePanelRatio ^ n + 1 = truncatedDiagonalLabel L n := by
  classical
  let w : RF := (primeLabel .x * primeLabel .y)⁻¹
  have hw : (1 + w) ^ n = ∑ k ∈ range (n + 1), (if k &&& n = k then w ^ k else 0) :=
    by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro k _
    have hk := congrArg (algebraMap (ZMod 2) RF) (binary_choose_eq_submask n k)
    push_cast at hk
    simp only [one_pow, mul_one]
    by_cases hm : k &&& n = k
    · simp only [ite_eq_left hm, map_one] at hk ⊢
      rw [hk, mul_one]
    · simp only [ite_eq_right hm, map_zero] at hk ⊢
      rw [hk, mul_zero]
  have hsum :
    (∑ k ∈ range (n + 1), (if k &&& n = k then w ^ k else 0)) =
      1 + ∑ k ∈ truncatedSubmasks L n, siteM (diagonalSite k) :=
    by
    let A := truncatedSubmasks L n
    have hz : 0 ∉ A := by simp [A, truncatedSubmasks]
    have hA : insert 0 A ⊆ range (n + 1) :=
      by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · simp
      · have hm := (mem_filter.mp hk).2.2
        exact mem_range.mpr (lt_of_le_of_lt (hm ▸ Nat.and_le_right) (Nat.lt_succ_self _))
    rw [← sum_subset hA]
    · rw [sum_insert hz]
      congr 1
      · simp
      · apply sum_congr rfl
        intro k hk
        have hm : k &&& n = k := (mem_filter.mp hk).2.2
        rw [ite_eq_left hm, diagonalSite_label]
    · intro k hk hnk
      apply ite_eq_right
      intro hm
      apply hnk
      by_cases h0 : k = 0
      · simp [h0]
      · exact
          mem_insert_of_mem
            (mem_filter.mpr
              ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hk) (by omega)), h0, hm⟩)
  have h11 : (1 : RF) + 1 = 0 :=
    by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact CharP.cast_eq_zero RF 2
  rw [ratio_eq_one_add_inverse, show (primeLabel .x * primeLabel .y)⁻¹ = w from rfl, hw, hsum,
    truncatedDiagonalLabel]
  rw [add_right_comm, h11, zero_add]

end
end U1.N5
