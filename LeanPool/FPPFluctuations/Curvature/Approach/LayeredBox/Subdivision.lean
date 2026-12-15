/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Cuts
import Mathlib.Algebra.Order.Floor.Semiring

/-! Whole-layer end reservations and middle parts on the scales of a:box. -/

public section

namespace FPPCurvature

/-- Two end pieces use `q / 16` layers each. The middle is split into at least six
parts, each having length between `l / (8 * K)` and `l`. -/
theorem layeredBox_subdivision_bounds {L l q K : ℕ} (hL : 1 ≤ L) (hK : 6 ≤ K)
    (hl : (64 + 4 * K) * L ≤ l)
    (hlo : l ≤ 2 * (q * L)) (hhi : q * L ≤ 3 * l) :
    let e := q / 16
    let m := q - 2 * e
    K ≤ m ∧ 2 * e + m = q ∧
    (l : ℝ) / 64 ≤ (e * L : ℕ) ∧ e * L ≤ l / 2 ∧
    ∀ a < K,
      let s := ((a + 1) * m / K - a * m / K) * L
      (l : ℝ) / (8 * K) ≤ (s : ℝ) ∧ s ≤ l := by
  dsimp only
  let e := q / 16
  let m := q - 2 * e
  have heq : e * 16 ≤ q := Nat.div_mul_le_self q 16
  have hqe : q < e * 16 + 16 := Nat.lt_div_mul_add (by decide)
  have hq : 64 + 4 * K ≤ 2 * q := by
    apply Nat.le_of_mul_le_mul_right (c := L)
    · simpa only [Nat.mul_assoc] using hl.trans hlo
    · omega
  have he : 1 ≤ e := by omega
  have hmq : 2 * e + m = q := by omega
  have hm : K ≤ m := by omega
  have hlend : l ≤ 64 * (e * L) := by
    have hh : 2 * q ≤ 64 * e := by omega
    exact hlo.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right L hh)
  have huend : e * L ≤ l / 2 := by
    have hh : 16 * (e * L) ≤ q * L := by
      simpa only [← Nat.mul_assoc, Nat.mul_comm 16 e] using Nat.mul_le_mul_right L heq
    omega
  have hmidlow : l ≤ 4 * (m * L) := by
    have hh : 2 * q ≤ 4 * m := by omega
    exact hlo.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right L hh)
  have hmidup : m * L ≤ 3 * l := (Nat.mul_le_mul_right L (by omega : m ≤ q)).trans hhi
  refine ⟨hm, hmq, ?_, huend, ?_⟩
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64)]
    exact_mod_cast (by simpa only [Nat.mul_comm] using hlend : l ≤ (e * L) * 64)
  · intro a ha
    let s := ((a + 1) * m / K - a * m / K) * L
    obtain ⟨h₁, h₂, hs⟩ := (cutPartition_spec L 0 m K (by omega) hm).2.2 a ha
    rw [hs, Int.cast_natCast] at h₁ h₂
    change (l : ℝ) / (8 * K) ≤ (s : ℝ) ∧ s ≤ l
    have hK0 : (0 : ℝ) < K := by positivity
    have hh₁ : (l : ℝ) ≤ 4 * ((m * L : ℕ) : ℝ) := by exact_mod_cast hmidlow
    have hh₂ : ((m * L : ℕ) : ℝ) ≤ 3 * l := by exact_mod_cast hmidup
    have hK' : (6 : ℝ) ≤ K := by exact_mod_cast hK
    refine ⟨?_, ?_⟩
    · apply le_trans _ h₁
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hh₁ hK0.le]
    · have h := h₂.trans (show 2 * ((m * L : ℕ) : ℝ) / K ≤ l by
        apply (div_le_iff₀ hK0).mpr
        have := mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg (α := ℝ) l)
        linarith only [hh₂, this])
      exact_mod_cast h

end FPPCurvature
