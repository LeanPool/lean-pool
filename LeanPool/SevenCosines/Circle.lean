/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Main

/-! # A specialization to the great-circle equation -/

@[expose] public section

namespace Sept
noncomputable section

private theorem slopes {a b : ℝ} (hb : 0 < b) (h : Special a b) :
    b = phi ∨ b = phi⁻¹ := by
  have hp := phi_gt
  have hφ : phi ≠ 0 := by linarith
  have H : 2 *|a| = b * (2 *|a / b|) := by
    rw [abs_div, abs_of_pos hb]
    have hn := hb.ne'
    field_simp
  have aux (p : ℝ) (hp : 0 < p) (h : ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, p}) :
      b = p ∨ b = p⁻¹ := by
    have H' := Set.ext_iff.mp h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at H'
    have h1 := (H' 1).mpr (Or.inl rfl)
    have h2 := (H' p).mpr (Or.inr rfl)
    have h3 := (H' (2 *|a|)).mp (Or.inl rfl)
    have h4 := (H' (2 *|a / b|)).mp (Or.inr rfl)
    have h5 : (2 *|a / b| = 1 ∧ 2 *|a| = p) ∨ (2 *|a| = 1 ∧ 2 *|a / b| = p) := by grind
    rcases h5 with ⟨hl, hr⟩|⟨hl, hr⟩
    · rw [hl, hr, mul_one] at H; exact Or.inl H.symm
    · rw [hl, hr] at H
      right
      rw [← one_div, eq_div_iff hp.ne']
      exact H.symm
  rcases h with h | h
  · exact aux phi (by linarith) h
  · simpa only [inv_inv, or_comm] using aux phi⁻¹ (inv_pos.mpr (by linarith)) h

/-- Arithmetic specialization to the line from the great circle calculation. -/
theorem circle_criterion {b : ℝ} (hb : 0 < b) :
    Special ((1 - b ^ 2) / 2) b ↔ b = phi ∨ b = phi⁻¹ := by
  refine ⟨slopes hb, ?_⟩
  have hp := phi_gt
  have hp2 : phi ^ 2 = phi + 1 := by
    unfold phi; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  rintro (rfl | rfl)
  · left
    rw [show (1 - phi ^ 2) / 2 = -phi / 2 by linarith,
      show -phi / 2 / phi = -1 / 2 by
        have : phi ≠ 0 := by linarith
        field_simp]
    rw [abs_of_neg (show -phi / 2 < 0 by linarith), abs_of_neg (show (-1 : ℝ) / 2 < 0 by norm_num)]
    rw [show 2 * (-(-phi / 2)) = phi by ring, show (2 : ℝ) * (-(-1 / 2)) = 1 by norm_num,
      Set.pair_comm]
  · right
    have hi : 0 < phi⁻¹ := inv_pos.mpr (by linarith)
    rw [show (1 - (phi⁻¹) ^ 2) / 2 = phi⁻¹ / 2 by rw [phi_inv]; nlinarith,
      show phi⁻¹ / 2 / phi⁻¹ = 1 / 2 by have := hi.ne'; field_simp]
    rw [abs_of_pos (show phi⁻¹ / 2 > 0 by linarith), abs_of_pos (show (1 : ℝ) / 2 > 0 by norm_num),
      show 2 * (phi⁻¹ / 2) = phi⁻¹ by ring, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Set.pair_comm]

theorem great_circle {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    (pairs ((1 - b ^ 2) / 2) b).encard ≤ 26 ∧
     ((pairs ((1 - b ^ 2) / 2) b).encard = 26 ↔ b = phi ∨ b = phi⁻¹) := by
  have h : ((1 - b ^ 2) / 2) * b ≠ 0 := by
    apply mul_ne_zero (div_ne_zero (sub_ne_zero.mpr ?_) (by norm_num)) hb.ne'
    intro hh
    rcases sq_eq_one_iff.mp hh.symm with hh|hh
    · exact hb1 hh
    · linarith
  exact ⟨twenty_six h, (twenty_six_iff h).trans (circle_criterion hb)⟩

end
end Sept
