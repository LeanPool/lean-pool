/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveAffineSelector
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveAffineRangeCount

/-!
# Affine mechanical words

The ceiling-difference coding of the tail of an affine-floor selector is
periodic in its phase. This is the first step in the mechanical-word
representation used for Kamae (1973), Example 2, p. 149.
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- The length-`n` mechanical word with slope `a` and phase `t`, encoded by
successive differences of integer ceilings. Kamae (1973), Example 2,
p. 149. -/
noncomputable def mechanicalWord
    (a t : ℝ) (n : ℕ) : Fin n → Bool :=
  fun j =>
    decide
      (Int.ceil (t + ((j.val + 1 : ℕ) : ℝ) * a) -
          Int.ceil (t + (j.val : ℕ) * a) = 1)

/-- Adding one to the phase adds one to both consecutive ceilings, so the
mechanical word is one-periodic. Kamae (1973), Example 2, p. 149. -/
theorem mechanicalWord_add_one
    (a t : ℝ) (n : ℕ) :
    mechanicalWord a (t + 1) n = mechanicalWord a t n := by
  funext j
  simp only [mechanicalWord]
  have hleft :
      t + 1 + ((j.val + 1 : ℕ) : ℝ) * a =
        (t + ((j.val + 1 : ℕ) : ℝ) * a) + 1 := by ring
  have hright :
      t + 1 + (j.val : ℕ) * a =
        (t + (j.val : ℕ) * a) + 1 := by ring
  rw [hleft, hright, Int.ceil_add_one, Int.ceil_add_one]
  simp

/-- On the tail `m ≥ ⌈c⌉`, the length-`n` block of the range indicator of
`k ↦ ⌊b k + c⌋` starting at `m` is the mechanical word with slope `1/b` and
phase `(m - c)/b`. This is the mechanical-word representation of the tail in
Kamae (1973), Example 2, p. 149. -/
theorem affineFloor_indicator_block_eq_mechanicalWord
    (b c : ℝ) (hb : 1 ≤ b) (hc : 0 ≤ c)
    {m : ℕ} (hm : Nat.ceil c ≤ m) (n : ℕ) :
    (fun j : Fin n =>
      rangeIndicator (affineFloorSelector b c) (m + j.val)) =
    mechanicalWord b⁻¹ (((m : ℝ) - c) / b) n := by
  funext j
  have hp : Nat.ceil c ≤ m + j.val := le_trans hm (Nat.le_add_right _ _)
  have key := affineFloor_mem_range_iff_ceil b c hb hc hp
  have hnext :
      ((m : ℝ) - c) / b + ((j.val + 1 : ℕ) : ℝ) * b⁻¹ =
        (((m + j.val : ℕ) : ℝ) - c) / b + b⁻¹ := by
    push_cast
    ring
  have hcur :
      ((m : ℝ) - c) / b + ((j.val : ℕ) : ℝ) * b⁻¹ =
        (((m + j.val : ℕ) : ℝ) - c) / b := by
    push_cast
    ring
  simp only [mechanicalWord]
  rw [hnext, hcur, Bool.eq_iff_iff, decide_eq_true_iff]
  exact key


end Agafonov.Kamae1973
