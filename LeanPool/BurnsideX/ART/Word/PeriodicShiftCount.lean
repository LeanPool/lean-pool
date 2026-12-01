/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Lean.Elab.Tactic.Omega

/-! # Counting proper periodic translates of a trace shorter than two periods -/

@[expose] public section

namespace ART

/-- At most two copies are lost at the ends. Count the actual phase-aligned
positions whose entire trace is strictly inside the repeated word. -/
theorem periodic_interior_shift_count_lower_bound (p len phase N : ℕ)
    (hp : 0 < p) (hphase : phase < p) (hlen : len < 2 * p) :
    N - 2 ≤ ((Finset.range N).filter
      (fun k => 0 < phase + k * p ∧ phase + k * p + len < N * p)).card := by
  by_cases hzero : phase = 0
  · have hinj : Function.Injective (fun k : ℕ => k + 1) :=
      fun _ _ h => Nat.add_right_cancel h
    have hsubset : (Finset.range (N - 2)).image (fun k => k + 1) ⊆
        (Finset.range N).filter
          (fun k => 0 < phase + k * p ∧ phase + k * p + len < N * p) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hjN := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · rw [hzero, Nat.zero_add]
        exact Nat.mul_pos (by omega) hp
      · have hbound : (j + 1 + 2) * p ≤ N * p :=
          Nat.mul_le_mul_right p (by omega)
        have hstep : (j + 1) * p + len < (j + 1) * p + 2 * p :=
          Nat.add_lt_add_left hlen _
        rw [← Nat.add_mul] at hstep
        rw [hzero, Nat.zero_add]
        exact hstep.trans_le hbound
    have hcard := Finset.card_le_card hsubset
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_range] using hcard
  · have hpositive : 0 < phase := Nat.pos_of_ne_zero hzero
    have hsubset : Finset.range (N - 2) ⊆
        (Finset.range N).filter
          (fun k => 0 < phase + k * p ∧ phase + k * p + len < N * p) := by
      intro k hk
      have hkN := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have hthree : phase + len < 3 * p := by
        have h := Nat.add_lt_add hphase hlen
        omega
      calc
        phase + k * p + len = k * p + (phase + len) := by omega
        _ < k * p + 3 * p := Nat.add_lt_add_left hthree _
        _ = (k + 3) * p := (Nat.add_mul k 3 p).symm
        _ ≤ N * p := Nat.mul_le_mul_right p (by omega)
    simpa only [Finset.card_range] using Finset.card_le_card hsubset

end ART
