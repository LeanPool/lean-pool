/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Fin.Basic

/-! Block indices and spacing for the sampled list of radii (pl:5132–5133). -/

public section

namespace FPPCurvature

/-- The `j`-th entry of the selected list, as an index into the decreasing radii: entry `s j` among
the first `B` of the `j`-th block of `2B` indices (pl:5133). -/
@[expose] def blockPick (B : ℕ) {J : ℕ} (s : Fin J → Fin B) (j : Fin J) : ℕ :=
  2 * B * (j : ℕ) + (s j : ℕ)

theorem blockPick_lt (B : ℕ) {J : ℕ} (s : Fin J → Fin B) (j : Fin J) :
    blockPick B s j < 2 * B * J := by
  have h := Nat.mul_le_mul_left (2 * B) j.isLt
  rw [Nat.mul_succ] at h
  have hs := (s j).isLt
  unfold blockPick
  omega

/-- Spacing: consecutive picks are more than `B` indices apart (radius ratio at least `2^B`). -/
theorem add_lt_blockPick (B : ℕ) {J : ℕ} (s : Fin J → Fin B) {i j : Fin J} (hij : i < j) :
    blockPick B s i + B < blockPick B s j := by
  have h := Nat.mul_le_mul_left (2 * B) (show (i : ℕ) + 1 ≤ j from hij)
  rw [Nat.mul_succ] at h
  have hs := (s i).isLt
  unfold blockPick
  omega

end FPPCurvature
