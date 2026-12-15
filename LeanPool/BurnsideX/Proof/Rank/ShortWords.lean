/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core
public import Mathlib.Tactic.Linarith

/-! # Short words and the canonical letters at every already constructed rank -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem not_hasLargeRankPower_of_word_length_le {m : ℕ}
    (n s : ℕ) (q : ℚ) (A : FreeGroup (Fin m))
    (hsize : (A.toWord.length : ℚ) ≤ q) : ¬HasLargeRankPower n s q A := by
  intro hlarge
  obtain ⟨a, ha, _, _, _, u, _, hu, hlong⟩ :=
    (hasLargeRankPower_iff n s q A).mp hlarge
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hsize
  have halen : (1 : ℚ) ≤ a.toWord.length := by
    exact_mod_cast List.length_pos_iff.mpr
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have huq : (u.length : ℚ) ≤ q := (Nat.cast_le.mpr hu.length_le).trans hsize
  have hmul : q ≤ q * (a.toWord.length : ℚ) := by
    calc
      q = q * 1 := (mul_one q).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left halen hq
  exact (not_lt_of_ge (huq.trans hmul)) hlong

/-- The immediate-canonicality field, iterated only through the supplied
finite prefix, fixes every word below its uniform length threshold. -/
theorem canonicalWords_of_short_word_upto {m : ℕ} (n r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (hsize : (A.toWord.length : ℚ) ≤ (n : ℚ) / 2 - 77) :
    A ∈ canonicalWords n r := by
  induction r with
  | zero => rw [canonicalWords_zero]; trivial
  | succ r ih =>
    have hAold := ih (fun i hi => hprev i (hi.trans (Nat.le_succ r)))
    apply (hprev (r + 1) le_rfl).immediate (by omega) A
      (by simpa only [Nat.add_sub_cancel] using hAold)
    exact not_hasLargeRankPower_of_word_length_le n (r + 1) _ A
      (hsize.trans (old_immediate_bound_le_rankImmediateThreshold n))

end BurnsideX.Proof
