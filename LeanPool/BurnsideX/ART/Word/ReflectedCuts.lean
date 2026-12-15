/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RotationPowers

/-! # Literal reflected cyclic cuts -/

@[expose] public section

namespace ART

/-- Reflecting a rotated word and then moving the same cut restores the
reflection at the original cut. This also covers the empty word. -/
theorem invRev_rotate_cancel {α : Type*} (W : List (α × Bool)) (k : ℕ) :
    (FreeGroup.invRev (W.rotate k)).rotate k = FreeGroup.invRev W := by
  cases W with
  | nil => simp only [List.rotate_nil, FreeGroup.invRev_empty]
  | cons a W =>
    rw [invRev_rotate, List.rotate_rotate]
    have hpos : 0 < (a :: W).length := by simp only [List.length_cons]; omega
    have hmod := Nat.mod_lt k hpos
    have hdiv := Nat.mod_add_div k (a :: W).length
    have hindex : (a :: W).length - k % (a :: W).length + k =
        (a :: W).length * (k / (a :: W).length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hindex]
    simpa only [FreeGroup.invRev_length] using
      List.rotate_length_mul (FreeGroup.invRev (a :: W)) (k / (a :: W).length + 1)

/-- The two reflected cuts sum to one origin plus whole cycles. Thus
reflection at that origin, followed by the new cut, is exactly reflection
at the old cut, with no loss of the literal word. -/
theorem invRev_rotate_of_reflected_cut_sum {α : Type*} (W : List (α × Bool))
    (origin oldCut newCut cycles : ℕ)
    (hsum : oldCut + newCut = W.length * cycles + origin) :
    (FreeGroup.invRev (W.rotate origin)).rotate newCut = FreeGroup.invRev (W.rotate oldCut) := by
  have hrotate : (W.rotate oldCut).rotate newCut = W.rotate origin := by
    rw [List.rotate_rotate, hsum, ← List.rotate_rotate, List.rotate_length_mul]
  calc
    _ = (FreeGroup.invRev ((W.rotate oldCut).rotate newCut)).rotate newCut :=
      congrArg (fun w => (FreeGroup.invRev w).rotate newCut) hrotate.symm
    _ = _ := invRev_rotate_cancel (W.rotate oldCut) newCut

/-- Four consecutive pieces are identified by their concatenation and
the first three lengths. This retains actual cyclic segments, not just their sizes. -/
theorem four_append_eq_of_lengths {α : Type*} (a b c d a' b' c' d' : List α)
    (hword : a ++ b ++ c ++ d = a' ++ b' ++ c' ++ d')
    (ha : a.length = a'.length) (hb : b.length = b'.length) (hc : c.length = c'.length) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hword' : a ++ (b ++ (c ++ d)) = a' ++ (b' ++ (c' ++ d')) := by
    simpa only [List.append_assoc] using hword
  obtain ⟨h₁, hrest⟩ := List.append_inj hword' ha
  obtain ⟨h₂, hrest'⟩ := List.append_inj hrest hb
  obtain ⟨h₃, h₄⟩ := List.append_inj hrest' hc
  exact ⟨h₁, h₂, h₃, h₄⟩

end ART
