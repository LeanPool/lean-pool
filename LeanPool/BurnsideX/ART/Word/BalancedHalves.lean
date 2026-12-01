/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Inverse

/-! # Literal balanced halves of a reduced free-group word -/

@[expose] public section

namespace ART

/-- Both halves retain their actual positions and have at most half the
word length rounded up. The empty word is allowed. -/
theorem exists_balanced_free_group_halves {α : Type*} [DecidableEq α]
    (R : FreeGroup α) :
    ∃ U V : FreeGroup α, R.toWord = U.toWord ++ V.toWord ∧ R = U * V ∧
      U.toWord <:+: R.toWord ∧ V.toWord <:+: R.toWord ∧
      2 * U.toWord.length ≤ R.toWord.length + 1 ∧
      2 * V.toWord.length ≤ R.toWord.length + 1 := by
  let k := (R.toWord.length + 1) / 2
  let U := FreeGroup.mk (R.toWord.take k)
  let V := FreeGroup.mk (R.toWord.drop k)
  have hred : FreeGroup.IsReduced (R.toWord.take k ++ R.toWord.drop k) := by
    rw [List.take_append_drop]
    exact FreeGroup.isReduced_toWord
  have hU : U.toWord = R.toWord.take k := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append]
  have hV : V.toWord = R.toWord.drop k := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.right_of_append]
  have hword : R.toWord = U.toWord ++ V.toWord := by
    rw [hU, hV, List.take_append_drop]
  have hmul : R = U * V := by
    have h := congrArg FreeGroup.mk hword
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using h
  refine ⟨U, V, hword, hmul, ?_, ?_, ?_, ?_⟩
  · rw [hword]; exact List.infix_append_left
  · rw [hword]; exact List.infix_append_right
  · rw [hU, List.length_take]
    dsimp only [k]
    omega
  · rw [hV, List.length_drop]
    dsimp only [k]
    omega

end ART
