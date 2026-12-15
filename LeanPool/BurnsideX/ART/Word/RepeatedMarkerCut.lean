/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # The actual cut spanning five periodic marker copies -/

@[expose] public section

namespace ART

/-- The literal cut from one marker through q further copies at the same
periodic phase. The formula includes both actual outer contexts. -/
theorem repeated_marker_cut {α : Type*} (block marker H L R : List α)
    (hblock : block = marker ++ H) (N k q : ℕ) (hk : k + q + 1 ≤ N) :
    L ++ (List.replicate N block).flatten ++ R =
      (L ++ (List.replicate k block).flatten) ++
        ((List.replicate q block).flatten ++ marker) ++
        (H ++ (List.replicate (N - k - q - 1) block).flatten ++ R) := by
  have hsplit : N = k + q + 1 + (N - k - q - 1) := by omega
  conv_lhs => rw [hsplit]
  simp only [List.replicate_add, List.flatten_append, List.replicate_one,
    List.flatten_singleton, List.append_assoc]
  rw [hblock]
  simp only [List.append_assoc]

end ART
