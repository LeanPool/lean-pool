/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxHoleMatch
public import LeanPool.DegreeFibreSwitches.BoxNoSquare

/-! # An even cycle without odd-distance chords gives a disconnected pair -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- Saturate the pairs in one parity class and add either alternating matching.
A first legal switch would give a four-cycle among the edges of the simple cycle. -/
theorem broken_of_hole {c : Caps n} {a : Fin n} {w : List (Fin n)} {k : Nat}
    (h : Hole c a w) (hl : w.length + 1 ≤ k) : Broken (Fits c) k := by
  obtain ⟨U, red, blue, force⟩ := HoleProof.witnesses h (walk_cycle_nodup h.1 h.2.1)
  obtain ⟨simple, long, odd, fit, _⟩ := h
  refine broken_of_pair U (evens (walk a w a)) (odds (walk a w a))
    red blue (closed_same fit.1 odd) ?_ ?_
  · intro path
    obtain ⟨_, _, _, _, four, ab, bd, de, ea⟩ := force path
    exact walk_no_square simple long four ab bd de ea
  · rw [alt_length, walk_length]
    exact hl

end DegreeBox
end
