/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Bounds

/-!
# Word: ThreePartBound

One-reserve three-part periodic factor bound building directly on pinned
upstream `ART.Word.Bounds`.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Whole-copy exclusion adds across seams. Once the exclusions have
been combined, a single phase reserve bounds every fractional factor. -/
theorem periodic_factor_length_lt_three_parts_one_reserve {α : Type*} (a X Y Z : List α)
    (p q s k : ℕ)
    (hX : ¬(List.replicate p a).flatten <:+: X)
    (hY : ¬(List.replicate q a).flatten <:+: Y)
    (hZ : ¬(List.replicate s a).flatten <:+: Z)
    (u : List α) (hword : u <:+: X ++ Y ++ Z)
    (hu : u <:+: (List.replicate k a).flatten) :
    u.length < (p + q + s + 1) * a.length := by
  have hXY := not_replicate_infix_append a X Y p q hX hY
  have hXYZ := not_replicate_infix_append a (X ++ Y) Z (p + q) s hXY hZ
  by_contra hlarge
  exact hXYZ ((replicate_infix_of_long_factor a (p + q + s) k u hu
    (le_of_not_gt hlarge)).trans hword)

end BurnsideX.Proof
