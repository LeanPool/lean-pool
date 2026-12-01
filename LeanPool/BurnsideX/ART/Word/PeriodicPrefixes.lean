/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-! # Comparing finite prefixes of one periodic word -/

@[expose] public section

namespace ART

/-- A prefix of a repeated word also fits into any other repetition whose
length is large enough. Both are compared inside one common longer repetition. -/
theorem prefix_replicate_of_prefix_length_le {α : Type*} (a u : List α) (K N : ℕ)
    (hu : u <+: (List.replicate K a).flatten) (hlen : u.length ≤ N * a.length) :
    u <+: (List.replicate N a).flatten := by
  apply List.prefix_of_prefix_length_le
    (hu.trans (flatten_replicate_prefix a (by omega : K ≤ K + N)))
    (flatten_replicate_prefix a (by omega : N ≤ K + N))
  simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] using hlen

end ART
