/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-! # Equal-length periods aligned at the same whole-period prefix -/

@[expose] public section

namespace ART

/-- One full common aligned period identifies equal-length period words.
No primitive-root or rank hypothesis is needed for this literal fact. -/
theorem eq_of_equal_length_periodic_prefixes {α : Type*} (a b u : List α) (K J : ℕ)
    (hua : u <+: (List.replicate K a).flatten)
    (hub : u <+: (List.replicate J b).flatten)
    (hlen : a.length = b.length) (hlong : a.length ≤ u.length) : a = b := by
  have ha : a <+: (List.replicate (K + 1) a).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a (show 1 ≤ K + 1 by omega)
  have hb : b <+: (List.replicate (J + 1) b).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix b (show 1 ≤ J + 1 by omega)
  have hau : a <+: u := List.prefix_of_prefix_length_le ha
    (hua.trans (flatten_replicate_prefix a (Nat.le_succ K))) hlong
  have hbu : b <+: u := List.prefix_of_prefix_length_le hb
    (hub.trans (flatten_replicate_prefix b (Nat.le_succ J))) (by omega)
  exact (List.prefix_of_prefix_length_le hau hbu hlen.le).eq_of_length hlen

end ART
