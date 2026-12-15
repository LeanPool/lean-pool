/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Global

/-!
# CyclicCanonical

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Global specialization of the finite-stage cyclic-power theorem. -/
theorem IsCyclicallyCanonical.pow (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (i : ℕ) (a : FreeGroup (Fin m))
    (ha : IsCyclicallyCanonical n i a) (k : ℕ) (hk : 0 < k) :
    IsCyclicallyCanonical n i (a ^ k) :=
  IsCyclicallyCanonical.pow_of_core m n hm hn hbound i
    (rankCoreHypotheses m n hm hn hbound i) a ha k hk

end BurnsideX.Proof
