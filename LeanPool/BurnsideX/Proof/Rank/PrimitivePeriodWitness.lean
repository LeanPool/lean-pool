/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.CyclicWords

/-! # A long primitive power supplies the preceding cyclic-canonical witness -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A primitive period whose fifteenth power occurs literally in an old
canonical word is cyclically canonical there, provided its n-th power is
not among those relators. The ambient reduced word certifies cyclic reduction. -/
theorem primitive_period_cyclicallyCanonical_of_power_infix {m n r : ℕ} (hr : 0 < r)
    (W a : FreeGroup (Fin m)) (hW : W ∈ canonicalWords n r) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i)) (N : ℕ) (hN : 15 ≤ N)
    (hpower : (List.replicate N a.toWord).flatten <:+: W.toWord) :
    IsCyclicallyCanonical n r a := by
  have hfifteen : (List.replicate 15 a.toWord).flatten <:+: W.toWord :=
    (flatten_replicate_prefix a.toWord hN).isInfix.trans hpower
  have htwo : a.toWord ++ a.toWord <+: (List.replicate N a.toWord).flatten := by
    have h := flatten_replicate_prefix a.toWord (by omega : 2 ≤ N)
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using h
  have hcyc := cyclicallyReduced_of_repeated_infix a.toWord W.toWord
    FreeGroup.isReduced_toWord (htwo.isInfix.trans hpower)
  exact (isCyclicallyCanonical_pos_iff n r hr a).mpr
    ⟨hcyc, ⟨W, hW, hfifteen⟩, a, 1, ha, by omega, by rw [pow_one], hnot⟩

end BurnsideX.Proof
