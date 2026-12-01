/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # The deferred successor normal form selects an already proved representative

Existence and uniqueness are an explicit Higher premise, as at rank one.
The canonical-word predicate must be realized from the paper's winner
construction independently of this choice rule; no range equation is assumed
as a shortcut to the unique-representative theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Basic obligation: choose the unique canonical representative of each
quotient class after its full existence and uniqueness theorem is proved.
This law asserts neither existence nor an unproved property of the winner
construction, and does not implement the deferred canonicalization function. -/
theorem rankCanonicalForm_succ_spec {m : ℕ} (n s : ℕ) (hs : 2 ≤ s)
    (hex : ∀ x : FreeGroup (Fin m), ∃! y : FreeGroup (Fin m),
      y ∈ canonicalWords n s ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) x)
    (x : FreeGroup (Fin m)) :
    rankCanonicalForm n s x ∈ canonicalWords n s ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i))
        (rankCanonicalForm n s x) =
          QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) x := by
  cases s with
  | zero => omega
  | succ s =>
    rw [rankCanonicalForm, StageRaw.normal_succ_union]
    exact Classical.epsilon_spec ((hex x).exists)

end BurnsideX.Proof
