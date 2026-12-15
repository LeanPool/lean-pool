/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.UlmsTheorem.Ulm.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ulm_theorem.{u} :
    ∀ (p : ℕ) [_hp : Fact (Nat.Prime p)] {G H : Type u} [AddCommGroup G]
      [AddCommGroup H] [Countable G] [Countable H],
      UlmsTheorem.IsReducedPGroup p G →
        UlmsTheorem.IsReducedPGroup p H →
          (Nonempty.{u + 1} (G ≃+ H) ↔
            ∀ (α : Ordinal.{0}),
              UlmsTheorem.ulmInvariant p (G := G) α = UlmsTheorem.ulmInvariant p (G := H) α) :=
  _root_.UlmsTheorem.ulm_theorem
