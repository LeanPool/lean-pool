/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BrauerGroupNew.Wedderburn
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_WedderburnArtin.{u} :
    ∀ (A : Type u) [Ring A] [IsArtinianRing A] [_simple : IsSimpleRing A],
      ∃ (n : ℕ),
        n ≠ 0 ∧
          ∃ (I : Ideal A) (_ : IsSimpleModule A ↥I),
            Nonempty.{u + 1} (A ≃+* Matrix (Fin n) (Fin n) (Module.End A ↥I)ᵐᵒᵖ) :=
  _root_.WedderburnArtin
