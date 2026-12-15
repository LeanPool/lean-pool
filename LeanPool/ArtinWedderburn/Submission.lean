/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ArtinWedderburn.ArtinWedderburnTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ArtinWedderburnForPrime.{u} :
    ∀ {R : Type u} [Ring R] [_h_nontriv : Nontrivial R],
      LeanPool.ArtinWedderburn.IsPrimeRing R →
        IsArtinian R R →
          ∃ (n : ℕ) (D : Type u) (_x : DivisionRing D),
            Nonempty.{u + 1} (R ≃+* Matrix (Fin n) (Fin n) D) :=
  _root_.LeanPool.ArtinWedderburn.ArtinWedderburnForPrime
