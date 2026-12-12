/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PCFTheory.ClubGuessing
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_isClubGuessing_of_cof_uncountable.{u_1} :
    ∀ {Ϟ : Ordinal.{u_1}} {κ : Cardinal.{u_1}},
      Cardinal.aleph0 < κ →
        Order.succ κ < Ϟ.cof →
          ∀ {S : Set Ordinal},
            Ordinal.IsStationary S Ϟ →
              (∀ α ∈ S, α.cof = κ) →
                ∃ (f : (α : (↑S : Type (u_1 + 1))) → (↑α : Ordinal).Club),
                  Ordinal.IsClubGuessing f Ϟ :=
  _root_.Ordinal.exists_isClubGuessing_of_cof_uncountable
