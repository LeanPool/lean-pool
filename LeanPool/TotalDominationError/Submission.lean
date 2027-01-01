/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError
meta import LeanPoolLinters.Challenge

/-! # The largest error in Written on the Wall II, Problem 281 -/

challenge_pair

open TotalDominationError.WOW281

public theorem parametersExist :
    ∀ {V : Type} (L : List V) (A : V → V → Prop) (_G : graph L A)
    (_hn : 3 ≤ L.length),
      ∃ g m e f, parameters L A g m e f ∧
        ∀ g' m' e' f', parameters L A g' m' e' f' →
          g = g' ∧ m = m' ∧ e = e' ∧ f = f' :=
  TotalDominationError.WOW281.wellDefined

public theorem sharpError :
    ∀ (n : Nat) (_hn : 3 ≤ n),
      errorAt n (target n) ∧ ∀ d : Int, errorAt n d → d ≤ target n :=
  TotalDominationError.WOW281.maximumError

public theorem counterexampleOrders :
    ∀ (n : Nat) (_hn : 3 ≤ n),
      (∃ d : Int, errorAt n d ∧ 0 < d) ↔ 13 ≤ n :=
  TotalDominationError.WOW281.violationOrders
