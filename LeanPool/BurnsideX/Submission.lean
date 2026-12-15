/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BurnsideX.Infinitude
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_freeBurnside_infinite :
    ∀ (m n : ℕ),
      2 ≤ m →
        Odd n →
          491 ≤ n →
            Infinite (PresentedGroup (α := Fin m) (Set.range fun (w : FreeGroup (Fin m)) ↦ w
              ^ n)) :=
  _root_.BurnsideX.freeBurnside_infinite
