/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DeligneDrinfeld.Completion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open DeligneDrinfeld

/-- The Deligne–Drinfeld conjecture, in the form of `DeligneDrinfeld.MainStatement`. -/
public theorem problem_main :
    ∃ (e : OddFree ≃ₗ[ℚ] W) (h : Graded e),
      (∀ a b, (e ⁅a, b⁆ : L) = ihara (e a) (e b)) ∧
      Function.LeftInverse (completedInv e h) (completed e h) ∧
      Function.RightInverse (completedInv e h) (completed e h) ∧
      Continuous (completed e h) ∧ Continuous (completedInv e h) ∧
      (∀ (a b : OddCompletion) n,
        (e (∑ i ∈ Finset.range (n + 1), ⁅(a i : OddFree), (b (n - i) : OddFree)⁆) : L) =
          ∑ i ∈ Finset.range (n + 1), ihara (completed e h a i) (completed e h b (n - i))) :=
  _root_.DeligneDrinfeld.main
