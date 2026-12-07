/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Polytopes.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_MainTheoremOfPolytopes :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E],
      (∀ (S : Set E) (hS : S.Finite),
          ∃ (H_ : Set (Halfspace E)) (hH_ : H_.Finite), Hpolytope hH_ = Vpolytope hS) ∧
        ∀ {H_ : Set (Halfspace E)} (hH_ : H_.Finite),
          IsCompact (Hpolytope hH_) →
            ∃ (S : Set E) (hS : S.Finite), Hpolytope hH_ = Vpolytope hS :=
  _root_.MainTheoremOfPolytopes
