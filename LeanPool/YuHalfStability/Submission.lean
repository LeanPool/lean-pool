/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.YuHalfStability.YuHalf.Headline
meta import LeanPoolLinters.Challenge

/-! # The symmetric one-half stability conjecture on the Boolean cube -/

challenge_pair

open YuHalf.Spec

public theorem problem_yuHalfFullBounded :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 → 0 ≤ deficit ρ f :=
  YuHalf.yuHalfFullBounded

public theorem problem_yuHalfFullBoundedEq :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f) :=
  YuHalf.yuHalfFullBoundedEq
