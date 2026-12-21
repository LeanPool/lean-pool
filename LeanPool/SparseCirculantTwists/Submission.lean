/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Twist

public theorem problem_sparse_twist :
    ∀ {n : ℕ} [NeZero n] {T : Finset (ZMod n)}, (circulant T).Connected →
      2 ^ (circulant T).degree 0 < n → ∃ p : ZMod n, p ≠ 0 ∧ Stable T p :=
  Twist.exists_stable_of_degree

public theorem problem_square_root :
    ∀ {n : ℕ} [NeZero n], 2 ≤ n →
      Real.logb 2 n + RootGap.uniformCoeff * Real.sqrt (Real.logb 2 n) - Real.logb 2 3 ≤
        (minNoStableDegree n : ℝ) :=
  Twist.RootGap.min_no_stable_sqrt

public theorem problem_exact_order :
    minNoStableDegree 1019 = 12 ∧ Gadget.g 1019 = 12 :=
  Twist.Cert.exact_order
