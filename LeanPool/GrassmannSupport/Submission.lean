/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.GrassmannSupport.MinimumSupport
meta import LeanPoolLinters.Challenge

/-! # Minimum support of low-degree Boolean functions on Grassmann graphs -/

challenge_pair

open GrassmannMinSupport

open scoped BigOperators

public theorem minimum_support : ∀ (K : Type) [Field K] [Fintype K] (n k d : ℕ),
    2 * k ≤ n → d ≤ k →
    minNonemptySupportSize K n k d = gaussBinom (Fintype.card K) (n - d) (k - d) :=
  GrassmannMinSupport.conjecture_holds

public theorem nonnegative_sum_bound : ∀ {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    [Fintype (SubspaceOfDim K n k)], 2 * k ≤ n → d ≤ k →
    ∀ {f : SubspaceOfDim K n k → ℝ}, HasDegreeLe K n k d f →
      (∀ Y, 0 ≤ f Y) → ∀ X : SubspaceOfDim K n k,
      (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) * f X ≤
        ∑ Y : SubspaceOfDim K n k, f Y :=
  GrassmannMinSupport.nonneg_sum_ge_gaussBinom_mul

public theorem minimizers_intersect : ∀ {K : Type} [Field K] [Fintype K] {n k d : ℕ},
    2 * k ≤ n → d ≤ k → ∀ F : Finset (SubspaceOfDim K n k),
      HasDegreeLe K n k d (charFun K n k F) →
      F.card = gaussBinom (Fintype.card K) (n - d) (k - d) →
      ∀ X ∈ F, ∀ Y ∈ F, d ≤ Module.finrank K ↥(X.val ⊓ Y.val) :=
  GrassmannMinSupport.min_support_d_intersecting
