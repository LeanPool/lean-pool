/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos36LowerBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_minOverlap_lower_bound :
    ∀ (N : ℕ), 1 ≤ N → (38058 : ℝ) / 100000 ≤ Erdos36.MinOverlapQuotient N :=
  _root_.minOverlap_lower_bound

public theorem problem_erdos_36_lower_liminf :
    (38058 : ℝ) / 100000 ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient :=
  _root_.Erdos36.erdos_36_lower_liminf

public theorem problem_erdos_36_lower_exists :
    ∃ (c : ℝ), 0.38055470 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient :=
  _root_.Erdos36.erdos_36_lower_exists
