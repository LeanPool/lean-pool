/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ten_triangle_cover_lower_bound :
    ConwaySoifer.LowerBound :=
  _root_.ConwaySoifer.ten_triangle_cover_lower_bound
