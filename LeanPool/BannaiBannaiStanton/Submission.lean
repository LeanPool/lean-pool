/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BannaiBannaiStanton.BoundOnDistanceSet
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_bannai_bannai_stanton_bound :
    ∀ {d s : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
      (hdis : (BannaiBannaiStanton.distanceSet S).Finite),
      s = hdis.toFinset.card → S.encard ≤ ↑((d + s).choose s) :=
  _root_.BannaiBannaiStanton.bannai_bannai_stanton_bound
