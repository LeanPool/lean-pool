/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Examples.Sharp
public import LeanPool.KalaiD5.Targets

/-!
# Kalai's face-count conjecture in dimension five

Source: url:https://github.com/smoralesduarte/kalai-d5-long/tree/7b4f7cc9fb100822fd756844fc40ceb785919e76
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu, S. Morales, Yuan Yao, Hailun Zheng
Status: verified
Main declarations: `KalaiD5.kalai_d5_bound`, `KalaiD5.kalai_d5_equality`,
  `KalaiD5.kalai_d5_equality_std`, `KalaiD5.exists_polytope_faceCount_eq_two_hundred_forty_three`
Tags: convex-polytopes, face-lattices, discrete-geometry
MSC: 52B05, 52B11, 52B12
-/
