/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExoticFourSphere.Geometry.SmoothPoincare
public import LeanPool.ExoticFourSphere.Yamabe.ExoticSphere
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exotic_four_sphere_exists :
    ExoticFourSphere.Yamabe.ExoticFourSphereExists :=
  sorry

public theorem problem_smooth_dimension_four_false :
    ¬ExoticFourSphere.Geometry.SmoothPoincare.SmoothConjectureFor 4 :=
  sorry
