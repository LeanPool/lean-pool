/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau
meta import LeanPoolLinters.Challenge
/-! # C19Landau challenge pair -/

challenge_pair

open C19Landau

/-- On one fixed critical occupied medium, the native phase-speed set has
greatest lower bound zero. -/
public theorem problem_critical_native_speed_glb :
    (∀ a ∈ criticalNativeSpeeds, 0 ≤ a) ∧
    (∀ l : ℝ, (∀ a ∈ criticalNativeSpeeds, l ≤ a) → l ≤ 0) :=
  C19Landau.critical_native_speed_glb
