/-
Copyright (c) 2027 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HyperbolicTrigonometry.Congruence
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.HyperbolicTrigonometry UpperHalfPlane Real
open scoped Congruent

public theorem problem_cosh_dist_eq :
    ∀ z w u : ℍ, cosh (dist w u) = cosh (dist z w) * cosh (dist z u) -
      sinh (dist z w) * sinh (dist z u) * cos (interiorAngle z w u) :=
  cosh_dist_eq

public theorem problem_sinh_mul_sin_eq :
    ∀ {z w : ℍ}, z ≠ w → ∀ u : ℍ, sinh (dist z u) * sin (interiorAngle z w u) =
      sinh (dist w u) * sin (interiorAngle w u z) :=
  sinh_mul_sin_eq

public theorem problem_cos_add_cos_mul_cos :
    ∀ {z w u : ℍ}, z ≠ w → w ≠ u → u ≠ z →
      cos (interiorAngle u z w) + cos (interiorAngle z w u) * cos (interiorAngle w u z) =
        sin (interiorAngle z w u) * sin (interiorAngle w u z) * cosh (dist z w) :=
  cos_add_cos_mul_cos

public theorem problem_congruent_of_interiorAngle_eq :
    ∀ {z w u z' w' u' : ℍ}, z ≠ w → w ≠ u → u ≠ z → z' ≠ w' → w' ≠ u' → u' ≠ z' →
      0 < interiorAngle z w u → 0 < interiorAngle w u z → 0 < interiorAngle u z w →
      interiorAngle z w u = interiorAngle z' w' u' → interiorAngle w u z = interiorAngle w' u' z' →
      interiorAngle u z w = interiorAngle u' z' w' → ![z, w, u] ≅ ![z', w', u'] :=
  congruent_of_interiorAngle_eq

public theorem problem_exists_dist_eq_iff :
    ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      ((∃ z w u : ℍ, dist w u = a ∧ dist u z = b ∧ dist z w = c) ↔
        a ≤ b + c ∧ b ≤ c + a ∧ c ≤ a + b) :=
  exists_dist_eq_iff
