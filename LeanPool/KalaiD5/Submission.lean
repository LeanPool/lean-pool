/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.KalaiD5
meta import LeanPoolLinters.Challenge

/-! # The dimension-five Kalai bound, equality cases and sharpness -/

open KalaiD5

challenge_pair

/-- The number of nonempty faces is at least 243. -/
public theorem problem_bound :
    ∀ (P : Set E5) (c : E5), PolytopeSet P → FullDim P → CentralAt c P → 243 ≤ faceCount P :=
  KalaiD5.kalai_d5_bound

/-- Exactly 243 nonempty faces characterizes the centered Hanner polytopes. -/
public theorem problem_equality :
    ∀ (P : Set E5) (c : E5), PolytopeSet P → FullDim P → CentralAt c P →
      (faceCount P = 243 ↔ Hanner ((fun x => x - c) '' P)) :=
  KalaiD5.kalai_d5_equality

/-- The equality case in coordinates. -/
public theorem problem_equality_standard :
    ∀ (P : Set E5) (c : E5), PolytopeSet P → FullDim P → CentralAt c P →
      (faceCount P = 243 ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
        StdHanner 5 H ∧ (fun x => x - c) '' P = e '' H) :=
  KalaiD5.kalai_d5_equality_std

/-- A full-dimensional centrally symmetric 5-polytope with exactly 243 nonempty faces exists. -/
public theorem problem_sharp :
    ∃ (P : Set E5) (c : E5), PolytopeSet P ∧ FullDim P ∧ CentralAt c P ∧ faceCount P = 243 :=
  KalaiD5.exists_polytope_faceCount_eq_two_hundred_forty_three
