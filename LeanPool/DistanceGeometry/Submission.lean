/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DistanceGeometry.SchoenbergHard
public import LeanPool.DistanceGeometry.Trilateration
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_schoenberg :
    ∀ {n k : ℕ} [NeZero n] {D : Matrix (Fin n) (Fin n) ℝ},
      DistanceGeometry.IsPreDistMatrix D →
        (DistanceGeometry.EmbedsIn D k ↔
          (DistanceGeometry.centeredGram D).PosSemidef ∧
            (DistanceGeometry.centeredGram D).rank ≤ k) :=
  _root_.DistanceGeometry.schoenberg

public theorem problem_trilateration_le_two :
    ∀ {c : Fin 3 → EuclideanSpace ℝ (Fin 3)},
      AffineIndependent ℝ c →
        ∀ (r : Fin 3 → ℝ), (DistanceGeometry.trilaterationSet c r).encard ≤ 2 :=
  _root_.DistanceGeometry.trilateration_le_two
