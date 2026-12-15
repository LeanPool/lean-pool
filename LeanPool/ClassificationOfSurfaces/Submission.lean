/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ClassificationOfSurfaces.EvalStatement
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_classification_of_surfaces.{u_1} :
    ∀ (S : Type u_1) [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
      [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (H := EuclideanHalfSpace 2) (modelWithCornersEuclideanHalfSpace 2) 0 S],
      Nonempty.{max 1 (u_1 + 1)}
          (S ≃ₜ LeanEval.Topology.ClassificationOfSurfaces.SphereRepresentative) ∨
        ∃ (p : ℕ) (n : ℕ),
          (1 ≤ p ∨ 1 ≤ n) ∧
              Nonempty.{max 1 (u_1 + 1)}
                (S ≃ₜ Quot (LeanEval.Topology.ClassificationOfSurfaces.OrientableRel p n)) ∨
            1 ≤ p ∧
              Nonempty.{max 1 (u_1 + 1)}
                (S ≃ₜ
                  Quot (LeanEval.Topology.ClassificationOfSurfaces.NonOrientableRel p n)) :=
  _root_.LeanEval.Topology.ClassificationOfSurfaces.classification_of_surfaces
