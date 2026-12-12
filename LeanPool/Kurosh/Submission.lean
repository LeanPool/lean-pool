/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Kurosh.KuroshSolution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_kurosh_decomposition_with_inclusions.{u, v} :
    ∀ {ι : Type v} (G : ι → Type u) [(i : ι) → Group (G i)]
      (H : Subgroup (GraphCoveringTheory.KuroshStatement.FreeProduct G)),
      ∃ (J : Type (max u v)) (X : Type (max u v)) (A : J → Subgroup ↥H),
        (∀ (j : J),
            ∃ (i : ι) (g : GraphCoveringTheory.KuroshStatement.FreeProduct G),
              A j = GraphCoveringTheory.KuroshStatement.intersectionFactorInH G H i g) ∧
          ∃ (freePartMap : ULift (FreeGroup X) →* ↥H) (decomposition :
            GraphCoveringTheory.KuroshStatement.Product G H A X ≃* ↥H),
            decomposition.toMonoidHom =
              GraphCoveringTheory.KuroshStatement.inducedHom G H A X freePartMap :=
  _root_.GraphCoveringTheory.KuroshStatement.kurosh_decomposition_with_inclusions
