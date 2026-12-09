/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ACMax
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_acmax_conjecture :
    ∀ (n : ℕ),
      4 ≤ n →
        ∀ [Nonempty (Fin n)],
          ACMax.algConn (V := Fin 2 ⊕ Fin (n - 2))
                (completeBipartiteGraph (Fin 2) (Fin (n - 2))) =
              2 ∧
            ∀ (G : SimpleGraph (Fin n)),
              (@SimpleGraph.edgeFinset _ G
                      (@SimpleGraph.fintypeEdgeSet _ G _ fun a b ↦
                        Classical.propDecidable (G.Adj a b))).card =
                  2 * (n - 2) →
                ACMax.algConn G ≤ 2 :=
  _root_.ACMax.acmax_conjecture
