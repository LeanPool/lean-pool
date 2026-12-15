/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Monsky.MainStatement
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_monsky_theorem :
    ∀ (n : ℕ),
      (∃ (S : Finset (Fin 3 → EuclideanSpace ℝ (Fin 2))),
          LeanPool.Monsky.closedHull LeanPool.Monsky.unitSquare =
              ⋃ Δ ∈ S, LeanPool.Monsky.closedHull Δ ∧
            (↑S : Set (Fin 3 → EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
                LeanPool.Monsky.openHull ∧
              (∀ Δ₁ ∈ S,
                  ∀ Δ₂ ∈ S,
                    Eq (α := ENNReal)
                      ((MeasureTheory.MeasureSpace.volume :
                            Set (EuclideanSpace ℝ (Fin 2)) → ENNReal)
                          (LeanPool.Monsky.openHull Δ₁) :
                        ENNReal)
                      ((MeasureTheory.MeasureSpace.volume :
                            Set (EuclideanSpace ℝ (Fin 2)) → ENNReal)
                          (LeanPool.Monsky.openHull Δ₂) :
                        ENNReal)) ∧
                S.card = n) ↔
        n ≠ 0 ∧ Even n :=
  _root_.LeanPool.Monsky.monsky_theorem
