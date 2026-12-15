/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KasamiCyclicAdditive.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_carlet_kasami_cyclic_additive_literature.{u_1} :
    ∀ {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
      [CharP K 2] {n k : ℕ},
      k.Coprime n →
        Fintype.card K = 2 ^ n →
          ∀ {v₁ v₂ : K},
            v₁ ≠ 0 →
              v₂ ≠ 0 →
                v₁ ≠ v₂ →
                  KasamiCyclicAdditive.coefficientTripleCount k v₁ v₂ = 2 ^ (2 * n - 3) :=
  _root_.KasamiCyclicAdditive.carlet_kasami_cyclic_additive_literature
