/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GraphExtremal.Extremal.WeightShifting
public import LeanPool.GraphExtremal.Extremal.Zykov
public import LeanPool.GraphExtremal.Paley
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_isClique_support_le.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {f : (V → ℝ) → ℝ},
      (∀ ⦃u v : V⦄,
          u ≠ v →
            ¬G.Adj u v →
              ∀ (p : V → ℝ),
                ConvexOn ℝ (β := ℝ) Set.univ fun (t : ℝ) ↦
                  f
                    (p +
                      t •
                        HSub.hSub (α := V → ℝ) (Pi.single (M := fun (_a : V) ↦ ℝ) u 1)
                          (Pi.single (M := fun (_a : V) ↦ ℝ) v 1))) →
        ∀ {p : V → ℝ},
          0 ≤ p →
            ∃ (q : V → ℝ),
              0 ≤ q ∧
                Eq (α := ℝ) (∑ i : V, q i) (∑ i : V, p i) ∧
                  Function.support q ⊆ Function.support p ∧
                    G.IsClique (Function.support q) ∧ f p ≤ f q :=
  _root_.SimpleGraph.exists_isClique_support_le

public theorem problem_cliqueWeight_le_choose_mul.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {r s : ℕ},
      G.CliqueFree (r + 1) →
        ∀ {p : V → ℝ},
          0 ≤ p →
            G.cliqueWeight s p ≤
              (↑(r.choose s) : ℝ) * HDiv.hDiv (α := ℝ) (∑ i : V, p i) (↑r : ℝ) ^ s :=
  _root_.SimpleGraph.cliqueWeight_le_choose_mul

public theorem problem_paleyGraph_isSRGWith.{u_1} :
    ∀ {F : Type u_1} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 →
        IsSquare (-1 : F) →
          (SimpleGraph.paleyGraph F).IsSRGWith (Fintype.card F) ((Fintype.card F - 1) / 2)
            ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) :=
  _root_.SimpleGraph.paleyGraph_isSRGWith
