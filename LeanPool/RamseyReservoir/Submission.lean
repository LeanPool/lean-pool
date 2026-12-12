/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RamseyReservoir.Bireservoir
public import LeanPool.RamseyReservoir.Book
public import LeanPool.RamseyReservoir.HomogeneousBlocks
public import LeanPool.RamseyReservoir.Reservoir
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_pivot.{u_1} :
    ∀ {V : Type u_1} {G : SimpleGraph V} {S : G.Bireservoir} [DecidableEq V]
      [DecidableRel G.Adj] {R : ℕ → ℕ → ℕ} {r s : ℕ},
      SimpleGraph.IsPascal R →
        S.IsWinning R r s →
          S.red.card < r →
            S.blue.card < s →
              ∃ (v : V) (hv : v ∈ S.pool),
                (S.redPivot hv).IsWinning R r s ∨ (S.bluePivot hv).IsWinning R r s :=
  _root_.SimpleGraph.Bireservoir.IsWinning.exists_pivot

public theorem problem_ramseyNumber_three_three :
    SimpleGraph.ramseyNumber ![3, 3] = 6 :=
  _root_.SimpleGraph.ramseyNumber_three_three

public theorem problem_exists_isNClique_of_card_nonadj_le.{u_1} :
    ∀ {V : Type u_1} {G : SimpleGraph V} (R : G.Reservoir) [DecidableRel G.Adj]
      {d : ℕ},
      (∀ v ∈ R.pool, {w ∈ R.pool | ¬G.Adj v w}.card ≤ d) →
        ∀ (j : ℕ),
          j * d < R.pool.card → ∃ (s : Finset V), G.IsNClique (R.spine.card + (j + 1)) s :=
  _root_.SimpleGraph.Reservoir.exists_isNClique_of_card_nonadj_le

public theorem problem_not_cliqueFree_or.{u_1} :
    ∀ {V : Type u_1} {G : SimpleGraph V} {m n r s : ℕ},
      G.ContainsBook m n →
        SimpleGraph.RamseyBound n (r - m) s → ¬G.CliqueFree r ∨ ¬Gᶜ.CliqueFree s :=
  _root_.SimpleGraph.ContainsBook.not_cliqueFree_or

public theorem problem_isNClique_anchor.{u_1, u_2} :
    ∀ {V : Type u_1} {ι : Type u_2} {G : SimpleGraph V} (F : G.HomogeneousBlocks ι)
      [DecidableEq V] [DecidableEq ι] {m n : ℕ} {I : Finset ι},
      F.quotient.IsNClique m I →
        ∀ {i₀ : ι},
          i₀ ∈ I →
            ∀ {t : Finset V},
              G.IsNClique n t →
                t ⊆ F.block i₀ →
                  G.IsNClique (n + m - 1) (t ∪ Finset.map F.repEmbedding (I.erase i₀)) :=
  _root_.SimpleGraph.HomogeneousBlocks.isNClique_anchor
