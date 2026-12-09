/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ProbabilisticMethod.DependentRandomChoice
public import LeanPool.ProbabilisticMethod.LocalLemma
public import LeanPool.ProbabilisticMethod.RandomGraph
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_prod_one_sub_le_weightProb_forall_not.{u_2, u_3} :
    ∀ {ι : Type u_2} {β : Type u_3} {E : ι → β → Prop}
      [(i : ι) → DecidablePred (E i)] {Ω : Finset β} {w : β → ℝ},
      (∀ a ∈ Ω, 0 ≤ w a) →
        ∑ a ∈ Ω, w a = 1 →
          ∀ {I : Finset ι} {Γ : ι → Finset ι},
            Ω.LopsidedWeights w I E Γ →
              ∀ {x : ι → ℝ},
                (∀ (i : ι), 0 ≤ x i) →
                  (∀ (i : ι), x i ≤ 1) →
                    (∀ i ∈ I, Ω.weightProb w (E i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) →
                      ∏ i ∈ I, (1 - x i) ≤ Ω.weightProb w (Finset.Avoids E I) :=
  _root_.Finset.prod_one_sub_le_weightProb_forall_not

public theorem problem_exists_forall_not_of_symmetric_lll.{u_1, u_2} :
    ∀ {α : Type u_1} {ι : Type u_2} [DecidableEq α] {U : Finset α} {p : ℝ}
      {E : ι → Finset α → Prop} [(i : ι) → DecidablePred (E i)]
      [DecidableEq ι],
      0 ≤ p →
        p ≤ 1 →
          ∀ {I : Finset ι} {T : ι → Finset α},
            (∀ i ∈ I, T i ⊆ U) →
              (∀ i ∈ I, Finset.DependsOnCoords (E i) (T i)) →
                ∀ {q : ℝ} {d : ℕ},
                  (∀ i ∈ I, U.bernoulliProb p (E i) ≤ q) →
                    (∀ i ∈ I, {j ∈ I | j ≠ i ∧ ¬Disjoint (T i) (T j)}.card ≤ d) →
                      Real.exp 1 * q * ((↑d : ℝ) + 1) ≤ 1 →
                        ∃ A ∈ U.powerset, ∀ i ∈ I, ¬E i A :=
  _root_.Finset.exists_forall_not_of_symmetric_lll

public theorem problem_exists_dependentRandomChoice.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Nonempty V] {t r m a : ℕ},
      1 ≤ r →
        a * Fintype.card V ^ t + (Fintype.card V).choose r * m ^ t ≤
            ∑ v : V, G.degree v ^ t →
          ∃ (W : Finset V),
            a ≤ W.card ∧
              ∀ S ⊆ W,
                S.card = r → m ≤ Finset.card.{u_1} (α := V) {u : V | ∀ v ∈ S, G.Adj v u} :=
  _root_.SimpleGraph.exists_dependentRandomChoice

public theorem problem_exists_dependentRandomChoice_of_card_edgeFinset.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Nonempty V] {t r m a : ℕ},
      1 ≤ r →
        (↑a : ℝ) +
              (↑((Fintype.card V).choose r) : ℝ) *
                HDiv.hDiv (α := ℝ) (↑m : ℝ) (↑(Fintype.card V) : ℝ) ^ t ≤
            (↑(Fintype.card V) : ℝ) *
              (2 * (↑G.edgeFinset.card : ℝ) / (↑(Fintype.card V) : ℝ) /
                  (↑(Fintype.card V) : ℝ)) ^
                t →
          ∃ (W : Finset V),
            a ≤ W.card ∧
              ∀ S ⊆ W,
                S.card = r → m ≤ Finset.card.{u_1} (α := V) {u : V | ∀ v ∈ S, G.Adj v u} :=
  _root_.SimpleGraph.exists_dependentRandomChoice_of_card_edgeFinset

public theorem problem_exists_large_cliqueFree_of_deletion.{u_1} :
    ∀ {V : Type u_1} [Fintype V] {p : ℝ},
      0 ≤ p →
        p ≤ 1 →
          ∀ {k l : ℕ},
            1 ≤ k →
              1 ≤ l →
                ∃ (G : SimpleGraph V) (t : Finset V),
                  (↑(Fintype.card V) : ℝ) -
                        ((↑((Fintype.card V).choose k) : ℝ) * p ^ k.choose 2 +
                          (↑((Fintype.card V).choose l) : ℝ) * (1 - p) ^ l.choose 2) ≤
                      (↑t.card : ℝ) ∧
                    (∀ s ⊆ t, ¬G.IsNClique k s) ∧ ∀ s ⊆ t, ¬Gᶜ.IsNClique l s :=
  _root_.SimpleGraph.exists_large_cliqueFree_of_deletion
