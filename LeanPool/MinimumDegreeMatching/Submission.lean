/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MinimumDegreeMatching.BKLO
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_lemma107K2_holds :
    ∀ (ρ : ℝ) (k : ℕ),
      0 < ρ →
        0 < k →
          ∃ (n₀ : ℕ),
            ∀ {V : Type} [DecidableEq V] (H : Finset (Sym2 V)) (S U W : Finset V),
              n₀ ≤ S.card →
                (∀ e ∈ H, ¬e.IsDiag) →
                  H ⊆ BKLOK2.cliqueEdges S →
                    U ⊆ S →
                      W ⊆ S →
                        Disjoint U W →
                          HDiv.hDiv (α := ℝ) (↑S.card : ℝ) (↑k : ℝ) - 1 ≤ (↑W.card : ℝ) →
                            (∀ x ∈ U, 2 ∣ BKLOK2.degTo H x W) →
                              (∀ x ∈ U,
                                  ∀ y ∈ BKLOK2.nbhdIn H x W,
                                    1 / 2 * (↑(BKLOK2.degTo H x W) : ℝ) +
                                        18 * (↑k : ℝ) * √ρ ^ 3 * (↑W.card : ℝ) ≤
                                      (↑(BKLOK2.degTo H y (BKLOK2.nbhdIn H x W)) : ℝ)) →
                                (∀ x ∈ U,
                                    ∀ x' ∈ U,
                                      x ≠ x' →
                                        (↑(BKLOK2.codegTo H x x' W) : ℝ) ≤
                                          2 * ρ ^ 2 * (↑W.card : ℝ)) →
                                  (∀ y ∈ W,
                                      (↑(BKLOK2.degTo H y U) : ℝ) ≤
                                        2 * (↑k : ℝ) * ρ * (↑W.card : ℝ)) →
                                    ∃ (Mx : V → Finset (Finset V)),
                                      (∀ x ∈ U, BKLOK2.GoodMatching H W x (Mx x)) ∧
                                        (↑U : Set V).Pairwise fun (x y : V) ↦
                                          Disjoint (BKLOK2.famEdges (Mx x))
                                            (BKLOK2.famEdges (Mx y)) :=
  _root_.BKLOK2.lemma107K2_holds
