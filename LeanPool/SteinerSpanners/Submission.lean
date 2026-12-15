/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SteinerSpanners
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_thm_1_3_non_metric_steiner_spanner_lower_bound :
    ∃ (M : ℝ) (c : ℕ → ℝ) (c₀ : ℕ → ℝ) (β₁ : ℕ → ℝ) (β₂ : ℕ → ℝ) (A : ℕ → ℝ),
      0 < M ∧
        (∀ (C₁ : ℕ),
            3 ≤ C₁ →
              (2 : ℝ) ^ (-M * HPow.hPow (α := ℝ) (↑C₁ : ℝ) 3 * Real.logb 2 (↑C₁ : ℝ)) ≤ c C₁ ∧
                0 < c₀ C₁ ∧ 0 < β₁ C₁ ∧ β₁ C₁ ≤ β₂ C₁ ∧ 0 < A C₁) ∧
          ∀ (p : ℝ),
            1 ≤ p →
              ∀ (C : ℝ),
                1 ≤ C →
                  have C₁ := Max.max 3 ⌈C ^ p⌉₊;
                  (2 : ℝ) ^ (-(81 * M) * C ^ (4 * p)) ≤
                      (2 : ℝ) ^ (-(81 * M) * C ^ (3 * p) * Real.logb 2 (C ^ p + 1)) ∧
                    (2 : ℝ) ^ (-(81 * M) * C ^ (3 * p) * Real.logb 2 (C ^ p + 1)) ≤ c C₁ ∧
                      ∃ (nSeq : ℕ → ℕ),
                        StrictMono nSeq ∧
                          (∀ (j : ℕ), 2 ≤ nSeq j) ∧
                            ∀ (j : ℕ),
                              ∃ (d : ℕ) (P : Fin (nSeq j) → Fin d → ℝ),
                                1 ≤ d ∧
                                  β₁ C₁ * Real.logb 2 (↑(nSeq j) : ℝ) ≤ (↑d : ℝ) ∧
                                    (↑d : ℝ) ≤ β₂ C₁ * Real.logb 2 (↑(nSeq j) : ℝ) ∧
                                      (∀ (i : Fin (nSeq j)) (k : Fin d),
                                          P i k = 0 ∨ P i k = 1) ∧
                                        Function.Injective P ∧
                                          HighDimSteinerSpanners.aspectRatio p P ≤ A C₁ ∧
                                            ∀ (S : Type) [Fintype S]
                                              (H : SimpleGraph (Fin (nSeq j) ⊕ S))
                                              (w : Sym2 (Fin (nSeq j) ⊕ S) → ℝ),
                                              HighDimSteinerSpanners.IsNonMetricSteinerSpanner
                                                  p P C H w →
                                                c₀ C₁ *
                                                    HPow.hPow (α := ℝ) (↑(nSeq j) : ℝ)
                                                      (1 + c C₁) ≤
                                                  (↑(Nat.card (↑H.edgeSet : Type)) : ℝ) :=
  _root_.HighDimSteinerSpanners.thm_1_3_non_metric_steiner_spanner_lower_bound

public theorem problem_thm_1_2_geometric_spanner_lower_bound :
    ∃ (M : ℝ),
      0 < M ∧
        ∀ (p : ℝ),
          1 ≤ p →
            ∀ (C : ℝ),
              1 ≤ C →
                ∃ (c : ℝ) (c₀ : ℝ) (A : ℝ) (β₁ : ℝ) (β₂ : ℝ),
                  (2 : ℝ) ^ (-M * C ^ (4 * p)) ≤
                      (2 : ℝ) ^ (-M * C ^ (3 * p) * Real.logb 2 (C ^ p + 1)) ∧
                    (2 : ℝ) ^ (-M * C ^ (3 * p) * Real.logb 2 (C ^ p + 1)) ≤ c ∧
                      0 < c₀ ∧
                        0 < A ∧
                          0 < β₁ ∧
                            β₁ ≤ β₂ ∧
                              ∃ (nSeq : ℕ → ℕ),
                                StrictMono nSeq ∧
                                  (∀ (j : ℕ), 2 ≤ nSeq j) ∧
                                    ∀ (j : ℕ),
                                      ∃ (d : ℕ) (P : Fin (nSeq j) → Fin d → ℝ),
                                        1 ≤ d ∧
                                          β₁ * Real.logb 2 (↑(nSeq j) : ℝ) ≤ (↑d : ℝ) ∧
                                            (↑d : ℝ) ≤ β₂ * Real.logb 2 (↑(nSeq j) : ℝ) ∧
                                              (∀ (i : Fin (nSeq j)) (k : Fin d),
                                                  P i k = 0 ∨ P i k = 1) ∧
                                                Function.Injective P ∧
                                                  HighDimSteinerSpanners.aspectRatio p P ≤
                                                      A ∧
                                                    ∀ (G : SimpleGraph (Fin (nSeq j))),
                                                      HighDimSteinerSpanners.IsGeometricSpanner
                                                          p P C G →
                                                        c₀ *
                                                            HPow.hPow (α := ℝ)
                                                              (↑(nSeq j) : ℝ) (1 + c) ≤
                                                          (↑(Nat.card (↑G.edgeSet : Type)) :
                                                            ℝ) :=
  _root_.HighDimSteinerSpanners.thm_1_2_geometric_spanner_lower_bound

public theorem problem_cor_1_4_lp_dvoretzky_lower_bound :
    ∃ (M : ℝ) (c : ℝ → ℝ) (c₀ : ℝ → ℝ) (A : ℝ → ℝ),
      0 < M ∧
        (∀ (C : ℝ),
            1 ≤ C → (2 : ℝ) ^ (-M * C ^ 6 * Real.logb 2 (C + 1)) ≤ c C ∧ 0 < c₀ C ∧ 0 < A C) ∧
          ∀ (p : ℝ),
            2 < p →
              ∀ (C : ℝ),
                1 ≤ C →
                  ∃ (β₁ : ℝ) (β₂ : ℝ),
                    0 < β₁ ∧
                      β₁ ≤ β₂ ∧
                        ∃ (nSeq : ℕ → ℕ),
                          StrictMono nSeq ∧
                            (∀ (j : ℕ), 2 ≤ nSeq j) ∧
                              ∀ (j : ℕ),
                                ∃ (d : ℕ) (P : Fin (nSeq j) → Fin d → ℝ),
                                  1 ≤ d ∧
                                    β₁ * Real.logb 2 (↑(nSeq j) : ℝ) ^ (p / 2) ≤ (↑d : ℝ) ∧
                                      (↑d : ℝ) ≤
                                          β₂ * Real.logb 2 (↑(nSeq j) : ℝ) ^ (p / 2) ∧
                                        Function.Injective P ∧
                                          HighDimSteinerSpanners.aspectRatio p P ≤ A C ∧
                                            (∀ (S : Type) [Fintype S]
                                                (H : SimpleGraph (Fin (nSeq j) ⊕ S))
                                                (w : Sym2 (Fin (nSeq j) ⊕ S) → ℝ),
                                                HighDimSteinerSpanners.IsNonMetricSteinerSpanner
                                                    p P C H w →
                                                  c₀ C *
                                                      HPow.hPow (α := ℝ) (↑(nSeq j) : ℝ)
                                                        (1 + c C) ≤
                                                    (↑(Nat.card (↑H.edgeSet : Type)) : ℝ)) ∧
                                              ∀ (G : SimpleGraph (Fin (nSeq j))),
                                                HighDimSteinerSpanners.IsGeometricSpanner p
                                                    P C G →
                                                  c₀ C *
                                                      HPow.hPow (α := ℝ) (↑(nSeq j) : ℝ)
                                                        (1 + c C) ≤
                                                    (↑(Nat.card (↑G.edgeSet : Type)) : ℝ) :=
  _root_.HighDimSteinerSpanners.cor_1_4_lp_dvoretzky_lower_bound

public theorem problem_thm_2_3_locally_list_bounded_csp_codes :
    ∃ (M_L : ℝ),
      0 < M_L ∧
        ∀ (C₁ : ℕ),
          3 ≤ C₁ →
            ∃ (L : ℕ) (q : ℕ) (K : ℕ) (R₀ : ℕ) (μ₀ : ℝ),
              2 ≤ L ∧
                (↑L : ℝ) ≤ M_L * HPow.hPow (α := ℝ) (↑C₁ : ℝ) 3 * Real.logb 2 (↑C₁ : ℝ) ∧
                  2 ≤ q ∧
                    K = 20 * C₁ ^ 2 ∧
                      160 * C₁ < R₀ ∧
                        0 < μ₀ ∧
                          have c := (2 : ℝ) ^ (-(↑(2 * L + 5) : ℝ));
                          ∀ (rStar : ℕ),
                            R₀ ≤ rStar →
                              have N := 2 ^ L * rStar;
                              ∃ (X : Finset (Fin N → Fin q)) (L_X : ↥X → ↥X → Finset ↥X),
                                2 ≤ X.card ∧
                                  2 / 5 * μ₀ * (↑rStar : ℝ) ≤ Real.logb 2 (↑X.card : ℝ) ∧
                                    Real.logb 2 (↑X.card : ℝ) ≤ 3 / 2 * μ₀ * (↑rStar : ℝ) ∧
                                      1 / 192 * HPow.hPow (α := ℝ) (↑X.card : ℝ) (1 + c) ≤
                                          (↑(HighDimSteinerSpanners.exactDistPairs X
                                                  rStar).card :
                                            ℝ) ∧
                                        (∀ x ∈ X,
                                            ∀ y ∈ X,
                                              x ≠ y →
                                                (↑rStar : ℝ) / 2 ≤
                                                  (↑(hammingDist (β := fun (_i : Fin N) ↦
                                                        Fin q) x y) :
                                                    ℝ)) ∧
                                          HighDimSteinerSpanners.ListSizeCond C₁ rStar K X
                                              L_X ∧
                                            HighDimSteinerSpanners.OverlapCond C₁ rStar K
                                                X ∧
                                              HighDimSteinerSpanners.ListHitCond C₁ rStar X
                                                L_X :=
  _root_.HighDimSteinerSpanners.thm_2_3_locally_list_bounded_csp_codes

public theorem problem_prop_3_4_three_hop_hypercube_collapse :
    ∀ (p : ℝ),
      1 ≤ p →
        (∀ (ρ : ℝ),
            0 < ρ →
              ρ < 1 →
                ∃ (ε : ℝ),
                  0 < ε ∧
                    ∀ (d : ℕ),
                      1 ≤ d →
                        ∀ (P : Finset (Fin d → Bool)),
                          2 ≤ P.card →
                            2 ^ ((1 - ε) * (↑d : ℝ)) ≤ (↑P.card : ℝ) →
                              (∃ (S : Finset (Fin d → Bool)),
                                  Disjoint P S ∧
                                    ∃ (H : SimpleGraph ↥(P ∪ S)),
                                      have w :=
                                        HighDimSteinerSpanners.cubeSubgraphWeight p (P ∪ S);
                                      Nat.card (↑H.edgeSet : Type) ≤ 2 * P.card ∧
                                        (∀ (x y : Fin d → Bool) (hx : x ∈ P) (hy : y ∈ P),
                                            ENNReal.ofReal
                                                (HighDimSteinerSpanners.cubeLpDist p x y) ≤
                                              HighDimSteinerSpanners.graphDist H w
                                                ⟨x, Finset.mem_union_left S hx⟩
                                                ⟨y, Finset.mem_union_left S hy⟩) ∧
                                          ∀ (x y : Fin d → Bool) (hx : x ∈ P) (hy : y ∈ P),
                                            1 / 3 * ρ * (↑d : ℝ) ≤
                                                (↑(hammingDist (β := fun (_i : Fin d) ↦ Bool)
                                                      x y) :
                                                  ℝ) →
                                              (↑(hammingDist (β := fun (_i : Fin d) ↦ Bool) x
                                                        y) :
                                                    ℝ) ≤
                                                  ρ * (↑d : ℝ) →
                                                ∃ (q :
                                                  H.Walk ⟨x, Finset.mem_union_left S hx⟩
                                                    ⟨y, Finset.mem_union_left S hy⟩),
                                                  q.IsPath ∧
                                                    q.length ≤ 3 ∧
                                                      HighDimSteinerSpanners.walkWeight w
                                                          q ≤
                                                        5760 *
                                                          HighDimSteinerSpanners.cubeLpDist
                                                            p x y) ∧
                                ((∀ x ∈ P,
                                    ∀ y ∈ P,
                                      x ≠ y →
                                        1 / 3 * ρ * (↑d : ℝ) ≤
                                          (↑(hammingDist (β := fun (_i : Fin d) ↦ Bool) x
                                                y) :
                                            ℝ)) →
                                  ∃ (S : Finset (Fin d → Bool)),
                                    Disjoint P S ∧
                                      ∃ (H : SimpleGraph ↥(P ∪ S)),
                                        have w :=
                                          HighDimSteinerSpanners.cubeSubgraphWeight p
                                            (P ∪ S);
                                        (↑(Nat.card (↑H.edgeSet : Type)) : ℝ) ≤
                                            2 * (↑P.card : ℝ) * Real.logb 2 (2 / ρ) ∧
                                          (∀ (x y : Fin d → Bool) (hx : x ∈ P) (hy : y ∈ P),
                                              ENNReal.ofReal
                                                  (HighDimSteinerSpanners.cubeLpDist p x
                                                    y) ≤
                                                HighDimSteinerSpanners.graphDist H w
                                                  ⟨x, Finset.mem_union_left S hx⟩
                                                  ⟨y, Finset.mem_union_left S hy⟩) ∧
                                            ∀ (x y : Fin d → Bool) (hx : x ∈ P)
                                              (hy : y ∈ P),
                                              x ≠ y →
                                                ∃ (q :
                                                  H.Walk ⟨x, Finset.mem_union_left S hx⟩
                                                    ⟨y, Finset.mem_union_left S hy⟩),
                                                  q.IsPath ∧
                                                    q.length ≤ 3 ∧
                                                      HighDimSteinerSpanners.walkWeight w
                                                          q ≤
                                                        5760 *
                                                          HighDimSteinerSpanners.cubeLpDist
                                                            p x y)) ∧
          ∀ (d : ℕ),
            2 ≤ d →
              ∃ (H : SimpleGraph (Fin d → Bool)),
                have w : Sym2 (Fin d → Bool) → ℝ :=
                  (Sym2.lift :
                      { f : (Fin d → Bool) → (Fin d → Bool) → ℝ //
                          ∀ (a₁ a₂ : Fin d → Bool), f a₁ a₂ = f a₂ a₁ } →
                        Sym2 (Fin d → Bool) → ℝ)
                    ⟨fun (u v : Fin d → Bool) ↦ HighDimSteinerSpanners.cubeLpDist p u v,
                      fun (u v : Fin d → Bool) ↦
                      by
                        simp only [HighDimSteinerSpanners.cubeLpDist,
                          HighDimSteinerSpanners.lpDist, abs_sub_comm]⟩;
                (↑(Nat.card (↑H.edgeSet : Type)) : ℝ) ≤ 4 * 2 ^ d * Real.logb 2 (↑d : ℝ) ∧
                  (∀ (x y : Fin d → Bool),
                      ENNReal.ofReal (HighDimSteinerSpanners.cubeLpDist p x y) ≤
                        HighDimSteinerSpanners.graphDist H w x y) ∧
                    ∀ (x y : Fin d → Bool),
                      x ≠ y →
                        ∃ (q : H.Walk x y),
                          q.IsPath ∧
                            q.length ≤ 3 ∧
                              HighDimSteinerSpanners.walkWeight w q ≤
                                5760 * HighDimSteinerSpanners.cubeLpDist p x y :=
  _root_.HighDimSteinerSpanners.prop_3_4_three_hop_hypercube_collapse
