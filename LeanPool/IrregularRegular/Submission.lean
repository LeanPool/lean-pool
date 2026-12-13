/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.MainTheorems
meta import LeanPoolLinters.Challenge

/-! # Irregular subgraphs of regular graphs -/

challenge_pair

universe u

open IrregularRegular

/-- Every admissible almost-uniform degree histogram is realized by a spanning subgraph. -/
public theorem exact_histogram : ∀ (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∀ q : Fin (d + 1) → ℕ, Admissible d (Fintype.card V) q →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          H ≤ G ∧ ∀ i : Fin (d + 1), degreeCount H i.val = q i :=
  IrregularRegular.exact_degree_histogram

/-- Some spanning subgraph has every degree class within one of the mean. -/
public theorem histogram_within_one : ∀ (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ ∀ i : Fin (d + 1),
          |(degreeCount H i.val : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℕ)| ≤ 1 :=
  IrregularRegular.degree_histogram_within_one
