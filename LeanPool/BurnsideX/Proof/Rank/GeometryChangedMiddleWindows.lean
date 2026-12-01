/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SmallGapInterface
public import LeanPool.BurnsideX.Proof.Rank.RankTwoCorrectionPieceWindows

/-! # The remaining small-interior geometry after excluding unchanged frames

The original physical window goals are retained. These Higher ingredients
concern only the complementary changed-frame case; they still owe actual
certification cuts, contraction cases and SAME selected correction witnesses.
The paper's generic rank-two no-separator assertion is not reinstated.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 2 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

end

section

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)

include hm hn hbound hprev in
/-- Higher: select the one-sided window from the maximal common-prefix
cut of the actual output. Retain the rank-one trivial inherited prefix,
actual certification faces, common far endpoints and literal cropped gaps.
The statement concerns every observed factor without an internal long mark. -/
theorem exists_rank_two_prefix_small_interior_window_of_changed_frame
    (hnormal : RankNormalizationHypotheses m n 2)
    (hproducts : RankProductGeometryHypotheses m n 2 triangles)
    (hset : RankCanonicalSetHypotheses m n 2)
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 2)
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n 1 a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n 2 (rankCanonicalForm n 1 a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (v : List (Fin m × Bool)) (hv : v <:+: M₃.toWord)
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (hchanged : ¬(W = rankCanonicalForm n 1 a)) :
    ∃ blocks : List (List (Fin m × Bool)), blocks ≠ [] ∧ blocks.length ≤ 7 ∧
      v <:+: blocks.flatten ∧ blocks.flatten <:+: W.toWord ∧
      ∀ B ∈ blocks,
        (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n 2 ∧
          B <:+: (List.replicate K b.toWord).flatten) ∨
        (∃ c d : Fin m × Bool, ∃ K L : ℕ,
          B = List.replicate K c ++ List.replicate L d) := by
  obtain ⟨blocks, hne, hcount, hfactor, hwindow, hblocks⟩ :=
    exists_rank_two_prefix_correction_piece_window m n hm hn hbound triangles hprev
      hnormal hproducts hset A a p₀ e₁ e₃ W p M₁ M₃
      hA ha hboundary hwinner hframe v hv hsmall hchanged
  refine ⟨blocks, hne, hcount, hfactor, hwindow, ?_⟩
  intro F hF
  rcases hblocks F hF with hperiod | hselected
  · exact Or.inl hperiod
  · obtain ⟨H, K, p₁, q₁, X₁, d₁, d₂, d₃, hH, hK, htuple, hF⟩ := hselected
    exact Or.inr ((rankOne_selected_correction_shape (by omega) hn (hprev 1 le_rfl)
      H K p₁ q₁ X₁ d₁ d₂ d₃ hH hK htuple).fragment_two_runs hF)

end

end BurnsideX.Proof
