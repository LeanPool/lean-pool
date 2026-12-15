/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankTwoNonemptyCorrectionPerimeters

/-! # Actual rank-two window pieces before their run-count projection

The correction alternatives retain canonical inputs and the SAME selected
rank-one tuple. Choosing these positioned pieces from the actual endpoint
certification is Higher. A separator-free corridor alone gives no such cut.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)

include hm hn hbound hprev in
/-- Higher, the nonempty observed window: select the actual positioned window, including contracted
or
empty endpoint pieces. Every nonperiodic piece is cropped from a supplied
prepared cap or a specific selected old correction. Their occurrence cuts,
canonical input words and tuple choices remain explicit. -/
theorem exists_nonempty_rank_two_prefix_correction_piece_window
    (hnormal : RankNormalizationHypotheses m n 2)
    (hproducts : RankProductGeometryHypotheses m n 2 triangles)
    (hset : RankCanonicalSetHypotheses m n 2)
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 2)
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n 1 a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n 2 (rankCanonicalForm n 1 a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (v : List (Fin m × Bool)) (hv : v <:+: M₃.toWord) (hvne : v ≠ [])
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
        (∃ H K p₁ q₁ X₁ d₁ d₂ d₃ : FreeGroup (Fin m),
          H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
          triangles 1 H K = (p₁, q₁, X₁, d₁, d₂, d₃) ∧
          (B <:+: d₁.toWord ∨ B <:+: d₂.toWord ∨ B <:+: d₃.toWord)) := by
  obtain ⟨L₀, u, W₀, D, z, E, W₁, w, R₀, hperimeter⟩ :=
    exists_nonempty_rank_two_prefix_correction_perimeter m n hm hn hbound triangles hprev
      (hnormal := hnormal) (hA := hA) (hwinner := hwinner) (hframe := hframe)
      (hv := hv) (hvne := hvne) (hsmall := hsmall) (hchanged := hchanged)
      (hproducts := hproducts) (hset := hset) (ha := ha) (hboundary := hboundary)
  exact hperimeter.to_blocks

end

end BurnsideX.Proof
