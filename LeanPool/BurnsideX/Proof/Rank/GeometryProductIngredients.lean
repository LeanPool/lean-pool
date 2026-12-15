/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerFrames

/-! # Product preparation and actual winner localization

The first ingredient is a positioned semicanonical refinement. The second
locates the changes made by an actual winner mask and proves its middle free.
The canonical-representative agreement is assembled by their consumer.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Higher, the iterated seam preparation preceding winner choices in
`can_triangle_multiplication`. It retains full old cancellation and the
literal free/fractional/free middle, not merely an arbitrary same-coset word. -/
theorem exists_rank_semicanonical_product_seam
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A B p₀ q₀ X e₁ e₂ e₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hselected : triangles r A B = (p₀, q₀, X, e₁, e₂, e₃)) :
    ∃ C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46) A B p₀ q₀ X C L Q R U V := by
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hAold : A ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
  have hBold : B ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
  exact exists_semicanonical_product_preparation_of_bounds m n hm hn hbound (r + 1)
    (by omega) hprevCore ((n : ℚ) / 2 + 46) (by linarith) (by linarith)
      A B p₀ q₀ X e₁ e₂ e₃
      (by simpa only [Nat.add_sub_cancel] using hAold)
      (by simpa only [Nat.add_sub_cancel] using hBold)
      (hset.bounded A hA) (hset.bounded B hB)
      (by simpa only [Nat.add_sub_cancel] using hselected)

include hm hn hbound hr hprev in
/-- Higher, locate winner changes between their leftmost and rightmost
affected occurrences. Certification-shift bounds and multiplication-gap
cases prove that the resulting middle is current-rank free. The resulting
word is the actual supplied winner output, not an assumed new normal form. -/
theorem exists_rank_winner_product_seam
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46) A B p₀ q₀ X C L Q R
        U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W)
    (hselected_old : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
      triangles r A B = (p₀, q₀, X, e₁, e₂, e₃)) :
    ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
      A.toWord = p.toWord ++ M₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ M₂.toWord ++ q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ M₂.toWord ++ q.toWord) ∧
      W.toWord = p.toWord ++ M₃.toWord ++ q.toWord ∧
      IsPowerFreeModulo n (r + 1) 15 M₃ ∧
      p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
      (p = p₀ → q = q₀ → W = rankCanonicalForm n r (A * B)) := by
  obtain ⟨p, q, M₁, M₂, M₃, hframe⟩ := exists_rank_product_winner_frame m n hm hn hbound
    r hr triangles hprev hnormal hgluing A B p₀ q₀ X C L Q R U V W hA hB hprepared hwinner
  have hfree : IsPowerFreeModulo n (r + 1) 15 M₃ := by
    apply (isPowerFreeModulo_iff n (r + 1) 15 M₃).mpr
    intro a ha hnot hpower
    have hbad := rank_primitive_power_exponent_lt_in_product_winner_middle m n hm hn hbound
      r hr triangles hprev hnormal hgluing A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃
      hA hB hprepared hwinner hframe hselected_old a ha hnot 15 hpower
    omega
  refine ⟨p, q, M₁, M₂, M₃, hframe.left, hframe.right, hframe.reduced, hframe.word,
    hfree, hframe.retained_prefix, hframe.retained_suffix, ?_⟩
  simpa only [Nat.add_sub_cancel] using hframe.aligned

end BurnsideX.Proof
