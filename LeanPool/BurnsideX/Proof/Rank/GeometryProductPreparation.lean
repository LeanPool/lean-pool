/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryProductIngredients
public import LeanPool.BurnsideX.Proof.Rank.GeometryFoldIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedWinnerAgreement

/-! # The preliminary product seam and its protected folds

The preliminary output side is free, whereas the input sides are not yet
known to be free. The second ingredient uses that same preliminary geometry
also on the inverse products and stops folds at the protected old boundaries.
Both proofs are assembled over their next Higher ingredients, including the
stronger current-rank freeness and the selected rank-one exception.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, `can_triangle_multiplication`: construct the actual preliminary
seam. The preparation and winner-context argument prove output freeness;
retained boundaries are measured against the SAME selected old product.
Aligned boundaries certify that no new-rank turn occurred in its old seam. -/
theorem exists_rank_product_seam_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (hB : B ∈ canonicalWords n (r + 1)) :
    let (p₀, q₀, X, _, _, _) := triangles r A B
    ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
      RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃ ∧
      p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
      (p = p₀ → q = q₀ →
        rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)) := by
  have hset := rank_canonical_set_succ m n hm hn hbound r hr triangles hprev
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  rcases hselected : triangles r A B with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  obtain ⟨C, L, Q, R, U, V, hprepared⟩ := exists_rank_semicanonical_product_seam
    m n hm hn hbound r hr triangles hprev hnormal hset A B p₀ q₀ X e₁ e₂ e₃
      hA hB hselected
  have hC : C ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hprepared.canonical
  have hmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C := by
    intro hlarge
    have hBand : (n : ℚ) / 2 + 46 + 46 ≤ (n : ℚ) - 123 :=
      (auxiliary_half_add_add_le_sub_iff n 46 46 123).mpr
        ((Nat.le_add_right 430 61).trans hbound)
    exact hprepared.bounded (hlarge.mono_threshold hBand)
  obtain ⟨W, hwinner⟩ := hlaws.exists_output C (by simpa only [Nat.add_sub_cancel] using hC) hmu
  have hCanC := rankCanonicalForm_eq_winner_output_of_prepared_product_succ m n hm hn hbound r hr
    triangles hprev hlaws hnormal A B p₀ q₀ X C L Q R U V W hA hB hprepared hwinner
  have hCanAB : rankCanonicalForm n (r + 1) (A * B) = W :=
    ((hnormal.classify _ _).mpr hprepared.coset.symm).trans hCanC
  obtain ⟨p, q, M₁, M₂, M₃, hleft, hright, hred, hout, hfree, hp, hq, haligned⟩ :=
    exists_rank_winner_product_seam m n hm hn hbound r hr triangles hprev hnormal hgluing
      A B p₀ q₀ X C L Q R U V W hA hB hprepared hwinner ⟨e₁, e₂, e₃, hselected⟩
  refine ⟨p, q, M₁, M₂, M₃, ⟨hleft, hright, hred, ?_, hfree⟩, hp, hq, ?_⟩
  · rw [hCanAB]
    exact hout
  · intro hpEq hqEq
    exact hCanAB.trans (haligned hpEq hqEq)

/-- Higher, the geometric folding step of `can_triangle_multiplication_cor`.
The universal preliminary product theorem can be used on the actual inverse
products, not on arbitrary witnesses. The resulting first/second sides are
proved free; the third is an actual subword of the supplied free output seam.
The equality/crossing safeguard and the skip at an already aligned side must
preserve the last implication. All canonical ambient inclusions and the
selected rank-one shapes needed for one-letter freeness come from `hprev`.
No normal-closure or complete-triangle conclusion is assumed here. -/
theorem exists_rank_product_protected_folds_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (hprepareSeams : ∀ A ∈ canonicalWords (m := m) n (r + 1),
      ∀ B ∈ canonicalWords n (r + 1),
        let (p₀, q₀, X, _, _, _) := triangles r A B
        ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃ ∧
          p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (p = p₀ → q = q₀ →
            rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)))
    (A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hselected : triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (hseam : RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃)
    (hp : p.toWord <+: p₀.toWord) (hq : q.toWord <:+ q₀.toWord)
    (haligned : p = p₀ → q = q₀ →
      rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)) :
    ∃ P Q d₁ d₂ d₃ : FreeGroup (Fin m),
      A.toWord = P.toWord ++ d₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ d₂.toWord ++ Q.toWord ∧
      FreeGroup.IsReduced (P.toWord ++ d₁.toWord ++ d₂.toWord ++ Q.toWord) ∧
      (rankCanonicalForm n (r + 1) (A * B)).toWord =
        P.toWord ++ d₃.toWord ++ Q.toWord ∧
      IsPowerFreeModulo n (r + 1) 15 d₁ ∧
      IsPowerFreeModulo n (r + 1) 15 d₂ ∧
      d₃.toWord <:+: M₃.toWord ∧
      P.toWord <+: p₀.toWord ∧ Q.toWord <:+ q₀.toWord ∧
      (P = p₀ → Q = q₀ →
        rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)) := by
  obtain ⟨P, d₁, N, hleft, hfree₁, hN, hP, hreflectP⟩ :=
    exists_rank_product_left_protected_seam m n hm hn hbound r hr triangles hprev
      hnormal hgluing hprepareSeams A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃
      hA hB hselected hseam hp hq
  obtain ⟨Q, d₂, d₃, hright, hfree₂, h₃, hQ, hreflectQ⟩ :=
    exists_rank_product_right_protected_seam m n hm hn hbound r hr triangles hprev
      hnormal hgluing hprepareSeams A B p₀ q₀ X e₁ e₂ e₃ P q d₁ M₂ N
      hA hB hselected hleft hP hq
  exact ⟨P, Q, d₁, d₂, d₃, hright.left, hright.right, hright.reduced, hright.output,
    hfree₁, hfree₂, h₃.trans hN, hP, hQ,
    fun hPeq hQeq => haligned (hreflectP hPeq) (hreflectQ hQeq)⟩

end BurnsideX.Proof
