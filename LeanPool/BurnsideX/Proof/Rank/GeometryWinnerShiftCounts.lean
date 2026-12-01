/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerOrderedScanCuts

/-! # Actual periodic translates between the selected winner contexts -/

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
/-- Higher: the SAME internal mark has at most eleven phase-aligned proper
translates in the actual winner middle. The set is the explicit list of
positions strictly inside the displayed primitive power. Certification-context
transport and the three-occurrence central gap must bound this actual set;
no numerical surrogate or unrelated occurrence family is supplied. -/
theorem rank_product_winner_middle_periodic_shift_count_le_eleven
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W)
    (hframe : RankAffectedProductFrameHypotheses (triangles := triangles) m n (r + 1) A B p₀ q₀ X
        C L R W p q M₁ M₂ M₃)
    (hselected_old : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
      triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N a.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r a) (hN : 15 ≤ N)
    (Lᵢ uᵢ Rᵢ : List (Fin m × Bool)) (hL : Lᵢ ≠ []) (hR : Rᵢ ≠ [])
    (hmax : IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ)
    (c : FreeGroup (Fin m)) (K : ℕ) (hrel : c ^ n ∈ relators n (r + 1))
    (hperiod : uᵢ <+: (List.replicate K c.toWord).flatten)
    (hlong : 78 * c.toWord.length ≤ uᵢ.length)
    (S : Finset ℕ) (hS : S = ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % a.toWord.length + k * a.toWord.length ∧
        Lᵢ.length % a.toWord.length + k * a.toWord.length + uᵢ.length <
          N * a.toWord.length))) : S.card ≤ 11 := by
  exact rank_product_winner_middle_periodic_shift_count_le_eleven_via_actual_scans
    m n hm hn hbound r hr triangles hprev hnormal hgluing
    A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old
    a ha hnot N hpower hcyclic hN Lᵢ uᵢ Rᵢ hL hR hmax c K hrel hperiod hlong S hS

include hm hn hbound hr hprev in
/-- Higher: the SAME internal mark has at most eleven phase-aligned proper
translates in the actual winner middle. The set is the explicit list of
positions strictly inside the displayed primitive power. Certification-context
transport and the three-occurrence central gap must bound this actual set;
no numerical surrogate or unrelated occurrence family is supplied. -/
theorem rank_prefix_winner_middle_periodic_shift_count_le_eleven
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n (r + 1) (rankCanonicalForm n r a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hnot : b ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N b.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r b) (hN : 15 ≤ N)
    (Lᵢ uᵢ Rᵢ : List (Fin m × Bool)) (hL : Lᵢ ≠ []) (hR : Rᵢ ≠ [])
    (hmax : IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ)
    (c : FreeGroup (Fin m)) (K : ℕ) (hrel : c ^ n ∈ relators n (r + 1))
    (hperiod : uᵢ <+: (List.replicate K c.toWord).flatten)
    (hlong : 78 * c.toWord.length ≤ uᵢ.length)
    (S : Finset ℕ) (hS : S = ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % b.toWord.length + k * b.toWord.length ∧
        Lᵢ.length % b.toWord.length + k * b.toWord.length + uᵢ.length <
          N * b.toWord.length))) : S.card ≤ 11 := by
  exact rank_prefix_winner_middle_periodic_shift_count_le_eleven_via_actual_scan
    m n hm hn hbound r hr triangles hprev hnormal hproducts hset A a p₀ e₁ e₃ W p M₁ M₃
    hA ha hboundary hwinner hframe b hb hnot N hpower hcyclic hN
    Lᵢ uᵢ Rᵢ hL hR hmax c K hrel hperiod hlong S hS

end BurnsideX.Proof
