/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.ProductActualMarkerPowerBound
public import LeanPool.BurnsideX.Proof.Rank.GeometryRankTwoSmallWindows
public import LeanPool.BurnsideX.Proof.Rank.PrefixForeignPowerBound
public import LeanPool.BurnsideX.Proof.Rank.RankTwoNoMarkerProductBound

/-! # The exceptional rank-two and actual-marker cases of the small interior -/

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
/-- Higher: retain the actual rank-two preparation/endpoint provenance in
the exceptional first step. A primitive absent rank-two period need only
contain an earlier OR current relator marker, so the higher-rank marker
argument cannot be applied uniformly at this base. -/
theorem rank_two_product_winner_small_interior_power_bound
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
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (hrank : r = 1) : N < 15 := by
  subst r
  by_cases hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a
  · exact rank_two_product_power_bound_without_current_cyclic_marker
      hm hn hbound hprev hnormal A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃
      hA hB hprepared hframe hselected_old a ha hcyclic hnot hNoMarker N hN hpower
  have hCurrent : ∃ c : FreeGroup (Fin m), c ^ n ∈ relators n 2 ∧ IsCyclicPowerSubword c a := by
    by_contra hNone
    apply hNoMarker
    intro b hb hMarker
    exact hNone ⟨b, hb, hMarker⟩
  obtain ⟨c, hrel, hmarker⟩ := hCurrent
  have hRoot := root_properties_of_pow_mem_relators n 2 (by omega) (by omega) c hrel
  exact rank_product_winner_small_interior_power_bound_via_actual_marker
    m n hm hn hbound 1 hr triangles hprev hnormal hgluing
    A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old
    a ha hnot N hpower hcyclic hN hinterior c hRoot.1 hRoot.2 hrel hmarker

include hm hn hbound hr hprev in
/-- Higher: the actual gap and small-occurrence analysis with a specified
current-rank fifteenth-power marker in the primitive period. Preserve all
contraction, rank-free-middle and one-sided cases at the original cuts.
The marker is an actual cyclic occurrence, not a count inferred from length. -/
theorem rank_product_winner_small_interior_power_bound_of_cyclic_relator_marker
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
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (c : FreeGroup (Fin m)) (_hc : IsPrimitive c)
    (_hccyc : FreeGroup.IsCyclicallyReduced c.toWord)
    (hrel : c ^ n ∈ relators n (r + 1)) (hmarker : IsCyclicPowerSubword c a)
    (hrank : 2 ≤ r) :
    N < 15 := by
  have _ := hrank
  exact rank_product_winner_small_interior_power_bound_via_actual_marker
    m n hm hn hbound r hr triangles hprev hnormal hgluing
    A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old
    a ha hnot N hpower hcyclic hN hinterior c _hc _hccyc hrel hmarker

include hm hn hbound hr hprev in
/-- Higher: retain the actual rank-two preparation/endpoint provenance in
the exceptional first step. A primitive absent rank-two period need only
contain an earlier OR current relator marker, so the higher-rank marker
argument cannot be applied uniformly at this base. -/
theorem rank_two_prefix_winner_small_interior_power_bound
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
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (hrank : r = 1) : N < 15 := by
  subst r
  have hraw : FreeGroup.mk (List.replicate N b.toWord).flatten = b ^ N := by
    rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  obtain ⟨blocks, hne, hlength, hfactor, _, hblocks⟩ :=
    exists_rank_two_prefix_small_interior_window m n hm hn hbound triangles hprev
      hnormal hproducts hset A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe
      (List.replicate N b.toWord).flatten hpower
      (by simpa only [hraw] using hinterior)
  have hboundN := power_exponent_lt_twice_periodic_run_block_count
    m n hm hn hbound 2 le_rfl
    (fun i hi => (hprev i hi).toRankCoreHypotheses)
    b hb hcyclic hnot N blocks hne hblocks hfactor
  have hfourteen : N < 14 := hboundN.trans_le (Nat.mul_le_mul_left 2 hlength)
  exact False.elim (not_lt_of_ge (show 14 ≤ N by omega) hfourteen)

include hm hn hbound hr hprev in
/-- Higher: the actual gap and small-occurrence analysis with a specified
current-rank fifteenth-power marker in the primitive period. Preserve all
contraction, rank-free-middle and one-sided cases at the original cuts.
The marker is an actual cyclic occurrence, not a count inferred from length. -/
theorem rank_prefix_winner_small_interior_power_bound_of_cyclic_relator_marker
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
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (c : FreeGroup (Fin m)) (_hc : IsPrimitive c)
    (_hccyc : FreeGroup.IsCyclicallyReduced c.toWord)
    (hrel : c ^ n ∈ relators n (r + 1)) (hmarker : IsCyclicPowerSubword c b)
    (hrank : 2 ≤ r) :
    N < 15 := by
  exact rank_prefix_small_interior_power_bound_via_actual_reverse_cut
    m n hm hn hbound r hr triangles hprev hnormal hproducts hset
      A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe
      b hb hnot N hpower hcyclic hN hinterior c _hc _hccyc hrel hmarker hrank

end BurnsideX.Proof
