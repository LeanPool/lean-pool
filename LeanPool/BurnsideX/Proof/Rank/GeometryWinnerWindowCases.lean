/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerShiftCounts
public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerSmallInteriorCases

/-! # The long-interior and small-occurrence cases of winner nonperiodicity

Frame selection and its nonperiodicity are separate ingredients. The latter
uses the actual preparation history and certification contexts at these
same cuts, never arbitrary word factorizations.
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
/-- Higher: an internal at-least-78 occurrence has at most eleven
periodic shifts between the actual left/right certification contexts. Counting
the two end shifts bounds the input exponent by thirteen. -/
theorem rank_primitive_power_exponent_lt_in_product_winner_middle_of_long_interior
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
    (hinterior : ∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length) : N ≤
            13 := by
  obtain ⟨Lᵢ, uᵢ, Rᵢ, hL, hR, hmax, c, K, hrel, hperiod, hlong⟩ := hinterior
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hsub : uᵢ <:+: (a ^ N).toWord :=
    ⟨Lᵢ, Rᵢ, (((isMaximalRankOccurrence_iff n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ).mp hmax).2.1).symm⟩
  rw [word_pow_of_cyclicallyReduced a hcyclic.cyclicallyReduced N] at hsub
  have hshort := new_relator_overlap_lt_two_periods m n hm hn hbound
    (r + 1) (by omega) hprevCore a c ha
    (by simpa only [Nat.add_sub_cancel] using hcyclic) hnot hrel N K uᵢ hsub hperiod.isInfix
  have hpos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  let S : Finset ℕ := ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % a.toWord.length + k * a.toWord.length ∧
        Lᵢ.length % a.toWord.length + k * a.toWord.length + uᵢ.length <
          N * a.toWord.length))
  have hlower : N - 2 ≤ S.card := periodic_interior_shift_count_lower_bound
    a.toWord.length uᵢ.length (Lᵢ.length % a.toWord.length) N hpos
      (Nat.mod_lt _ hpos) hshort
  have hupper := rank_product_winner_middle_periodic_shift_count_le_eleven
      m n hm hn hbound r hr triangles hprev hnormal hgluing
      A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old
      a ha hnot N hpower hcyclic hN Lᵢ uᵢ Rᵢ hL hR hmax c K hrel hperiod hlong S rfl
  omega

include hm hn hbound hr hprev in
/-- Higher: with no long internal rank occurrence, use the actual
selected preparation gap and the small-occurrence separation cases to exclude
fifteen repetitions. Retain contractions and the one-sided boundary cases. -/
theorem rank_primitive_power_exponent_lt_in_product_winner_middle_of_no_long_interior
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
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) : N <
            15 := by
  by_cases hrank : r = 1
  · exact rank_two_product_winner_small_interior_power_bound
      m n hm hn hbound r hr triangles hprev hnormal hgluing
      A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old
      a ha hnot N hpower hcyclic hN hinterior hrank
  · obtain ⟨c, hc, hccyc, hrel, hmarker⟩ := exists_rank_relator_cyclicPowerSubword
      m n hm hn hbound (r + 1) (by omega)
      (by simpa only [Nat.add_sub_cancel] using (hprev r le_rfl).toRankCoreHypotheses)
      a ha (by simpa only [Nat.add_sub_cancel] using hcyclic) hnot
    exact rank_product_winner_small_interior_power_bound_of_cyclic_relator_marker
      m n hm hn hbound r hr triangles hprev hnormal hgluing
      A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old
      a ha hnot N hpower hcyclic hN hinterior c hc hccyc hrel hmarker (by omega)

include hm hn hbound hr hprev in
/-- Higher: an internal at-least-78 occurrence has at most eleven
periodic shifts between the actual left/right certification contexts. Counting
the two end shifts bounds the input exponent by thirteen. -/
theorem rank_primitive_power_exponent_lt_in_prefix_winner_middle_of_long_interior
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
    (hinterior : ∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length) : N ≤
            13 := by
  obtain ⟨Lᵢ, uᵢ, Rᵢ, hL, hR, hmax, c, K, hrel, hperiod, hlong⟩ := hinterior
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hsub : uᵢ <:+: (b ^ N).toWord :=
    ⟨Lᵢ, Rᵢ, (((isMaximalRankOccurrence_iff n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ).mp hmax).2.1).symm⟩
  rw [word_pow_of_cyclicallyReduced b hcyclic.cyclicallyReduced N] at hsub
  have hshort := new_relator_overlap_lt_two_periods m n hm hn hbound
    (r + 1) (by omega) hprevCore b c hb
    (by simpa only [Nat.add_sub_cancel] using hcyclic) hnot hrel N K uᵢ hsub hperiod.isInfix
  have hpos : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  let S : Finset ℕ := ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % b.toWord.length + k * b.toWord.length ∧
        Lᵢ.length % b.toWord.length + k * b.toWord.length + uᵢ.length <
          N * b.toWord.length))
  have hlower : N - 2 ≤ S.card := periodic_interior_shift_count_lower_bound
    b.toWord.length uᵢ.length (Lᵢ.length % b.toWord.length) N hpos
      (Nat.mod_lt _ hpos) hshort
  have hupper := rank_prefix_winner_middle_periodic_shift_count_le_eleven
      m n hm hn hbound r hr triangles hprev hnormal hproducts hset
      A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe
      b hb hnot N hpower hcyclic hN Lᵢ uᵢ Rᵢ hL hR hmax c K hrel hperiod hlong S rfl
  omega

include hm hn hbound hr hprev in
/-- Higher: with no long internal rank occurrence, use the actual
selected preparation gap and the small-occurrence separation cases to exclude
fifteen repetitions. Retain contractions and the one-sided boundary cases. -/
theorem rank_primitive_power_exponent_lt_in_prefix_winner_middle_of_no_long_interior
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
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) : N <
            15 := by
  by_cases hrank : r = 1
  · exact rank_two_prefix_winner_small_interior_power_bound
      m n hm hn hbound r hr triangles hprev hnormal hproducts hset
      A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe
      b hb hnot N hpower hcyclic hN hinterior hrank
  · obtain ⟨c, hc, hccyc, hrel, hmarker⟩ := exists_rank_relator_cyclicPowerSubword
      m n hm hn hbound (r + 1) (by omega)
      (by simpa only [Nat.add_sub_cancel] using (hprev r le_rfl).toRankCoreHypotheses)
      b hb (by simpa only [Nat.add_sub_cancel] using hcyclic) hnot
    exact rank_prefix_winner_small_interior_power_bound_of_cyclic_relator_marker
      m n hm hn hbound r hr triangles hprev hnormal hproducts hset
      A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe
      b hb hnot N hpower hcyclic hN hinterior c hc hccyc hrel hmarker (by omega)

end BurnsideX.Proof
