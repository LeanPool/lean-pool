/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.CommonPrefixRemainders
public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerWindowCases
public import LeanPool.BurnsideX.Proof.Rank.PrimitivePeriodWitness
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOutputCanonical
public import LeanPool.BurnsideX.ART.Word.RetainedProductCuts
public import LeanPool.BurnsideX.Proof.Rank.WinnerAffectedEnds
public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerAffectedSelection

/-! # Winner affected frames and primitive-power bounds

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
/-- Higher, select the actual unaffected ends around the product winner
output. The empty-change case must retain the old aligned seam. Freeness of
the middle is not asserted by this positional ingredient. -/
theorem exists_rank_product_winner_frame
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W) :
    ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
      RankAffectedProductFrameHypotheses (triangles := triangles) m n (r + 1) A B p₀ q₀ X C L R W
          p q M₁ M₂ M₃ := by
  obtain ⟨p, q, hAffected, hdisjoint, haligned⟩ :=
    exists_rank_product_winner_affected_ends m n hm hn hbound r hr triangles hprev
      hnormal hgluing A B p₀ q₀ X C L Q R U V W hA hB hprepared hwinner
  obtain ⟨hpL, hqR, hpW, hqW⟩ := hAffected.retained_ends hprepared.word
  obtain ⟨M₁, M₂, M₃, hleft, hright, hred, hword⟩ := exists_retained_product_cuts
    A B X W L R U V p q hprepared.left hprepared.right hprepared.reduced
      hpL hqR hpW hqW hdisjoint
  refine ⟨p, q, M₁, M₂, M₃, {
    left := hleft
    right := hright
    reduced := hred
    word := hword
    retained_prefix := hpL.trans hprepared.retained_prefix
    retained_suffix := hqR.trans hprepared.suffix
    affected := hAffected
    aligned := ?_ }⟩
  simpa only [Nat.add_sub_cancel] using haligned

include hm hn hbound hr hprev in
/-- Higher, a primitive new period repeated inside the affected product
middle has exponent below fifteen. Its proof splits the long-occurrence
certification-shift count and the small-occurrence preparation-gap cases,
including literal contractions in the selected preparation history. -/
theorem rank_primitive_power_exponent_lt_in_product_winner_middle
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
    (hpower : (List.replicate N a.toWord).flatten <:+: M₃.toWord) : N < 15 := by
  classical
  by_cases hshort : N < 15
  · exact hshort
  have hN : 15 ≤ N := by omega
  have hmiddle : M₃.toWord <:+: W.toWord := ⟨p.toWord, q.toWord, hframe.word.symm⟩
  have hWold : W ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hwinner.mem_preceding
  have hnotOld : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hir, hrel⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hrel⟩⟩)
  have hcyclic := primitive_period_cyclicallyCanonical_of_power_infix (by omega : 0 < r)
    W a hWold ha hnotOld N hN (hpower.trans hmiddle)
  by_cases hinterior : ∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length
  · have hcount := rank_primitive_power_exponent_lt_in_product_winner_middle_of_long_interior
        m n hm hn hbound r hr triangles hprev hnormal hgluing
        A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old a ha
            hnot N hpower hcyclic hN hinterior
    omega
  · exact rank_primitive_power_exponent_lt_in_product_winner_middle_of_no_long_interior
        m n hm hn hbound r hr triangles hprev hnormal hgluing
        A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hwinner hframe hselected_old a ha
            hnot N hpower hcyclic hN hinterior

/-- Retain the longest common prefix of the old boundary and any supplied
output. This literal positional fact needs no winner or canonicality law;
the freeness of the residual remains a separate substantive ingredient. -/
theorem exists_rank_prefix_winner_frame {m : ℕ}
    (a p₀ W : FreeGroup (Fin m)) (hp₀a : p₀.toWord <+: a.toWord) :
    ∃ p M₁ M₃ : FreeGroup (Fin m), RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃ := by
  classical
  obtain ⟨P, hP₀, hPW, hmax⟩ := exists_longest_common_prefix p₀.toWord W.toWord
  obtain ⟨U, hraw⟩ := hP₀.trans hp₀a
  obtain ⟨V, hout⟩ := hPW
  have hred₁ : FreeGroup.IsReduced (P ++ U) := by
    rw [hraw]
    exact FreeGroup.isReduced_toWord
  have hred₃ : FreeGroup.IsReduced (P ++ V) := by
    rw [hout]
    exact FreeGroup.isReduced_toWord
  have hPword : (FreeGroup.mk P).toWord = P := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred₁.left_of_append]
  have hUword : (FreeGroup.mk U).toWord = U := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred₁.right_of_append]
  have hVword : (FreeGroup.mk V).toWord = V := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred₃.right_of_append]
  refine ⟨FreeGroup.mk P, FreeGroup.mk U, FreeGroup.mk V, ?_⟩
  refine { left := ?_, word := ?_, retained_prefix := ?_, maximal_prefix := ?_ }
  · rw [hPword, hUword]
    exact hraw.symm
  · rw [hPword, hVword]
    exact hout.symm
  · rw [hPword]
    exact hP₀
  · rw [hPword]
    exact hmax

include hm hn hbound hr hprev in
/-- Higher, the one-sided winner-context form of the same primitive-power
bound. The current canonical ambient A and inherited old endpoint witness
remain explicit; new prefix triangles are not assumed. -/
theorem rank_primitive_power_exponent_lt_in_prefix_winner_middle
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
    (hpower : (List.replicate N b.toWord).flatten <:+: M₃.toWord) : N < 15 := by
  classical
  by_cases hshort : N < 15
  · exact hshort
  have hN : 15 ≤ N := by omega
  have hmiddle : M₃.toWord <:+: W.toWord := by
    refine ⟨p.toWord, [], ?_⟩
    simpa only [List.append_nil] using hframe.word.symm
  have hWold : W ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hwinner.mem_preceding
  have hnotOld : b ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hir, hrel⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hrel⟩⟩)
  have hcyclic := primitive_period_cyclicallyCanonical_of_power_infix (by omega : 0 < r)
    W b hWold hb hnotOld N hN (hpower.trans hmiddle)
  by_cases hinterior : ∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length
  · have hcount := rank_primitive_power_exponent_lt_in_prefix_winner_middle_of_long_interior
        m n hm hn hbound r hr triangles hprev hnormal hproducts hset
        A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe b hb hnot N hpower hcyclic hN
            hinterior
    omega
  · exact rank_primitive_power_exponent_lt_in_prefix_winner_middle_of_no_long_interior
        m n hm hn hbound r hr triangles hprev hnormal hproducts hset
        A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hwinner hframe b hb hnot N hpower hcyclic hN
            hinterior

end BurnsideX.Proof
