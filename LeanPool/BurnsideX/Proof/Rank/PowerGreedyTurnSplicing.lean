/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerNearRelatorComplementBound
public import LeanPool.BurnsideX.Proof.Rank.PowerFractionalPositiveSplicing
public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementTailSplicing

/-! # Local simultaneous-turn splicing and the actual bounded alternatives

These Higher constructions still owe one coherent old-rank periodic family
and the paired-cut threshold-47 finite accounting. No generic rotation
surcharge is assumed by these local geometric ingredients.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: construct the actual local turn alternative. The protected
case retains one periodic family and the paired-cut threshold-47
estimate; the fallback concerns the SAME normalized U.
Neither old-quotient conjugacy nor opaque cyclic-cost descent is assumed. -/
theorem exists_short_greedy_splicing_geometry_of_long_positive_remainder (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (_hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (_hB : IsCyclicallyCanonical n r B)
    (_hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (_hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (_hb : b <+: a.toWord)
    (_hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : n + 15 ≤ k)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (_hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (_hposition : L.length = X.length + cut)
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hprefix : u <+: D.toWord)
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) :
    (∃ C : FreeGroup (Fin m),
      RankGreedySplicingHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  left
  obtain ⟨T, hT⟩ := hprefix
  have hDword : D.toWord = (List.replicate k a.toWord).flatten ++ (b ++ T) := by
    simpa only [hdecomp, List.append_assoc] using hT.symm
  exact exists_splicing_of_long_positive_prefix m n hm hn hbound r hr
    (fun j hj => (hprev j hj).toRankCoreHypotheses) a D U hmark.relator
      hD hDnon (b ++ T) k hk hDword hU

/-- Higher: construct the actual local turn alternative. The protected
case retains one periodic family and the paired-cut threshold-47
estimate; the fallback concerns the SAME normalized U.
Neither old-quotient conjugacy nor opaque cyclic-cost descent is assumed. -/
theorem exists_short_greedy_splicing_geometry_of_short_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : k < n + 15)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hposition : L.length = X.length + cut)
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hprefix : u <+: D.toWord)
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) :
    (∃ C : FreeGroup (Fin m),
      RankGreedySplicingHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  by_cases hwhole : D.toWord = u
  · right
    right
    rw [hU]
    have hperiod : D.toWord <+: (List.replicate J a.toWord).flatten := by
      rw [hwhole]
      exact hmark.fractional
    have hlower : ((n : ℚ) - 139) * (a.toWord.length : ℚ) < (D.toWord.length : ℚ) := by
      rw [hwhole]
      have hle : ((n : ℚ) - 139) * (a.toWord.length : ℚ) ≤
          ((n : ℚ) - 138) * (a.toWord.length : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact hle.trans_lt hmark.large
    have hupper : D.toWord.length ≤ (n + 139) * a.toWord.length := by
      rw [hwhole]
      have hlen : u.length = k * a.toWord.length + b.length := by
        rw [hdecomp, List.length_append, PowerRemainder.length_flatten_replicate]
      have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ n + 139 by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    simpa only [Nat.add_sub_cancel] using
      not_hasLargeRankPower_normalized_near_relator_complement m n hm hn hbound
        (r + 1) (by omega) triangles (fun j hj => hprev j (by omega))
          a D hmark.relator J hperiod hlower hupper
  · have htail : u.length < D.toWord.length := by
      have hle := hprefix.length_le
      by_contra hnot
      obtain ⟨T, hT⟩ := hprefix
      have hlength := congrArg List.length hT
      simp only [List.length_append] at hlength
      have hTzero : T = [] := List.length_eq_zero_iff.mp (by omega)
      apply hwhole
      simpa only [hTzero, List.append_nil] using hT.symm
    exact exists_short_greedy_splicing_geometry_of_short_complement_with_nonempty_tail
      m n hm hn hbound r hr triangles hprev hcore B A hB hnon X Y L u R N a J
        hmark hshort k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon hprefix U hU htail

/-- Higher: construct the actual local turn alternative. The protected
case retains one periodic family and the paired-cut threshold-47
estimate; the fallback concerns the SAME normalized U.
Neither old-quotient conjugacy nor opaque cyclic-cost descent is assumed. -/
theorem exists_fractional_greedy_splicing_geometry (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hlong : B.toWord.length < u.length)
    (k : ℕ) (D : FreeGroup (Fin m)) (hDsource : D = FreeGroup.mk (B.toWord.rotate k))
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hperiod : D.toWord <+: (List.replicate J a.toWord).flatten)
    (hlarge : ((n : ℚ) - 139) * (a.toWord.length : ℚ) < (D.toWord.length : ℚ))
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) :
    (∃ C : FreeGroup (Fin m),
      RankGreedySplicingHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  by_cases hbounded : D.toWord.length ≤ (n + 139) * a.toWord.length
  · right
    right
    rw [hU]
    have hsmall := not_hasLargeRankPower_normalized_near_relator_complement m n hm hn
      hbound (r + 1) (by omega) triangles
        (fun j hj => hprev j (by simpa only [Nat.add_sub_cancel] using hj))
        a D hmark.relator J hperiod hlarge hbounded
    simpa only [Nat.add_sub_cancel] using hsmall
  · exact exists_long_positive_fractional_greedy_splicing_geometry m n hm hn hbound
      r hr triangles hprev hcore B A hB hnon X Y L u R N a J hmark hlong
        k D hDsource hD hDnon hperiod hlarge U hU (by omega)
end BurnsideX.Proof
