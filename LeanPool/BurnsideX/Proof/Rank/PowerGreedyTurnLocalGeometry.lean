/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyTurnSplicing

/-! # Actual protected and bounded local configurations of the cyclic greedy turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: construct the actual local turn alternative. The protected
case retains one periodic family and separate threshold-47 splicing
and rotation budgets; the fallback concerns the SAME normalized U.
Neither old-quotient conjugacy nor opaque cyclic-cost descent is assumed. -/
theorem exists_short_greedy_turn_geometry_of_long_positive_remainder (m n : ℕ)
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
    (hk : n + 15 ≤ k)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hposition : L.length = X.length + cut)
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hprefix : u <+: D.toWord)
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) :
    (∃ C : FreeGroup (Fin m),
      RankGreedyProtectedCoreHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  rcases exists_short_greedy_splicing_geometry_of_long_positive_remainder
      m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk cut D
      hDsource hposition hD hDnon hprefix U hU with ⟨C, hsplice⟩ | hfallback
  · exact Or.inl ⟨C, hsplice.to_protected_core⟩
  · exact Or.inr hfallback

/-- Higher: construct the actual local turn alternative. The protected
case retains one periodic family and separate threshold-47 splicing
and rotation budgets; the fallback concerns the SAME normalized U.
Neither old-quotient conjugacy nor opaque cyclic-cost descent is assumed. -/
theorem exists_short_greedy_turn_geometry_of_short_complement (m n : ℕ)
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
      RankGreedyProtectedCoreHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  rcases exists_short_greedy_splicing_geometry_of_short_complement
      m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk cut D
      hDsource hposition hD hDnon hprefix U hU with ⟨C, hsplice⟩ | hfallback
  · exact Or.inl ⟨C, hsplice.to_protected_core⟩
  · exact Or.inr hfallback

/-- Higher: construct the actual local turn alternative. The protected
case retains one periodic family and separate threshold-47 splicing
and rotation budgets; the fallback concerns the SAME normalized U.
Neither old-quotient conjugacy nor opaque cyclic-cost descent is assumed. -/
theorem exists_fractional_greedy_turn_geometry (m n : ℕ)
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
      RankGreedyProtectedCoreHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  rcases exists_fractional_greedy_splicing_geometry
      m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hlong k D hDsource hD hDnon hperiod hlarge U hU with ⟨C,
          hsplice⟩ | hfallback
  · exact Or.inl ⟨C, hsplice.to_protected_core⟩
  · exact Or.inr hfallback

end BurnsideX.Proof
