/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementProtectedSplicing

/-! # Short complements with an actual nonempty untouched tail -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: the selected short-complement turn has a strict untouched
tail. Split the protected simultaneous splicing and bounded two-triangle
output using that actual tail, retaining ONE old periodic family and the
paired physical-cut estimate. The whole-period endpoint is handled separately;
no freeness of concatenated correcting caps is asserted. -/
theorem exists_short_greedy_splicing_geometry_of_short_complement_with_nonempty_tail (m n : ℕ)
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
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (htail : u.length < D.toWord.length) :
    (∃ C : FreeGroup (Fin m),
      RankGreedySplicingHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  classical
  by_cases hfree : ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord
  · exact Or.inr (Or.inl hfree)
  have hmarker : ∃ c : FreeGroup (Fin m), IsPrimitive c ∧ c ^ n ∈ relators n (r + 1) ∧
      (List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord := by
    by_contra hnone
    apply hfree
    intro c hc hcrel hsub
    exact hnone ⟨c, hc, hcrel, hsub⟩
  obtain ⟨c, hc, hcrel, hcoreMark⟩ := hmarker
  exact Or.inl (exists_short_complement_protected_splicing_of_cyclic_core_marker
    m n hm hn hbound r hr triangles hprev hcore B A hB hnon X Y L u R N a J
    hmark hshort k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon hprefix
    U hU htail c hc hcrel hcoreMark)

end BurnsideX.Proof
