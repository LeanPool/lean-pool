/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyTurnLocalGeometry
public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyCoreAssembly

/-! # Actual old-quotient cores and cyclic estimates of the local greedy turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: for the actual positioned cyclic cut, construct an old-quotient
cyclic core of the raw inverse-relator turn. Retain independent cyclic descent
and the exact 169 fallback. Cost is compared with the ORIGINAL B. Current
quotient conjugacy is deduced separately by killing the inserted relator. -/
theorem exists_short_greedy_old_turn_core_of_long_positive_remainder (m n : ℕ)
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
    (hprefix : u <+: D.toWord) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) ((a ^ n)⁻¹ * D))
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  let U := rankCanonicalForm n r ((a ^ n)⁻¹ * D)
  have hgeometry := exists_short_greedy_turn_geometry_of_long_positive_remainder
    m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon
          hprefix U rfl
  exact exists_old_greedy_core_of_local_geometry m n hm hn hbound r triangles
    (hprev r le_rfl).toRankCoreHypotheses B D a cut U hB.cyclicallyReduced hDsource hDnon
        hmark.relator rfl 169 hgeometry

/-- Higher: for the actual positioned cyclic cut, construct an old-quotient
cyclic core of the raw inverse-relator turn. Retain independent cyclic descent
and the exact 169 fallback. Cost is compared with the ORIGINAL B. Current
quotient conjugacy is deduced separately by killing the inserted relator. -/
theorem exists_short_greedy_old_turn_core_of_short_complement (m n : ℕ)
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
    (hprefix : u <+: D.toWord) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) ((a ^ n)⁻¹ * D))
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  let U := rankCanonicalForm n r ((a ^ n)⁻¹ * D)
  have hgeometry := exists_short_greedy_turn_geometry_of_short_complement
    m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon
          hprefix U rfl
  exact exists_old_greedy_core_of_local_geometry m n hm hn hbound r triangles
    (hprev r le_rfl).toRankCoreHypotheses B D a cut U hB.cyclicallyReduced hDsource hDnon
        hmark.relator rfl 169 hgeometry

/-- Higher: the whole-period fractional turn has the same old-quotient
core construction and the same 169 bound on the normalized complement.
The original marked configuration and original cyclic cost remain explicit.
No current-rank conjugacy or automatic bounded fallback is a premise. -/
theorem exists_fractional_greedy_old_turn_core (m n : ℕ)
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
    (hlarge : ((n : ℚ) - 139) * (a.toWord.length : ℚ) < (D.toWord.length : ℚ)) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) ((a ^ n)⁻¹ * D))
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  let U := rankCanonicalForm n r ((a ^ n)⁻¹ * D)
  have hgeometry := exists_fractional_greedy_turn_geometry
    m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hlong k D hDsource hD hDnon hperiod hlarge U rfl
  exact exists_old_greedy_core_of_local_geometry m n hm hn hbound r triangles
    (hprev r le_rfl).toRankCoreHypotheses B D a k U hB.cyclicallyReduced hDsource hDnon
        hmark.relator rfl 169 hgeometry

end BurnsideX.Proof
