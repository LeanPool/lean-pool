/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerNormalizedPeriodicFamily
public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementPeriodicCost

/-! # Short complements with an actual nonempty untouched tail -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: construct one protected periodic family and the actual paired
cut budget in the remaining nonempty-tail case. The SAME normalized U has
an actual current forty-fifth power in its cyclic core. A marker on the
retained arc supplies the positive overlap used in the guarded case. -/
theorem exists_short_complement_protected_splicing_of_cyclic_core_marker (m n : ℕ)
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
    (htail : u.length < D.toWord.length)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c) (hcrel : c ^ n ∈ relators n (r + 1))
    (hcoreMark : (List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically U.toWord) :
    ∃ C : FreeGroup (Fin m), RankGreedySplicingHypotheses m n r (by omega) U C D := by
  obtain ⟨C, K₀, M₀, W, Z, hfamily, hC, hCnon⟩ :=
    exists_rank_periodic_family_of_normalized_relator_turn m n hm hn hbound r
      (hprev r le_rfl).toRankHypotheses a D U hmark.relator hDnon hU
  have hperiodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord :=
    ⟨K₀, M₀, W, Z, hfamily⟩
  refine ⟨C, hperiodic, ?_⟩
  exact short_complement_periodic_family_paired_cut_cost m n hm hn hbound r hr
    triangles hprev hcore B A hB hnon X Y L u R N a J hmark hshort
    k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon hprefix
    U hU htail c hc hcrel hcoreMark
    C hperiodic hC hCnon

end BurnsideX.Proof
