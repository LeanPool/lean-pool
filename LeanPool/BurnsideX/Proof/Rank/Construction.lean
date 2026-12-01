/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorConstruction

/-!
# Rank: Construction

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The initial internal invariant has no rank-one side obligation yet. -/
theorem exists_rankConstructionHypotheses_zero (m n : ℕ) :
    ∃ triangles, RankConstructionHypotheses m n 0 triangles := by
  obtain ⟨triangles, hzero⟩ := exists_rankHypotheses_zero m n
  refine ⟨triangles, { toRankHypotheses := hzero, rankOne_sides := ?_ }⟩
  intro hr
  omega

/-- Extend the selected construction, preserving its prefix and proved
rank-one provenance. The positive step is assembled over the explicitly named
normalization, geometry and eventual-power ingredients in `SuccessorConstruction`.
Their Higher proofs remain unfinished; this induction assembly is complete. -/
theorem exists_rankConstructionHypotheses_extend (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles) :
    ∃ next, (∀ i, i ≤ r → next i = triangles i) ∧
      ∀ i, i ≤ r + 1 → RankConstructionHypotheses m n i next := by
  by_cases hr : r = 0
  · subst r
    obtain ⟨next, hnextzero, hnext, hshape⟩ := exists_rankHypotheses_one_extend
      m n hm hn hbound triangles (hprev 0 le_rfl).toRankHypotheses
    refine ⟨next, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact hnextzero
    · intro i hi
      refine {
        toRankHypotheses := hnext i hi
        rankOne_sides := ?_ }
      intro _
      exact hshape
  · exact exists_rankConstructionHypotheses_succ_extend m n hm hn hbound r (Nat.pos_of_ne_zero hr)
      triangles hprev

/-- Simultaneous realization follows from the proved initial stage, the
positive-rank construction, and compatible-prefix dependent choice. The
substantial successor ingredients remain explicit Higher obligations. -/
theorem exists_rankHypotheses (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) :
    ∃ triangles, ∀ r, RankHypotheses m n r triangles := by
  obtain ⟨triangles, h⟩ := exists_prefix_limit (RankConstructionHypotheses m n)
    (fun _ _ _ hfg h => h.congr_upto hfg) (exists_rankConstructionHypotheses_zero m n)
    (fun r f hf => exists_rankConstructionHypotheses_extend m n hm hn hbound r f hf)
  exact ⟨triangles, fun r => (h r).toRankHypotheses⟩

end BurnsideX.Proof
