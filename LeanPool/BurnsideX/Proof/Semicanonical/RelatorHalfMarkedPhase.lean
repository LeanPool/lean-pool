/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PhasedTraceExtension
public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfPhasedTrace
public import LeanPool.BurnsideX.Proof.Semicanonical.RankTwoHalfPhasedTrace

/-! # The actual surviving half-relator mark and its old quotient phase -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: retain enough of the raw half to choose an actual maximal
occurrence in its old normalization, with the conjugated relator at THAT
cut equal to the original R in the OLD quotient. The phase equation is
substantive geometric data; equality of root lengths alone cannot supply it. -/
theorem exists_current_relator_half_marked_old_phase (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n s) (hne : R ≠ 1)
    (hword : R.toWord = U.toWord ++ V.toWord)
    (hUhalf : 2 * U.toWord.length ≤ R.toWord.length + 1)
    (hVhalf : 2 * V.toWord.length ≤ R.toWord.length + 1) :
    ∃ L u T : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      IsMaximalRankOccurrence n s (rankCanonicalForm n (s - 1) U) L u T ∧
      a ^ n ∈ relators n s ∧ u <+: (List.replicate K a.toWord).flatten ∧
      (15 : ℚ) * a.toWord.length ≤ u.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j))
          (FreeGroup.mk L * a ^ n * (FreeGroup.mk L)⁻¹) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) R := by
  have hseed : ∃ P z T : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      (rankCanonicalForm n (s - 1) U).toWord = P ++ z ++ T ∧
      a ^ n ∈ relators n s ∧ z <+: (List.replicate K a.toWord).flatten ∧
      16 * a.toWord.length ≤ z.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j))
          (FreeGroup.mk P * a ^ n * (FreeGroup.mk P)⁻¹) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) R := by
    by_cases hs2 : s = 2
    · subst s
      exact exists_rank_two_half_phased_trace n hn hbound R U V hR hword hVhalf
    · exact exists_current_relator_half_phased_trace m n hm hn hbound s (by omega)
        triangles hprev R U V hR hne hword hUhalf hVhalf
  obtain ⟨P, z, T, a, K, htrace, ha, hz, hlo, hphase⟩ := hseed
  obtain ⟨L, u, T', b, J, hmax, hb, hu, hmeasure, hsame⟩ :=
    exists_maximal_rank_trace_with_same_conjugated_power m n hm hn hbound s (by omega)
      (fun i hi => (hprev i hi).toRankCoreHypotheses)
      (rankCanonicalForm n (s - 1) U) a P z T htrace ha K hz hlo
  refine ⟨L, u, T', b, J, hmax, hb, hu, hmeasure, ?_⟩
  rw [hsame]
  exact hphase

end BurnsideX.Proof
