/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface
public import LeanPool.BurnsideX.Proof.Turns.DesignatedComplement

/-! # Marked original and complementary sides at every finite-family corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A coherent family of unturned occurrences determines actual marked sides
for every label at every corner, including labels already processed. Opposite
faces are linked by the exact inverse turn and both complement budgets. -/
theorem exists_rank_turn_family_sides {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    (words : Finset ι → FreeGroup (Fin m))
    (familyOcc : Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset ι → ι → FreeGroup (Fin m))
    (familyLeft familyRight : Finset ι → ι → List (Fin m × Bool))
    (hfamily : ∀ T ⊆ S, RankTurnFamilyHypotheses m n r E (S \ T) lengths cores coreRoots
      (words T) (familyOcc T) (familyRoots T) (familyLeft T) (familyRight T))
    (hface : ∀ T ⊆ S, ∀ i ∈ S \ T, words (insert i T) = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc T i).1 * (familyRoots T i ^ n)⁻¹ *
        FreeGroup.mk (familyOcc T i).2.1 * FreeGroup.mk (familyOcc T i).2.2)) :
    ∃ sideOcc : Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset ι → ι → FreeGroup (Fin m),
      ∀ T ⊆ S, ∀ i ∈ S, RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots
        T i (sideOcc T i) (sideRoots T i) := by
  classical
  have hchoose : ∀ T : Finset ι, ∀ i : ι,
      ∃ occ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ root : FreeGroup (Fin m), T ⊆ S → i ∈ S →
        RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots T i occ root := by
    intro T i
    by_cases hT : T ⊆ S
    · by_cases hiS : i ∈ S
      · by_cases hiT : i ∈ T
        · have hU : T.erase i ⊆ S := (Finset.erase_subset i T).trans hT
          have hiU : i ∈ S \ T.erase i := Finset.mem_sdiff.mpr ⟨hiS, Finset.notMem_erase i T⟩
          have hstage := hfamily (T.erase i) hU
          obtain ⟨K, hu⟩ := hstage.fractional i hiU
          obtain ⟨B, M, v, R, b, J, _, hforward, hmax, hb, hblen, hv,
            hvlong, hbudgetLo, hbudgetHi, hinverse, _⟩ := exists_designated_rank_complement
              m n hm hn hbound r hr hprev (words (T.erase i)) (familyRoots (T.erase i) i)
              hstage.canonical (hstage.relator i hiU)
              (familyOcc (T.erase i) i).1 (familyOcc (T.erase i) i).2.1
              (familyOcc (T.erase i) i).2.2 K (hstage.maximal i hiU) hu
              (hstage.sixteen_periods hiU) (hstage.upper_le_n_sub_fortysix hiU)
          have hBT : B = words T := hforward.trans (by
            simpa only [Finset.insert_erase hiT] using (hface (T.erase i) hU i hiU).symm)
          have hlength := hstage.period_length i hiU
          refine ⟨(M, v, R), b, fun _ _ => ?_⟩
          refine {
            canonical := (hfamily T hT).canonical
            maximal := by
              change IsMaximalRankOccurrence n r (words T) M v R
              simpa only [hBT] using hmax
            relator := hb
            fractional := ⟨J, hv⟩
            period_length := hblen.trans hlength
            lower := by simpa only [hlength] using hvlong
            output := by
              change words (if i ∈ T then T.erase i else insert i T) =
                rankCanonicalForm n (r - 1)
                  (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk R)
              simpa only [ite_eq_left hiT] using hinverse
            unprocessed := fun hnot => False.elim (hnot hiT)
            processed := fun _ => ?_ }
          simpa only [hlength] using And.intro hbudgetLo hbudgetHi
        · have hiActive : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hiS, hiT⟩
          have hstage := hfamily T hT
          refine ⟨familyOcc T i, familyRoots T i, fun _ _ => ?_⟩
          exact {
            canonical := hstage.canonical
            maximal := hstage.maximal i hiActive
            relator := hstage.relator i hiActive
            fractional := hstage.fractional i hiActive
            period_length := hstage.period_length i hiActive
            lower := by
              simpa only [hstage.period_length i hiActive] using hstage.sixteen_periods hiActive
            output := by
              change words (if i ∈ T then T.erase i else insert i T) =
                rankCanonicalForm n (r - 1)
                  (FreeGroup.mk (familyOcc T i).1 * (familyRoots T i ^ n)⁻¹ *
                    FreeGroup.mk (familyOcc T i).2.1 * FreeGroup.mk (familyOcc T i).2.2)
              simpa only [ite_eq_right hiT] using hface T hT i hiActive
            unprocessed := fun _ => ⟨rfl, rfl⟩
            processed := fun hi => False.elim (hiT hi) }
      · exact ⟨familyOcc T i, familyRoots T i, fun _ hi => False.elim (hiS hi)⟩
    · exact ⟨familyOcc T i, familyRoots T i, fun hyes _ => False.elim (hT hyes)⟩
  choose sideOcc sideRoots hside using hchoose
  exact ⟨sideOcc, sideRoots, fun T hT i hi => hside T i hT hi⟩

end BurnsideX.Proof
