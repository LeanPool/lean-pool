/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.OriginalFamilyPassiveReserve
public import LeanPool.BurnsideX.Proof.Turns.ConsecutiveFamily
public import LeanPool.BurnsideX.Proof.Turns.FamilyCoherence
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # Constructing certification's coherent marked family from its enumeration -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The narrow winner-source bound supplies the wider preparation-source
bound without changing either reserve convention. -/
theorem not_hasLargeRankPower_preparation_of_winner_bound
    {m n r : ℕ} {A : FreeGroup (Fin m)}
    (h : ¬HasLargeRankPower n r ((n : ℚ) - 123) A) :
    ¬HasLargeRankPower n r ((n : ℚ) - 122) A := fun hlarge =>
  h (hlarge.mono_threshold (sub_le_sub_left
    (show (122 : ℚ) ≤ 123 from Nat.cast_le.mpr (Nat.le_succ 122)) (n : ℚ)))

/-- Original labels are literal occurrences in the source word. A sharper
source cap therefore sharpens their bounds independently of the reserve
used to construct the whole preparation family. -/
theorem RankCertificationFamilyHypotheses.original_length_le_of_source_bound
    {m n r N c : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {lCaps rCaps : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots words
      occ roots lCaps rCaps sideOcc sideRoots)
    (hn : 0 < n) (hr : 0 < r) (hc : c ≤ n)
    (hBound : ¬HasLargeRankPower n r ((n : ℚ) - c) A) (j : Fin N) :
    (occ ∅ j).2.1.length ≤ (n - c) * lengths j := by
  have hj : j ∈ (Finset.univ : Finset (Fin N)) \ ∅ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩
  have hstage := h.stage ∅
  have hmax : IsMaximalRankOccurrence n r A (occ ∅ j).1 (occ ∅ j).2.1 (occ ∅ j).2.2 :=
    h.source ▸ hstage.maximal j hj
  obtain ⟨K, hK⟩ := hstage.fractional j hj
  have hle := hmax.length_le_of_not_hasLargeRankPower n r hn hr ((n : ℚ) - c)
    A (occ ∅ j).1 (occ ∅ j).2.1 (occ ∅ j).2.2 (roots ∅ j)
    (hstage.relator j hj) K hK hBound
  rw [hstage.period_length j hj, ← Nat.cast_sub hc, ← Nat.cast_mul] at hle
  exact Nat.cast_le.mp hle

/-- Build all finite subset words and both orientations of every marked
side from a complete ordered enumeration. Every field is proved using the
preceding-rank hypotheses; no current-rank normalization is assumed. -/
theorem exists_rank_certification_family (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) (N : ℕ)
    (occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : Fin N → FreeGroup (Fin m))
    (hdata : ∀ i, IsMaximalRankOccurrence n r A (occ i).1 (occ i).2.1 (occ i).2.2 ∧
      roots i ^ n ∈ relators n r ∧ ∃ K : ℕ,
        (occ i).2.1 <+: (List.replicate K (roots i).toWord).flatten ∧
          78 * (roots i).toWord.length ≤ (occ i).2.1.length ∧
          (occ i).2.1.length ≤ (n - 122) * (roots i).toWord.length)
    (hordered : StrictMono (fun i => (occ i).1.length))
    (hcomplete : Set.range occ = {t | IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2 ∧
      ∃ a : FreeGroup (Fin m), a ^ n ∈ relators n r ∧ ∃ K : ℕ,
        t.2.1 <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ t.2.1.length})
    (E : Fin N → Fin N → Prop) [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) :
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
      RankCertificationFamilyHypotheses m n r N A E (fun i => (roots i).toWord.length)
        cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots := by
  obtain ⟨cores, coreRoots, leftCaps, rightCaps, hbase⟩ :=
    exists_initial_consecutive_rank_turn_family m n hm hn hbound r hr hprev A hA occ roots
      hdata hordered E hE
  obtain ⟨words, familyOcc, familyRoots, familyLeft, familyRight,
    hwords, hocc, hroots, _, _, hstage, hface⟩ :=
    exists_coherent_rank_turn_family m n hm hn hbound r hr hprev hbase
  obtain ⟨sideOcc, sideRoots, hsides⟩ := exists_rank_turn_family_sides m n hm hn hbound r hr hprev
    words familyOcc familyRoots familyLeft familyRight hstage
      (fun T hT i hi => (hface T hT i hi).2.1)
  refine ⟨cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight, sideOcc,
      sideRoots, {
    source := hwords
    graph := hE
    ordered := by simpa only [hocc] using hordered
    complete := by simpa only [hocc] using hcomplete
    original_bounds := ?_
    stage := fun T => hstage T (Finset.subset_univ T)
    face := fun T => hface T (Finset.subset_univ T)
    sides := fun T i => hsides T (Finset.subset_univ T) i (Finset.mem_univ i) }⟩
  intro i
  obtain ⟨_, _, _, _, hlo, hhi⟩ := hdata i
  simpa only [hocc] using And.intro hlo hhi

theorem family_passive_middle_upper {m n r N : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {lCaps rCaps : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots words
      occ roots lCaps rCaps sideOcc sideRoots)
    (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T) :
    (occ T j).2.1.length ≤ (n - 61) * lengths j := by
  apply bare_wide_passive_upper_at_any_corner hm hn hbound hr hprev
    (fun U => ?_) (fun U i hi => (h.face U i hi).2)
    (fun i j => (h.graph i j).trans ?_) j T hj (h.original_bounds j).2
  · let hs := h.stage U
    exact ⟨hs.canonical, hs.symmetric, hs.irrefl, hs.degree_bound, hs.maximal, hs.relator,
      hs.fractional, hs.period_length, hs.ordered, hs.core_decomposition, hs.sixteen_periods,
      hs.upper_le_n_sub_fortysix, hs.fortyseven_periods_of_adj⟩
  · simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

end BurnsideX.Proof
