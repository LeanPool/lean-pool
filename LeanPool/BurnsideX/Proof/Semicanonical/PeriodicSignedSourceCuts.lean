/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicBridgeCuts
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicCertificationCubeRows

/-! # Actual bridges feeding the signed periodic neighbour construction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Construct the common bridge from actual translated source positions.
The bridge begins at the left mark's END and ends at the right mark's
prescribed source31 cut. Maximal overlap places these cuts in order even
when the two original marks overlap. -/
theorem exists_certification_common_periodic_source_bridge
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (i j : Bool → Fin J) (horder : ∀ t, i t < j t)
    (b : FreeGroup (Fin m)) (u z : List (Fin m × Bool))
    (hRootJ : ∀ t, familyRoots ∅ (j t) = b)
    (hBodyI : ∀ t, (familyOcc ∅ (i t)).2.1 = u)
    (hBodyJ : ∀ t, (familyOcc ∅ (j t)).2.1 = z)
    (hLeft : ∀ t, P.length < (familyOcc ∅ (i t)).1.length)
    (hRight : ∀ t, (familyOcc ∅ (j t)).1.length + z.length < P.length + N * a.toWord.length)
    (hShiftI : (familyOcc ∅ (i true)).1.length = (familyOcc ∅ (i false)).1.length + a.toWord.length)
    (hShiftJ : (familyOcc ∅ (j true)).1.length = (familyOcc ∅ (j false)).1.length +
        a.toWord.length) :
    ∃ bridge : List (Fin m × Bool), ∀ t, (familyOcc ∅ (i t)).2.2 =
      bridge ++ z.drop (31 * b.toWord.length) ++ (familyOcc ∅ (j t)).2.2 := by
  have hactive (k : Fin J) : k ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmaxI (t : Bool) : IsMaximalRankOccurrence n r A (familyOcc ∅ (i t)).1 u
      (familyOcc ∅ (i t)).2.2 := by
    simpa only [hFamily.source, hBodyI t] using (hFamily.stage ∅).maximal (i t) (hactive _)
  have hmaxJ (t : Bool) : IsMaximalRankOccurrence n r A (familyOcc ∅ (j t)).1 z
      (familyOcc ∅ (j t)).2.2 := by
    simpa only [hFamily.source, hBodyJ t] using (hFamily.stage ∅).maximal (j t) (hactive _)
  have hb : b ^ n ∈ relators n r := by
    simpa only [hRootJ false] using (hFamily.stage ∅).relator (j false) (hactive _)
  obtain ⟨K, hperiod⟩ := (hFamily.stage ∅).fractional (j false) (hactive _)
  have hz : z <+: (List.replicate K b.toWord).flatten := by
    simpa only [hRootJ false, hBodyJ false] using hperiod
  have hbLength : b.toWord.length = lengths (j false) := by
    simpa only [hRootJ false] using (hFamily.stage ∅).period_length (j false) (hactive _)
  have hlong : 78 * b.toWord.length ≤ z.length := by
    simpa only [hbLength, hBodyJ false] using (hFamily.original_bounds (j false)).1
  obtain ⟨reserve, hzGuard, _hreserve⟩ := exists_fixed_original_periodic_guard b.toWord z K hz hlong
  have hzDrop : z = (List.replicate 31 b.toWord).flatten ++ z.drop (31 * b.toWord.length) := by
    have hdrop : z.drop (31 * b.toWord.length) = (List.replicate 16 b.toWord).flatten ++
        reserve := by
      rw [hzGuard]
      simpa only [List.append_assoc, PowerRemainder.length_flatten_replicate] using
        (List.drop_left (l₁ := (List.replicate 31 b.toWord).flatten)
          (l₂ := (List.replicate 16 b.toWord).flatten ++ reserve))
    rw [hdrop]
    simpa only [List.append_assoc] using hzGuard
  let first := fun t => (familyOcc ∅ (i t)).1 ++ u
  let last := fun t => (familyOcc ∅ (j t)).1 ++ (List.replicate 31 b.toWord).flatten
  have hwordI (t : Bool) : A.toWord = first t ++ (familyOcc ∅ (i t)).2.2 :=
    ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hmaxI t)).2.1
  have hwordJ (t : Bool) : A.toWord = last t ++ z.drop (31 * b.toWord.length) ++
      (familyOcc ∅ (j t)).2.2 := by
    have hw := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hmaxJ t)).2.1
    rw [hzDrop] at hw
    simpa only [last, List.append_assoc] using hw
  have hcutsOrder (t : Bool) : (first t).length ≤ (last t).length := by
    obtain ⟨KI, hI⟩ := (hFamily.stage ∅).fractional (i t) (hactive _)
    have hIperiod : u <+: (List.replicate KI (familyRoots ∅ (i t)).toWord).flatten := by
      simpa only [hBodyI t] using hI
    have hbound := ((hmaxI t).end_le_start_add_sixteen m n hm hn hbound r hr hprev A
      (familyOcc ∅ (i t)).1 u (familyOcc ∅ (i t)).2.2
      (familyOcc ∅ (j t)).1 z (familyOcc ∅ (j t)).2.2 (hmaxJ t)
      (familyRoots ∅ (i t)) b ((hFamily.stage ∅).relator (i t) (hactive _)) hb
      KI K hIperiod hz (hFamily.ordered (horder t))).2
    simp only [first, last, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨bridge, hbridge⟩ := exists_common_periodic_bridge_between_prefix_cuts
    A.toWord P (List.replicate N a.toWord).flatten Q a.toWord.length hword
    (hasPeriod_flatten_replicate _ _) first last
    (fun t => ⟨(familyOcc ∅ (i t)).2.2, (hwordI t).symm⟩)
    (fun t => ⟨z.drop (31 * b.toWord.length) ++ (familyOcc ∅ (j t)).2.2,
      by simpa only [List.append_assoc] using (hwordJ t).symm⟩) hcutsOrder
    (fun t => by have := hLeft t; simp only [first, List.length_append]; omega)
    (fun t => by
      have := hRight t
      have hzlen := congrArg List.length hzDrop
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hzlen
      simp only [last, List.length_append, PowerRemainder.length_flatten_replicate]
      omega)
    (by simp only [first, List.length_append]; omega)
    (by simp only [last, List.length_append]; omega)
  refine ⟨bridge, ?_⟩
  intro t
  apply List.append_cancel_left (as := first t)
  have hw := (hwordI t).symm.trans (hwordJ t)
  simpa only [← hbridge t, List.append_assoc] using hw

/-- Actual translated original triples construct their own bridge cuts and
boundary letters. The right neighbour may continue beyond the displayed
power: only its actual starting cut is used for the bridge. -/
theorem rank_certification_eight_corners_of_physical_translates
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    (periodRoot : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N periodRoot.toWord).flatten ++ Q)
    (i j k : Bool → Fin J) (hcoverLeft : ∀ t, i t ⋖ j t) (hcoverRight : ∀ t, j t ⋖ k t)
    (a b c : FreeGroup (Fin m)) (u z : List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots ∅ (i t) = a)
    (hRootJ : ∀ t, familyRoots ∅ (j t) = b)
    (hRootK : ∀ t, familyRoots ∅ (k t) = c)
    (hBodyI : ∀ t, (familyOcc ∅ (i t)).2.1 = u)
    (hBodyJ : ∀ t, (familyOcc ∅ (j t)).2.1 = z)
    (hLeft : ∀ t, P.length < (familyOcc ∅ (i t)).1.length)
    (hRight : ∀ t, (familyOcc ∅ (j t)).1.length + z.length <
      P.length + N * periodRoot.toWord.length)
    (hKRight : ∀ t, (familyOcc ∅ (k t)).1.length ≤ P.length + N * periodRoot.toWord.length)
    (hShiftI : (familyOcc ∅ (i true)).1.length =
      (familyOcc ∅ (i false)).1.length + periodRoot.toWord.length)
    (hShiftJ : (familyOcc ∅ (j true)).1.length =
      (familyOcc ∅ (j false)).1.length + periodRoot.toWord.length)
    (hShiftK : (familyOcc ∅ (k true)).1.length =
      (familyOcc ∅ (k false)).1.length + periodRoot.toWord.length) :
    ∀ l own q, cost (j false) l own q = cost (j true) l own q := by
  have hactive (p : Fin J) : p ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax (p : Fin J) : IsMaximalRankOccurrence n r A
      (familyOcc ∅ p).1 (familyOcc ∅ p).2.1 (familyOcc ∅ p).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal p (hactive p)
  have hMaxJ (t : Bool) : IsMaximalRankOccurrence n r A (familyOcc ∅ (j t)).1 z
      (familyOcc ∅ (j t)).2.2 := by simpa only [hBodyJ t] using hmax (j t)
  have hJLeft (t : Bool) : P.length < (familyOcc ∅ (j t)).1.length :=
    (hLeft t).trans (hFamily.ordered (hcoverLeft t).lt)
  have hWordJ (t : Bool) : A.toWord = (familyOcc ∅ (j t)).1 ++ z ++ (familyOcc ∅ (j t)).2.2 :=
    ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hMaxJ t)).2.1
  have hb : b ^ n ∈ relators n r := by
    simpa only [hRootJ false] using (hFamily.stage ∅).relator (j false) (hactive _)
  have hc : c ^ n ∈ relators n r := by
    simpa only [hRootK false] using (hFamily.stage ∅).relator (k false) (hactive _)
  obtain ⟨KJ, hFracJ⟩ := (hFamily.stage ∅).fractional (j false) (hactive _)
  have hz : z <+: (List.replicate KJ b.toWord).flatten := by
    simpa only [hRootJ false, hBodyJ false] using hFracJ
  have hBLength : b.toWord.length = lengths (j false) := by
    simpa only [hRootJ false] using (hFamily.stage ∅).period_length (j false) (hactive _)
  have hzLong : 78 * b.toWord.length ≤ z.length := by
    simpa only [hBodyJ false, ← hBLength] using (hFamily.original_bounds (j false)).1
  obtain ⟨reserve, hzGuard, hReserve⟩ := exists_fixed_original_periodic_guard b.toWord z KJ hz
      hzLong
  obtain ⟨bridgeLeft, hBridgeLeft⟩ := exists_certification_common_periodic_source_bridge
    hm hn hbound hr hprev hFamily periodRoot P Q N hword i j (fun t => (hcoverLeft t).lt)
    b u z hRootJ hBodyI hBodyJ hLeft hRight hShiftI hShiftJ
  let first := fun t => (familyOcc ∅ (j t)).1 ++
    (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten
  let last := fun t => (familyOcc ∅ (k t)).1
  have hCutWordJ (t : Bool) : A.toWord = first t ++ reserve ++ (familyOcc ∅ (j t)).2.2 := by
    simpa only [first, hzGuard, List.append_assoc] using hWordJ t
  have hFirstLast (t : Bool) : (first t).length ≤ (last t).length := by
    obtain ⟨KK, hFracK⟩ := (hFamily.stage ∅).fractional (k t) (hactive _)
    have hKperiod : (familyOcc ∅ (k t)).2.1 <+: (List.replicate KK c.toWord).flatten := by
      simpa only [hRootK t] using hFracK
    have he := ((hMaxJ t).end_le_start_add_sixteen m n hm hn hbound r hr hprev A
      (familyOcc ∅ (j t)).1 z (familyOcc ∅ (j t)).2.2
      (familyOcc ∅ (k t)).1 (familyOcc ∅ (k t)).2.1 (familyOcc ∅ (k t)).2.2
      (hmax (k t)) b c hb hc KJ KK hz hKperiod (hFamily.ordered (hcoverRight t).lt)).1
    have hzlen := congrArg List.length hzGuard
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hzlen
    simp only [first, last, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨bridgeRight, hBridgeRight⟩ := exists_common_periodic_bridge_between_prefix_cuts
    A.toWord P (List.replicate N periodRoot.toWord).flatten Q periodRoot.toWord.length hword
    (hasPeriod_flatten_replicate _ _) first last
    (fun t => ⟨reserve ++ (familyOcc ∅ (j t)).2.2,
      by simpa only [List.append_assoc] using (hCutWordJ t).symm⟩)
    (fun t => ⟨(familyOcc ∅ (k t)).2.1 ++ (familyOcc ∅ (k t)).2.2,
      by simpa only [last, List.append_assoc] using
        (((isMaximalRankOccurrence_iff n r A _ _ _).mp (hmax (k t))).2.1).symm⟩)
    hFirstLast
    (fun t => by have := hJLeft t; simp only [first, List.length_append]; omega)
    (by simpa only [last, PowerRemainder.length_flatten_replicate] using hKRight)
    (by simp only [first, List.length_append]; omega)
    (by simpa only [last] using hShiftK)
  have hBoundary := periodic_literal_mark_boundary_letters_eq A.toWord P
    (List.replicate N periodRoot.toWord).flatten Q z periodRoot.toWord.length hword
    (hasPeriod_flatten_replicate _ _) (fun t => (familyOcc ∅ (j t)).1)
    (fun t => (familyOcc ∅ (j t)).2.2) hWordJ hJLeft
    (by simpa only [PowerRemainder.length_flatten_replicate] using hRight) hShiftJ
  exact rank_certification_periodic_eight_measure_corners_eq hm hn hbound hr hprev hFamily hNarrow
      hSigned
    hTables i j k hcoverLeft hcoverRight a b c u z reserve bridgeLeft bridgeRight
    hRootI hRootJ hRootK hBodyI hBodyJ hzGuard hReserve hBridgeLeft
    (fun t => by simpa only [first, last, List.append_assoc] using (hBridgeRight t).symm)
    (fun t => (hBoundary.1 t).2) hBoundary.2.2 hBoundary.2.1

end BurnsideX.Proof
