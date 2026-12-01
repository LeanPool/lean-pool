/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicBridgeCuts
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedLeftNeighbour
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Right-neighbour agreement for translated initial scan marks -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Equal physical target marks with translated right neighbours have equal
unprocessed rows for both choices of that neighbour. The strict interior of
the target supplies its preceding letter, independently of any earlier mark. -/
theorem rank_certification_right_column_of_physical_translates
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
    (j k : Bool → Fin J) (hcoverRight : ∀ t, j t ⋖ k t)
    (b c : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hRootJ : ∀ t, familyRoots ∅ (j t) = b)
    (hRootK : ∀ t, familyRoots ∅ (k t) = c)
    (hBodyJ : ∀ t, (familyOcc ∅ (j t)).2.1 = z)
    (hJLeft : ∀ t, P.length < (familyOcc ∅ (j t)).1.length)
    (hRight : ∀ t, (familyOcc ∅ (j t)).1.length + z.length <
      P.length + N * periodRoot.toWord.length)
    (hKRight : ∀ t, (familyOcc ∅ (k t)).1.length ≤ P.length + N * periodRoot.toWord.length)
    (hShiftJ : (familyOcc ∅ (j true)).1.length =
      (familyOcc ∅ (j false)).1.length + periodRoot.toWord.length)
    (hShiftK : (familyOcc ∅ (k true)).1.length =
      (familyOcc ∅ (k false)).1.length + periodRoot.toWord.length) :
    ∀ q, cost (j false) false false q = cost (j true) false false q := by
  have hactive (p : Fin J) : p ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax (p : Fin J) : IsMaximalRankOccurrence n r A
      (familyOcc ∅ p).1 (familyOcc ∅ p).2.1 (familyOcc ∅ p).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal p (hactive p)
  have hMaxJ (t : Bool) : IsMaximalRankOccurrence n r A (familyOcc ∅ (j t)).1 z
      (familyOcc ∅ (j t)).2.2 := by simpa only [hBodyJ t] using hmax (j t)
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
  have hbLen (t : Bool) : b.toWord.length = lengths (j t) := by
    simpa only [hRootJ t] using (hFamily.stage ∅).period_length (j t) (hactive _)
  have hUpperK (t : Bool) : (familyOcc ∅ (k t)).2.1.length ≤ (n - 123) * c.toWord.length := by
    have hlen := (hFamily.stage ∅).period_length (k t) (hactive _)
    simpa only [← hlen, hRootK t] using hNarrow (k t)
  have hBody := rank_certification_left_neighbour_body_and_right_letter_eq_of_common_source_cut
    hm hn hbound hr hprev hFamily hSigned (fun _ => ∅) k j (by simp) (by simp)
    (fun t => (hcoverRight t).lt) c b hb (List.replicate 31 b.toWord).flatten bridgeRight
    (fun _ => reserve) hRootK hUpperK hbLen
    (by intro t; simpa only [hBodyJ t] using hzGuard)
    (by intro t; simpa only [← hbLen t] using hReserve)
    (fun t => by simpa only [first, last, List.append_assoc] using (hBridgeRight t).symm)
    (fun t => (hBoundary.1 t).1) hBoundary.2.1
  have hLen := (hbLen false).symm.trans (hbLen true)
  have hAtZero (t : Bool) : cost (j t) false false false = (z.length : ℚ) / lengths (j t) := by
    have hrow := hTables.represents (j t) false ∅ false false (by simp)
      (by intro p hp; simp) (by intro p hp; simp)
    simpa only [Bool.false_eq_true, ite_false,
      ((hSigned.side ∅ (j t)).unprocessed (by simp)).1, hBodyJ t] using hrow.symm
  have hAtOne (t : Bool) : cost (j t) false false true =
      ((signedOcc {k t} (j t)).2.1.length : ℚ) / lengths (j t) := by
    have hrow := hTables.represents (j t) false {k t} false true
      (by simpa using ne_of_gt (hcoverRight t).lt)
      (by
        intro p hp
        have hne : p ≠ k t := ne_of_lt (hp.lt.trans (hcoverRight t).lt)
        simp [hne])
      (by intro p hp; have heq : p = k t := hp.unique_right (hcoverRight t); simp [heq])
    simpa only [Bool.false_eq_true, ite_false] using hrow.symm
  intro q
  cases q with
  | false => rw [hAtZero, hAtZero, hLen]
  | true =>
    have heq := hBody.1
    simp only [Finset.insert_empty] at heq
    rw [hAtOne, hAtOne, heq, hLen]

end BurnsideX.Proof
