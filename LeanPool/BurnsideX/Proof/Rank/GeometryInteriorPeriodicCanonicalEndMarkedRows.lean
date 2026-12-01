/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryLeftPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerWindowMatch

/-! # Actual canonical-end rows from a central periodic window -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section MatchedWindow

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n r N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
          minimum corners)

include hData in
/-- Deep periodic originals have actual matching complete guarded windows
in the canonical end run, including both certification contexts. -/
theorem exists_rank_interior_periodic_canonical_end_matched_run
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n r)
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length) :
    ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
    ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
    ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
    ∃ otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ otherInteracts : Fin M → Fin M → Prop,
    ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
    ∃ otherMinimum : Fin M → Bool → Bool × Bool,
    ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
      RankWinnerRunHypotheses m n r M (L * a ^ 15 * endR) otherLengths otherCores otherCoreRoots
          otherWords otherOcc otherRoots
        otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
            otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
            otherAllowedRight otherMinimum otherCorners otherChoice ∧
      lengths j = otherLengths otherJ ∧
      (∀ (own : Bool) (p : Bool × Bool),
        (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
        (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
          (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
      (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
        (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
      ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
        (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
        StrictMono f ∧ StrictMono g ∧ f jK = j ∧ g jK = otherJ ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
        ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
          b = familyRoots ∅ j ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
          ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
            (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
              middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
            (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
              middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
            (∀ i, ∃ P : List (Fin m × Bool),
              (signedOcc (T.image f) (f i)).1 = H ++ P ∧ (otherSignedOcc (T.image g) (g i)).1 =
                  H' ++ P ∧
              (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
              signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
            (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
              (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
                H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                    c.toWord).flatten).length) ∧
            (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
              (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                  (g i)).2.1.length <
                H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                    c.toWord).flatten).length) := by
  classical
  obtain ⟨hOld, hMu⟩ := canonical_source_in_winner_run_domain
    m n hm hn hbound r hs triangles hprev (L * a ^ 15 * endR) hEndCanonical
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
        hRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound r hs triangles hprev
      (L * a ^ 15 * endR) hOld hMu
  obtain ⟨otherJ, _q, _phase, _hPhase, _hPhaseLe, _hSourceStart, _hTargetStart,
    _hBody, _hRoot, hLength, hRows, hAllowed, hPhysical⟩ :=
    exists_rank_data_matching_periodic_window m n hm hn hbound r hs triangles hprev
      A (L * a ^ 15 * endR) N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
      otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
          otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      hData hRun.toRankWinnerComparisonDataHypotheses hA a L R Npow hNpow ha hnot hAword
      L.toWord endR.toWord hEndWord j hDeepLeft hDeepRight
  exact ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hLength, hRows, hAllowed, hPhysical⟩

include hData in
/-- The actual retained matched run gives the required marked rows in the
canonical end word, with the SAME bit pair on both sides. -/
theorem rank_interior_periodic_canonical_end_marked_rows
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n r)
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length) :
    RankWinnerObservedMarkedRowsHypotheses m n r (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2) := by
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriod, hRows, hAllowed, _hPhysical⟩ :=
    exists_rank_interior_periodic_canonical_end_matched_run hData hm hn hbound hs hprev hA
      a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j hDeepLeft hDeepRight
  refine ⟨⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriod, ?_⟩⟩
  intro own
  constructor
  · intro p hp
    exact ⟨p, (hAllowed p.1).1.mp hp.1, (hAllowed p.2).2.mp hp.2, (hRows own p).symm⟩
  · intro p hp
    exact ⟨p, ⟨(hAllowed p.1).1.mpr hp.1, (hAllowed p.2).2.mpr hp.2⟩, hRows own p⟩

end MatchedWindow

end BurnsideX.Proof
