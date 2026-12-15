/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedCubeBaseComparison
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationEligibleLabels

/-! # Extending the actual surviving label identification across an inverse face -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher: the survivor indices are already fixed by actual eligibility and
the full marked identification at the central face. Transport these SAME indices
through every signed corner and prove an actual sub-78 original-side row for
every new label outside their range. Pointwise inverse witnesses alone do not
provide this cross-face compatibility or account for newly born labels. -/
theorem rank_winner_central_survivors_extend_to_marked_cube (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (_hA : A ∈ canonicalWords n (s - 1)) (_hB : B ∈ canonicalWords n (s - 1))
    (_hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (_hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (N M : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (i : Fin N) (j : Fin M)
    (hforward : words {i} = B) (hback : otherWords {j} = A)
    (_hcentralMark : signedOcc {i} i = otherFamilyOcc ∅ j)
    (_hcentralRoot : signedRoots {i} i = otherFamilyRoots ∅ j)
    (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hold : StrictMono oldIndex) (hnew : StrictMono newIndex)
    (hcentral : ∃ k, oldIndex k = i ∧ newIndex k = j)
    (hrange : ∀ k, k ∈ Set.range oldIndex ↔
      78 * lengths k ≤ (signedOcc {i} k).2.1.length)
    (hmap : ∀ k, otherFamilyOcc ∅ (newIndex k) = signedOcc {i} (oldIndex k) ∧
      otherFamilyRoots ∅ (newIndex k) = signedRoots {i} (oldIndex k))
    (hperiods : ∀ k, lengths (oldIndex k) = otherLengths (newIndex k)) :
    (∀ T : Finset (Fin K),
      words (T.image oldIndex) = otherWords ({j} ∆ T.image newIndex)) ∧
    (∀ (T : Finset (Fin K)) (k : Fin K),
      signedOcc (T.image oldIndex) (oldIndex k) =
        otherSignedOcc ({j} ∆ T.image newIndex) (newIndex k)) ∧
    (∀ (T : Finset (Fin K)) (k : Fin K),
      signedRoots (T.image oldIndex) (oldIndex k) =
        otherSignedRoots ({j} ∆ T.image newIndex) (newIndex k)) ∧
    (∀ k : Fin M, (∀ a, newIndex a ≠ k) →
      ∃ l q : Bool, otherCost k l false q < 78) := by
  classical
  have hcores : ∀ t, t ≤ s - 1 → RankCoreHypotheses m n t triangles :=
    fun t ht => (hprev t ht).toRankCoreHypotheses
  obtain ⟨c, hci, hcj⟩ := hcentral
  have hinitial (k : Fin K) :
      signedOcc {i} (oldIndex k) = otherSignedOcc ∅ (newIndex k) ∧
      signedRoots {i} (oldIndex k) = otherSignedRoots ∅ (newIndex k) := by
    have hside := (hOtherData.signed.side ∅ (newIndex k)).unprocessed (by simp)
    exact ⟨(hmap k).1.symm.trans hside.1.symm, (hmap k).2.symm.trans hside.2.symm⟩
  have hupper (T : Finset (Fin N)) (k : Fin N) (hk : k ∉ T) :=
    (hData.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hotherUpper (T : Finset (Fin M)) (k : Fin M) (hk : k ∉ T) :=
    (hOtherData.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hcube := rank_signed_cubes_eq_of_marked_base hData.signed hOtherData.signed
    hupper hotherUpper
    hm hn hbound (by omega : 0 < s) hcores oldIndex newIndex hold hnew {i} ∅
    (hforward.trans hOtherData.family.source.symm) hinitial
  have hfull (T : Finset (Fin K)) :
      words (T.image oldIndex) = otherWords ({j} ∆ T.image newIndex) ∧
      ∀ k, signedOcc (T.image oldIndex) (oldIndex k) =
          otherSignedOcc ({j} ∆ T.image newIndex) (newIndex k) ∧
        signedRoots (T.image oldIndex) (oldIndex k) =
          otherSignedRoots ({j} ∆ T.image newIndex) (newIndex k) := by
    have hleft : ({i} : Finset (Fin N)) ∆ (({c} ∆ T).image oldIndex) = T.image oldIndex := by
      rw [Finset.image_symmDiff _ _ hold.injective, Finset.image_singleton, hci,
        symmDiff_symmDiff_cancel_left]
    have hright : (∅ : Finset (Fin M)) ∆ (({c} ∆ T).image newIndex) =
        {j} ∆ T.image newIndex := by
      rw [Finset.image_symmDiff _ _ hnew.injective, Finset.image_singleton, hcj]
      simp [Finset.symmDiff_def]
    simpa only [hleft, hright] using hcube ({c} ∆ T)
  refine ⟨(fun T => (hfull T).1), (fun T k => ((hfull T).2 k).1),
    (fun T k => ((hfull T).2 k).2), ?_⟩
  have hzero := (hfull ∅).2 c
  simp only [Finset.image_empty] at hzero
  have hzero' :
      signedOcc ∅ i = otherSignedOcc {j} j ∧
      signedRoots ∅ i = otherSignedRoots {j} j := by
    simpa [hci, hcj, Finset.symmDiff_def] using hzero
  have hbase : ∀ k ∈ ({j} : Finset (Fin M)),
      78 * otherLengths k ≤ (otherSignedOcc {j} k).2.1.length := by
    intro k hk
    have hkj : k = j := Finset.mem_singleton.mp hk
    subst k
    have hside := (hData.signed.side ∅ i).unprocessed (by simp)
    have hlength : lengths i = otherLengths j := by simpa only [hci, hcj] using hperiods c
    rw [← hlength, ← hzero'.1, hside.1]
    exact (hData.family.original_bounds i).1
  obtain ⟨P, reverseOld, reverseNew, hreverseOld, hreverseNew,
    hrangeReverse, hmapReverse, hperiodReverse, _⟩ :=
    exists_rank_certification_eligible_label_enumeration (by omega : 16 ≤ n)
      hOtherData.signed hOtherData.tables {j} hbase
      (by simpa only [hback] using hData.family)
  obtain ⟨d, hdj⟩ := (hrangeReverse j).mpr (hbase j (Finset.mem_singleton_self j))
  have hdi : reverseNew d = i := by
    apply hData.family.ordered.injective
    have hside := (hData.signed.side ∅ i).unprocessed (by simp)
    exact congrArg (fun t => t.1.length)
      ((hmapReverse d).1.trans (by rw [hdj, ← hzero'.1, hside.1]))
  have hinitialReverse (a : Fin P) :
      otherSignedOcc {j} (reverseOld a) = signedOcc ∅ (reverseNew a) ∧
      otherSignedRoots {j} (reverseOld a) = signedRoots ∅ (reverseNew a) := by
    have hside := (hData.signed.side ∅ (reverseNew a)).unprocessed (by simp)
    exact ⟨(hmapReverse a).1.symm.trans hside.1.symm,
      (hmapReverse a).2.symm.trans hside.2.symm⟩
  have hreverseCube := rank_signed_cubes_eq_of_marked_base hOtherData.signed hData.signed
    hotherUpper hupper
    hm hn hbound (by omega : 0 < s) hcores reverseOld reverseNew
    hreverseOld hreverseNew {j} ∅ (hback.trans hData.family.source.symm) hinitialReverse
  have hround (a : Fin P) :
      otherSignedOcc ∅ (reverseOld a) = signedOcc {i} (reverseNew a) := by
    have h := ((hreverseCube {d}).2 a).1
    simpa [Finset.image_singleton, hdj, hdi, Finset.symmDiff_def] using h
  intro k hnot
  have hkj : k ≠ j := fun hk => hnot c (hcj.trans hk.symm)
  have hkbase : k ∉ ({j} : Finset (Fin M)) := by simpa using hkj
  obtain ⟨l, q, hrow⟩ := hOtherData.tables.exists_original_row_at_corner {j} k hkbase
  by_cases hlarge : 78 * otherLengths k ≤ (otherSignedOcc {j} k).2.1.length
  · obtain ⟨a, ha⟩ := (hrangeReverse k).mpr hlarge
    have hotherSide := (hOtherData.signed.side ∅ (reverseOld a)).unprocessed (by simp)
    have heligible : 78 * lengths (reverseNew a) ≤
        (signedOcc {i} (reverseNew a)).2.1.length := by
      rw [← hperiodReverse a, ← hround a, hotherSide.1]
      exact (hOtherData.family.original_bounds (reverseOld a)).1
    obtain ⟨b, hb⟩ := (hrange (reverseNew a)).mpr heligible
    have hmatched : newIndex b = k := by
      apply hOtherData.family.ordered.injective
      exact congrArg (fun t => t.1.length)
        ((hmap b).1.trans (by rw [hb, ← hround a, hotherSide.1, ha]))
    exact False.elim (hnot b hmatched)
  · refine ⟨l, q, ?_⟩
    rw [← hrow]
    apply (div_lt_iff₀ (by exact_mod_cast hOtherData.tables.period_pos k :
      (0 : ℚ) < otherLengths k)).mpr
    exact_mod_cast (lt_of_not_ge hlarge)

end BurnsideX.Proof
