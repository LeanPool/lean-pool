/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamily

public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.ReverseDiagramSuffix

/-! # Pulling a long untracked occurrence across one adjacent boundary turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Erasing a processed label adjacent to an occurrence's ordered gap
produces an actual old maximal occurrence in the same gap. Only this
original forward face is reversed, at a cost below thirty-one periods;
the processed side itself needs no upper bound. -/
theorem exists_rank_certification_boundary_pullback (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight :
      Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (k : Fin N) (hk : k ∈ T) (cut : ℕ)
    (hboundary : k.val + 1 = cut ∨ k.val = cut)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z R : List (Fin m × Bool)) (J : ℕ)
    (hmaxZ : IsMaximalRankOccurrence n r (words T) M z R)
    (hz : z <+: (List.replicate J c.toWord).flatten)
    (hzlong : 47 * c.toWord.length ≤ z.length)
    (hleft : ∀ j : Fin N, j.val < cut → (signedOcc T j).1.length < M.length)
    (hright : ∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc T j).1.length) :
    ∃ old : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ d : FreeGroup (Fin m), ∃ I : ℕ,
      IsMaximalRankOccurrence n r (words (T.erase k)) old.1 old.2.1 old.2.2 ∧
      d ^ n ∈ relators n r ∧ d.toWord.length = c.toWord.length ∧
      old.2.1 <+: (List.replicate I d.toWord).flatten ∧
      z.length < old.2.1.length + 31 * c.toWord.length ∧
      (∀ j : Fin N, j.val < cut → (signedOcc (T.erase k) j).1.length < old.1.length) ∧
      (∀ j : Fin N, cut ≤ j.val → old.1.length < (signedOcc (T.erase k) j).1.length) := by
  classical
  let U := T.erase k
  have hkNot : k ∉ U := Finset.notMem_erase k T
  have hkActive : k ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkNot⟩
  have hins : insert k U = T := Finset.insert_erase hk
  have hstage := hCert.stage U
  have hpositive := (hSigned.side U k).unprocessed hkNot
  obtain ⟨K, hperiod⟩ := hstage.fractional k hkActive
  have hnorm : words T = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc U k).1 * (familyRoots U k ^ n)⁻¹ *
        FreeGroup.mk (familyOcc U k).2.1 * FreeGroup.mk (familyOcc U k).2.2) := by
    simpa only [hins] using (hCert.face U k hkActive).2.1
  obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiag⟩ := hSigned.processed_diagram T k hk
  have hDiag' : RankComplementDiagramHypotheses m n r (familyOcc U k).1
      ((familyRoots U k ^ n)⁻¹ * FreeGroup.mk (familyOcc U k).2.1).toWord
      (words T) p d₁ d₂ d₃ e (signedRoots T k) middle tail (signedOcc T k)
      (familyRoots U k).toWord.length := by
    simpa only [hstage.period_length k hkActive] using hDiag
  rcases hboundary with hboundary | hboundary
  · have hkLeft : (signedOcc T k).1.length < M.length := hleft k (by omega)
    obtain ⟨oldLeft, oldBody, d, I, x, hOld, hd, hdlen, hOldPeriod,
      _, _, _, _, hchange, hcontext⟩ :=
      exists_old_right_occurrence_of_forward_complement_diagram
        m n hm hn hbound r hr hprev (words U) (words T) (familyRoots U k) hstage.canonical
        (hstage.relator k hkActive) (familyOcc U k).1 (familyOcc U k).2.1 (familyOcc U k).2.2 K
        (hstage.maximal k hkActive) hperiod (hstage.sixteen_periods hkActive)
        (hstage.upper_le_n_sub_fortysix hkActive) hnorm
        p d₁ d₂ d₃ e (signedRoots T k) middle tail (signedOcc T k) hDiag'
        c hc M z R J hmaxZ hz hzlong hkLeft
    have hOldWord := congrArg List.length
      ((isMaximalRankOccurrence_iff n r (words U) oldLeft oldBody R).mp hOld).2.1
    have hTargetWord := congrArg List.length
      ((isMaximalRankOccurrence_iff n r (words U) (familyOcc U k).1
        (familyOcc U k).2.1 (familyOcc U k).2.2).mp (hstage.maximal k hkActive)).2.1
    simp only [List.length_append] at hOldWord hTargetWord
    have hkOld : (signedOcc U k).1.length < oldLeft.length := by
      rw [hpositive.1]
      exact (show IsMaximalRankOccurrence _ _ _ _ _ _ from hstage.maximal k
          hkActive).start_lt_of_end_lt (words U)
        (familyOcc U k).1 (familyOcc U k).2.1 (familyOcc U k).2.2
        oldLeft oldBody R hOld (by omega)
    refine ⟨(oldLeft, oldBody, R), d, I, hOld, hd, hdlen, hOldPeriod, hchange, ?_, ?_⟩
    · intro j hj
      have hjk : j ≤ k := by change j.val ≤ k.val; omega
      exact ((hSigned.ordered U).monotone hjk).trans_lt hkOld
    · intro j hj
      have hkj : k < j := by change k.val < j.val; omega
      have ht := hSigned.face U k hkNot j (ne_of_gt hkj)
      have hRj : (signedOcc T j).2.2 = (signedOcc U j).2.2 := by
        simpa only [hins] using (ht.after_context hkj).1
      have hEndOutput := hmaxZ.end_lt_of_start_lt (words T) M z R
        (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
        (hSigned.side T j).maximal (hright j hj)
      have hZWord := congrArg List.length
        ((isMaximalRankOccurrence_iff n r (words T) M z R).mp hmaxZ).2.1
      have hJWord := congrArg List.length
        ((isMaximalRankOccurrence_iff n r (words T) (signedOcc T j).1
          (signedOcc T j).2.1 (signedOcc T j).2.2).mp (hSigned.side T j).maximal).2.1
      have hJOldWord := congrArg List.length
        ((isMaximalRankOccurrence_iff n r (words U) (signedOcc U j).1
          (signedOcc U j).2.1 (signedOcc U j).2.2).mp (hSigned.side U j).maximal).2.1
      simp only [List.length_append, hRj] at hZWord hJWord hJOldWord
      exact hOld.start_lt_of_end_lt (words U) oldLeft oldBody R
        (signedOcc U j).1 (signedOcc U j).2.1 (signedOcc U j).2.2
        (hSigned.side U j).maximal (by omega)
  · have hkRight : M.length < (signedOcc T k).1.length := hright k (by omega)
    obtain ⟨oldBody, oldRight, I, x, hOld, hOldPeriod,
      _, _, _, _, _, hchange, hcontext⟩ :=
      exists_old_left_occurrence_of_forward_complement_diagram
        m n hm hn hbound r hr hprev (words U) (words T) (familyRoots U k)
        (hstage.relator k hkActive) (familyOcc U k).1 (familyOcc U k).2.1 (familyOcc U k).2.2 K
        (hstage.maximal k hkActive) hperiod (hstage.upper_le_n_sub_fortysix hkActive)
        p d₁ d₂ d₃ e (signedRoots T k) middle tail (signedOcc T k) hDiag'
        c hc M z R J hmaxZ hz hzlong hkRight
    have hkOld : M.length < (signedOcc U k).1.length := by
      simpa only [hpositive.1] using hcontext
    refine ⟨(M, oldBody, oldRight), c, I, hOld, hc, rfl, hOldPeriod, hchange, ?_, ?_⟩
    · intro j hj
      have hjk : j < k := by change j.val < k.val; omega
      have ht := hSigned.face U k hkNot j (ne_of_lt hjk)
      have hLj : (signedOcc T j).1 = (signedOcc U j).1 := by
        simpa only [hins] using (ht.before_context hjk).1
      simpa only [hLj] using hleft j hj
    · intro j hj
      have hkj : k ≤ j := by change k.val ≤ j.val; omega
      exact hkOld.trans_le ((hSigned.ordered U).monotone hkj)

end BurnsideX.Proof
