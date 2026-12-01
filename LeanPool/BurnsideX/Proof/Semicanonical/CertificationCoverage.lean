/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCorridor
public import LeanPool.BurnsideX.Proof.Semicanonical.GapFamily
public import LeanPool.BurnsideX.Proof.Semicanonical.GapPullbackPorts
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationBoundaryPullback
public import LeanPool.BurnsideX.ART.Semicanonical.OrderedGap
public import LeanPool.BurnsideX.ART.Turns.FiniteMarkedReduction

/-! # Every sufficiently long output occurrence is a stored signed label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An ordered cut has at most two adjacent labels, including exterior cuts. -/
theorem ordered_gap_boundary_card_le_two {N : ℕ} (T : Finset (Fin N)) (cut : ℕ) :
    (T.filter (fun j => j.val + 1 = cut ∨ j.val = cut)).card ≤ 2 := by
  have hleft : (T.filter (fun j => j.val + 1 = cut)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (Nat.add_right_cancel
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have hright : (T.filter (fun j => j.val = cut)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hleft hright)


section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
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

include hCert hSigned

/-- An untracked maximal occurrence cannot have 139 periods. All outside
labels erase at zero loss, then the literal boundary ports give the reserve. -/
theorem rank_certification_long_gap_false
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (cut : ℕ) (hcut : cut ≤ N)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z R : List (Fin m × Bool)) (J : ℕ)
    (hmax : IsMaximalRankOccurrence n r (words T) M z R)
    (hperiod : z <+: (List.replicate J c.toWord).flatten)
    (hlong : 139 * c.toWord.length ≤ z.length)
    (hleft : ∀ j : Fin N, j.val < cut → (signedOcc T j).1.length < M.length)
    (hright : ∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc T j).1.length) : False := by
  classical
  let boundary := fun j : Fin N => j.val + 1 = cut ∨ j.val = cut
  let P := fun (U : Finset (Fin N))
      (state : List (Fin m × Bool) × List (Fin m × Bool)) =>
    IsMaximalRankOccurrence n r (words U) state.1 z state.2 ∧
      (∀ j : Fin N, j.val < cut → (signedOcc U j).1.length < state.1.length) ∧
      (∀ j : Fin N, cut ≤ j.val → state.1.length < (signedOcc U j).1.length)
  have hstep : ∀ U ⊆ (Finset.univ : Finset (Fin N)), ∀ state, P U state →
      ∀ k ∈ U, ¬boundary k → ∃ next, P (U.erase k) next := by
    intro U _ state hstate k hk hnot
    have houtside : k.val + 1 < cut ∨ cut < k.val := by
      rcases lt_or_ge (k.val + 1) cut with h | h
      · exact Or.inl h
      · have hnear : cut < k.val + 1 := lt_of_le_of_ne h (fun he => hnot (Or.inl he.symm))
        exact Or.inr (lt_of_le_of_ne (Nat.le_of_lt_succ hnear) (fun he => hnot (Or.inr he.symm)))
    obtain ⟨M', R', hmax', hleft', hright', _, _⟩ :=
      rank_certification_corridor_erase hm hn hbound hprev hSigned U cut hcut k hk houtside
        state.1 z state.2 hstate.1 hstate.2.1 hstate.2.2
    exact ⟨(M', R'), hmax', hleft', hright'⟩
  obtain ⟨state, hstate⟩ := finite_subset_erase_to_filter boundary Finset.univ P hstep
    T (Finset.subset_univ T) (M, R) ⟨hmax, hleft, hright⟩
  let U₀ := T.filter boundary
  have hboundary : ∀ k ∈ U₀, boundary k := fun k hk => (Finset.mem_filter.mp hk).2
  have finish (U : Finset (Fin N)) (hEmpty : U = ∅)
      (L u Q : List (Fin m × Bool)) (d : FreeGroup (Fin m)) (K : ℕ)
      (hmaxU : IsMaximalRankOccurrence n r (words U) L u Q)
      (hd : d ^ n ∈ relators n r) (hu : u <+: (List.replicate K d.toWord).flatten)
      (h78 : 78 * d.toWord.length ≤ u.length)
      (hleftU : ∀ j : Fin N, j.val < cut → (signedOcc U j).1.length < L.length)
      (hrightU : ∀ j : Fin N, cut ≤ j.val → L.length < (signedOcc U j).1.length) : False := by
    subst U
    have hmem : (L, u, Q) ∈ Set.range (familyOcc ∅) := by
      rw [hCert.complete]
      exact ⟨by simpa only [hCert.source] using hmaxU, d, hd, K, hu, h78⟩
    obtain ⟨j, hj⟩ := hmem
    have hsigned : signedOcc ∅ j = (L, u, Q) :=
      ((hSigned.side ∅ j).unprocessed (Finset.notMem_empty j)).1.trans hj
    rcases lt_or_ge j.val cut with hjLeft | hjRight
    · have hbad : L.length < L.length := by simpa only [hsigned] using hleftU j hjLeft
      exact (Nat.lt_irrefl _) hbad
    · have hbad : L.length < L.length := by simpa only [hsigned] using hrightU j hjRight
      exact (Nat.lt_irrefl _) hbad
  have hStart : 47 * c.toWord.length ≤ z.length :=
    (Nat.mul_le_mul_right _ (show 47 ≤ 139 from Nat.le_add_right 47 92)).trans hlong
  have h78Start : 78 * c.toWord.length ≤ z.length :=
    (Nat.mul_le_mul_right _ (show 78 ≤ 139 from Nat.le_add_right 78 61)).trans hlong
  have hOneLoss {d x y : ℕ} (hX : 139 * d ≤ x) (hLoss : x < y + 31 * d) :
      78 * d < y := by
    have hSum : 78 * d + 31 * d ≤ 139 * d := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (show 109 ≤ 139 from Nat.le_add_right 109 30)
    exact Nat.lt_of_add_lt_add_right (hSum.trans_lt (hX.trans_lt hLoss))
  by_cases hL : ∃ k ∈ U₀, k.val + 1 = cut
  · obtain ⟨k, hk, hkLeft⟩ := hL
    obtain ⟨mid, a, I, hMaxMid, ha, haLen, hMid, hLostL, hLeftMid, hRightMid,
      shared, hShared, hSharedLong, portL⟩ :=
      gap_boundary_pullback_with_port m n hm hn hbound r hr hprev hCert hSigned
        U₀ k hk cut true hkLeft c hc state.1 z state.2 J hstate.1 hperiod hStart hstate.2.1
            hstate.2.2
    have hMiddleLong : 78 * a.toWord.length < mid.2.1.length := by
      rw [haLen]
      exact hOneLoss hlong hLostL
    let U₁ := U₀.erase k
    have hOnlyRight (j : Fin N) (hj : j ∈ U₁) : j.val = cut := by
      rcases hboundary j (Finset.mem_of_mem_erase hj) with h | h
      · have hSame : j = k := Fin.ext (Nat.add_right_cancel (h.trans hkLeft.symm))
        exact ((Finset.mem_erase.mp hj).1 hSame).elim
      · exact h
    by_cases hempty : U₁ = ∅
    · exact finish U₁ hempty _ _ _ a I hMaxMid ha hMid hMiddleLong.le hLeftMid hRightMid
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hjRight := hOnlyRight j hj
    have hDone : U₁.erase j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (Finset.mem_erase.mp hi).1
        (Fin.ext ((hOnlyRight i (Finset.mem_of_mem_erase hi)).trans hjRight.symm))
    have hMidStart : 47 * a.toWord.length ≤ mid.2.1.length :=
      (Nat.mul_le_mul_right _ (show 47 ≤ 78 from Nat.le_add_right 47 31)).trans hMiddleLong.le
    obtain ⟨old, b, Q, hMaxOld, hb, hbLen, hOld, hLostR, hLeftOld, hRightOld,
      _, _, _, portR⟩ := gap_boundary_pullback_with_port m n hm hn hbound r hr hprev hCert hSigned
        U₁ j hj cut false hjRight a ha mid.1 mid.2.1 mid.2.2 I hMaxMid hMid hMidStart hLeftMid
            hRightMid
    have hOldLong : 78 * c.toWord.length < old.2.1.length := by
      rw [haLen] at hLostR
      rcases portL with hSmallL | ⟨l, hl, hlPeriod, hlLong, _, hlRoot, hlFine, hlLoss⟩
      · exact gap_pullbacks_preserve_seventy_eight_of_one_short_loss hlong hSmallL hLostR
      · rcases portR with hSmallR | ⟨t, ht, htPeriod, htLong, htShort, htRoot, htFine, htLoss⟩
        · rw [haLen] at hSmallR
          have h := hlong.trans_lt (hLostL.trans_le (Nat.add_le_add_right hSmallR _))
          have hs : 139 * c.toWord.length = 78 * c.toWord.length + (30 * c.toWord.length + 31 *
              c.toWord.length) := by
            rw [← Nat.add_mul, ← Nat.add_mul]
          rw [hs, Nat.add_assoc] at h
          exact Nat.lt_of_add_lt_add_right h
        · rw [haLen] at htLong htShort htRoot htFine htLoss
          exact gap_pullbacks_preserve_seventy_eight_of_literal_ports
            ((Nat.succ_pos 490).trans_le hbound) hr c hc z mid.2.1 old.2.1 shared l t J hperiod
            _ _ _ rfl hlong hShared.1 hShared.2 hSharedLong hl ht htShort hlLong.le htLong.le
            hlRoot htRoot hlFine htFine hlPeriod htPeriod hlLoss.le htLoss.le
    have hbLen' := hbLen.trans haLen
    exact finish (U₁.erase j) hDone _ _ _ b Q hMaxOld hb hOld
      (hbLen'.symm ▸ hOldLong.le) hLeftOld hRightOld
  · have hOnlyRight (j : Fin N) (hj : j ∈ U₀) : j.val = cut := by
      rcases hboundary j hj with h | h
      · exact (hL ⟨j, hj, h⟩).elim
      · exact h
    by_cases hempty : U₀ = ∅
    · exact finish U₀ hempty _ _ _ c J hstate.1 hc hperiod h78Start hstate.2.1 hstate.2.2
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hjRight := hOnlyRight j hj
    have hDone : U₀.erase j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (Finset.mem_erase.mp hi).1
        (Fin.ext ((hOnlyRight i (Finset.mem_of_mem_erase hi)).trans hjRight.symm))
    obtain ⟨old, b, Q, hMaxOld, hb, hbLen, hOld, hLost, hLeftOld, hRightOld, _, _, _, _⟩ :=
      gap_boundary_pullback_with_port m n hm hn hbound r hr hprev hCert hSigned
        U₀ j hj cut false hjRight c hc state.1 z state.2 J hstate.1 hperiod hStart hstate.2.1
            hstate.2.2
    have hReserve := hOneLoss hlong hLost
    exact finish (U₀.erase j) hDone _ _ _ b Q hMaxOld hb hOld
      (hbLen.symm ▸ hReserve.le) hLeftOld hRightOld


/-- Every maximal output occurrence of at least 139 periods is exactly one
stored signed label, with its aligned root. This is coverage, rather than a
bound only on the already stored labels. -/
theorem exists_rank_certification_label_of_large_output
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z R : List (Fin m × Bool)) (J : ℕ)
    (hmax : IsMaximalRankOccurrence n r (words T) M z R)
    (hperiod : z <+: (List.replicate J c.toWord).flatten)
    (hlong : 139 * c.toWord.length ≤ z.length) :
    ∃ j : Fin N, signedOcc T j = (M, z, R) ∧ signedRoots T j = c := by
  have hmark : ∃ j : Fin N, signedOcc T j = (M, z, R) := by
    by_contra hnone
    have hne (j : Fin N) : (signedOcc T j).1.length ≠ M.length := by
      intro heq
      exact hnone ⟨j, maximalRankOccurrence_start_injOn n r (words T)
        (hSigned.side T j).maximal hmax heq⟩
    obtain ⟨cut, hcut, hleft, hright⟩ := exists_ordered_gap
      (fun j => (signedOcc T j).1.length) (hSigned.ordered T) M.length hne
    exact rank_certification_long_gap_false hCert hSigned hm hn hbound hr hprev
      T cut hcut c hc M z R J hmax hperiod hlong hleft hright
  obtain ⟨j, hj⟩ := hmark
  obtain ⟨K, hperiodJ⟩ := (hSigned.side T j).fractional
  have hroot : c = signedRoots T j := eq_of_aligned_rank_periods_long n r ((show 16 ≤ 491 from
      Nat.le_add_right 16 475).trans hbound) hr
    c (signedRoots T j) hc (hSigned.side T j).relator z J K hperiod
      (by simpa only [hj] using hperiodJ)
      ((Nat.mul_le_mul_right c.toWord.length (show 16 ≤ 139 from Nat.le_add_right 16 123)).trans
          hlong)
  exact ⟨j, hj, hroot.symm⟩

end


end BurnsideX.Proof
