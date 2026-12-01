/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedNeighbourMasks
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedOwnTurn

/-! # The actual own-complement corner after the left neighbour -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The original right guard stays fixed across the nonedge left turn. The
constructed left window fixes the actual common before cut; the original
right bridge fixes the after cut. Thus the own complement is literal and aligned. -/
theorem rank_certification_left_neighbour_own_complement_eq_of_variable_right_endpoint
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
    (i j k : Bool → Fin J) (hij : ∀ t, i t < j t) (hjk : ∀ t, j t < k t)
    (a b c : FreeGroup (Fin m)) (u z reserve bridgeLeft bridgeRight : List (Fin m × Bool))
        (v : Bool → List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots ∅ (i t) = a)
    (hRootJ : ∀ t, familyRoots ∅ (j t) = b)
    (hRootK : ∀ t, familyRoots ∅ (k t) = c)
    (hBodyI : ∀ t, (familyOcc ∅ (i t)).2.1 = u)
    (hBodyJ : ∀ t, (familyOcc ∅ (j t)).2.1 = z)
    (hBodyK : ∀ t, (familyOcc ∅ (k t)).2.1 = v t)
    (hzGuard : z = (List.replicate 31 b.toWord).flatten ++
      (List.replicate 16 b.toWord).flatten ++ reserve)
    (hBridgeLeft : ∀ t, (familyOcc ∅ (i t)).2.2 = bridgeLeft ++
      z.drop (31 * b.toWord.length) ++ (familyOcc ∅ (j t)).2.2)
    (hBridgeRight : ∀ t, (familyOcc ∅ (k t)).1 = (familyOcc ∅ (j t)).1 ++
      (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten ++ bridgeRight)
    (hRightNonempty : ∀ t, (familyOcc ∅ (j t)).2.2 ≠ [])
    (hRightLetter : ((familyOcc ∅ (j false)).2.2).head? = ((familyOcc ∅ (j true)).2.2).head?) :
    (signedOcc (insert (j false) {i false}) (j false)).2.1 =
      (signedOcc (insert (j true) {i true}) (j true)).2.1 ∧
    signedRoots (insert (j false) {i false}) (j false) =
      signedRoots (insert (j true) {i true}) (j true) := by
  have hactive (q : Fin J) : q ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hji (t : Bool) : j t ≠ i t := ne_of_gt (hij t)
  have hki (t : Bool) : k t ≠ i t := ne_of_gt ((hij t).trans (hjk t))
  have hc : c ^ n ∈ relators n r := by
    simpa only [hRootK false] using (hFamily.stage ∅).relator (k false) (hactive _)
  have hcLen (t : Bool) : c.toWord.length = lengths (k t) := by
    simpa only [hRootK t] using (hFamily.stage ∅).period_length (k t) (hactive _)
  have hFracC (t : Bool) : ∃ KC : ℕ, v t <+: (List.replicate KC c.toWord).flatten := by
    simpa only [hRootK t, hBodyK t] using (hFamily.stage ∅).fractional (k t) (hactive _)
  choose KC hFracC using hFracC
  have hvLong (t : Bool) : 78 * c.toWord.length ≤ (v t).length := by
    simpa only [hBodyK t, ← hcLen t] using (hFamily.original_bounds (k t)).1
  have hGuardC (t : Bool) := exists_original_periodic_guard_at_offset
    c.toWord (v t) (KC t) 47 16 15 (hFracC t)
      (by simpa only [show 47 + 16 + 15 = 78 from rfl] using hvLong t)
  choose rightPad hvGuard _hPadReserve using hGuardC
  have hOriginalTail (t : Bool) : reserve ++ (familyOcc ∅ (j t)).2.2 =
      bridgeRight ++ v t ++ (familyOcc ∅ (k t)).2.2 := by
    have hJword := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (by
      simpa only [hFamily.source] using (hFamily.stage ∅).maximal (j t) (hactive _))).2.1
    have hKword := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (by
      simpa only [hFamily.source] using (hFamily.stage ∅).maximal (k t) (hactive _))).2.1
    apply List.append_cancel_left (as := (familyOcc ∅ (j t)).1 ++
      (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten)
    simpa only [hBodyJ t, hBodyK t, hzGuard, hBridgeRight t, List.append_assoc]
      using hJword.symm.trans hKword
  have hAfterLength : reserve.length ≤ (bridgeRight ++ (List.replicate 47
      c.toWord).flatten).length := by
    obtain ⟨KJ, hFracJ⟩ := (hFamily.stage ∅).fractional (j false) (hactive _)
    have he := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hFamily.stage ∅).maximal (j false)
        (hactive _)).end_le_start_add_sixteen
      m n hm hn hbound r hr hprev (words ∅)
      (familyOcc ∅ (j false)).1 (familyOcc ∅ (j false)).2.1 (familyOcc ∅ (j false)).2.2
      (familyOcc ∅ (k false)).1 (familyOcc ∅ (k false)).2.1 (familyOcc ∅ (k false)).2.2
      ((hFamily.stage ∅).maximal (k false) (hactive _))
      (familyRoots ∅ (j false)) (familyRoots ∅ (k false))
      ((hFamily.stage ∅).relator (j false) (hactive _)) ((hFamily.stage ∅).relator (k false)
          (hactive _))
      KJ (KC false) hFracJ (by simpa only [← hBodyK false, ← hRootK false] using hFracC false)
          (hFamily.ordered (hjk false))).2
    rw [hBodyJ false, hzGuard, hBridgeRight false, hRootK false] at he
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at he ⊢
    omega
  have hAfterPrefix : reserve <+: bridgeRight ++ (List.replicate 47 c.toWord).flatten :=
    List.prefix_of_prefix_length_le
      (List.prefix_append reserve (familyOcc ∅ (j false)).2.2)
      (show bridgeRight ++ (List.replicate 47 c.toWord).flatten <+:
          reserve ++ (familyOcc ∅ (j false)).2.2 from
        ⟨(List.replicate 16 c.toWord).flatten ++ rightPad false ++ (familyOcc ∅ (k false)).2.2,
          by simpa only [hvGuard false, List.append_assoc] using (hOriginalTail false).symm⟩)
      hAfterLength
  obtain ⟨after, hAfterCut⟩ := hAfterPrefix
  have hAfter (t : Bool) : (familyOcc ∅ (j t)).2.2 = after ++
      (List.replicate 16 c.toWord).flatten ++ rightPad t ++ (familyOcc ∅ (k t)).2.2 := by
    apply List.append_cancel_left (as := reserve)
    have hw := hOriginalTail t
    simp only [hvGuard t, ← List.append_assoc] at hw
    rw [← hAfterCut] at hw
    simpa only [List.append_assoc] using hw
  have hUpperI : u.length ≤ (n - 123) * a.toWord.length := by
    simpa only [hBodyI false, ← (hFamily.stage ∅).period_length (i false) (hactive _), hRootI false]
      using hNarrow (i false)
  obtain ⟨_hBodyLetter, leftPad, leftTail, leftMiddle, targetLeft, hLeft⟩ :=
    rank_certification_right_neighbour_guarded_eq_at_masks hm hn hbound hr hprev
      hFamily hSigned (fun _ => ∅) i j (by simp) (by simp) hij a b u z bridgeLeft reserve
      hRootI hRootJ hBodyI hBodyJ hUpperI hzGuard hBridgeLeft hRightNonempty hRightLetter
  simp only [Finset.insert_empty] at hLeft
  let S := fun t => ({i t} : Finset (Fin J))
  let U := targetLeft ++ (List.replicate 16 b.toWord).flatten ++ reserve
  let outer := fun t => (signedOcc (S t) (i t)).1 ++ leftPad t
  have hj (t : Bool) : j t ∉ S t := by simpa only [S, Finset.mem_singleton] using hji t
  have hOldJ (t : Bool) := (hSigned.side (S t) (j t)).unprocessed (hj t)
  have hOldK (t : Bool) := (hSigned.side (S t) (k t)).unprocessed (by
    simpa only [S, Finset.mem_singleton] using hki t)
  have hSourceBody (t : Bool) : (familyOcc (S t) (j t)).2.1 = U := by
    simpa only [← (hOldJ t).1] using (hLeft t).1
  have hLeftBody (t : Bool) : (signedOcc (S t) (i t)).2.1 = leftPad t ++
      (List.replicate 16 a⁻¹.toWord).flatten ++ leftTail t := (hLeft t).2.1
  have hLeftFacing (t : Bool) : 46 * a⁻¹.toWord.length < (leftTail t).length := (hLeft t).2.2.2.1
  have hWindow (t : Bool) : (words (S t)).toWord = outer t ++
      (List.replicate 15 a⁻¹.toWord).flatten ++ leftMiddle ++
      (List.replicate 16 b.toWord).flatten ++ reserve ++ (familyOcc ∅ (j t)).2.2 :=
    (hLeft t).2.2.2.2.1
  have hJTransport (t : Bool) := hSigned.face ∅ (i t) (by simp) (j t) (hji t)
  have hKTransport (t : Bool) := hSigned.face ∅ (i t) (by simp) (k t) (hki t)
  simp only [Finset.insert_empty] at hJTransport hKTransport
  have hJTail (t : Bool) : (familyOcc (S t) (j t)).2.2 = (familyOcc ∅ (j t)).2.2 := by
    simpa only [← (hOldJ t).1, ((hSigned.side ∅ (j t)).unprocessed (by simp)).1]
      using ((hJTransport t).after_context (hij t)).1
  have hKTail (t : Bool) : (signedOcc (S t) (k t)).2.2 = (familyOcc ∅ (k t)).2.2 := by
    simpa only [S, ((hSigned.side ∅ (k t)).unprocessed (by simp)).1]
      using ((hKTransport t).after_context ((hij t).trans (hjk t))).1
  have hnotEdge (t : Bool) : ¬E (i t) (k t) := by
    intro hedge
    rcases (hFamily.graph _ _).mp hedge with hc | hc
    · exact hc.2 (hij t) (hjk t)
    · exact (not_lt_of_ge hc.1.le) ((hij t).trans (hjk t))
  have hRightBody (t : Bool) : (signedOcc (S t) (k t)).2.1 =
      (List.replicate 47 c.toWord).flatten ++ (List.replicate 16 c.toWord).flatten ++ rightPad
          t := by
    have hc := ((hKTransport t).noninteracting (hnotEdge t)).1
    simpa only [S, ((hSigned.side ∅ (k t)).unprocessed (by simp)).1, hBodyK t, hvGuard t] using hc
  have hCut (t : Bool) : (familyOcc (S t) (j t)).1 ++ targetLeft =
      outer t ++ (List.replicate 15 a⁻¹.toWord).flatten ++ leftMiddle := by
    have hw := ((isMaximalRankOccurrence_iff n r (words (S t)) _ _ _).mp
      ((hSigned.side (S t) (j t)).maximal)).2.1
    rw [(hOldJ t).1] at hw
    apply List.append_cancel_right (bs := (List.replicate 16 b.toWord).flatten ++ reserve ++
      (familyOcc ∅ (j t)).2.2)
    simpa only [hSourceBody t, U, hJTail t, List.append_assoc] using hw.symm.trans (hWindow t)
  have haLen (t : Bool) : a⁻¹.toWord.length = lengths (i t) := by
    simpa only [hRootI t, FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      (hFamily.stage ∅).period_length (i t) (hactive _)
  have hBracket : (outer false ++ (List.replicate 15 a⁻¹.toWord).flatten).length <
      (familyOcc (S false) (j false)).1.length := by
    obtain ⟨I, hI⟩ := (hSigned.side (S false) (i false)).fractional
    obtain ⟨H, hH⟩ := (hSigned.side (S false) (j false)).fractional
    have he := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side (S false)
        (i false)).maximal).end_le_start_add_sixteen
      m n hm hn hbound r hr hprev (words (S false))
      (signedOcc (S false) (i false)).1 (signedOcc (S false) (i false)).2.1 (signedOcc (S false)
          (i false)).2.2
      (signedOcc (S false) (j false)).1 (signedOcc (S false) (j false)).2.1 (signedOcc (S false)
          (j false)).2.2
      (hSigned.side (S false) (j false)).maximal (signedRoots (S false) (i false))
      (signedRoots (S false) (j false)) (hSigned.side (S false) (i false)).relator
      (hSigned.side (S false) (j false)).relator I H hI hH (hSigned.ordered (S false)
          (hij false))).1
    rw [(hSigned.side (S false) (i false)).period_length, ← haLen false, (hOldJ false).1] at he
    have hbodylen := congrArg List.length (hLeftBody false)
    have hfacing := hLeftFacing false
    simp only [outer, List.length_append, PowerRemainder.length_flatten_replicate] at hbodylen ⊢
    omega
  have hOuter : outer false ++ (List.replicate 15 a⁻¹.toWord).flatten <+:
      (familyOcc (S false) (j false)).1 ++ targetLeft :=
    ⟨leftMiddle, by simpa only [List.append_assoc] using (hCut false).symm⟩
  obtain ⟨before, hbefore⟩ := List.prefix_of_prefix_length_le hOuter
    (List.prefix_append (familyOcc (S false) (j false)).1 targetLeft) hBracket.le
  have hMiddle : leftMiddle = before ++ targetLeft := by
    apply List.append_cancel_left (as := outer false ++ (List.replicate 15 a⁻¹.toWord).flatten)
    simpa only [← hbefore, List.append_assoc] using (hCut false).symm
  have hSourceLeft (t : Bool) : (familyOcc (S t) (j t)).1 =
      outer t ++ (List.replicate 15 a⁻¹.toWord).flatten ++ before := by
    apply List.append_cancel_right (bs := targetLeft)
    simpa only [hMiddle, List.append_assoc] using hCut t
  have hSourceRight (t : Bool) : (familyOcc (S t) (j t)).2.2 = after ++
      (List.replicate 16 c.toWord).flatten ++ rightPad t ++ (signedOcc (S t) (k t)).2.2 := by
    rw [hJTail t, hAfter t, hKTail t]
  have hactiveJ (t : Bool) : j t ∈ Finset.univ \ S t :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj t⟩
  let ownRoot := familyRoots (S false) (j false)
  have hOwnRoot (t : Bool) : familyRoots (S t) (j t) = ownRoot := by
    obtain ⟨K₀, h₀⟩ := (hFamily.stage (S false)).fractional (j false) (hactiveJ false)
    obtain ⟨Kt, ht⟩ := (hFamily.stage (S t)).fractional (j t) (hactiveJ t)
    apply eq_of_aligned_rank_periods_long n r (by omega) hr
      (familyRoots (S t) (j t)) ownRoot ((hFamily.stage (S t)).relator (j t) (hactiveJ t))
      ((hFamily.stage (S false)).relator (j false) (hactiveJ false)) U Kt K₀
      (by simpa only [hSourceBody t] using ht) (by simpa only [hSourceBody false, ownRoot] using h₀)
    simpa only [hSourceBody t] using (hFamily.stage (S t)).sixteen_periods (hactiveJ t)
  have haInv : a⁻¹ ^ n ∈ relators n r := by
    have ha : a ^ n ∈ relators n r := by
      simpa only [hRootI false] using (hFamily.stage ∅).relator (i false) (hactive _)
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  exact rank_certification_own_complement_eq_of_common_guarded_source_cuts
    hm hn hbound hr hprev hFamily hSigned S i j k hj hij hjk ownRoot a⁻¹ c haInv hc
    U before after leftPad leftTail (fun _ => (List.replicate 47 c.toWord).flatten)
    rightPad hOwnRoot hSourceBody haLen hcLen hLeftBody hRightBody
    (fun t => (hLeftFacing t).le) (by
      intro t
      simp only [PowerRemainder.length_flatten_replicate]
      exact le_rfl)
    hSourceLeft hSourceRight

end BurnsideX.Proof
