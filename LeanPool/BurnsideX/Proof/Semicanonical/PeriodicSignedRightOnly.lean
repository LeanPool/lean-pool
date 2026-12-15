/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedOwnTurn

/-! # The actual own-complement corner after the right neighbour -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The left original guard survives the nonedge right turn. Actual original
bridge cuts and maximal order construct its common before piece. The right
turn constructs the common after piece, even when its terminal body extends.
The own-turn comparison therefore uses actual preserved outer guards. -/
theorem rank_certification_right_neighbour_own_complement_eq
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
    (hRootI : ∀ t, familyRoots ∅ (i t) = a)
    (hRootJ : ∀ t, familyRoots ∅ (j t) = b)
    (hRootK : ∀ t, familyRoots ∅ (k t) = c)
    (hBodyI : ∀ t, (familyOcc ∅ (i t)).2.1 = u)
    (hBodyJ : ∀ t, (familyOcc ∅ (j t)).2.1 = z)
    (hzGuard : z = (List.replicate 31 b.toWord).flatten ++
      (List.replicate 16 b.toWord).flatten ++ reserve)
    (hReserve : 31 * b.toWord.length ≤ reserve.length)
    (hBridgeLeft : ∀ t, (familyOcc ∅ (i t)).2.2 = bridgeLeft ++
      z.drop (31 * b.toWord.length) ++ (familyOcc ∅ (j t)).2.2)
    (hBridgeRight : ∀ t, (familyOcc ∅ (k t)).1 = (familyOcc ∅ (j t)).1 ++
      (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten ++ bridgeRight)
    (hLeftLetter : ((familyOcc ∅ (j false)).1).getLast? =
      ((familyOcc ∅ (j true)).1).getLast?) :
    (signedOcc (insert (j false) {k false}) (j false)).2.1 =
      (signedOcc (insert (j true) {k true}) (j true)).2.1 ∧
    signedRoots (insert (j false) {k false}) (j false) =
      signedRoots (insert (j true) {k true}) (j true) := by
  have hactive (q : Fin J) : q ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hjkNe (t : Bool) : j t ≠ k t := ne_of_lt (hjk t)
  have hikNe (t : Bool) : i t ≠ k t := ne_of_lt ((hij t).trans (hjk t))
  have ha : a ^ n ∈ relators n r := by
    simpa only [hRootI false] using (hFamily.stage ∅).relator (i false) (hactive _)
  have hb : b ^ n ∈ relators n r := by
    simpa only [hRootJ false] using (hFamily.stage ∅).relator (j false) (hactive _)
  have haLen (t : Bool) : a.toWord.length = lengths (i t) := by
    simpa only [hRootI t] using (hFamily.stage ∅).period_length (i t) (hactive _)
  have hbLen (t : Bool) : b.toWord.length = lengths (j t) := by
    simpa only [hRootJ t] using (hFamily.stage ∅).period_length (j t) (hactive _)
  have hcLen (t : Bool) : c⁻¹.toWord.length = lengths (k t) := by
    simpa only [hRootK t, FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      (hFamily.stage ∅).period_length (k t) (hactive _)
  obtain ⟨KI, hFracI⟩ := (hFamily.stage ∅).fractional (i false) (hactive _)
  have hu : u <+: (List.replicate KI a.toWord).flatten := by
    simpa only [hRootI false, hBodyI false] using hFracI
  have huLong : 78 * a.toWord.length ≤ u.length := by
    simpa only [hBodyI false, ← haLen false] using (hFamily.original_bounds (i false)).1
  obtain ⟨leftFacing, huGuard, hLeftReserve⟩ := exists_original_periodic_guard_at_offset
    a.toWord u KI 15 16 47 hu (by simpa only [show 15 + 16 + 47 = 78 from rfl] using huLong)
  have hzDrop : z.drop (31 * b.toWord.length) = (List.replicate 16 b.toWord).flatten ++
      reserve := by
    rw [hzGuard]
    simpa only [List.append_assoc, PowerRemainder.length_flatten_replicate] using
      (List.drop_left (l₁ := (List.replicate 31 b.toWord).flatten)
        (l₂ := (List.replicate 16 b.toWord).flatten ++ reserve))
  have hOriginalCut (t : Bool) : (familyOcc ∅ (j t)).1 ++ (List.replicate 31 b.toWord).flatten =
      (familyOcc ∅ (i t)).1 ++ u ++ bridgeLeft := by
    have hIword := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
      ((hFamily.stage ∅).maximal (i t) (hactive _))).2.1
    have hJword := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
      ((hFamily.stage ∅).maximal (j t) (hactive _))).2.1
    rw [hBodyI t, hBridgeLeft t, hzDrop] at hIword
    rw [hBodyJ t, hzGuard] at hJword
    apply List.append_cancel_right (bs := (List.replicate 16 b.toWord).flatten ++ reserve ++
      (familyOcc ∅ (j t)).2.2)
    simpa only [List.append_assoc] using hJword.symm.trans hIword
  have hBeforeLength : ((familyOcc ∅ (i false)).1 ++ (List.replicate 15 a.toWord).flatten ++
      (List.replicate 15 a.toWord).flatten).length ≤ (familyOcc ∅ (j false)).1.length := by
    obtain ⟨KJ, hFracJ⟩ := (hFamily.stage ∅).fractional (j false) (hactive _)
    have he := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hFamily.stage ∅).maximal (i false)
        (hactive _)).end_le_start_add_sixteen
      m n hm hn hbound r hr hprev (words ∅)
      (familyOcc ∅ (i false)).1 (familyOcc ∅ (i false)).2.1 (familyOcc ∅ (i false)).2.2
      (familyOcc ∅ (j false)).1 (familyOcc ∅ (j false)).2.1 (familyOcc ∅ (j false)).2.2
      ((hFamily.stage ∅).maximal (j false) (hactive _))
      (familyRoots ∅ (i false)) (familyRoots ∅ (j false))
      ((hFamily.stage ∅).relator (i false) (hactive _)) ((hFamily.stage ∅).relator (j false)
          (hactive _))
      KI KJ hFracI hFracJ (hFamily.ordered (hij false))).1
    rw [hBodyI false, hRootI false] at he
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hSplit (d : FreeGroup (Fin m)) :
      (List.replicate 16 d.toWord).flatten = (List.replicate 15 d.toWord).flatten ++ d.toWord := by
    rw [show 16 = 15 + 1 from rfl, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hPreOuter : (familyOcc ∅ (i false)).1 ++ (List.replicate 15 a.toWord).flatten ++
      (List.replicate 15 a.toWord).flatten <+:
        (familyOcc ∅ (j false)).1 ++ (List.replicate 31 b.toWord).flatten :=
    ⟨a.toWord ++ leftFacing ++ bridgeLeft, by
      simpa only [huGuard, hSplit, List.append_assoc] using (hOriginalCut false).symm⟩
  obtain ⟨before, hbefore⟩ := List.prefix_of_prefix_length_le hPreOuter
    (List.prefix_append (familyOcc ∅ (j false)).1 (List.replicate 31 b.toWord).flatten)
        hBeforeLength
  have hCommonBefore : u ++ bridgeLeft = (List.replicate 15 a.toWord).flatten ++
      (List.replicate 15 a.toWord).flatten ++ before ++ (List.replicate 31 b.toWord).flatten := by
    apply List.append_cancel_left (as := (familyOcc ∅ (i false)).1)
    simpa only [← hbefore, List.append_assoc] using (hOriginalCut false).symm
  have hBefore (t : Bool) : (familyOcc ∅ (j t)).1 = (familyOcc ∅ (i t)).1 ++
      (List.replicate 15 a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten ++ before := by
    apply List.append_cancel_right (bs := (List.replicate 31 b.toWord).flatten)
    simpa only [hCommonBefore, List.append_assoc] using hOriginalCut t
  have hLeftNonempty (t : Bool) : (familyOcc ∅ (j t)).1 ≠ [] := by
    have ho := hFamily.ordered (hij t)
    change (familyOcc ∅ (i t)).1.length < (familyOcc ∅ (j t)).1.length at ho
    intro he
    rw [he] at ho
    simp only [List.length_nil] at ho
    omega
  have hUpperK (t : Bool) : (familyOcc ∅ (k t)).2.1.length ≤ (n - 123) * c.toWord.length := by
    simpa only [← (hFamily.stage ∅).period_length (k t) (hactive _), hRootK t]
      using hNarrow (k t)
  obtain ⟨targetRight, rightMiddle, rightPad, rightTail, hBody, _hLetter,
      hRightBody, hRightReserves, hWindow, hRightCut, _hClass, _hClassEnd⟩ :=
    rank_certification_left_neighbour_guarded_window_of_common_source_cut
      hm hn hbound hr hprev hFamily hSigned (fun _ => ∅) k j (by simp) (by simp) hjk c b hb
      (List.replicate 31 b.toWord).flatten bridgeRight (fun _ => reserve)
      hRootK hUpperK hbLen (by intro t; simpa only [hBodyJ t] using hzGuard)
      (by intro t; simpa only [← hbLen t] using hReserve) hBridgeRight hLeftNonempty hLeftLetter
  simp only [Finset.insert_empty] at hBody hRightBody hRightReserves hWindow hRightCut
  let S := fun t => ({k t} : Finset (Fin J))
  let U := (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten ++
      targetRight
  have hj (t : Bool) : j t ∉ S t := by simpa only [S, Finset.mem_singleton] using hjkNe t
  have hOldJ (t : Bool) := ((hSigned.side (S t) (j t)).unprocessed (hj t)).1
  have hSourceBody (t : Bool) : (familyOcc (S t) (j t)).2.1 = U := by
    simpa only [← hOldJ t] using hBody t
  have hJTransport (t : Bool) := hSigned.face ∅ (k t) (by simp) (j t) (hjkNe t)
  have hITransport (t : Bool) := hSigned.face ∅ (k t) (by simp) (i t) (hikNe t)
  simp only [Finset.insert_empty] at hJTransport hITransport
  have hJHead (t : Bool) : (familyOcc (S t) (j t)).1 = (familyOcc ∅ (j t)).1 := by
    simpa only [← hOldJ t, ((hSigned.side ∅ (j t)).unprocessed (by simp)).1]
      using ((hJTransport t).before_context (hjk t)).1
  have hIHead (t : Bool) : (signedOcc (S t) (i t)).1 = (familyOcc ∅ (i t)).1 := by
    simpa only [S, ((hSigned.side ∅ (i t)).unprocessed (by simp)).1]
      using ((hITransport t).before_context ((hij t).trans (hjk t))).1
  have hnotEdge (t : Bool) : ¬ E (k t) (i t) := by
    intro hedge
    rcases (hFamily.graph _ _).mp hedge with hc | hc
    · exact (not_lt_of_ge hc.1.le) ((hij t).trans (hjk t))
    · exact hc.2 (hij t) (hjk t)
  have hLeftBody (t : Bool) : (signedOcc (S t) (i t)).2.1 =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate 16 a.toWord).flatten ++
          leftFacing := by
    have he := ((hITransport t).noninteracting (hnotEdge t)).1
    simpa only [S, ((hSigned.side ∅ (i t)).unprocessed (by simp)).1, hBodyI t, huGuard] using he
  have hSourceLeft (t : Bool) : (familyOcc (S t) (j t)).1 =
      ((signedOcc (S t) (i t)).1 ++ (List.replicate 15 a.toWord).flatten) ++
        (List.replicate 15 a.toWord).flatten ++ before := by
    simpa only [hJHead t, hIHead t, List.append_assoc] using hBefore t
  have hWordFromJ (t : Bool) : (words (S t)).toWord =
      (familyOcc (S t) (j t)).1 ++ (List.replicate 31 b.toWord).flatten ++
        (List.replicate 16 b.toWord).flatten ++ rightMiddle ++
          (List.replicate 16 c⁻¹.toWord).flatten ++ rightTail t ++ (signedOcc (S t) (k t)).2.2 := by
    simpa only [S, hJHead t, hSplit, List.append_assoc] using hWindow t
  have hTailWord (t : Bool) : targetRight ++ (familyOcc (S t) (j t)).2.2 =
      rightMiddle ++ (List.replicate 16 c⁻¹.toWord).flatten ++ rightTail t ++
        (signedOcc (S t) (k t)).2.2 := by
    have hw := ((isMaximalRankOccurrence_iff n r (words (S t)) _ _ _).mp
      ((hFamily.stage (S t)).maximal (j t) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj t⟩))).2.1
    apply List.append_cancel_left (as := (familyOcc (S t) (j t)).1 ++
      (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten)
    simpa only [hSourceBody t, U, List.append_assoc] using hw.symm.trans (hWordFromJ t)
  have hRightLength : targetRight.length ≤ rightMiddle.length := by
    obtain ⟨H, hH⟩ := (hSigned.side (S false) (j false)).fractional
    obtain ⟨G, hG⟩ := (hSigned.side (S false) (k false)).fractional
    have he := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side (S false)
        (j false)).maximal).end_le_start_add_sixteen
      m n hm hn hbound r hr hprev (words (S false))
      (signedOcc (S false) (j false)).1 (signedOcc (S false) (j false)).2.1 (signedOcc (S false)
          (j false)).2.2
      (signedOcc (S false) (k false)).1 (signedOcc (S false) (k false)).2.1 (signedOcc (S false)
          (k false)).2.2
      (hSigned.side (S false) (k false)).maximal (signedRoots (S false) (j false))
      (signedRoots (S false) (k false)) (hSigned.side (S false) (j false)).relator
      (hSigned.side (S false) (k false)).relator H G hH hG (hSigned.ordered (S false)
          (hjk false))).2
    rw [(hSigned.side (S false) (k false)).period_length, ← hcLen false, hOldJ false,
      hSourceBody false] at he
    have hc := congrArg List.length (hRightCut false)
    have hreserve := (hRightReserves false).1
    simp only [hJHead false, S, U, List.length_append,
      PowerRemainder.length_flatten_replicate] at he hc
    omega
  have hPreRight : targetRight <+: rightMiddle := List.prefix_of_prefix_length_le
    (List.prefix_append targetRight (familyOcc (S false) (j false)).2.2)
    (show rightMiddle <+: targetRight ++ (familyOcc (S false) (j false)).2.2 from
      ⟨(List.replicate 16 c⁻¹.toWord).flatten ++ rightTail false ++ (signedOcc (S false)
          (k false)).2.2,
        by simpa only [List.append_assoc] using (hTailWord false).symm⟩) hRightLength
  obtain ⟨after, hafter⟩ := hPreRight
  have hSourceRight (t : Bool) : (familyOcc (S t) (j t)).2.2 = after ++
      (List.replicate 16 c⁻¹.toWord).flatten ++ rightTail t ++ (signedOcc (S t) (k t)).2.2 := by
    apply List.append_cancel_left (as := targetRight)
    simpa only [← hafter, List.append_assoc] using hTailWord t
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
  have hcInv : c⁻¹ ^ n ∈ relators n r := by
    have hc : c ^ n ∈ relators n r := by
      simpa only [hRootK false] using (hFamily.stage ∅).relator (k false) (hactive _)
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (c ^ n) hc
  exact rank_certification_own_complement_eq_of_common_guarded_source_cuts
    hm hn hbound hr hprev hFamily hSigned S i j k hj hij hjk ownRoot a c⁻¹ ha hcInv
    U before after (fun _ => (List.replicate 15 a.toWord).flatten) (fun _ => leftFacing)
    rightPad rightTail hOwnRoot hSourceBody haLen hcLen hLeftBody hRightBody
    (by intro t; omega) (fun t => (hRightReserves t).1.le) hSourceLeft hSourceRight

end BurnsideX.Proof
