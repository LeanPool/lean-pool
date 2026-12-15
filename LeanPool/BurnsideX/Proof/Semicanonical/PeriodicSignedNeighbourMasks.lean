/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementRightNeighbourLocality
public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover

/-! # Actual neighbour locality at the existing nonempty cube corners -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Read neighbour locality at the ACTUAL supplied masks. The turned source
keeps the explicit original n-123 bound; the protected target need only have
its remaining left31 reserve and16 core. No new complete78 family or domain
condition for an intermediate history is asserted. -/
theorem rank_certification_right_neighbour_guarded_eq_at_masks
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
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (S : Bool → Finset (Fin J)) (i j : Bool → Fin J)
    (hi : ∀ t, i t ∉ S t) (hj : ∀ t, j t ∉ S t) (horder : ∀ t, i t < j t)
    (a b : FreeGroup (Fin m)) (u z bridge reserve : List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots (S t) (i t) = a)
    (hRootJ : ∀ t, familyRoots (S t) (j t) = b)
    (hBodyI : ∀ t, (familyOcc (S t) (i t)).2.1 = u)
    (hBodyJ : ∀ t, (familyOcc (S t) (j t)).2.1 = z)
    (hUpper : u.length ≤ (n - 123) * a.toWord.length)
    (hzGuard : z = (List.replicate 31 b.toWord).flatten ++
      (List.replicate 16 b.toWord).flatten ++ reserve)
    (hBridge : ∀ t, (familyOcc (S t) (i t)).2.2 = bridge ++
      z.drop (31 * b.toWord.length) ++ (familyOcc (S t) (j t)).2.2)
    (hRightNonempty : ∀ t, (familyOcc (S t) (j t)).2.2 ≠ [])
    (hRightLetter : ((familyOcc (S false) (j false)).2.2).head? =
      ((familyOcc (S true) (j true)).2.2).head?) :
    ((signedOcc (insert (i false) (S false)) (j false)).2.1 =
      (signedOcc (insert (i true) (S true)) (j true)).2.1 ∧
      ((signedOcc (insert (i false) (S false)) (j false)).1).getLast? =
        ((signedOcc (insert (i true) (S true)) (j true)).1).getLast?) ∧
    ∃ guardLeft guardRight : Bool → List (Fin m × Bool), ∃ common commonTargetLeft : List
        (Fin m × Bool), ∀ t,
      (signedOcc (insert (i t) (S t)) (j t)).2.1 = commonTargetLeft ++
        (List.replicate 16 b.toWord).flatten ++ reserve ∧
      (signedOcc (insert (i t) (S t)) (i t)).2.1 = guardLeft t ++
        (List.replicate 16 a⁻¹.toWord).flatten ++ guardRight t ∧
      31 * a⁻¹.toWord.length < (guardLeft t).length ∧
      46 * a⁻¹.toWord.length < (guardRight t).length ∧
      (words (insert (i t) (S t))).toWord =
        ((signedOcc (insert (i t) (S t)) (i t)).1 ++ guardLeft t) ++
        (List.replicate 15 a⁻¹.toWord).flatten ++ common ++
        (List.replicate 16 b.toWord).flatten ++ reserve ++ (familyOcc (S t) (j t)).2.2 ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk ((signedOcc (insert (i t) (S t)) (i t)).1 ++ guardLeft t)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk (familyOcc (S t) (i t)).1 * a⁻¹ ^ 46) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk (((signedOcc (insert (i t) (S t)) (i t)).1 ++ guardLeft t) ++
          (List.replicate 16 a⁻¹.toWord).flatten)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk (familyOcc (S t) (i t)).1 * a⁻¹ ^ 62) := by
  have hactiveI (t : Bool) : i t ∈ Finset.univ \ S t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      hi t⟩
  have hactiveJ (t : Bool) : j t ∈ Finset.univ \ S t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      hj t⟩
  have hne (t : Bool) : j t ≠ i t := ne_of_gt (horder t)
  have ha : a ^ n ∈ relators n r := by
    simpa only [hRootI false] using (hFamily.stage (S false)).relator (i false) (hactiveI _)
  have hb : b ^ n ∈ relators n r := by
    simpa only [hRootJ false] using (hFamily.stage (S false)).relator (j false) (hactiveJ _)
  have hPeriodI (t : Bool) : a.toWord.length = lengths (i t) := by
    simpa only [hRootI t] using (hFamily.stage (S t)).period_length (i t) (hactiveI _)
  obtain ⟨KI, hFracI⟩ := (hFamily.stage (S false)).fractional (i false) (hactiveI _)
  have hu : u <+: (List.replicate KI a.toWord).flatten := by
    simpa only [hBodyI false, hRootI false] using hFracI
  obtain ⟨KJ, hFracJ⟩ := (hFamily.stage (S false)).fractional (j false) (hactiveJ _)
  have hz : z <+: (List.replicate KJ b.toWord).flatten := by
    simpa only [hBodyJ false, hRootJ false] using hFracJ
  have huLower : 16 * a.toWord.length ≤ u.length := by
    simpa only [hBodyI false, hRootI false] using (hFamily.stage (S false)).sixteen_periods
        (hactiveI _)
  have hzLower : 47 * b.toWord.length ≤ z.length := by
    have hlen := congrArg List.length hzGuard
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
    omega
  have hzDrop : z.drop (31 * b.toWord.length) = (List.replicate 16 b.toWord).flatten ++
      reserve := by
    rw [hzGuard]
    simpa only [List.append_assoc, PowerRemainder.length_flatten_replicate] using
      (List.drop_left (l₁ := (List.replicate 31 b.toWord).flatten)
        (l₂ := (List.replicate 16 b.toWord).flatten ++ reserve))
  have hBridgeFull (t : Bool) : (familyOcc (S t) (i t)).2.2 = bridge ++
      (List.replicate 16 b.toWord).flatten ++ reserve ++ (familyOcc (S t) (j t)).2.2 := by
    simpa only [hzDrop, List.append_assoc] using hBridge t
  have hFace (t : Bool) : words (insert (i t) (S t)) = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc (S t) (i t)).1 * (a ^ n)⁻¹ *
        FreeGroup.mk u * FreeGroup.mk (familyOcc (S t) (i t)).2.2) := by
    simpa only [hRootI t, hBodyI t] using (hFamily.face (S t) (i t) (hactiveI t)).2.1
  have hTargetTail (t : Bool) : (signedOcc (insert (i t) (S t)) (j t)).2.2 =
      (familyOcc (S t) (j t)).2.2 := by
    have htail := ((hSigned.face (S t) (i t) (hi t) (j t) (hne t)).after_context (horder t)).1
    have hsource := ((hSigned.side (S t) (j t)).unprocessed (hj t)).1
    simpa only [hsource] using htail
  have hTargetCore (t : Bool) : ∃ targetLeft : List (Fin m × Bool),
      (signedOcc (insert (i t) (S t)) (j t)).2.1 =
        targetLeft ++ (List.replicate 16 b.toWord).flatten ++ reserve := by
    have hmaxI : IsMaximalRankOccurrence n r (words (S t)) (familyOcc (S t) (i t)).1 u
        (familyOcc (S t) (i t)).2.2 := by
      simpa only [hBodyI t] using (hFamily.stage (S t)).maximal (i t) (hactiveI t)
    have hmaxJ : IsMaximalRankOccurrence n r (words (S t)) (familyOcc (S t) (j t)).1 z
        (familyOcc (S t) (j t)).2.2 := by
      simpa only [hBodyJ t] using (hFamily.stage (S t)).maximal (j t) (hactiveJ t)
    obtain ⟨C, M', P', c', N', _hTurn, hC, hnew, _hrel, _hlen, _hfrac, _hword, _hlo, _hhi⟩ :=
      exists_rank_turn_with_protected_right_neighbour_core m n hm hn hbound r hr hprev
        (words (S t)) a b (hFamily.stage (S t)).canonical ha hb
        (familyOcc (S t) (i t)).1 u (familyOcc (S t) (i t)).2.2
        (familyOcc (S t) (j t)).1 z (familyOcc (S t) (j t)).2.2
        (List.replicate 31 b.toWord).flatten (List.replicate 16 b.toWord).flatten reserve KI KJ
        hmaxI hmaxJ hu hz huLower
        (hUpper.trans (Nat.mul_le_mul_right _ (by omega : n - 123 ≤ n - 46))) hzLower
        ((hFamily.stage (S t)).ordered (i t) (hactiveI t) (j t) (hactiveJ t) (horder t)) hzGuard
        (by simp only [PowerRemainder.length_flatten_replicate]; exact le_rfl)
    have hCeq : C = words (insert (i t) (S t)) := hC.trans (hFace t).symm
    rw [hCeq] at hnew
    have heq := hnew.eq_of_same_end (words (insert (i t) (S t))) M'
      (P' ++ (List.replicate 16 b.toWord).flatten ++ reserve) (familyOcc (S t) (j t)).2.2
      (signedOcc (insert (i t) (S t)) (j t)).1 (signedOcc (insert (i t) (S t)) (j t)).2.1
      (signedOcc (insert (i t) (S t)) (j t)).2.2
      (hSigned.side (insert (i t) (S t)) (j t)).maximal (by rw [hTargetTail t])
    exact ⟨P', heq.2.1.symm⟩
  choose targetLeft hTargetBody using hTargetCore
  let V := ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
  have hc : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  obtain ⟨hV, hVlen⟩ := complement_prefix_and_length a hacyc n u KI hu
    (hUpper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 123)))
    ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
  have hVlong : 123 * a⁻¹.toWord.length ≤ V.length := by
    have hsplit : (n - 123) * a.toWord.length + 123 * a.toWord.length = n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 123 ≤ n)]
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    dsimp only [V]
    omega
  have hDiagrams (t : Bool) : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List
      (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (familyOcc (S t) (i t)).1 V
        (words (insert (i t) (S t))) p d₁ d₂ d₃ e (signedRoots (insert (i t) (S t)) (i t))
        middle tail (signedOcc (insert (i t) (S t)) (i t)) a⁻¹.toWord.length := by
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hdiagram⟩ :=
      hSigned.processed_diagram (insert (i t) (S t)) (i t) (Finset.mem_insert_self _ _)
    refine ⟨p, d₁, d₂, d₃, e, middle, tail, ?_⟩
    simpa only [Finset.erase_insert (hi t), hRootI t, hBodyI t, V,
      FreeGroup.toWord_inv, FreeGroup.invRev_length, hPeriodI t] using hdiagram
  choose p d₁ d₂ d₃ e middle tail hDiagram using hDiagrams
  apply right_neighbour_guarded_body_and_left_letter_eq_of_common_raw_turn_and_tail m n hm hn
      hbound r hr hprev a⁻¹ b hc hb
    V bridge reserve n hV hVlong
    (fun t => words (insert (i t) (S t))) p d₁ d₂ d₃ e
    (fun t => signedRoots (insert (i t) (S t)) (i t))
    (fun t => signedRoots (insert (i t) (S t)) (j t))
    (fun t => (familyOcc (S t) (i t)).1) (fun t => (familyOcc (S t) (j t)).2.2)
    middle tail targetLeft (fun t => signedOcc (insert (i t) (S t)) (i t))
    (fun t => signedOcc (insert (i t) (S t)) (j t)) hDiagram
    (fun t => (hSigned.side (insert (i t) (S t)) (j t)).canonical)
  · intro t
    simpa only [V, FreeGroup.mk_toWord, hBridgeFull t, mul_assoc] using hFace t
  · exact fun t => (hSigned.side (insert (i t) (S t)) (j t)).maximal
  · exact fun t => (hSigned.side (insert (i t) (S t)) (j t)).relator
  · exact fun t => (hSigned.side (insert (i t) (S t)) (j t)).fractional
  · exact hTargetBody
  · exact hTargetTail
  · exact fun t => hSigned.ordered (insert (i t) (S t)) (horder t)
  · exact hRightNonempty
  · exact hRightLetter

end BurnsideX.Proof
