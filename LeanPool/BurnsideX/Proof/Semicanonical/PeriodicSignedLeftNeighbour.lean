/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementLeftPrefixLocality
public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover

/-! # Actual masked left-neighbour corners, including an extended terminal mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual masked family supplies the right-hand turn and its processed
diagram. Prescribe the common original target guard, retain its right reserve,
and identify the transported target by its actual unchanged START. The turned
bodies may have different endpoints; their roots and initial phase agree.
No complete >=78 family is reconstructed after earlier turns. -/
theorem rank_certification_left_neighbour_guarded_window_of_common_source_cut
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
    (hi : ∀ t, i t ∉ S t) (hj : ∀ t, j t ∉ S t) (horder : ∀ t, j t < i t)
    (a b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r)
    (reserve bridge : List (Fin m × Bool)) (sourceRight : Bool → List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots (S t) (i t) = a)
    (hUpperI : ∀ t, (familyOcc (S t) (i t)).2.1.length ≤ (n - 123) * a.toWord.length)
    (hPeriodB : ∀ t, b.toWord.length = lengths (j t))
    (hTargetBody : ∀ t, (familyOcc (S t) (j t)).2.1 = reserve ++
      (List.replicate 16 b.toWord).flatten ++ sourceRight t)
    (hReserveRight : ∀ t, 31 * lengths (j t) ≤ (sourceRight t).length)
    (hBridge : ∀ t, (familyOcc (S t) (i t)).1 =
      (familyOcc (S t) (j t)).1 ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge)
    (hLeftNonempty : ∀ t, (familyOcc (S t) (j t)).1 ≠ [])
    (hLeftLetter : ((familyOcc (S false) (j false)).1).getLast? =
      ((familyOcc (S true) (j true)).1).getLast?) :
    ∃ residualRight windowMiddle : List (Fin m × Bool),
    ∃ guardLeft guardRight : Bool → List (Fin m × Bool),
      (∀ t, (signedOcc (insert (i t) (S t)) (j t)).2.1 = reserve ++
        (List.replicate 16 b.toWord).flatten ++ residualRight) ∧
      ((signedOcc (insert (i false) (S false)) (j false)).2.2).head? =
        ((signedOcc (insert (i true) (S true)) (j true)).2.2).head? ∧
      (∀ t, (signedOcc (insert (i t) (S t)) (i t)).2.1 = guardLeft t ++
        (List.replicate 16 a⁻¹.toWord).flatten ++ guardRight t) ∧
      (∀ t, 47 * a⁻¹.toWord.length < (guardLeft t).length ∧
        30 * a⁻¹.toWord.length < (guardRight t).length) ∧
      (∀ t, (words (insert (i t) (S t))).toWord =
        ((familyOcc (S t) (j t)).1 ++ reserve) ++ (List.replicate 16 b.toWord).flatten ++
          windowMiddle ++ (List.replicate 15 a⁻¹.toWord).flatten ++
            (a⁻¹.toWord ++ guardRight t ++ (signedOcc (insert (i t) (S t)) (i t)).2.2)) ∧
      (∀ t, (familyOcc (S t) (j t)).1 ++ reserve ++ (List.replicate 16 b.toWord).flatten ++
        windowMiddle = (signedOcc (insert (i t) (S t)) (i t)).1 ++ guardLeft t) ∧
      (∀ t, QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk ((signedOcc (insert (i t) (S t)) (i t)).1 ++ guardLeft t)) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk ((familyOcc (S t) (j t)).1 ++ reserve ++
            (List.replicate 16 b.toWord).flatten ++ bridge) * a⁻¹ ^ 62)) ∧
      (∀ t, QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk (((signedOcc (insert (i t) (S t)) (i t)).1 ++ guardLeft t) ++
            (List.replicate 16 a⁻¹.toWord).flatten)) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk ((familyOcc (S t) (j t)).1 ++ reserve ++
            (List.replicate 16 b.toWord).flatten ++ bridge) * a⁻¹ ^ 78)) := by
  have hactiveI (t : Bool) : i t ∈ Finset.univ \ S t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      hi t⟩
  have hactiveJ (t : Bool) : j t ∈ Finset.univ \ S t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      hj t⟩
  have hne (t : Bool) : j t ≠ i t := ne_of_lt (horder t)
  have ha : a ^ n ∈ relators n r := by
    simpa only [hRootI false] using (hFamily.stage (S false)).relator (i false) (hactiveI false)
  have hPeriodI (t : Bool) : a.toWord.length = lengths (i t) := by
    simpa only [hRootI t] using (hFamily.stage (S t)).period_length (i t) (hactiveI t)
  have hFracI (t : Bool) : ∃ K : ℕ, (familyOcc (S t) (i t)).2.1 <+:
      (List.replicate K a.toWord).flatten := by
    simpa only [hRootI t] using (hFamily.stage (S t)).fractional (i t) (hactiveI t)
  choose KI hFracI using hFracI
  have hFace (t : Bool) : words (insert (i t) (S t)) = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc (S t) (i t)).1 * (a ^ n)⁻¹ *
        FreeGroup.mk (familyOcc (S t) (i t)).2.1 * FreeGroup.mk (familyOcc (S t) (i t)).2.2) := by
    simpa only [hRootI t] using (hFamily.face (S t) (i t) (hactiveI t)).2.1
  have hTargetHead (t : Bool) :
      (signedOcc (insert (i t) (S t)) (j t)).1 = (familyOcc (S t) (j t)).1 := by
    have hhead := ((hSigned.face (S t) (i t) (hi t) (j t) (hne t)).before_context (horder t)).1
    have hsource := ((hSigned.side (S t) (j t)).unprocessed (hj t)).1
    simpa only [hsource] using hhead
  have hTargetCore (t : Bool) : ∃ targetRight : List (Fin m × Bool),
      (signedOcc (insert (i t) (S t)) (j t)).2.1 = reserve ++
        (List.replicate 16 b.toWord).flatten ++ targetRight := by
    have hstage := hFamily.stage (S t)
    obtain ⟨KJ, hFracJ⟩ := hstage.fractional (j t) (hactiveJ t)
    have hJlen : (familyRoots (S t) (j t)).toWord.length = b.toWord.length :=
      (hstage.period_length (j t) (hactiveJ t)).trans (hPeriodB t).symm
    have hlongJ : 47 * (familyRoots (S t) (j t)).toWord.length ≤
        (familyOcc (S t) (j t)).2.1.length := by
      have hres := hReserveRight t
      rw [← hPeriodB t] at hres
      rw [hJlen, hTargetBody t]
      simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨C, Q', T', N', _hTurn, hC, hnew, _hfrac, _hword, _hlo, _hhi⟩ :=
      exists_rank_turn_with_protected_left_neighbour_core m n hm hn hbound r hr hprev
        (words (S t)) a (familyRoots (S t) (j t)) hstage.canonical ha
        (hstage.relator (j t) (hactiveJ t))
        (familyOcc (S t) (i t)).1 (familyOcc (S t) (i t)).2.1 (familyOcc (S t) (i t)).2.2
        (familyOcc (S t) (j t)).1 (familyOcc (S t) (j t)).2.1 (familyOcc (S t) (j t)).2.2
        reserve (List.replicate 16 b.toWord).flatten (sourceRight t) (KI t) KJ
        (hstage.maximal (i t) (hactiveI t)) (hstage.maximal (j t) (hactiveJ t))
        (hFracI t) hFracJ
        (by simpa only [hRootI t] using hstage.sixteen_periods (hactiveI t))
        ((hUpperI t).trans (Nat.mul_le_mul_right _ (by omega : n - 123 ≤ n - 46)))
        hlongJ (hstage.ordered (j t) (hactiveJ t) (i t) (hactiveI t) (horder t))
        (hTargetBody t) (by
          simpa only [hstage.period_length (j t) (hactiveJ t)] using hReserveRight t)
    have hCeq : C = words (insert (i t) (S t)) := hC.trans (hFace t).symm
    rw [hCeq] at hnew
    have heq := hnew.eq_of_same_start (words (insert (i t) (S t)))
      (familyOcc (S t) (j t)).1 (reserve ++ (List.replicate 16 b.toWord).flatten ++ Q') T'
      (signedOcc (insert (i t) (S t)) (j t)).1
      (signedOcc (insert (i t) (S t)) (j t)).2.1 (signedOcc (insert (i t) (S t)) (j t)).2.2
      (hSigned.side (insert (i t) (S t)) (j t)).maximal (by rw [hTargetHead t])
    exact ⟨Q', heq.2.1.symm⟩
  choose targetRight hTargetCore using hTargetCore
  let V := fun t => ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc (S t) (i t)).2.1).toWord
  have hc : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hRaw (t : Bool) : V t <+: (List.replicate n a⁻¹.toWord).flatten ∧
      123 * a⁻¹.toWord.length ≤ (V t).length := by
    obtain ⟨hV, hVlen⟩ := complement_prefix_and_length a
      (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n
      (familyOcc (S t) (i t)).2.1 (KI t) (hFracI t)
      ((hUpperI t).trans (Nat.mul_le_mul_right _ (Nat.sub_le n 123)))
      ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc (S t) (i t)).2.1) rfl
    refine ⟨hV, ?_⟩
    have hsplit : (n - 123) * a.toWord.length + 123 * a.toWord.length = n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 123 ≤ n)]
    have hupper := hUpperI t
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    dsimp only [V]
    omega
  have hDiagrams (t : Bool) : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List
      (Fin m × Bool),
      RankComplementDiagramHypotheses m n r
        ((familyOcc (S t) (j t)).1 ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge)
        (V t) (words (insert (i t) (S t))) p d₁ d₂ d₃ e
        (signedRoots (insert (i t) (S t)) (i t)) middle tail
        (signedOcc (insert (i t) (S t)) (i t)) a⁻¹.toWord.length := by
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hdiagram⟩ :=
      hSigned.processed_diagram (insert (i t) (S t)) (i t) (Finset.mem_insert_self _ _)
    refine ⟨p, d₁, d₂, d₃, e, middle, tail, ?_⟩
    simpa only [Finset.erase_insert (hi t), hRootI t, V, hBridge t,
      FreeGroup.toWord_inv, FreeGroup.invRev_length, hPeriodI t] using hdiagram
  choose p d₁ d₂ d₃ e middle tail hDiagram using hDiagrams
  exact left_neighbour_guarded_window_of_common_prefix_turn_and_head
    m n hm hn hbound r hr hprev a⁻¹ b hc hb V bridge reserve (fun _ => n)
    (fun t => (hRaw t).1) (fun t => (hRaw t).2)
    (fun t => words (insert (i t) (S t))) p d₁ d₂ d₃ e
    (fun t => signedRoots (insert (i t) (S t)) (i t))
    (fun t => signedRoots (insert (i t) (S t)) (j t))
    (fun t => (familyOcc (S t) (j t)).1) middle tail targetRight
    (fun t => signedOcc (insert (i t) (S t)) (i t))
    (fun t => signedOcc (insert (i t) (S t)) (j t)) hDiagram
    (fun t => (hSigned.side (insert (i t) (S t)) (j t)).canonical)
    (fun t => (hSigned.side (insert (i t) (S t)) (j t)).maximal)
    (fun t => (hSigned.side (insert (i t) (S t)) (j t)).relator)
    (fun t => (hSigned.side (insert (i t) (S t)) (j t)).fractional)
    hTargetCore hTargetHead (fun t => hSigned.ordered _ (horder t)) hLeftNonempty hLeftLetter

/-- The guarded-body projection retains the common constructed right reserve. -/
theorem rank_certification_left_neighbour_guard_and_right_letter_eq_of_common_source_cut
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
    (hi : ∀ t, i t ∉ S t) (hj : ∀ t, j t ∉ S t) (horder : ∀ t, j t < i t)
    (a b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r)
    (reserve bridge : List (Fin m × Bool)) (sourceRight : Bool → List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots (S t) (i t) = a)
    (hUpperI : ∀ t, (familyOcc (S t) (i t)).2.1.length ≤ (n - 123) * a.toWord.length)
    (hPeriodB : ∀ t, b.toWord.length = lengths (j t))
    (hTargetBody : ∀ t, (familyOcc (S t) (j t)).2.1 = reserve ++
      (List.replicate 16 b.toWord).flatten ++ sourceRight t)
    (hReserveRight : ∀ t, 31 * lengths (j t) ≤ (sourceRight t).length)
    (hBridge : ∀ t, (familyOcc (S t) (i t)).1 =
      (familyOcc (S t) (j t)).1 ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge)
    (hLeftNonempty : ∀ t, (familyOcc (S t) (j t)).1 ≠ [])
    (hLeftLetter : ((familyOcc (S false) (j false)).1).getLast? =
      ((familyOcc (S true) (j true)).1).getLast?) :
    ∃ targetRight : List (Fin m × Bool),
      (∀ t, (signedOcc (insert (i t) (S t)) (j t)).2.1 = reserve ++
        (List.replicate 16 b.toWord).flatten ++ targetRight) ∧
      ((signedOcc (insert (i false) (S false)) (j false)).2.2).head? =
        ((signedOcc (insert (i true) (S true)) (j true)).2.2).head? := by
  obtain ⟨residualRight, windowMiddle, guardLeft, guardRight, hbody, hletter,
    _hGuardBody, _hReserves, _hWindow, _hCut, _hStartClass, _hEndClass⟩ :=
    rank_certification_left_neighbour_guarded_window_of_common_source_cut
      hm hn hbound hr hprev hFamily hSigned S i j hi hj horder a b hb reserve bridge sourceRight
      hRootI hUpperI hPeriodB hTargetBody hReserveRight hBridge hLeftNonempty hLeftLetter
  exact ⟨residualRight, hbody, hletter⟩
/-- The body/letter projection preserves the earlier caller contract. -/
theorem rank_certification_left_neighbour_body_and_right_letter_eq_of_common_source_cut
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
    (hi : ∀ t, i t ∉ S t) (hj : ∀ t, j t ∉ S t) (horder : ∀ t, j t < i t)
    (a b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r)
    (reserve bridge : List (Fin m × Bool)) (sourceRight : Bool → List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots (S t) (i t) = a)
    (hUpperI : ∀ t, (familyOcc (S t) (i t)).2.1.length ≤ (n - 123) * a.toWord.length)
    (hPeriodB : ∀ t, b.toWord.length = lengths (j t))
    (hTargetBody : ∀ t, (familyOcc (S t) (j t)).2.1 = reserve ++
      (List.replicate 16 b.toWord).flatten ++ sourceRight t)
    (hReserveRight : ∀ t, 31 * lengths (j t) ≤ (sourceRight t).length)
    (hBridge : ∀ t, (familyOcc (S t) (i t)).1 =
      (familyOcc (S t) (j t)).1 ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge)
    (hLeftNonempty : ∀ t, (familyOcc (S t) (j t)).1 ≠ [])
    (hLeftLetter : ((familyOcc (S false) (j false)).1).getLast? =
      ((familyOcc (S true) (j true)).1).getLast?) :
    (signedOcc (insert (i false) (S false)) (j false)).2.1 =
      (signedOcc (insert (i true) (S true)) (j true)).2.1 ∧
    ((signedOcc (insert (i false) (S false)) (j false)).2.2).head? =
      ((signedOcc (insert (i true) (S true)) (j true)).2.2).head? := by
  obtain ⟨targetRight, hbody, hletter⟩ :=
    rank_certification_left_neighbour_guard_and_right_letter_eq_of_common_source_cut
      hm hn hbound hr hprev hFamily hSigned S i j hi hj horder a b hb reserve bridge sourceRight
      hRootI hUpperI hPeriodB hTargetBody hReserveRight hBridge hLeftNonempty hLeftLetter
  exact ⟨(hbody false).trans (hbody true).symm, hletter⟩
end BurnsideX.Proof
