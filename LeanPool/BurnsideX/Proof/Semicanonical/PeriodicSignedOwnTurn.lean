/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedLeftNeighbour
public import LeanPool.BurnsideX.Proof.Turns.ComplementOwnTurnLocality

/-! # The actual own-label mask between prescribed neighbouring source guards -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The overlap bound between ordered occurrences with their fractional periods. -/
theorem ordered_fractional_marks_end_bound {m n r : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A a b : FreeGroup (Fin m)}
    {i j : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (hi : IsMaximalRankOccurrence n r A i.1 i.2.1 i.2.2)
    (hj : IsMaximalRankOccurrence n r A j.1 j.2.1 j.2.2)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hFracI : ∃ K : ℕ, i.2.1 <+: (List.replicate K a.toWord).flatten)
    (hFracJ : ∃ K : ℕ, j.2.1 <+: (List.replicate K b.toWord).flatten)
    (horder : i.1.length < j.1.length) :
    i.1.length + i.2.1.length ≤ j.1.length + 16 * a.toWord.length ∧
      i.1.length + i.2.1.length ≤ j.1.length + 16 * b.toWord.length := by
  obtain ⟨KI, hI⟩ := hFracI
  obtain ⟨KJ, hJ⟩ := hFracJ
  exact hi.end_le_start_add_sixteen m n hm hn hbound r hr hprev A i.1 i.2.1 i.2.2
    j.1 j.2.1 j.2.2 hj a b ha hb KI KJ hI hJ horder

private theorem own_turn_between_preserved_guards
    (m n r J : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    (triangles : ℕ →
      FreeGroup (Fin m) →
        FreeGroup (Fin m) →
          FreeGroup (Fin m) ×
            FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m))
    (hprev : ∀ i ≤ r - 1, RankCoreHypotheses m n i triangles) (E : Fin J → Fin J → Prop)
    (lengths : Fin J → ℕ)
    (words : Finset (Fin J) → FreeGroup (Fin m))
    (familyOcc signedOcc : Finset (Fin J) → Fin J → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool))
    (familyRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool))
    (sideCores : Fin J → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin J → Bool → FreeGroup (Fin m))
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc
      familyRoots signedOcc signedRoots signedLeft
      signedRight sideCores sideCoreRoots)
    (S : Bool → Finset (Fin J)) (left j right : Bool → Fin J) (hj : ∀ (t : Bool), j t ∉ S t)
    (hOrderLeft : ∀ (t : Bool), left t < j t)
    (hOrderRight : ∀ (t : Bool), j t < right t) (a b c : FreeGroup (Fin m))
    (hb : b ^ n ∈ relators n r)
    (hc : c ^ n ∈ relators n r) (u before after : List (Fin m × Bool))
    (leftPad rightPad : Bool → List (Fin m × Bool))
    (hRootJ : ∀ (t : Bool), familyRoots (S t) (j t) = a)
    (hBodyJ : ∀ (t : Bool), (familyOcc (S t) (j t)).2.1 = u)
    (hPeriodB : ∀ (t : Bool), b.toWord.length = lengths (left t))
    (hPeriodC : ∀ (t : Bool), c.toWord.length = lengths (right t))
    (hSourceLeft : ∀ (t : Bool),
      (familyOcc (S t) (j t)).1 =
        (signedOcc (S t) (left t)).1 ++ leftPad t ++ (List.replicate 15 b.toWord).flatten ++
      before)
    (hSourceRight : ∀ (t : Bool),
      (familyOcc (S t) (j t)).2.2 =
        after ++ (List.replicate 16 c.toWord).flatten ++ rightPad t ++ (signedOcc (S t) (right
      t)).2.2) :
    let T := fun t => insert (j t) (S t)
    let B := fun t => words (T t)
    ∀ (_ : a ^ n ∈ relators n r),
    ∀ (_ : ∀ (t : Bool), a.toWord.length = lengths (j t)),
    ∀ (K : ℕ),
    ∀ (_ : u <+: (List.replicate K a.toWord).flatten),
    ∀ (_ : u.length ≤ (n - 46) * a.toWord.length),
    ∀ (_ : ∀ (t : Bool),
      B t =
        rankCanonicalForm n (r - 1)
          (FreeGroup.mk (familyOcc (S t) (j t)).1 * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
      (familyOcc (S t) (j t)).2.2)),
    ∀ (_ : ∀ (t : Bool), (signedOcc (T t) (left t)).1 = (signedOcc (S t) (left t)).1),
    ∀ (_ : ∀ (t : Bool), (signedOcc (T t) (right t)).2.2 = (signedOcc (S t) (right t)).2.2),
    ∀ (newLeftFacing : Bool → List (Fin m × Bool)),
    ∀ (_ : ∀ (t : Bool), (signedOcc (T t) (left t)).2.1 = leftPad t ++ (List.replicate 16
      b.toWord).flatten ++ newLeftFacing t),
    ∀ (_ : ∀ (t : Bool), 16 * b.toWord.length < (b.toWord ++ newLeftFacing t).length),
    ∀ (newRightFacing : Bool → List (Fin m × Bool)),
    ∀ (_ : ∀ (t : Bool), (signedOcc (T t) (right t)).2.1 = newRightFacing t ++ (List.replicate 16
      c.toWord).flatten ++ rightPad t),
    ∀ (_ : ∀ (t : Bool), 16 * c.toWord.length < (newRightFacing t).length),
    (signedOcc (insert (j false) (S false)) (j false)).2.1 = (signedOcc (insert (j true) (S true))
      (j true)).2.1 ∧
      signedRoots (insert (j false) (S false)) (j false) = signedRoots (insert (j true) (S true))
      (j true) := by
  classical
  intro T B ha hPeriodJ K hu huhi hFace hLeftPrefix hRightSuffix newLeftFacing hNewLeftBody
    hNewLeftReserve newRightFacing hNewRightBody hNewRightReserve
  let outerLeft := fun t => (signedOcc (S t) (left t)).1 ++ leftPad t
  let outerRight := fun t => c.toWord ++ rightPad t ++ (signedOcc (S t) (right t)).2.2
  have hbSplit : (List.replicate 16 b.toWord).flatten = (List.replicate 15 b.toWord).flatten ++
      b.toWord := by
    rw [show 16 = 15 + 1 from rfl, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hcSplit : (List.replicate 16 c.toWord).flatten = (List.replicate 15 c.toWord).flatten ++
      c.toWord := by
    rw [show 16 = 15 + 1 from rfl, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hBracket (t : Bool) : (outerLeft t ++ (List.replicate 15 b.toWord).flatten).length <
      (signedOcc (T t) (j t)).1.length ∧
      (signedOcc (T t) (j t)).1.length + (signedOcc (T t) (j t)).2.1.length <
        ((signedOcc (T t) (right t)).1 ++ newRightFacing t).length := by
    obtain ⟨I, hI⟩ := (hSigned.side (T t) (left t)).fractional
    obtain ⟨H, hH⟩ := (hSigned.side (T t) (j t)).fractional
    obtain ⟨G, hG⟩ := (hSigned.side (T t) (right t)).fractional
    have hbracket := reserved_neighbour_guards_bracket_maximal_occurrence m n hm hn hbound r hr
        hprev
      (B t) (signedRoots (T t) (left t)) (signedRoots (T t) (j t)) (signedRoots (T t) (right t))
      (hSigned.side (T t) (left t)).relator (hSigned.side (T t) (j t)).relator (hSigned.side (T t)
          (right t)).relator
      (signedOcc (T t) (left t)).1 (signedOcc (T t) (left t)).2.1 (signedOcc (T t) (left t)).2.2
      (signedOcc (T t) (j t)).1 (signedOcc (T t) (j t)).2.1 (signedOcc (T t) (j t)).2.2
      (signedOcc (T t) (right t)).1 (signedOcc (T t) (right t)).2.1 (signedOcc (T t) (right t)).2.2
      (leftPad t) (List.replicate 15 b.toWord).flatten (b.toWord ++ newLeftFacing t)
      (newRightFacing t) (List.replicate 15 c.toWord).flatten (c.toWord ++ rightPad t)
      (hSigned.side (T t) (left t)).maximal (hSigned.side (T t) (j t)).maximal (hSigned.side (T t)
          (right t)).maximal
      I H G hI hH hG
      (by simpa only [hbSplit, List.append_assoc] using hNewLeftBody t)
      (by simpa only [hcSplit, List.append_assoc] using hNewRightBody t)
      (by simpa only [(hSigned.side (T t) (left t)).period_length, ← hPeriodB t] using
          hNewLeftReserve t)
      (by simpa only [(hSigned.side (T t) (right t)).period_length, ← hPeriodC t] using
          hNewRightReserve t)
      (hSigned.ordered (T t) (hOrderLeft t)) (hSigned.ordered (T t) (hOrderRight t))
    simpa only [outerLeft, hLeftPrefix t, List.append_assoc] using hbracket
  have hOutputCuts (t : Bool) : ∃ central : List (Fin m × Bool),
      (B t).toWord = outerLeft t ++ (List.replicate 15 b.toWord).flatten ++ central ++
        (List.replicate 15 c.toWord).flatten ++ outerRight t ∧
      (outerLeft t ++ (List.replicate 15 b.toWord).flatten).length + central.length =
        ((signedOcc (T t) (right t)).1 ++ newRightFacing t).length := by
    have hleftword : (B t).toWord = outerLeft t ++ (List.replicate 16 b.toWord).flatten ++
        (newLeftFacing t ++ (signedOcc (T t) (left t)).2.2) := by
      have hw := ((isMaximalRankOccurrence_iff n r (B t) (signedOcc (T t) (left t)).1
        (signedOcc (T t) (left t)).2.1 (signedOcc (T t) (left t)).2.2).mp (hSigned.side (T t)
            (left t)).maximal).2.1
      simpa only [hNewLeftBody t, hLeftPrefix t, outerLeft, List.append_assoc] using hw
    have hrightword : (B t).toWord = ((signedOcc (T t) (right t)).1 ++ newRightFacing t) ++
        (List.replicate 15 c.toWord).flatten ++ outerRight t := by
      have hw := ((isMaximalRankOccurrence_iff n r (B t) (signedOcc (T t) (right t)).1
        (signedOcc (T t) (right t)).2.1 (signedOcc (T t) (right t)).2.2).mp (hSigned.side (T t)
            (right t)).maximal).2.1
      simpa only [hNewRightBody t, hRightSuffix t, hcSplit, outerRight, List.append_assoc] using hw
    have hp : outerLeft t ++ (List.replicate 15 b.toWord).flatten <+: (B t).toWord :=
      ⟨b.toWord ++ newLeftFacing t ++ (signedOcc (T t) (left t)).2.2,
        by simpa only [hbSplit, List.append_assoc] using hleftword.symm⟩
    have hq : (signedOcc (T t) (right t)).1 ++ newRightFacing t <+: (B t).toWord :=
      ⟨(List.replicate 15 c.toWord).flatten ++ outerRight t,
        by simpa only [List.append_assoc] using hrightword.symm⟩
    obtain ⟨central, hcentral⟩ := List.prefix_of_prefix_length_le hp hq (by
      have hbracket := hBracket t
      omega)
    refine ⟨central, ?_, ?_⟩
    · simpa only [← hcentral, List.append_assoc] using hrightword
    · simpa only [List.length_append] using congrArg List.length hcentral
  choose central hOutput hCutLength using hOutputCuts
  let V := ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
  have haInv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨hV, hVlen⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n u K hu
      (huhi.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))) ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
  have hVlong : 46 * a⁻¹.toWord.length ≤ V.length := by
    have hsplit : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 46 ≤ n)]
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    dsimp only [V]
    omega
  have hRawNormal (t : Bool) : B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc (S t) (j t)).1 * FreeGroup.mk V * FreeGroup.mk (familyOcc (S t)
          (j t)).2.2) := by
    simpa only [V, FreeGroup.mk_toWord, mul_assoc] using hFace t
  have hcSixteen : c ^ 16 = c ^ 15 * c := pow_succ c 15
  have hNormal (t : Bool) : B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (outerLeft t) * b ^ 15 * FreeGroup.mk before * FreeGroup.mk V *
        FreeGroup.mk after * c ^ 15 * FreeGroup.mk (outerRight t)) := by
    rw [hRawNormal t]
    congr 1
    simp only [hSourceLeft t, hSourceRight t, outerLeft, outerRight,
      ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, hcSixteen, mul_assoc]
  have hDiagrams (t : Bool) : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List
      (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (outerLeft t ++ (List.replicate 15 b.toWord).flatten
          ++ before)
        V (B t) p d₁ d₂ d₃ e (signedRoots (T t) (j t)) middle tail
        (signedOcc (T t) (j t)) a⁻¹.toWord.length := by
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hdiagram⟩ := hSigned.processed_diagram (T t) (j t)
        (Finset.mem_insert_self _ _)
    refine ⟨p, d₁, d₂, d₃, e, middle, tail, ?_⟩
    simpa only [T, B, Finset.erase_insert (hj t), hRootJ t, hBodyJ t, V, hSourceLeft t,
      outerLeft, FreeGroup.toWord_inv, FreeGroup.invRev_length, hPeriodJ t] using hdiagram
  choose p d₁ d₂ d₃ e middle tail hDiagram using hDiagrams
  have hBodyEq := own_complement_body_eq_between_preserved_guards m n hm hn hbound r hr hprev
    a⁻¹ b c haInv hb hc V before after n hV hVlong B p d₁ d₂ d₃ e
    (fun t => signedRoots (T t) (j t)) outerLeft outerRight central middle tail
    (fun t => signedOcc (T t) (j t)) hDiagram hNormal hOutput (fun t => (hBracket t).1)
    (by intro t; have := (hBracket t).2; rw [← hCutLength t] at this; exact this)
  refine ⟨hBodyEq, ?_⟩
  obtain ⟨I, hI⟩ := (hSigned.side (T false) (j false)).fractional
  obtain ⟨H, hH⟩ := (hSigned.side (T true) (j true)).fractional
  apply eq_of_aligned_rank_periods_long n r (by omega) hr
    (signedRoots (T false) (j false)) (signedRoots (T true) (j true))
    (hSigned.side (T false) (j false)).relator (hSigned.side (T true) (j true)).relator
    (signedOcc (T false) (j false)).2.1 I H hI (by simpa only [hBodyEq] using hH)
  rw [(hSigned.side (T false) (j false)).period_length]
  exact (hSigned.side (T false) (j false)).lower

/-- Construct both preserved output guards from actual signed neighbour
marks and their separate facing reserves. Their actual cuts bracket the own
complement, so the old-quotient/IH11 own-turn locality theorem applies. The
source before/after pieces are positioned common source cuts, not assumed
output windows or comparison-row equalities. -/
theorem rank_certification_own_complement_eq_of_common_guarded_source_cuts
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
    (S : Bool → Finset (Fin J)) (left j right : Bool → Fin J) (hj : ∀ t, j t ∉ S t)
    (hOrderLeft : ∀ t, left t < j t) (hOrderRight : ∀ t, j t < right t)
    (a b c : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (u before after : List (Fin m × Bool))
    (leftPad leftFacing rightFacing rightPad : Bool → List (Fin m × Bool))
    (hRootJ : ∀ t, familyRoots (S t) (j t) = a)
    (hBodyJ : ∀ t, (familyOcc (S t) (j t)).2.1 = u)
    (hPeriodB : ∀ t, b.toWord.length = lengths (left t))
    (hPeriodC : ∀ t, c.toWord.length = lengths (right t))
    (hLeftBody : ∀ t, (signedOcc (S t) (left t)).2.1 = leftPad t ++
      (List.replicate 16 b.toWord).flatten ++ leftFacing t)
    (hRightBody : ∀ t, (signedOcc (S t) (right t)).2.1 = rightFacing t ++
      (List.replicate 16 c.toWord).flatten ++ rightPad t)
    (hLeftFacing : ∀ t, 46 * b.toWord.length ≤ (leftFacing t).length)
    (hRightFacing : ∀ t, 47 * c.toWord.length ≤ (rightFacing t).length)
    (hSourceLeft : ∀ t, (familyOcc (S t) (j t)).1 =
      ((signedOcc (S t) (left t)).1 ++ leftPad t) ++
        (List.replicate 15 b.toWord).flatten ++ before)
    (hSourceRight : ∀ t, (familyOcc (S t) (j t)).2.2 = after ++
      (List.replicate 16 c.toWord).flatten ++ rightPad t ++ (signedOcc (S t) (right t)).2.2) :
    (signedOcc (insert (j false) (S false)) (j false)).2.1 =
      (signedOcc (insert (j true) (S true)) (j true)).2.1 ∧
    signedRoots (insert (j false) (S false)) (j false) =
      signedRoots (insert (j true) (S true)) (j true) := by
  let T := fun t => insert (j t) (S t)
  let B := fun t => words (T t)
  let outerLeft := fun t => (signedOcc (S t) (left t)).1 ++ leftPad t
  let outerRight := fun t => c.toWord ++ rightPad t ++ (signedOcc (S t) (right t)).2.2
  have hactive (t : Bool) : j t ∈ Finset.univ \ S t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      hj t⟩
  have hOldJ (t : Bool) := ((hSigned.side (S t) (j t)).unprocessed (hj t)).1
  have ha : a ^ n ∈ relators n r := by
    simpa only [hRootJ false] using (hFamily.stage (S false)).relator (j false) (hactive false)
  have hPeriodJ (t : Bool) : a.toWord.length = lengths (j t) := by
    simpa only [hRootJ t] using (hFamily.stage (S t)).period_length (j t) (hactive t)
  obtain ⟨K, hFrac⟩ := (hFamily.stage (S false)).fractional (j false) (hactive false)
  have hu : u <+: (List.replicate K a.toWord).flatten := by
    simpa only [hBodyJ false, hRootJ false] using hFrac
  have hulo : 16 * a.toWord.length ≤ u.length := by
    simpa only [hBodyJ false, hRootJ false] using (hFamily.stage (S false)).sixteen_periods
        (hactive false)
  have huhi : u.length ≤ (n - 46) * a.toWord.length := by
    simpa only [hBodyJ false, hRootJ false] using (hFamily.stage
        (S false)).upper_le_n_sub_fortysix (hactive false)
  have hMaxJ (t : Bool) : IsMaximalRankOccurrence n r (words (S t))
      (familyOcc (S t) (j t)).1 u (familyOcc (S t) (j t)).2.2 := by
    simpa only [hBodyJ t] using (hFamily.stage (S t)).maximal (j t) (hactive t)
  have hFace (t : Bool) : B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc (S t) (j t)).1 * (a ^ n)⁻¹ * FreeGroup.mk u *
        FreeGroup.mk (familyOcc (S t) (j t)).2.2) := by
    simpa only [B, T, hRootJ t, hBodyJ t] using (hFamily.face (S t) (j t) (hactive t)).2.1
  have hLeftPrefix (t : Bool) : (signedOcc (T t) (left t)).1 = (signedOcc (S t) (left t)).1 :=
    ((hSigned.face (S t) (j t) (hj t) (left t) (ne_of_lt (hOrderLeft t))).before_context
        (hOrderLeft t)).1
  have hRightSuffix (t : Bool) : (signedOcc (T t) (right t)).2.2 = (signedOcc (S t)
      (right t)).2.2 :=
    ((hSigned.face (S t) (j t) (hj t) (right t) (ne_of_gt (hOrderRight t))).after_context
        (hOrderRight t)).1
  have hPreserveLeft (t : Bool) : ∃ newFacing : List (Fin m × Bool),
      (signedOcc (T t) (left t)).2.1 = leftPad t ++
        (List.replicate 16 b.toWord).flatten ++ newFacing ∧
      16 * b.toWord.length < (b.toWord ++ newFacing).length := by
    obtain ⟨I, hI⟩ := (hSigned.side (S t) (left t)).fractional
    have hlen : (signedRoots (S t) (left t)).toWord.length = b.toWord.length :=
      (hSigned.side (S t) (left t)).period_length.trans (hPeriodB t).symm
    have hlo : 47 * (signedRoots (S t) (left t)).toWord.length ≤
        (signedOcc (S t) (left t)).2.1.length := by
      have hres := hLeftFacing t
      rw [hlen, hLeftBody t]
      simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨C, newFacing, tail', N', _hTurn, hC, hnew, _hFrac, _hWord, _hLo, _hHi⟩ :=
      exists_rank_turn_with_protected_left_neighbour_core m n hm hn hbound r hr hprev
        (words (S t)) a (signedRoots (S t) (left t)) (hFamily.stage (S t)).canonical ha
        (hSigned.side (S t) (left t)).relator
        (familyOcc (S t) (j t)).1 u (familyOcc (S t) (j t)).2.2
        (signedOcc (S t) (left t)).1 (signedOcc (S t) (left t)).2.1 (signedOcc (S t) (left t)).2.2
        (leftPad t) (List.replicate 16 b.toWord).flatten (leftFacing t) K I
        (hMaxJ t) (hSigned.side (S t) (left t)).maximal hu hI hulo huhi hlo
        (by simpa only [hOldJ t] using hSigned.ordered (S t) (hOrderLeft t)) (hLeftBody t)
        (by rw [hlen]; have := hLeftFacing t; omega)
    have hCB : C = B t := hC.trans (hFace t).symm
    rw [hCB] at hnew
    have heq := hnew.eq_of_same_start (B t) (signedOcc (S t) (left t)).1
      (leftPad t ++ (List.replicate 16 b.toWord).flatten ++ newFacing) tail'
      (signedOcc (T t) (left t)).1 (signedOcc (T t) (left t)).2.1 (signedOcc (T t) (left t)).2.2
      (hSigned.side (T t) (left t)).maximal (by rw [hLeftPrefix t])
    have hbody := heq.2.1.symm
    have hchange := _hLo
    rw [hlen, hLeftBody t] at hchange
    have hreserve := hLeftFacing t
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hchange
    refine ⟨newFacing, hbody, ?_⟩
    simp only [List.length_append]
    omega
  have hPreserveRight (t : Bool) : ∃ newFacing : List (Fin m × Bool),
      (signedOcc (T t) (right t)).2.1 = newFacing ++
        (List.replicate 16 c.toWord).flatten ++ rightPad t ∧
      16 * c.toWord.length < newFacing.length := by
    obtain ⟨I, hI⟩ := (hSigned.side (S t) (right t)).fractional
    have hlen : (signedRoots (S t) (right t)).toWord.length = c.toWord.length :=
      (hSigned.side (S t) (right t)).period_length.trans (hPeriodC t).symm
    have hlo : 47 * (signedRoots (S t) (right t)).toWord.length ≤
        (signedOcc (S t) (right t)).2.1.length := by
      have hres := hRightFacing t
      rw [hlen, hRightBody t]
      simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨C, M', newFacing, root', N', _hTurn, hC, hnew, _hRel, _hLen, _hFrac, _hWord, _hLo,
        _hHi⟩ :=
      exists_rank_turn_with_protected_right_neighbour_core m n hm hn hbound r hr hprev
        (words (S t)) a (signedRoots (S t) (right t)) (hFamily.stage (S t)).canonical ha
        (hSigned.side (S t) (right t)).relator
        (familyOcc (S t) (j t)).1 u (familyOcc (S t) (j t)).2.2
        (signedOcc (S t) (right t)).1 (signedOcc (S t) (right t)).2.1 (signedOcc (S t)
            (right t)).2.2
        (rightFacing t) (List.replicate 16 c.toWord).flatten (rightPad t) K I
        (hMaxJ t) (hSigned.side (S t) (right t)).maximal hu hI hulo huhi hlo
        (by simpa only [hOldJ t] using hSigned.ordered (S t) (hOrderRight t)) (hRightBody t)
        (by rw [hlen]; have := hRightFacing t; omega)
    have hCB : C = B t := hC.trans (hFace t).symm
    rw [hCB] at hnew
    have heq := hnew.eq_of_same_end (B t) M'
      (newFacing ++ (List.replicate 16 c.toWord).flatten ++ rightPad t) (signedOcc (S t)
          (right t)).2.2
      (signedOcc (T t) (right t)).1 (signedOcc (T t) (right t)).2.1 (signedOcc (T t) (right t)).2.2
      (hSigned.side (T t) (right t)).maximal (by rw [hRightSuffix t])
    have hbody := heq.2.1.symm
    have hchange := _hLo
    rw [hlen, hRightBody t] at hchange
    have hreserve := hRightFacing t
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hchange
    exact ⟨newFacing, hbody, by omega⟩
  choose newLeftFacing hNewLeftBody hNewLeftReserve using hPreserveLeft
  choose newRightFacing hNewRightBody hNewRightReserve using hPreserveRight
  exact own_turn_between_preserved_guards m n r J hm hn hbound hr triangles hprev E lengths words
    familyOcc signedOcc familyRoots signedRoots signedLeft signedRight sideCores sideCoreRoots
    hSigned S left j right hj hOrderLeft hOrderRight a b c hb hc u before after leftPad rightPad
    hRootJ hBodyJ hPeriodB hPeriodC hSourceLeft hSourceRight ha hPeriodJ K hu huhi hFace
    hLeftPrefix hRightSuffix newLeftFacing hNewLeftBody hNewLeftReserve newRightFacing
    hNewRightBody hNewRightReserve

end BurnsideX.Proof
