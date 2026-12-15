/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionTables
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPolicyInversion
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerSetSymmetries
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCornerMeasures
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameReflection
public import LeanPool.BurnsideX.Proof.Turns.ComplementCapReflection
public import LeanPool.BurnsideX.ART.Word.InversePeriodPowers
public import LeanPool.BurnsideX.Proof.Semicanonical.BandLaws

/-! # Inverting actual comparison data and physical profile decisions

Whole-word inversion reverses the complete family and interchanges left and
right policies. The actual physical decision is reflected separately; finite
mask inversion then proves the required inverse output word.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reflect the actual source cube, essential interactions, literal
certification policies and minimizing corners. Active and complete-family
reflection supply the geometry; literal policy reflection swaps the two
neighbour bits before transporting every minimizing corner. -/
theorem rank_winner_comparison_data_inv (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (_hA : A ∈ canonicalWords n (s - 1))
    (_hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners) :
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin N) => T.image Fin.rev
  RankWinnerComparisonDataHypotheses m n s N A⁻¹
    (fun j : Fin N => lengths j.rev)
    (fun j : Fin N => FreeGroup.invRev (cores j.rev))
    (fun j : Fin N => inverseRoot (cores j.rev) (coreRoots j.rev))
    (fun T : Finset (Fin N) => (words (mirror T))⁻¹)
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (familyOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (familyOcc (mirror T) j.rev).2.1
        (familyRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyRight (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyLeft (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (sideOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (sideOcc (mirror T) j.rev).2.1 (sideRoots
        (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (signedOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (signedOcc (mirror T) j.rev).2.1
        (signedRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedRight (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedLeft (mirror T) j.rev))
    (fun (j : Fin N) (b : Bool) => FreeGroup.invRev (sideCores j.rev b))
    (fun (j : Fin N) (b : Bool) => inverseRoot (sideCores j.rev b) (sideCoreRoots j.rev b))
    (fun (j : Fin N) (l own q : Bool) => cost j.rev q own l)
    (fun i j : Fin N => interacts i.rev j.rev)
    (fun (j : Fin N) (own : Bool) => allowedRight j.rev own)
    (fun (j : Fin N) (own : Bool) => allowedLeft j.rev own)
    (fun (j : Fin N) (own : Bool) => ((minimum j.rev own).2, (minimum j.rev own).1))
    (fun (j : Fin N) (own : Bool) => (corners j.rev own).image Fin.rev) := by
  classical
  dsimp only
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hFamily := rank_certification_family_inv hm hn hbound (by omega : 0 < s) hprevCore
      hData.family
  have hSigned := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < s)
    hprevCore hData.family hData.signed
  have hTables := rank_certification_measure_tables_inv hData.tables
  have hPolicy := rank_winner_certified_policy_inv rankCertificationSequence lengths words
    signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight hData.policy
  have hcover (i j : Fin N) : i.rev ⋖ j.rev ↔ j ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (j.val + 1) ↔ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hgraph : (fun i j : Fin N => i.rev.val + 1 = j.rev.val ∨ j.rev.val + 1 = i.rev.val) =
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    funext i j
    apply propext
    change (N - (i.val + 1) + 1 = N - (j.val + 1) ∨
      N - (j.val + 1) + 1 = N - (i.val + 1)) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  refine {
    family := ?_
    original_upper := ?_
    signed := ?_
    tables := hTables
    policy := hPolicy
    minimum_allowed := fun j own =>
      ⟨(hData.minimum_allowed j.rev own).2, (hData.minimum_allowed j.rev own).1⟩
    minimum_le := ?_
    corner := ?_ }
  · simpa only [hgraph] using hFamily
  · intro j
    simpa only [Finset.image_empty, FreeGroup.invRev_length] using hData.original_upper j.rev
  · simpa only [hgraph] using hSigned
  · intro j own p hp
    exact hData.minimum_le j.rev own (p.2, p.1) ⟨hp.2, hp.1⟩
  · intro j own i
    have hmem : i ∈ (corners j.rev own).image Fin.rev ↔ i.rev ∈ corners j.rev own := by
      constructor
      · intro hi
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hi
        simpa only [← heq, Fin.rev_rev] using hk
      · intro hi
        exact Finset.mem_image.mpr ⟨i.rev, hi, Fin.rev_rev i⟩
    rw [hmem, hData.corner, hcover, hcover, or_comm]

/-- Reflect the ACTUAL complement diagram, endpoint lifts and
six-word frame of every tied minimum. Literal six-set inversion then
preserves the selected orientation. Scalar profile equality is insufficient
for this physical reflection statement. -/
theorem rank_winner_profile_decision_inv (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin N) => T.image Fin.rev
  let inverseChoice := fun k : ℕ => if k < N then choice (N - (k + 1)) else false
  RankWinnerProfileDecisionHypotheses m n s N
    (fun j : Fin N => lengths j.rev)
    (fun T : Finset (Fin N) => (words (mirror T))⁻¹)
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (familyOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (familyOcc (mirror T) j.rev).2.1
        (familyRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (signedOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (signedOcc (mirror T) j.rev).2.1
        (signedRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedRight (mirror T) j.rev))
    (fun (j : Fin N) (l own q : Bool) => cost j.rev q own l)
    (fun (j : Fin N) (own : Bool) => ((minimum j.rev own).2, (minimum j.rev own).1))
    (fun (j : Fin N) (own : Bool) => (corners j.rev own).image Fin.rev)
    inverseChoice := by
  classical
  dsimp only
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hData := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
    sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
    cost interacts allowedLeft allowedRight minimum corners
        hRun.toRankWinnerComparisonDataHypotheses
  dsimp only at hData
  have hmirror (T : Finset (Fin N)) : (T.image Fin.rev).image Fin.rev = T := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev, Finset.image_id']
  refine { winner := ?_, tie := ?_ }
  · intro j
    simpa only [ite_eq_left j.isLt, Fin.val_rev] using hRun.winner j.rev
  · intro j htie
    let i := j.rev
    let U := corners i false
    let V := corners i true
    have htieOld : cost i (minimum i false).1 false (minimum i false).2 =
        cost i (minimum i true).1 true (minimum i true).2 := htie
    obtain ⟨removedLeft, removedRight, capLeft, capRight, middle,
      cycles, Iu, Iv, Fu, Fv, shifted, u, v, c, d, p, d₁, d₂, d₃, e, tail,
      hDiagram, hRemovedLeft, hRemovedRight, hPrefix, hRaw, hBody,
      hMiddle, hRemovedLeftShort, hRemovedRightShort, hCapLeftShort, hCapRightShort,
      hCutU, hCutV, hFrame, hKey⟩ := hRun.tie i htieOld
    have hmeasure := winner_minimum_corner_profile_lengths hRun.tables i
      (minimum i) (corners i) (hRun.corner i)
      (hRun.minimum_le i false (minimum i true) (hRun.minimum_allowed i true))
    have hiU : i ∉ U := hmeasure.1
    have hiV : i ∉ V := hmeasure.2.1
    have hmeasure' := winner_minimum_corner_profile_lengths hData.tables j
      (fun own => ((minimum i own).2, (minimum i own).1))
      (fun own => (corners i own).image Fin.rev) (hData.corner j)
      (hData.minimum_le j false _ (hData.minimum_allowed j true))
    obtain ⟨removedLeft', removedRight', capLeft', capRight', middle',
      cycles', Iu', Iv', Fu', Fv', shifted', u', v', c', d', p', d₁', d₂', d₃', e', tail',
      hDiagram', hRemovedLeft', hRemovedRight', hPrefix', hRaw', hBody',
      hMiddle', hRemovedLeftShort', hRemovedRightShort', hCapLeftShort', hCapRightShort',
      hCutU', hCutV', hFrame'⟩ :=
      exists_winner_profile_midpoint_frame m n hm hn hbound s (by omega) hprevCore
        hData.family hData.signed (U.image Fin.rev) (V.image Fin.rev) j
        hmeasure'.1 hmeasure'.2.1 hmeasure'.2.2.1 (hmeasure'.2.2.2 htie)
    have hDiagramInv := hDiagram'
    have hPrefixInv := hPrefix'
    have hRawInv := hRaw'
    have hBodyInv := hBody'
    have hCutUInv := hCutU'
    have hCutVInv := hCutV'
    have hFrameInv := hFrame'
    simp only [Finset.image_insert, hmirror]
      at hDiagram' hPrefix' hRaw' hBody' hCutU' hCutV' hFrame'
    let a := familyRoots V i
    let raw := familyOcc V i
    let b := (FreeGroup.mk raw.2.1)⁻¹ * a⁻¹ * FreeGroup.mk raw.2.1
    have hiActive : i ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiV⟩
    have hjActive : j ∈ Finset.univ \ V.image Fin.rev :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmeasure'.2.1⟩
    have hstage := hRun.family.stage V
    have hstage' := hData.family.stage (V.image Fin.rev)
    have ha : a ^ n ∈ relators n s := hstage.relator i hiActive
    have hb : b ^ n ∈ relators n s := by
      simpa only [hmirror] using hstage'.relator j hjActive
    have halength : a.toWord.length = lengths i := hstage.period_length i hiActive
    have hblength : b.toWord.length = lengths i := by
      simpa only [hmirror] using hstage'.period_length j hjActive
    have hacyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).2
    have hbcyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega) b hb).2
    obtain ⟨K, hperiod⟩ := hstage.fractional i hiActive
    have hoffset := rank_complement_reflected_left_cap_offset m n hm hn hbound s (by omega)
      hprevCore (words V) (words (insert i V)) a hstage.canonical ha raw.1 raw.2.1 raw.2.2 K
      (hstage.maximal i hiActive) hperiod (hstage.sixteen_periods hiActive)
      (hstage.upper_le_n_sub_fortysix hiActive) (hRun.family.face V i hiActive).2.1
      p d₁ d₂ d₃ e (signedRoots (insert i V) i) middle tail (signedOcc (insert i V) i)
      capLeft capRight (by simpa only [halength] using hDiagram) hPrefix hBody
      b rfl p' d₁' d₂' d₃' e'
      ((FreeGroup.mk (signedOcc (insert i V) i).2.1)⁻¹ *
        (signedRoots (insert i V) i)⁻¹ * FreeGroup.mk (signedOcc (insert i V) i).2.1)
      middle' tail' capLeft' (by simpa only [hblength] using hDiagram') hPrefix'
    rw [← hRemovedLeft', ← hRemovedRight] at hoffset
    have hcircle : (b ^ n).toWord = FreeGroup.invRev ((a ^ n).toWord.rotate raw.2.1.length) :=
      inverse_period_power_word a hacyc
        (fun hz => (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz)) raw.2.1 K hperiod b rfl n
    have hpowerLength := congrArg List.length hcircle
    simp only [FreeGroup.invRev_length, List.length_rotate] at hpowerLength
    have hcoreU := congrArg List.length (hRun.signed.core_decomposition U i)
    have hcoreV := congrArg List.length (hRun.signed.core_decomposition V i)
    simp only [ite_eq_right hiU, ite_eq_right hiV, List.length_append] at hcoreU hcoreV
    have hsource := congrArg (fun t => t.2.1.length) ((hRun.signed.side V i).unprocessed hiV).1
    have hrawLength := congrArg List.length hRaw
    have hbodyLength := congrArg List.length hBody
    have hsourceLe := (hstage.upper_le_n_sub_fortysix hiActive).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
    have hpartition := (complement_prefix_and_length a hacyc n raw.2.1 K hperiod hsourceLe
      ((a ^ n)⁻¹ * FreeGroup.mk raw.2.1) rfl).2
    have hpowerWordLength : (a ^ n).toWord.length = n * a.toWord.length := by
      rw [word_pow_of_cyclicallyReduced a hacyc n, PowerRemainder.length_flatten_replicate]
    simp only [List.length_append] at hrawLength hbodyLength
    simp only [FreeGroup.invRev_length] at hCutU' hFrame'
    rw [hpowerLength] at hCutU' hCutV'
    let T := cycles * (a ^ n).toWord.length + cycles' * (a ^ n).toWord.length + raw.2.1.length
    have hsumU : Iu' + Fu = T := by
      have hend := hFrame.positive_end
      dsimp only [T]
      dsimp only [i, U, V, a, raw] at hCutU hCutU' hcoreU hcoreV hsource hend ⊢
      omega
    have hsumV : Iv' + Fv = T := by
      have hend := hFrame.negative_end
      dsimp only [T]
      change Iv + removedLeft.length = cycles * (a ^ n).toWord.length + capLeft.length at hCutV
      change Iv' + removedLeft'.length = cycles' * (a ^ n).toWord.length + capLeft'.length at hCutV'
      dsimp only [i, U, V, a, raw] at hCutV hCutV' hrawLength hbodyLength hpartition
      dsimp only [i, U, V, a, raw] at hpowerWordLength hend ⊢
      omega
    have hsumU' : Fu' + Iu = T := by
      have hend := hFrame.positive_end
      have hend' := hFrame'.positive_end
      simp only [FreeGroup.invRev_length] at hend'
      dsimp only [i, U, V, a, raw, T] at hend hend' hsumU ⊢
      omega
    have hsumV' : Fv' + Iv = T := by
      have hend := hFrame.negative_end
      have hend' := hFrame'.negative_end
      simp only [FreeGroup.invRev_length] at hend'
      rw [hpowerLength] at hend'
      dsimp only [i, U, V, a, raw, T] at hend hend' hsumV ⊢
      omega
    obtain ⟨hu', hv', hc', hd'⟩ := winner_profile_frame_segments_inv_of_reflected_sums
      (by omega : 0 < n) (by omega : 0 < s) a shifted b shifted'
      (signedOcc U i).2.1 (signedOcc (insert i V) i).2.1
      (FreeGroup.invRev (signedOcc U i).2.1) (FreeGroup.invRev (signedOcc (insert i V) i).2.1)
      Iu Iv Fu Fv Iu' Iv' Fu' Fv' u v c d u' v' c' d' hFrame hFrame' hacyc hbcyc
      raw.2.1.length T (cycles + cycles') hcircle
      (by dsimp only [T]; ring) (by omega) (by omega)
    refine ⟨removedLeft', removedRight', capLeft', capRight', middle',
      cycles', Iu', Iv', Fu', Fv', shifted', u', v', c', d', p', d₁', d₂', d₃', e', tail',
      hDiagramInv, hRemovedLeft', hRemovedRight', hPrefixInv, hRawInv, hBodyInv, hMiddle',
          hRemovedLeftShort',
      hRemovedRightShort', hCapLeftShort', hCapRightShort', hCutUInv, hCutVInv, hFrameInv, ?_⟩
    dsimp only at hKey ⊢
    rw [hu', hv', hc', hd', winner_left_word_set_inv, winner_right_word_set_inv]
    simpa only [i, ite_eq_left j.isLt, Fin.val_rev,
      Finset.coe_symmDiff, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] using hKey

/-- Actual comparison-data reflection and physical decision reflection
assemble an inverse run. The displayed output equality follows solely
from reversing its finite mask. -/
theorem rank_winner_inverse_output_from_reflection (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    IsRankWinnerOutput n s A⁻¹
      (words (Finset.univ.filter (fun i : Fin N => choice i.val = true)))⁻¹ := by
  classical
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin N) => T.image Fin.rev
  let inverseChoice := fun k : ℕ => if k < N then choice (N - (k + 1)) else false
  have hData := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners
        hRun.toRankWinnerComparisonDataHypotheses
  dsimp only at hData
  have hDecision := rank_winner_profile_decision_inv m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners choice hRun
  dsimp only at hDecision
  have hRunInv : RankWinnerRunHypotheses m n s N A⁻¹
    (fun j : Fin N => lengths j.rev)
    (fun j : Fin N => FreeGroup.invRev (cores j.rev))
    (fun j : Fin N => inverseRoot (cores j.rev) (coreRoots j.rev))
    (fun T : Finset (Fin N) => (words (mirror T))⁻¹)
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (familyOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (familyOcc (mirror T) j.rev).2.1
        (familyRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyRight (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyLeft (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (sideOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (sideOcc (mirror T) j.rev).2.1 (sideRoots
        (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (signedOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (signedOcc (mirror T) j.rev).2.1
        (signedRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedRight (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedLeft (mirror T) j.rev))
    (fun (j : Fin N) (b : Bool) => FreeGroup.invRev (sideCores j.rev b))
    (fun (j : Fin N) (b : Bool) => inverseRoot (sideCores j.rev b) (sideCoreRoots j.rev b))
    (fun (j : Fin N) (l own q : Bool) => cost j.rev q own l)
    (fun i j : Fin N => interacts i.rev j.rev)
    (fun (j : Fin N) (own : Bool) => allowedRight j.rev own)
    (fun (j : Fin N) (own : Bool) => allowedLeft j.rev own)
    (fun (j : Fin N) (own : Bool) => ((minimum j.rev own).2, (minimum j.rev own).1))
    (fun (j : Fin N) (own : Bool) => (corners j.rev own).image Fin.rev)
    inverseChoice :=
    { toRankWinnerComparisonDataHypotheses := hData
      toRankWinnerProfileDecisionHypotheses := hDecision }
  have hchoice (j : Fin N) : inverseChoice j.val = choice j.rev.val := by
    simp only [inverseChoice, ite_eq_left j.isLt, Fin.val_rev]
  have hmask :
      (Finset.univ.filter (fun i : Fin N => inverseChoice i.val = true)).image Fin.rev =
        Finset.univ.filter (fun i : Fin N => choice i.val = true) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
      have hbit := (Finset.mem_filter.mp hj).2
      rw [hchoice j] at hbit
      subst i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩
    · intro hi
      refine Finset.mem_image.mpr ⟨i.rev, ?_, Fin.rev_rev i⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hchoice i.rev, Fin.rev_rev]
      exact (Finset.mem_filter.mp hi).2
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hAinv := canonicalWords_inv (hprevCore (s - 1) le_rfl) A hA
  have hsmallInv : ¬HasLargeRankPower n s ((n : ℚ) - 123) A⁻¹ := by
    intro h
    have hback := h.inv_of_core n s (by omega) (by omega) hprevCore
    exact hsmall (by simpa only [inv_inv] using hback)
  apply (isRankWinnerOutput_iff n s A⁻¹ _).mpr
  refine ⟨hAinv, hsmallInv, N,
    (fun j : Fin N => lengths j.rev),
    (fun j : Fin N => FreeGroup.invRev (cores j.rev)),
    (fun j : Fin N => inverseRoot (cores j.rev) (coreRoots j.rev)),
    (fun T : Finset (Fin N) => (words (mirror T))⁻¹),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (familyOcc (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (familyOcc (mirror T) j.rev).2.1
        (familyRoots (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyRight (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyLeft (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (sideOcc (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (sideOcc (mirror T) j.rev).2.1 (sideRoots
        (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (signedOcc (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (signedOcc (mirror T) j.rev).2.1
        (signedRoots (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedRight (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedLeft (mirror T) j.rev)),
    (fun (j : Fin N) (b : Bool) => FreeGroup.invRev (sideCores j.rev b)),
    (fun (j : Fin N) (b : Bool) => inverseRoot (sideCores j.rev b) (sideCoreRoots j.rev b)),
    (fun (j : Fin N) (l own q : Bool) => cost j.rev q own l),
    (fun i j : Fin N => interacts i.rev j.rev),
    (fun (j : Fin N) (own : Bool) => allowedRight j.rev own),
    (fun (j : Fin N) (own : Bool) => allowedLeft j.rev own),
    (fun (j : Fin N) (own : Bool) => ((minimum j.rev own).2, (minimum j.rev own).1)),
    (fun (j : Fin N) (own : Bool) => (corners j.rev own).image Fin.rev),
    inverseChoice, hRunInv, ?_⟩
  change (words (Finset.univ.filter (fun i : Fin N => choice i.val = true)))⁻¹ =
    (words ((Finset.univ.filter (fun i : Fin N => inverseChoice i.val = true)).image Fin.rev))⁻¹
  rw [hmask]

end BurnsideX.Proof
