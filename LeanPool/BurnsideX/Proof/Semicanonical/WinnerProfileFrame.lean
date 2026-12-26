/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFramePhase
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerProfileFrameWords
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameCapBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerSideSets

/-! # The midpoint frame of two actual equal-length minimizing profiles -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem profile_cycle_offsets {periodLength : ℕ} (hpos : 0 < periodLength)
    (firstStart secondStart firstCap secondCap : ℕ) :
    let base := periodLength * (firstStart + secondStart + 1)
    base + firstCap - firstStart + firstStart = base + firstCap ∧
      base + secondCap - secondStart + secondStart = base + secondCap := by
  intro base
  have hcycles : firstStart + secondStart + 1 ≤ base := by
    simpa only [base, one_mul] using
      Nat.mul_le_mul_right (firstStart + secondStart + 1) (show 1 ≤ periodLength from hpos)
  constructor <;> omega

private theorem profile_prefix_in_full_power {α : Type*} {root phase word : List α} {n : ℕ}
    (hphase : root = phase) (hprefix : ∃ K : ℕ, word <+: (List.replicate K root).flatten)
    (hlen : word.length ≤ n * phase.length) : word <+: (List.replicate n phase).flatten := by
  obtain ⟨K, hK⟩ := hprefix
  exact prefix_replicate_of_prefix_length_le phase word K n (hphase ▸ hK) hlen

private theorem rotated_profile_relator (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord) (cut : ℕ) :
    ∃ shifted : FreeGroup (Fin m), shifted.toWord = a.toWord.rotate cut ∧
      shifted ^ n ∈ relators n r ∧ (shifted ^ n).toWord = (a ^ n).toWord.rotate cut := by
  let shifted := FreeGroup.mk (a.toWord.rotate cut)
  have hshiftWord : shifted.toWord = a.toWord.rotate cut := by
    rw [show shifted = FreeGroup.mk (a.toWord.rotate cut) from rfl, FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate _ hacyc _).isReduced.reduce_eq]
  have hshiftRel : shifted ^ n ∈ relators n r := by
    have h := relators_rotate_of_core m n hm hn hbound r hr hprev (a ^ n) ha cut
    rwa [← pow_mk_rotate_of_cyclicallyReduced a hacyc n cut] at h
  have hshiftCyc : FreeGroup.IsCyclicallyReduced shifted.toWord := by
    rw [hshiftWord]
    exact cyclicallyReduced_rotate _ hacyc _
  refine ⟨shifted, hshiftWord, hshiftRel, ?_⟩
  rw [word_pow_of_cyclicallyReduced shifted hshiftCyc n, hshiftWord,
    word_pow_of_cyclicallyReduced a hacyc n, rotate_flatten_replicate]

private theorem negative_profile_core_phase (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (ha : a ^ n ∈ relators n r) (root : FreeGroup (Fin m)) (hroot : root ^ n ∈ relators n r)
    (source body : List (Fin m × Bool)) (K J : ℕ)
    (hu : source <+: (List.replicate K a.toWord).flatten)
    (hsource : source.length ≤ (n - 46) * a.toWord.length)
    (removedLeft removedRight capLeft capRight middle : List (Fin m × Bool))
    (hraw : ((a ^ n)⁻¹ * FreeGroup.mk source).toWord = removedLeft ++ middle ++ removedRight)
    (hnegative : body = capLeft ++ middle ++ capRight)
    (hperiod : body <+: (List.replicate J root.toWord).flatten)
    (hmiddle : 16 * a.toWord.length ≤ middle.length) :
    root.toWord.rotate capLeft.length = (FreeGroup.invRev a.toWord).rotate removedLeft.length := by
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hsourceLength := hsource.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have hrawPeriod := (complement_prefix_and_length a hacyc n source K hu
    hsourceLength ((a ^ n)⁻¹ * FreeGroup.mk source) rfl).1
  have h := rank_period_rotations_eq_of_shared_profile_core m n hm hn hbound r hr hprev
    a⁻¹ root hainv hroot removedLeft removedRight capLeft capRight middle n J
    (by simpa only [← hraw] using hrawPeriod)
    (by simpa only [← hnegative] using hperiod)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hmiddle)
  simpa only [FreeGroup.toWord_inv] using h.symm

/-- Actual equal-length profile minima determine the paper's midpoint
frame. Minimality is used only to compare the positive minimum with the
positive counterpart at the negative minimum's corner. The two exact cut
equations retain their positions relative to a shared whole-cycle lift. -/
theorem exists_winner_profile_midpoint_frame (m n : ℕ)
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
    (U V : Finset (Fin N)) (j : Fin N) (hjU : j ∉ U) (hjV : j ∉ V)
    (hminimum : (signedOcc U j).2.1.length ≤ (signedOcc V j).2.1.length)
    (htie : (signedOcc U j).2.1.length = (signedOcc (insert j V) j).2.1.length) :
    ∃ removedLeft removedRight capLeft capRight middle : List (Fin m × Bool),
    ∃ cycles Iu Iv Fu Fv : ℕ, ∃ shifted : FreeGroup (Fin m),
    ∃ u₀ v₀ c d : List (Fin m × Bool),
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (familyOcc V j).1
        ((familyRoots V j ^ n)⁻¹ * FreeGroup.mk (familyOcc V j).2.1).toWord
        (words (insert j V)) p d₁ d₂ d₃ e (signedRoots (insert j V) j) middle tail
        (signedOcc (insert j V) j) (lengths j) ∧
      removedLeft = d₂.toWord ∧ removedRight = e.toWord ∧
      (signedOcc (insert j V) j).1 ++ capLeft = p.toWord ++ d₃.toWord ∧
      ((familyRoots V j ^ n)⁻¹ * FreeGroup.mk (familyOcc V j).2.1).toWord =
        removedLeft ++ middle ++ removedRight ∧
      (signedOcc (insert j V) j).2.1 = capLeft ++ middle ++ capRight ∧
      16 * lengths j ≤ middle.length ∧
      removedLeft.length < 15 * lengths j ∧ removedRight.length < 15 * lengths j ∧
      capLeft.length < 15 * lengths j ∧ capRight.length < 15 * lengths j ∧
      Iu + (signedLeft U j).length = cycles * (familyRoots V j ^ n).toWord.length +
        (signedLeft V j).length ∧
      Iv + removedLeft.length = cycles * (familyRoots V j ^ n).toWord.length + capLeft.length ∧
      RankWinnerProfileFrameHypotheses m n r (familyRoots V j) shifted
        (signedOcc U j).2.1 (signedOcc (insert j V) j).2.1 Iu Iv Fu Fv u₀ v₀ c d := by
  classical
  have hjActive : j ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjV⟩
  have hstage := hCert.stage V
  have hpositive := (hSigned.side V j).unprocessed hjV
  let a := familyRoots V j
  have ha : a ^ n ∈ relators n r := hstage.relator j hjActive
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have halength : a.toWord.length = lengths j := hstage.period_length j hjActive
  obtain ⟨K, hu⟩ := hstage.fractional j hjActive
  obtain ⟨p, d₁, d₂, d₃, e, middle₀, tail₀, hDiagram⟩ :=
    hSigned.processed_diagram (insert j V) j (Finset.mem_insert_self j V)
  have hDiagram' : RankComplementDiagramHypotheses m n r (familyOcc V j).1
      ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc V j).2.1).toWord
      (words (insert j V)) p d₁ d₂ d₃ e (signedRoots (insert j V) j) middle₀ tail₀
      (signedOcc (insert j V) j) a.toWord.length := by
    simpa only [Finset.erase_insert hjV, halength] using hDiagram
  obtain ⟨removedLeft, removedRight, capLeft, capRight, middle,
    P, D₁, D₂, D₃, E, tail, hActual, hremovedLeft, hremovedRight, hprefix,
    hraw, hnegative, hpartition,
    hmiddleLong, hremovedLeftShort, hremovedRightShort, hcapLeftShort, hcapRightShort⟩ :=
    exists_winner_profile_complement_frame_caps
      m n hm hn hbound r hr hprev (words V) (words (insert j V)) a hstage.canonical ha
        (familyOcc V j).1 (familyOcc V j).2.1 (familyOcc V j).2.2 K
        (hstage.maximal j hjActive) hu (hstage.sixteen_periods hjActive)
        (hstage.upper_le_n_sub_fortysix hjActive) (hCert.face V j hjActive).2.1
        p d₁ d₂ d₃ e (signedRoots (insert j V) j) middle₀ tail₀ (signedOcc (insert j V) j) hDiagram'
  have hbudget := ((hSigned.side (insert j V) j).processed (Finset.mem_insert_self j V)).2
  simp only [Finset.erase_insert hjV, ← hpositive.1] at hbudget
  have htwice : (n + 30) * lengths j ≤ 2 * (n * lengths j) := by
    calc
      _ ≤ (2 * n) * lengths j := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_assoc _ _ _
  have hpositiveLength : (signedOcc U j).2.1.length ≤ n * a.toWord.length := by
    rw [halength]
    omega
  have hnegativeLength : (signedOcc (insert j V) j).2.1.length ≤ n * a.toWord.length := by
    rw [← htie]
    exact hpositiveLength
  obtain ⟨JV, hperiodV⟩ := (hSigned.side (insert j V) j).fractional
  have hpositivePhase : (signedRoots U j).toWord.rotate (signedLeft U j).length =
      a.toWord.rotate (signedLeft V j).length := by
    have h := rank_signed_profile_core_period_rotation m n hm hn hbound r hr hprev hSigned V U j
      (by simp only [hjV, hjU])
    simpa only [hpositive.2] using h.symm
  have hnegativePhase := negative_profile_core_phase m n hm hn hbound r hr hprev a hacyc ha
    (signedRoots (insert j V) j) (hSigned.side (insert j V) j).relator
    (familyOcc V j).2.1 (signedOcc (insert j V) j).2.1 K JV hu
    (hstage.upper_le_n_sub_fortysix hjActive) removedLeft removedRight capLeft capRight middle
    hraw hnegative hperiodV hmiddleLong
  let W := (a ^ n).toWord
  have hWpow : W = (List.replicate n a.toWord).flatten := word_pow_of_cyclicallyReduced a hacyc n
  have hWlen : W.length = n * a.toWord.length := by
    rw [hWpow, PowerRemainder.length_flatten_replicate]
  have hWpos : 0 < W.length := by rw [hWlen]; exact Nat.mul_pos (by omega) hapos
  let cycles := (signedLeft U j).length + removedLeft.length + 1
  let base := W.length * cycles
  let Iu := base + (signedLeft V j).length - (signedLeft U j).length
  let Iv := base + capLeft.length - removedLeft.length
  obtain ⟨hcutU, hcutV⟩ :
      Iu + (signedLeft U j).length = base + (signedLeft V j).length ∧
        Iv + removedLeft.length = base + capLeft.length :=
    profile_cycle_offsets hWpos (signedLeft U j).length
    removedLeft.length (signedLeft V j).length capLeft.length
  have hcapBounds := rank_signed_profile_cap_diameter hSigned hCert.graph (by omega) hr j U V hjU
      hjV
  rw [← halength] at hcapBounds
  have hstartArc : Iu < Iv + 46 * a.toWord.length ∧ Iv < Iu + 46 * a.toWord.length := by
    obtain ⟨hleftBounds, _⟩ := hcapBounds
    constructor <;> omega
  have hbasePeriod : base = a.toWord.length * (n * cycles) := by dsimp only [base]; rw [hWlen]; ring
  have hrootU : (signedRoots U j).toWord = a.toWord.rotate Iu :=
    profile_period_eq_rotate_of_cut a.toWord (signedRoots U j).toWord
      (signedLeft V j).length (signedLeft U j).length Iu (n * cycles) hpositivePhase
      (by simpa only [hbasePeriod] using hcutU)
  have hrootV : (signedRoots (insert j V) j).toWord = FreeGroup.invRev (a.toWord.rotate Iv) :=
    profile_period_eq_inverse_rotate_of_cut a.toWord (signedRoots (insert j V) j).toWord
      removedLeft.length capLeft.length Iv (n * cycles) hnegativePhase
      (by simpa only [hbasePeriod] using hcutV)
  have hUembed : (signedOcc U j).2.1 <+: W.rotate Iu := by
    rw [hWpow, rotate_flatten_replicate]
    exact profile_prefix_in_full_power hrootU (hSigned.side U j).fractional
      (by simpa only [List.length_rotate] using hpositiveLength)
  have hVembed : (signedOcc (insert j V) j).2.1 <+: FreeGroup.invRev (W.rotate Iv) := by
    rw [hWpow, rotate_flatten_replicate, invRev_flatten_replicate]
    exact profile_prefix_in_full_power hrootV ⟨JV, hperiodV⟩
      (by simpa only [FreeGroup.invRev_length, List.length_rotate] using hnegativeLength)
  let Fu := Iu + (signedOcc U j).2.1.length
  let Fv := Iv + (W.length - (signedOcc (insert j V) j).2.1.length)
  have hnegativeEnd : Fv + (signedOcc (insert j V) j).2.1.length = Iv + W.length := by
    dsimp only [Fv]
    have hlen : (signedOcc (insert j V) j).2.1.length ≤ W.length :=
      hnegativeLength.trans_eq hWlen.symm
    rw [Nat.add_assoc, Nat.sub_add_cancel hlen]
  have hends : Fu + Fv = Iu + Iv + W.length := by dsimp only [Fu]; omega
  have hpositiveCoreU := congrArg List.length (hSigned.core_decomposition U j)
  have hpositiveCoreV := congrArg List.length (hSigned.core_decomposition V j)
  simp only [ite_eq_right hjU, ite_eq_right hjV, List.length_append]
    at hpositiveCoreU hpositiveCoreV
  have hcycleLength := congrArg List.length hpartition
  have hnegativeBodyLength := congrArg List.length hnegative
  simp only [List.length_append, FreeGroup.invRev_length] at hcycleLength hnegativeBodyLength
  have hpositiveBodyV : (signedOcc V j).2.1.length = (familyOcc V j).2.1.length :=
    congrArg (fun t => t.2.1.length) hpositive.1
  have hendArc : Fu < Fv + 46 * a.toWord.length ∧ Fv < Fu + 46 * a.toWord.length := by
    obtain ⟨_, hrightBounds⟩ := hcapBounds
    change (a ^ n).toWord.length = _ at hcycleLength
    change Fv + (signedOcc (insert j V) j).2.1.length = Iv + (a ^ n).toWord.length at hnegativeEnd
    dsimp only [Fu]
    constructor <;> omega
  have hfour : 4 * a.toWord.length ≤ W.length := by
    rw [hWlen]
    exact Nat.mul_le_mul_right _ (by omega : 4 ≤ n)
  obtain ⟨u₀, v₀, c, d, hframe, hc, hd, hcshort, hdshort, hmid, hequal, hperiodLong⟩ :=
    exists_word_midpoint_profile_frame W (Iu + Iv) a.toWord.length hapos hfour
  obtain ⟨shifted, hshiftWord, hshiftRel, hshiftPower⟩ :=
    rotated_profile_relator m n hm hn hbound r hr hprev a ha hacyc ((Iu + Iv + 1) / 2)
  refine ⟨removedLeft, removedRight, capLeft, capRight, middle, cycles, Iu, Iv, Fu, Fv,
    shifted, u₀, v₀, c, d, P, D₁, D₂, D₃, E, tail,
    ?_, hremovedLeft, hremovedRight, hprefix, hraw, hnegative,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, {
      relator := hshiftRel
      period_length := by rw [hshiftWord, List.length_rotate]
      positive_prefix := hUembed
      negative_prefix := hVembed
      positive_end := rfl
      negative_end := hnegativeEnd
      endpoint_sum := hends
      start_arc := hstartArc
      end_arc := hendArc
      midpoint_period := hshiftWord
      frame := hshiftPower.trans hframe
      start_cap := hc
      end_cap := by simpa only [hends] using hd
      start_cap_short := hcshort
      end_cap_short := hdshort
      middle_length := by simpa only [hends] using hmid
      equal_middle_lengths := hequal
      one_period := by simpa only [hshiftWord, List.length_rotate] using hperiodLong }⟩
  · simpa only [a, halength] using hActual
  · simpa only [halength] using hmiddleLong
  · simpa only [halength] using hremovedLeftShort
  · simpa only [halength] using hremovedRightShort
  · simpa only [halength] using hcapLeftShort
  · simpa only [halength] using hcapRightShort
  · simpa only [base, Nat.mul_comm] using hcutU
  · simpa only [base, Nat.mul_comm] using hcutV

/-- The actual profile midpoint frame therefore supplies distinct six-word
sets for the higher-rank tie break. -/
theorem RankWinnerProfileFrameHypotheses.side_word_sets_ne {m n r : ℕ}
    {a shifted : FreeGroup (Fin m)} {positive negative : List (Fin m × Bool)}
    {Iu Iv Fu Fv : ℕ} {u₀ v₀ c d : List (Fin m × Bool)}
    (h : RankWinnerProfileFrameHypotheses m n r a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d)
    (hn : Odd n) (hnpos : 0 < n) (hr : 2 ≤ r) :
    ({u₀, FreeGroup.invRev u₀, c ++ u₀, u₀ ++ d,
      FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
      FreeGroup.invRev d ++ FreeGroup.invRev u₀} : Finset (List (Fin m × Bool))) ≠
    {v₀, FreeGroup.invRev v₀, FreeGroup.invRev c ++ v₀, v₀ ++ FreeGroup.invRev d,
      FreeGroup.invRev v₀ ++ c, d ++ FreeGroup.invRev v₀} :=
  winner_side_word_sets_ne n r hn hnpos hr shifted h.relator u₀ v₀ c d h.frame
    h.start_cap_short h.end_cap_short h.one_period

end BurnsideX.Proof
