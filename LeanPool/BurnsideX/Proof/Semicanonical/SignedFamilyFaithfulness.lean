/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerSelectedBoundaries
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationProcessedReserves
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerExtremeRoot
public import LeanPool.BurnsideX.ART.Word.MarkedCapCrop
public import LeanPool.BurnsideX.ART.Word.EqualLengthPeriodTransfer
public import LeanPool.BurnsideX.ART.Word.OppositePeriodPrefix

/-! # Faithfulness at the first processed mark of an actual signed family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A nonempty processed mask cannot reproduce the original source word.
The first mark retains its singleton context and aligned root. Its actual
reserve exceeds thirty-one periods; cropping the selected cap leaves a long
inverse body between the SAME free correcting sides. -/
theorem rank_signed_mask_ne_source_of_first_processed {m n s : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankConstructionHypotheses m n k triangles)
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ j : Fin N, (familyOcc ∅ j).2.1.length ≤ (n - 123) * lengths j)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc
      familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmin : ∀ k ∈ T, i ≤ k) :
    words T ≠ A := by
  classical
  intro hequal
  let a := familyRoots ∅ i
  let u := (familyOcc ∅ i).2.1
  let b := signedRoots {i} i
  have hCore : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hstage := hFamily.stage ∅
  have hi0 : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have ha : a ^ n ∈ relators n s := hstage.relator i hi0
  have hperiodLength : a.toWord.length = lengths i := hstage.period_length i hi0
  obtain ⟨K, hu⟩ := hstage.fractional i hi0
  have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  obtain ⟨p, _, _, _, _, _, _, d₁, d₂, d₃, e, middle, tail, cap, hdiag, hcapCut, hcapShort⟩ :=
    exists_rank_selected_singleton_boundaries_with_marked_caps hm hn hbound hs hprev hFamily
        hSigned i
  have hleft := hSigned.left_context_eq_singleton_of_first_processed i T hi hmin
  have hrootSame := hSigned.root_eq_singleton_of_first_processed (by omega) (by omega) i T hi hmin
  have hlong := rank_certification_processed_reserve hFamily hNarrow hSigned hTables
    (by omega : 123 ≤ n) T i hi
  have hwordS := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side {i} i).maximal).2.1
  have hwordT := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side T i).maximal).2.1
  rw [hequal, hleft] at hwordT
  have hbodyCut : (signedOcc {i} i).2.1 ++ (signedOcc {i} i).2.2 = cap ++ middle ++ tail := by
    apply List.append_cancel_left (as := (signedOcc {i} i).1)
    have hw := hwordS.symm.trans hdiag.word
    rw [hcapCut] at hw
    simpa only [List.append_assoc] using hw
  have hcapBodyS : cap <+: (signedOcc {i} i).2.1 := by
    have hcapPre : cap <+: (signedOcc {i} i).2.1 ++ (signedOcc {i} i).2.2 :=
      ⟨middle ++ tail, by simpa only [List.append_assoc] using hbodyCut.symm⟩
    apply List.prefix_of_prefix_length_le hcapPre (List.prefix_append _ _)
    have hlo := (hSigned.side {i} i).lower
    omega
  obtain ⟨J, hperiodS⟩ := (hSigned.side {i} i).fractional
  obtain ⟨J', hperiodT⟩ := (hSigned.side T i).fractional
  rw [hrootSame] at hperiodT
  have hcapBodyT : cap <+: (signedOcc T i).2.1 := by
    apply List.prefix_of_prefix_length_le
      (hcapBodyS.trans (hperiodS.trans
        (flatten_replicate_prefix b.toWord (le_max_left J J'))))
      (hperiodT.trans (flatten_replicate_prefix b.toWord (le_max_right J J')))
    omega
  obtain ⟨E', v, hE', hv, hvlong, hcrop⟩ := exists_marked_body_crop_at_short_cap
    A.toWord p.toWord d₃.toWord (signedOcc {i} i).1 (signedOcc T i).2.1
      (signedOcc T i).2.2 cap (lengths i) hwordT hcapCut hcapBodyT hcapShort hlong
  have hsourceWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hstage.maximal i hi0)).2.1
  rw [hFamily.source, hdiag.left] at hsourceWord
  have hwordEq : d₁.toWord ++ u ++ (familyOcc ∅ i).2.2 = E' ++ v ++ (signedOcc T i).2.2 := by
    apply List.append_cancel_left (as := p.toWord)
    simpa only [List.append_assoc] using hsourceWord.symm.trans hcrop
  let raw := (a ^ n)⁻¹ * FreeGroup.mk u
  have huN : u.length ≤ n * a.toWord.length := by
    have hup := hNarrow i
    rw [← hperiodLength] at hup
    exact hup.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 123))
  obtain ⟨hrawPeriod, hrawLength⟩ := complement_prefix_and_length a hroot.2 n u K hu huN raw rfl
  have hrawLong : 46 * a.toWord.length ≤ raw.toWord.length := by
    have hup := hNarrow i
    rw [← hperiodLength] at hup
    have hsplit : n * a.toWord.length =
        (n - 123) * a.toWord.length + 123 * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 123 ≤ n by omega)]
    have hlength : (familyOcc ∅ i).2.1.length + raw.toWord.length =
        (n - 123) * a.toWord.length + 123 * a.toWord.length :=
      hrawLength.trans hsplit
    omega
  have haInv : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega) hCore (a ^ n) ha
  obtain ⟨x, hxmid, _, hxlong, _, _⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound s (by omega) hCore a⁻¹ haInv (familyOcc ∅ i).1 raw.toWord n hrawPeriod
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hrawLong)
      (words {i}) p d₁ d₂ d₃ e b middle tail (signedOcc {i} i)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hperiodLength] using hdiag)
  have hmidBody : middle <:+: (signedOcc {i} i).2.1 := by
    apply isInfix_of_literal_interval_containment (words {i}).toWord
      (p.toWord ++ d₃.toWord) middle tail (signedOcc {i} i).1
      (signedOcc {i} i).2.1 (signedOcc {i} i).2.2 hdiag.word hwordS
    · simpa only [List.length_append] using hdiag.contains_start
    · simpa only [List.length_append] using hdiag.contains_end
  have hxraw : x <:+: (List.replicate n a⁻¹.toWord).flatten :=
    hxmid.isInfix.trans ((show middle <:+: raw.toWord from
      ⟨d₂.toWord, e.toWord, hdiag.raw.symm⟩).trans hrawPeriod.isInfix)
  have hxb : x <:+: (List.replicate J b.toWord).flatten :=
    (hxmid.isInfix.trans hmidBody).trans hperiodS.isInfix
  have hbLength : b.toWord.length = a⁻¹.toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact (hSigned.side {i} i).period_length.trans hperiodLength.symm
  obtain ⟨M, hvInv⟩ := exists_power_infix_transfer_of_equal_period_lengths
    a⁻¹.toWord b.toWord x v n J J' hxraw hxb hbLength
      (by simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hxlong ⊢; omega)
      (hv.isInfix.trans hperiodT.isInfix)
  have hinverse : FreeGroup.invRev v <:+: (List.replicate M a.toWord).flatten := by
    simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv, FreeGroup.invRev_invRev] using
      invRev_isInfix hvInv
  obtain ⟨c, I, hc, hclen, hvc⟩ := exists_aligned_rank_period m n hm hn hbound s (by omega)
    hCore b (hSigned.side {i} i).relator v J' (hv.isInfix.trans hperiodT.isInfix)
  have hcLength : c.toWord.length = a.toWord.length :=
    hclen.trans ((hSigned.side {i} i).period_length.trans hperiodLength.symm)
  have hEfree : ¬(List.replicate 15 a.toWord).flatten <:+: E' :=
    not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
      d₃ (IsCanonicalTriangle.free hdiag.triangle).2.2 E' hE'.isInfix a ha
  have hDfree : ¬(List.replicate 15 c.toWord).flatten <:+: d₁.toWord :=
    not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
      d₁ (IsCanonicalTriangle.free hdiag.triangle).1 d₁.toWord (List.infix_refl _) c hc
  have huLong : 16 * a.toWord.length ≤ u.length := by
    rw [hperiodLength]
    exact (Nat.mul_le_mul_right _ (by omega : 16 ≤ 78)).trans (hFamily.original_bounds i).1
  exact not_equal_of_opposite_periodic_bodies_and_free_prefixes a c.toWord
    d₁.toWord u (familyOcc ∅ i).2.2 E' v (signedOcc T i).2.2 K I M hroot.1.ne_one
    hu hvc hcLength huLong (by simpa only [hperiodLength] using hvlong) hEfree hDfree hinverse
        hwordEq

end BurnsideX.Proof
