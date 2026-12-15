/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalShapeInterface
public import LeanPool.BurnsideX.Proof.Turns.OutputCases
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle
public import LeanPool.BurnsideX.Proof.Rank.SelectedCorrectionTriangles
public import LeanPool.BurnsideX.Proof.Rank.RankOneCorrectionFragments
public import LeanPool.BurnsideX.Proof.Rank.TriangleFolds
public import LeanPool.BurnsideX.Proof.Rank.RankOneConstruction
public import LeanPool.BurnsideX.Proof.Rank.RankTwoFractionRuns
public import LeanPool.BurnsideX.Proof.Rank.Basis
public import LeanPool.BurnsideX.Proof.Rank.RankTwoAbsorbedMiddleFree

/-! # The actual rank-two output across a short reduced fraction

Use the constructed rank-one family twice. A surviving fractional piece keeps
both actual triangles. If that piece is absorbed, the remaining two caps are
cropped separately from the actual outgoing sides.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A nonempty reduced current fraction between surviving canonical outside
words has all the required local preparation shapes at rank two. -/
theorem exists_rank_two_short_fraction_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (C a V b : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n 1)
    (L u R : List (Fin m × Bool)) (hCword : C.toWord = L ++ u ++ R)
    (hb : b ^ n ∈ relators n 2) (J : ℕ)
    (hperiod : V.toWord <+: (List.replicate J b.toWord).flatten)
    (hraw : V = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hred : FreeGroup.IsReduced (L ++ V.toWord ++ R))
    (hshort : V.toWord.length < 30 * a.toWord.length) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n 2 C' P' Q' S' L u R a := by
  have hCred : FreeGroup.IsReduced (L ++ u ++ R) := by
    rw [← hCword]
    exact FreeGroup.isReduced_toWord
  let H := FreeGroup.mk L
  let I := FreeGroup.mk R
  have hHword : H.toWord = L := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hCred.left_of_append.left_of_append]
  have hIword : I.toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hCred.right_of_append]
  have hH : H ∈ canonicalWords n 1 := canonicalWords_one_subword n hn C H hC (by
    rw [hHword]
    exact ⟨[], u ++ R, by simpa only [List.nil_append, List.append_assoc] using hCword.symm⟩)
  have hI : I ∈ canonicalWords n 1 := canonicalWords_one_subword n hn C I hC (by
    rw [hIword]
    exact ⟨L ++ u, [], by simpa only [List.append_nil] using hCword.symm⟩)
  have hV := rankTwo_fraction_mem_canonicalWords_one n hn hbound b V hb J hperiod.isInfix
  obtain ⟨base, hbase⟩ := exists_rankHypotheses_zero m n
  obtain ⟨next, _, hnext, hnextShape⟩ :=
    exists_rankHypotheses_one_extend m n hm hn hbound base hbase
  have hconstruction : RankConstructionHypotheses m n 1 next := {
    toRankHypotheses := hnext 1 le_rfl
    rankOne_sides := fun _ => hnextShape }
  have hcore := hconstruction.toRankCoreHypotheses
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i next :=
    fun i hi => (hnext i hi).toRankCoreHypotheses
  obtain ⟨p₁, q₁, d₁, d₂, d₃, _, hD, hDshape, hL, hVcut, hfirst⟩ :=
    exists_selected_triangle_with_rankOne_shape (by omega) hn hconstruction H V hH hV
      L V.toWord [] (by simpa only [List.append_nil] using hHword)
      (by simp) hred.left_of_append
  let Z := rankCanonicalForm n 1 (H * V)
  have hZ : Z ∈ canonicalWords n 1 := rankCanonicalForm_mem hcore _
  have hreal := (hconstruction.triangle Z hZ I hI).1
  generalize htuple : next 1 Z I = t at hreal
  obtain ⟨p₂, q₂, X, e₁, e₂, e₃⟩ := t
  have hEshape := rankOne_selected_correction_shape (by omega) hn hconstruction
    Z I p₂ q₂ X e₁ e₂ e₃ hZ hI htuple
  obtain ⟨hE, hleft, hright, hsecondred, hsecond⟩ :=
    (triangleRealizes_iff n 1 Z I p₂ q₂ X e₁ e₂ e₃).mp hreal
  let B := rankCanonicalForm n 1 (H * V * I)
  have houtput : B.toWord = p₂.toWord ++ e₃.toWord ++ q₂.toWord := by
    simpa only [Z, B, rankCanonicalForm_mul_left hcore] using hsecond
  have htarget : B = rankCanonicalForm n 1
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) := by
    simp only [B, H, I, hraw, mul_assoc]
  have hq₂ : q₂.toWord <:+ R := by
    rw [hIword] at hright
    exact ⟨X⁻¹.toWord ++ e₂.toWord, by simpa only [List.append_assoc] using hright.symm⟩
  have hcut : p₂.toWord ++ (e₁.toWord ++ X.toWord) =
      p₁.toWord ++ d₃.toWord ++ q₁.toWord := by
    simpa only [Z, List.append_assoc] using hleft.symm.trans hfirst
  have htwoCaps (P D : List (Fin m × Bool)) (hP : P <+: p₁.toWord)
      (hDsub : D <:+: d₃.toWord)
      (hout : B.toWord = P ++ D ++ e₃.toWord ++ q₂.toWord) :
      ∃ C' P' Q' S' : FreeGroup (Fin m),
        RankMarkedTurnLocalShapeHypotheses m n 2 C' P' Q' S' L u R a := by
    have hPsub : P <+: L := hP.trans ⟨d₁.toWord, hL⟩
    have hPred : FreeGroup.IsReduced P := FreeGroup.isReduced_toWord.infix hP.isInfix
    have hDred : FreeGroup.IsReduced D := FreeGroup.isReduced_toWord.infix hDsub
    have hQsub : D ++ e₃.toWord <:+: B.toWord :=
      ⟨P, q₂.toWord, by simpa only [List.append_assoc] using hout.symm⟩
    have hQred : FreeGroup.IsReduced (D ++ e₃.toWord) := FreeGroup.isReduced_toWord.infix hQsub
    let P' := FreeGroup.mk P
    let D' := FreeGroup.mk D
    let Q' := FreeGroup.mk (D ++ e₃.toWord)
    have hPword : P'.toWord = P := by rw [FreeGroup.toWord_mk, hPred.reduce_eq]
    have hDword : D'.toWord = D := by rw [FreeGroup.toWord_mk, hDred.reduce_eq]
    have hQword : Q'.toWord = D ++ e₃.toWord := by rw [FreeGroup.toWord_mk, hQred.reduce_eq]
    have hfreeD : IsPowerFreeModulo n 1 15 D' :=
      hD.free.2.2.of_infix (by simpa only [hDword] using hDsub)
    have hDtwo := (hDshape rfl).fragment_two_runs (Or.inr (Or.inr hDsub))
    refine ⟨B, P', Q', q₂, {
      target := htarget
      prefix_cut := by simpa only [hPword] using hPsub
      suffix_cut := hq₂.trans (List.suffix_append _ _)
      suffix_length := by have hle := hq₂.length_le; omega
      word := by simpa only [hPword, hQword, List.append_assoc] using hout
      rank_two_middle := ?_
      middle := ⟨D', e₃, [], ?_, ?_, ?_, Or.inl rfl⟩
      geometry := Or.inr (Or.inl ⟨by simpa only [← hraw] using hshort,
        D', e₃, ?_, hfreeD, hE.free.2.2, Or.inl ?_⟩) }⟩
    · intro _
      exact ⟨D, [], e₃.toWord, ⟨by simpa only [List.nil_append, List.append_nil] using hQword,
        hDtwo, hEshape.output, Or.inl rfl⟩⟩
    · simp only [hQword, hDword, List.append_nil]
    · exact not_rank_power_fifteen_in_free_fragment n 2 (by omega) (by omega)
        D' hfreeD D'.toWord (List.infix_refl _)
    · exact not_rank_power_fifteen_in_free_fragment n 2 (by omega) (by omega)
        e₃ hE.free.2.2 e₃.toWord (List.infix_refl _)
    · simp only [hQword, hDword]
    · intro c hc
      simpa only [hQword] using rank_two_power_fifteen_not_in_two_two_run_pieces
        (by omega : 0 < n) D e₃.toWord hDtwo hEshape.output c hc
  rcases three_positions_of_triangle_cut p₁.toWord d₃.toWord q₁.toWord p₂.toWord
      (e₁.toWord ++ X.toWord) hcut with hP | ⟨D, _, hDpre, hp₂, _⟩ | ⟨z, hzne, hp₂, hq₁⟩
  · exact htwoCaps p₂.toWord [] hP List.nil_infix (by simpa only [List.append_nil] using houtput)
  · exact htwoCaps p₁.toWord D (List.prefix_refl _) hDpre.isInfix (by rw [houtput, hp₂])
  · have hqne : q₁.toWord ≠ [] := by
      intro hz
      have hlen := congrArg List.length hq₁
      simp only [hz, List.length_nil, List.length_append] at hlen
      exact hzne (List.length_eq_zero_iff.mp (by omega))
    have hqRred : FreeGroup.IsReduced (q₁.toWord ++ R) := by
      apply hred.infix
      exact ⟨L ++ d₂.toWord, [], by
        simp only [← hVcut, List.append_nil, List.append_assoc]⟩
    have hZred : FreeGroup.IsReduced (p₁.toWord ++ d₃.toWord ++ q₁.toWord) := by
      rw [← hfirst]
      exact FreeGroup.isReduced_toWord
    have hnoCancel : FreeGroup.IsReduced
        ((p₁.toWord ++ d₃.toWord ++ q₁.toWord) ++ R) :=
      FreeGroup.IsReduced.append_overlap hZred hqRred hqne
    have hX : X.toWord = [] := by
      apply maximal_cancellation_unique Z I (p₂.toWord ++ e₁.toWord)
        (e₂.toWord ++ q₂.toWord) X.toWord
        (p₁.toWord ++ d₃.toWord ++ q₁.toWord) R [] hleft
      · simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright
      · simpa only [List.append_assoc] using hsecondred
      · simpa only [Z, List.append_nil] using hfirst
      · simpa only [FreeGroup.invRev, List.map_nil, List.reverse_nil, List.nil_append] using hIword
      · exact hnoCancel
    simp only [hX, List.append_nil] at hq₁
    have hR : R = e₂.toWord ++ q₂.toWord := by
      simpa only [hIword, FreeGroup.toWord_inv, hX, FreeGroup.invRev,
        List.map_nil, List.reverse_nil, List.nil_append] using hright
    have hv : V.toWord = d₂.toWord ++ z ++ e₁.toWord := by
      rw [← hVcut, hq₁]
      simp only [List.append_assoc]
    have hzsub : z <:+: V.toWord := ⟨d₂.toWord, e₁.toWord, hv.symm⟩
    obtain ⟨c, K, hc, _, hzc⟩ := exists_aligned_rank_period m n hm hn hbound 2 (by omega)
      hcores b hb z J (hzsub.trans hperiod.isInfix)
    let Q' := FreeGroup.mk (d₃.toWord ++ z ++ e₃.toWord)
    have hout : B.toWord = p₁.toWord ++ (d₃.toWord ++ z ++ e₃.toWord) ++ q₂.toWord := by
      rw [houtput, hp₂]
      simp only [List.append_assoc]
    have hQred : FreeGroup.IsReduced (d₃.toWord ++ z ++ e₃.toWord) :=
      FreeGroup.isReduced_toWord.infix ⟨p₁.toWord, q₂.toWord, hout.symm⟩
    have hQword : Q'.toWord = d₃.toWord ++ z ++ e₃.toWord := by
      rw [FreeGroup.toWord_mk, hQred.reduce_eq]
    refine ⟨B, p₁, Q', q₂, {
      target := htarget
      prefix_cut := ⟨d₁.toWord, hL⟩
      suffix_cut := hq₂.trans (List.suffix_append _ _)
      suffix_length := by have hle := hq₂.length_le; omega
      word := by simpa only [hQword, List.append_assoc] using hout
      rank_two_middle := fun _ => ⟨d₃.toWord, z, e₃.toWord,
        ⟨hQword, (hDshape rfl).output, hEshape.output, Or.inr ⟨c, K, hc, hzc⟩⟩⟩
      middle := ⟨d₃, e₃, z, hQword, ?_, ?_, Or.inr ⟨c, K, hc, hzc⟩⟩
      geometry := Or.inr (Or.inr ⟨d₁, d₂, d₃, e₁, e₂, e₃, z, hD, hE, hzne,
        hL.symm, hR, by simpa only [← hraw] using hv, hQword⟩) }⟩
    · exact not_rank_power_fifteen_in_free_fragment n 2 (by omega) (by omega)
        d₃ hD.free.2.2 d₃.toWord (List.infix_refl _)
    · exact not_rank_power_fifteen_in_free_fragment n 2 (by omega) (by omega)
        e₃ hE.free.2.2 e₃.toWord (List.infix_refl _)

end BurnsideX.Proof
