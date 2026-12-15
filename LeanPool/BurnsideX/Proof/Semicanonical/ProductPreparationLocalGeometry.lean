/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationTurnInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInputLength
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationContinuationMeasure
public import LeanPool.BurnsideX.Proof.Semicanonical.PositivePreparationBound
public import LeanPool.BurnsideX.Proof.Turns.PositiveLocalShape
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationNearGeometry
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationShortFrontierCuts
public import LeanPool.BurnsideX.ART.Word.SeamFrontierRefinement

/-! # Selected seam output shape and the free middle when preparation continues -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: realize the selected turn's actual frontiers, input remainders
and one of the three geometric output alternatives. The original mark and
unfinished state are retained; no continuation estimate is assumed here.
The exceptional rank-two output must also retain its actual two-run caps
and fractional middle, including the short/empty complement cases. This
stronger local construction remains a Higher obligation. -/
theorem exists_rank_product_preparation_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (hsplit : u = x ++ Q.toWord ++ y) (hx : x ≠ []) (hy : y ≠ []) :
    ∃ C' P' Q' S' U' V' : FreeGroup (Fin m),
      RankProductPreparationTurnShapeHypotheses m n s A B X C' P' Q' S' U' V' L u R a := by
  have hane : a.toWord ≠ [] := fun hz =>
    (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz)
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  have hexists : ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
    by_cases hk : n + 15 ≤ k
    · exact exists_positive_rank_turn_local_shape (by omega) (by omega) (by omega)
        (hprev (s - 1) le_rfl) C a hstate.canonical L u R hmark ha K hu k b hb hdecomp hk
    · exact exists_near_rank_preparation_local_shape m n hm hn hbound s hs hprev
        κ hmin hmax A B p₀ q₀ X C P Q S U V hA hB hsmallA hsmallB hstate
        L u R x y a K hmark ha hu hmeasure hP hS hsplit hx hy k b hb hbshort hdecomp (by omega)
  obtain ⟨C', P', Q', S', hshape⟩ := hexists
  have hprefix : P'.toWord <+: P.toWord :=
    hshape.prefix_cut.trans ⟨x, hP.symm⟩
  have hsuffix : S'.toWord <:+ S.toWord := by
    rcases hshape.geometry with hpositive | hshort | htwo
    · rw [hpositive.2.2.1]
      exact ⟨y, hS.symm⟩
    · exact (rank_preparation_short_right_frontier_strict m n hm hn hbound s (by omega)
        hprev κ hmax A B p₀ q₀ X C P Q S U V hsmallA hstate L u R x y S'.toWord a K
        hmark ha hu hmeasure hP hS hsplit hshort.1 hshape.suffix_cut hshape.suffix_length).1
    · obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _hD, _hE, _hne,
        _hL, hR, _hraw, _hout⟩ := htwo
      exact (show S'.toWord <:+ R from ⟨e₂.toWord, hR.symm⟩).trans ⟨y, hS.symm⟩
  obtain ⟨U', V', hleft, hright, hred⟩ :=
    exists_product_seam_remainders_of_refined_frontiers A B X P S U V P' S'
      hstate.left hstate.right hstate.reduced hprefix hsuffix
  exact ⟨C', P', Q', S', U', V', {
    target := hshape.target
    prefix_cut := hshape.prefix_cut
    suffix_cut := hshape.suffix_cut
    suffix_length := hshape.suffix_length
    word := hshape.word
    left := hleft
    right := hright
    reduced := hred
    rank_two_middle := hshape.rank_two_middle
    middle := hshape.middle
    geometry := hshape.geometry }⟩

/-- Higher: the actual selected new middle is forty-six-power-free if
the target still exceeds the preparation bound. Use the output alternatives
and complement prolongation, retaining the original input bounds. -/
theorem rank_product_preparation_continuing_middle_free (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (_hA : A ∈ canonicalWords n (s - 1)) (_hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (hsplit : u = x ++ Q.toWord ++ y) (_hx : x ≠ []) (_hy : y ≠ [])
    (C' P' Q' S' U' V' : FreeGroup (Fin m))
    (hshape : RankProductPreparationTurnShapeHypotheses m n s
      A B X C' P' Q' S' U' V' L u R a)
    (hlarge : HasLargeRankPower n s (κ + 46) C') :
    ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q'.toWord := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hκ : 0 ≤ κ := by linarith only [hnQ, hmin]
  have hbudget : κ + 46 ≤ n := by linarith only [hnQ, hmax]
  have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have hane : a.toWord ≠ [] := fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  have hupper := rank_preparation_crossing_length_lt_two_bounds m n hm hn hbound s
    (by omega) hprev κ A B p₀ q₀ X C P Q S U V hsmallA hsmallB hstate
      L u R x y a K hmark ha hu hmeasure hP hS hsplit
  have hLpre : L <+: A.toWord := ⟨x ++ U.toWord ++ X.toWord, by
    simpa only [hP, List.append_assoc] using hstate.left.symm⟩
  have hRsuf : R <:+ B.toWord := ⟨X⁻¹.toWord ++ V.toWord ++ y, by
    simpa only [hS, List.append_assoc] using hstate.right.symm⟩
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hmark.reduced_parts.1]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hmark.reduced_parts.2.2]
  have hboundedL : ¬HasLargeRankPower n s κ (FreeGroup.mk L) :=
    not_hasLargeRankPower_of_infix hsmallA (by rw [hLword]; exact hLpre.isInfix)
  have hboundedR : ¬HasLargeRankPower n s κ (FreeGroup.mk R) :=
    not_hasLargeRankPower_of_infix hsmallB (by rw [hRword]; exact hRsuf.isInfix)
  have hulo : 15 * a.toWord.length ≤ u.length := by
    have hnum : (15 : ℚ) ≤ κ + 46 := by linarith only [hnQ, hmin]
    have h := (mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg a.toWord.length)).trans hmeasure.le
    exact_mod_cast h
  have hcontinuing := rank_product_preparation_continuing_turn_measure m n hm hn hbound s
    (by omega) hprev κ hmin A B p₀ q₀ X C P Q S U V hsmallA hsmallB hstate
      L u R x y a K hmark ha hu hmeasure hP hS C' hshape.target hlarge
  rcases hshape.geometry with hpositive | hshort | htwo
  · obtain ⟨hdelete, _hPout, _hSout, hQout⟩ := hpositive
    have hpositive : n * a.toWord.length ≤ u.length := by
      have h := congrArg List.length hdelete
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at h
      omega
    obtain ⟨J, hvpre, _, _⟩ := positive_complement_word_prefix_and_deletion
      a hroot.2 hane n K u hu hpositive v rfl
    by_cases hvlong : 16 * a.toWord.length ≤ v.toWord.length
    · have hsmall := not_hasLargeRankPower_positive_preparation_target m n hm hn hbound s
        (by omega) hprev κ hκ hbudget C a C' v hstate.canonical L u R hmark ha K hu
          hpositive rfl hvlong hupper hboundedL hboundedR hshape.target
      exact False.elim (hsmall (hlarge.mono_threshold (by linarith)))
    · intro b hb
      rw [hQout]
      exact not_rank_power_fortysix_in_short_fractional m n hm hn hbound s (by omega)
        hprev a ha v.toWord J hvpre.isInfix (by omega) b hb
  · obtain ⟨_hvshort, D, E, hQout, hD, hE, _hSelected⟩ := hshort
    intro b hb
    rw [hQout]
    exact not_rank_power_fortysix_in_two_free_fragments n s (by omega) (by omega)
      D E hD hE D.toWord E.toWord (List.infix_refl _) (List.infix_refl _) b hb
  · obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, _hne,
      hleft, hright, hvword, hQout⟩ := htwo
    have hmiddleV : middle <:+: v.toWord := ⟨d₂.toWord, e₁.toWord, hvword.symm⟩
    by_cases hN : u.length ≤ n * a.toWord.length
    · have hvpre := (complement_prefix_and_length a hroot.2 n u K hu hN v rfl).1
      have hmiddlePeriod := hmiddleV.trans hvpre.isInfix
      by_cases hmiddleLong : 16 * a.toWord.length ≤ middle.length
      · have huN := prefix_replicate_of_prefix_length_le a.toWord u K n hu hN
        have hwordA : C.toWord = P'.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ S'.toWord := by
          simpa only [hleft, hright, List.append_assoc] using
            ((isMaximalRankOccurrence_iff n s C L u R).mp hmark).2.1
        have hwordB : C'.toWord = P'.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ S'.toWord := by
          rw [hshape.word, hQout]
          simp only [List.append_assoc]
        obtain ⟨M, v₁, v₂, T, c, J, hmaxC, hc, hfrac, hclen,
          hstartWord, _hendWord, _, _, _, htotal⟩ :=
            exists_bounded_maximal_complement_prolongation m n hm hn hbound s (by omega) hprev
              C C' a v P' S' d₁ d₂ d₃ e₁ e₂ e₃ hstate.canonical ha hD hE u middle
                hwordA hwordB huN rfl hvword hulo hmiddleLong
        have htotalQ : (u.length : ℚ) + (v₁ ++ middle ++ v₂).length <
            ((n : ℚ) + 30) * a.toWord.length := by exact_mod_cast htotal
        have h76 : (76 : ℚ) ≤ κ := by linarith only [hnQ, hmin]
        have h76mul := mul_le_mul_of_nonneg_right h76 (Nat.cast_nonneg a.toWord.length)
        have hcentral : ((v₁ ++ middle ++ v₂).length : ℚ) ≤ κ * c.toWord.length := by
          rw [hclen]
          nlinarith only [htotalQ, hcontinuing, h76mul]
        have hainv : a⁻¹ ^ n ∈ relators n s := by
          simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega)
            hprev (a ^ n) ha
        obtain ⟨d, I, hd, hdlen, hseed⟩ := exists_aligned_rank_period
          m n hm hn hbound s (by omega) hprev a⁻¹ hainv middle n hmiddlePeriod
        have hdlen' : d.toWord.length = a.toWord.length := by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hdlen
        have hboundedP : ¬HasLargeRankPower n s κ P' :=
          not_hasLargeRankPower_of_infix hboundedL
            (by rw [hLword]; exact hshape.prefix_cut.isInfix)
        have hboundedS : ¬HasLargeRankPower n s κ S' :=
          not_hasLargeRankPower_of_infix hboundedR
            (by rw [hRword]; exact (show S'.toWord <:+ R from ⟨e₂.toWord, hright.symm⟩).isInfix)
        have hstartLen := congrArg List.length hstartWord
        simp only [List.length_append] at hstartLen
        have hsmall := not_hasLargeRankPower_of_bounded_retained_middle
          m n hm hn hbound s (by omega) hprev κ hκ C' P' S' d c d₃.toWord middle e₃.toWord
            M (v₁ ++ middle ++ v₂) T hwordB hboundedP hboundedS hd hc I J hseed hfrac
            (by simpa only [hdlen'] using hmiddleLong) hmaxC (by omega)
            (by simp only [List.length_append]; omega) hcentral
            (not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
              d₃ hD.free.2.2 d₃.toWord (List.infix_refl _))
            (not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
              e₃ hE.free.2.2 e₃.toWord (List.infix_refl _))
        exact False.elim (hsmall (hlarge.mono_threshold (by linarith)))
      · intro b hb
        rw [hQout]
        exact not_rank_power_fortysix_in_short_inverse_middle m n hm hn hbound s (by omega)
          hprev a d₃ e₃ ha hD.free.2.2 hE.free.2.2 d₃.toWord middle e₃.toWord
            (List.infix_refl _) (List.infix_refl _) n hmiddlePeriod (by omega) b hb
    · have hpositive : n * a.toWord.length ≤ u.length := by omega
      obtain ⟨J, hvpre, _, _⟩ := positive_complement_word_prefix_and_deletion
        a hroot.2 hane n K u hu hpositive v rfl
      have hmiddlePeriod := hmiddleV.trans hvpre.isInfix
      by_cases hmiddleLong : 16 * a.toWord.length ≤ middle.length
      · have hvlong : 16 * a.toWord.length ≤ v.toWord.length :=
          hmiddleLong.trans hmiddleV.length_le
        have hsmall := not_hasLargeRankPower_positive_preparation_target m n hm hn hbound s
          (by omega) hprev κ hκ hbudget C a C' v hstate.canonical L u R hmark ha K hu
            hpositive rfl hvlong hupper hboundedL hboundedR hshape.target
        exact False.elim (hsmall (hlarge.mono_threshold (by linarith)))
      · intro b hb
        rw [hQout]
        exact not_rank_power_fortysix_in_short_middle m n hm hn hbound s (by omega)
          hprev a d₃ e₃ ha hD.free.2.2 hE.free.2.2 d₃.toWord middle e₃.toWord
            (List.infix_refl _) (List.infix_refl _) J hmiddlePeriod (by omega) b hb

end BurnsideX.Proof
