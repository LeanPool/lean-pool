/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementTail
public import LeanPool.BurnsideX.Proof.Turns.LargePrefix
public import LeanPool.BurnsideX.Proof.Turns.BackwardCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.IsolationFamilies
public import LeanPool.BurnsideX.Proof.Turns.IsolatedTransport
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # A previous retained complement protects the passed prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The next long turn in a left-to-right scan preserves the passed-prefix
bound. A previous long complement isolates all earlier occurrences; between
it and the chosen turn, minimality excludes every old occurrence above θ.
All output and inverse data are the actual designated turn witnesses. -/
theorem not_hasLargeRankPower_in_refinement_prefix_after_barrier (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ : ℚ) (hθ : 16 ≤ θ) (A B H a s b c : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (hB : B ∈ canonicalWords n (r - 1))
    (Lₜ uₜ Rₜ O w U P X v Y S M z T : List (Fin m × Bool)) (Kₜ K I J : ℕ)
    (ha : a ^ n ∈ relators n r) (hs : s ^ n ∈ relators n r)
    (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hmaxTurn : IsMaximalRankOccurrence n r A Lₜ uₜ Rₜ)
    (hperiodTurn : uₜ <+: (List.replicate Kₜ a.toWord).flatten)
    (hturnLo : 15 * a.toWord.length ≤ uₜ.length) (hturnHi : uₜ.length ≤ (n - 30) * a.toWord.length)
    (hforward : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk Lₜ * (a ^ n)⁻¹ * FreeGroup.mk uₜ * FreeGroup.mk Rₜ))
    (hbarrier : IsMaximalRankOccurrence n r A O w U)
    (hbarrierPeriod : w <+: (List.replicate J c.toWord).flatten)
    (hbarrierLong : 47 * c.toWord.length ≤ w.length)
    (hbarrierBound : (w.length : ℚ) ≤ θ * c.toWord.length)
    (hbarrierOrder : O.length < Lₜ.length)
    (hH : H.toWord = O ++ w) (hpassed : ¬HasLargeRankPower n r (θ + 31) H)
    (hfirst : ∀ L' u' R' : List (Fin m × Bool), ∀ d : FreeGroup (Fin m), ∀ N : ℕ,
      IsMaximalRankOccurrence n r A L' u' R' → d ^ n ∈ relators n r →
      u' <+: (List.replicate N d.toWord).flatten → θ * d.toWord.length < (u'.length : ℚ) →
      O.length < L'.length → Lₜ.length ≤ L'.length)
    (hword : B.toWord = P ++ X ++ v ++ Y ++ S) (hP : P.length ≤ Lₜ.length)
    (hseed : v <+: (List.replicate K s.toWord).flatten) (hseedLong : 16 * s.toWord.length ≤
        v.length)
    (hmaxComp : IsMaximalRankOccurrence n r B M z T)
    (hcompPeriod : z <+: (List.replicate I b.toWord).flatten)
    (hcompLo : 16 * b.toWord.length ≤ z.length) (hcompHi : z.length ≤ (n - 46) * b.toWord.length)
    (hcompBound : (z.length : ℚ) ≤ θ * b.toWord.length)
    (hstart : M.length ≤ P.length + X.length) (hend : P.length + X.length + v.length ≤ M.length +
        z.length)
    (hinverse : A = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk z * FreeGroup.mk T))
    (hX : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: X)
    (hY : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: Y) :
    ¬HasLargeRankPower n r (θ + 31) (FreeGroup.mk (M ++ z)) := by
  intro hbad
  have hmaxWord := ((isMaximalRankOccurrence_iff n r B M z T).mp hmaxComp).2.1
  have hprefixReduced : FreeGroup.IsReduced (M ++ z) := by
    have hred : FreeGroup.IsReduced ((M ++ z) ++ T) := by rw [← hmaxWord]; exact
        FreeGroup.isReduced_toWord
    exact hred.left_of_append
  obtain ⟨L', u', R', d, N, hnewMax, hd, hnewPeriod, hnewLarge, hnewOrder⟩ :=
    exists_earlier_maximal_occurrence_of_large_prefix m n hm hn hbound r hr hprev θ hθ B
      (FreeGroup.mk (M ++ z)) b M z T hb I hmaxComp hcompPeriod hcompBound
      (by rw [FreeGroup.toWord_mk, hprefixReduced.reduce_eq]) hbad
  have hnewLong : 47 * d.toWord.length ≤ u'.length := by
    have hq := (mul_le_mul_of_nonneg_right (by linarith : (47 : ℚ) ≤ θ + 31) (Nat.cast_nonneg
        d.toWord.length)).trans hnewLarge.le
    exact_mod_cast hq
  have hnewStart := left_occurrence_starts_before_retained_middle m n hm hn hbound r hr hprev
    B P X v Y S L' u' R' M z T hword hnewMax hmaxComp hnewOrder s d hs hd K N
    hseed hnewPeriod hseedLong hnewLong hstart hend hX hY
  obtain ⟨u₀, R₀, N₀, holdMax, holdPeriod, holdLarge⟩ :=
    exists_old_large_left_occurrence_of_inverse_turn m n hm hn hbound r hr hprev θ hθ A B b d hB
        hb hd
      M z T L' u' R' I N hmaxComp hnewMax hnewOrder hcompPeriod hnewPeriod hcompLo hcompHi
          hnewLarge hinverse
  rcases lt_trichotomy L'.length O.length with hbefore | hequal | hafter
  · have hiso := isRankIsolatedToRight_of_long_middle m n hm hn hbound r hr hprev
      A (L', u₀, R₀) (O, w, U) (Lₜ, uₜ, Rₜ) holdMax hbarrier hmaxTurn c J hc
      hbarrierPeriod hbarrierLong hbefore hbarrierOrder
    obtain ⟨R₁, hpreserved⟩ := hiso.exists_left_occurrence_after_turn m n hm hn hbound r hr hprev
      A B a hA ha Lₜ uₜ Rₜ L' u₀ R₀ Kₜ hperiodTurn hturnLo hturnHi hforward
    have heq : (L', u', R') = (L', u₀, R₁) := maximalRankOccurrence_start_injOn n r B hnewMax
        hpreserved rfl
    have hwordEq : u' = u₀ := congrArg (fun t => t.2.1) heq
    have holdEnd := holdMax.end_lt_of_start_lt A L' u₀ R₀ O w U hbarrier hbefore
    have hHframe : A.toWord = [] ++ H.toWord ++ U := by
      simpa only [hH, List.nil_append] using ((isMaximalRankOccurrence_iff n r A O w U).mp
          hbarrier).2.1
    have hsub := isInfix_of_literal_interval_containment A.toWord L' u₀ R₀ [] H.toWord U
      ((isMaximalRankOccurrence_iff n r A L' u₀ R₀).mp holdMax).2.1 hHframe
      (by simp only [List.length_nil]; omega) (by
        simp only [List.length_nil, hH, List.length_append]
        omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr (θ + 31) H d
        hpassed hd N₀ u₀ hsub holdPeriod.isInfix
    rw [hwordEq] at hnewLarge
    exact hnewLarge.not_ge hsmall
  · have heq : (L', u₀, R₀) = (O, w, U) := maximalRankOccurrence_start_injOn n r A holdMax
      hbarrier hequal
    have hwordEq : u₀ = w := congrArg (fun t => t.2.1) heq
    have holdLong : 16 * d.toWord.length ≤ u₀.length := by
      have hq := (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg d.toWord.length)).trans
          holdLarge.le
      exact_mod_cast hq
    have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr d c hd hc u₀ N₀ J holdPeriod
      (by simpa only [hwordEq] using hbarrierPeriod) holdLong
    have hsmall : (u₀.length : ℚ) ≤ θ * d.toWord.length := by simpa only [hwordEq,
        hroot] using hbarrierBound
    exact holdLarge.not_ge hsmall
  · have hmin := hfirst L' u₀ R₀ d N₀ holdMax hd holdPeriod holdLarge hafter
    omega

end BurnsideX.Proof
