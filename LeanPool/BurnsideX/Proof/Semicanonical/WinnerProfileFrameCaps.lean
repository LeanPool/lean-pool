/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramRealization

/-! # Actual short caps locating a complementary profile on its relator -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Recover the actual removed and prolonged caps of a prescribed maximal
complement. The common middle locates its two endpoints relative to the
literal relator partition; each individual cap is shorter than fifteen
periods. No conclusion is inferred from equality of inverse outputs alone. -/
theorem exists_winner_profile_complement_frame_caps (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (p₀ d₀₁ d₀₂ d₀₃ e₀ root : FreeGroup (Fin m))
    (middle₀ tail₀ : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiag : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p₀ d₀₁ d₀₂ d₀₃ e₀ root middle₀ tail₀ observer a.toWord.length) :
    ∃ removedLeft removedRight capLeft capRight middle : List (Fin m × Bool),
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B p d₁ d₂ d₃ e root middle tail observer a.toWord.length ∧
      removedLeft = d₂.toWord ∧ removedRight = e.toWord ∧
      observer.1 ++ capLeft = p.toWord ++ d₃.toWord ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = removedLeft ++ middle ++ removedRight ∧
      observer.2.1 = capLeft ++ middle ++ capRight ∧
      (a ^ n).toWord = u ++ FreeGroup.invRev (removedLeft ++ middle ++ removedRight) ∧
      16 * a.toWord.length ≤ middle.length ∧
      removedLeft.length < 15 * a.toWord.length ∧
      removedRight.length < 15 * a.toWord.length ∧
      capLeft.length < 15 * a.toWord.length ∧
      capRight.length < 15 * a.toWord.length := by
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨B₁, p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _, hforward, hD, hE,
    hL, hR, hVword, hwordB, hmidLong, huN, _⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev a A ha hA L u R
      hmax K hu hlo hhi
  have hB₁ : B₁ = B := hforward.trans hB.symm
  rw [hB₁] at hwordB
  have hframeA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨M, capLeft, capRight, T, b, J, hmaxV, hb, hperiod, hblen,
    hcapLeft, _, hcapLeftShort, hcapRightShort, _, _⟩ :=
    exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr hprev
      A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u middle hframeA hwordB huN
      rfl hVword (by omega) hmidLong
  have hcapLen := congrArg List.length hcapLeft
  simp only [List.length_append] at hcapLen
  have hFresh : RankComplementDiagramHypotheses m n r L V.toWord
      B p d₁ d₂ d₃ e₁ b middle (e₃.toWord ++ q.toWord)
      (M, capLeft ++ middle ++ capRight, T) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hVword
    word := by simpa only [List.append_assoc] using hwordB
    maximal := hmaxV
    relator := hb
    fractional := ⟨J, hperiod⟩
    period_length := hblen
    contains_start := by dsimp only; omega
    contains_end := by dsimp only; simp only [List.length_append]; omega }
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  obtain ⟨hVprefix, hVlen⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n u K hu hulen V rfl
  have hn46 : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a⁻¹.toWord.length ≤ V.toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hBcan : B ∈ canonicalWords n (r - 1) := by
    rw [hB]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  obtain ⟨hsame, hroot⟩ := rank_complement_witness_data_eq m n hm hn hbound r hr hprev
    a⁻¹ hainv L V.toWord n hVprefix hVlong B hBcan
    p₀ d₀₁ d₀₂ d₀₃ e₀ root p d₁ d₂ d₃ e₁ b middle₀ tail₀ middle (e₃.toWord ++ q.toWord)
    observer (M, capLeft ++ middle ++ capRight, T)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hDiag)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
  have hd₂sub : d₂.toWord <:+: V.toWord := by
    exact ⟨[], middle ++ e₁.toWord, by
      simpa only [List.nil_append, List.append_assoc] using hVword.symm⟩
  have he₁sub : e₁.toWord <:+: V.toWord := by rw [hVword]; exact List.infix_append_right
  have hd₂short := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a⁻¹ d₂ hainv 15 n hD.free.2.1 d₂.toWord
      (List.infix_refl _) (hd₂sub.trans hVprefix.isInfix)
  have he₁short := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a⁻¹ e₁ hainv 15 n hE.free.1 e₁.toWord
      (List.infix_refl _) (he₁sub.trans hVprefix.isInfix)
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  obtain ⟨w, hw, hVw⟩ := exists_complement_suffix a hacyc n u huN V rfl
  have hpartition : (a ^ n).toWord = u ++ FreeGroup.invRev (d₂.toWord ++ middle ++ e₁.toWord) := by
    rw [← hVword, hVw, FreeGroup.invRev_invRev, word_pow_of_cyclicallyReduced a hacyc n]
    exact hw.symm
  have hActual : RankComplementDiagramHypotheses m n r L V.toWord
      B p d₁ d₂ d₃ e₁ root middle (e₃.toWord ++ q.toWord) observer a.toWord.length := by
    rw [hsame, hroot]
    exact hFresh
  refine ⟨d₂.toWord, e₁.toWord, capLeft, capRight, middle,
    p, d₁, d₂, d₃, e₁, e₃.toWord ++ q.toWord, hActual, rfl, rfl,
    ?_, hVword, ?_, hpartition,
    hmidLong, ?_, ?_, hcapLeftShort, hcapRightShort⟩
  · rw [hsame]
    exact hcapLeft.symm
  · simp only [hsame]
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hd₂short
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using he₁short

end BurnsideX.Proof
