/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CanonicalPrefixTurn
public import LeanPool.BurnsideX.Proof.Turns.InverseWords

/-! # Turning the corresponding occurrence in a canonicalized suffix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long suffix occurrence can be turned before the canonical prefix is
reattached. Both inversions retain their designated occurrence and choose
its actual endpoint phase, rather than identifying roots from lengths. -/
theorem exists_turn_in_canonical_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B P Q a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hP : P.toWord <:+ A.toWord) (hsplit : A = Q * P)
    (ha : a ^ n ∈ relators n r) (L y x R T : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L (y ++ x) R)
    (hperiod : y ++ x <+: (List.replicate K a.toWord).flatten)
    (hword : P.toWord = T ++ x ++ R)
    (hlong : 31 * a.toWord.length ≤ x.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk (y ++ x) * FreeGroup.mk R)) :
    ∃ W : FreeGroup (Fin m), ∃ S v : List (Fin m × Bool),
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r (rankCanonicalForm n (r - 1) P) S v R ∧
      b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
      v <+: (List.replicate J b.toWord).flatten ∧
      x.length < v.length + 15 * a.toWord.length ∧
      W = rankCanonicalForm n (r - 1)
        (FreeGroup.mk S * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk R) ∧
      IsRankTurn n r (rankCanonicalForm n (r - 1) P) W ∧
      A = rankCanonicalForm n (r - 1)
        (rankCanonicalForm n (r - 1) Q * rankCanonicalForm n (r - 1) P) ∧
      B = rankCanonicalForm n (r - 1) (rankCanonicalForm n (r - 1) Q * W) := by
  obtain ⟨c, I, hc, hclen, hinvPeriod, hBInv⟩ := exists_inverted_designated_turn
    m n hm hn hbound r hr hprev B a ha L (y ++ x) R K hperiod hB
  have hPInv : P⁻¹.toWord <+: A⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hP
  have hsplitInv : A⁻¹ = P⁻¹ * Q⁻¹ := by rw [hsplit, mul_inv_rev]
  have hwordInv : P⁻¹.toWord = FreeGroup.invRev R ++ FreeGroup.invRev x ++ FreeGroup.invRev T := by
    simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
  obtain ⟨W, v, S, J, hmaxV, hv, hloss, hW, hturn, hproduct, hdiagram⟩ :=
    exists_turn_in_canonical_prefix m n hm hn hbound r hr hprev A⁻¹ B⁻¹ P⁻¹ Q⁻¹ c
      (canonicalWords_inv (hprev (r - 1) le_rfl) A hA) hPInv hsplitInv hc
      (FreeGroup.invRev R) (FreeGroup.invRev x) (FreeGroup.invRev y)
      (FreeGroup.invRev L) (FreeGroup.invRev T) I
      (by simpa only [FreeGroup.invRev_append] using hmax.inv m n hm hn hbound r hprev)
      (by simpa only [FreeGroup.invRev_append] using hinvPeriod) hwordInv
      (by simpa only [FreeGroup.invRev_length, hclen] using hlong)
      (by simpa only [FreeGroup.invRev_append] using hBInv)
  obtain ⟨b, N, hb, hblen, hbackPeriod, hbackOutput⟩ := exists_inverted_designated_turn
    m n hm hn hbound r hr hprev W c hc (FreeGroup.invRev R) v S J hv hW
  refine ⟨W⁻¹, FreeGroup.invRev S, FreeGroup.invRev v, b, N, ?_, hb,
    hblen.trans hclen, hbackPeriod, ?_, ?_, ?_, ?_, ?_⟩
  · have hback := hmaxV.inv m n hm hn hbound r hprev
    simpa only [(hprev (r - 1) le_rfl).inv, inv_inv, FreeGroup.invRev_invRev] using hback
  · simpa only [FreeGroup.invRev_length, hclen] using hloss
  · simpa only [FreeGroup.invRev_invRev] using hbackOutput
  · have hback := hturn.inv m n hm hn hbound r hr hprev
    simpa only [(hprev (r - 1) le_rfl).inv, inv_inv] using hback
  · simpa only [← (hprev (r - 1) le_rfl).inv, mul_inv_rev, inv_inv] using
      congrArg Inv.inv hproduct
  · simpa only [← (hprev (r - 1) le_rfl).inv, mul_inv_rev, inv_inv] using
      congrArg Inv.inv hdiagram

end BurnsideX.Proof
