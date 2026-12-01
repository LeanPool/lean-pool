/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProductCommutation
public import LeanPool.BurnsideX.Proof.Turns.BoundaryCorrespondence

/-! # The actual product-turn diagram when a long prefix survives -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A surviving sixteen-period prefix of the turned occurrence supplies
an actual turn in the canonical product. Its old starting context and aligned
root are preserved, so the first merging diagram commutes. -/
theorem exists_product_turn_of_retained_long_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C Z a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L x y R T : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L (x ++ y) R)
    (hperiod : x ++ y <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ x.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk (x ++ y) * FreeGroup.mk R))
    (hZ : Z = rankCanonicalForm n (r - 1) (A * C)) (hretained : Z.toWord = L ++ x ++ T) :
    ∃ v S : List (Fin m × Bool), ∃ J : ℕ,
      IsMaximalRankOccurrence n r Z L v S ∧ v <+: (List.replicate J a.toWord).flatten ∧ x <+: v ∧
      IsRankTurn n r Z (rankCanonicalForm n (r - 1) (B * C)) := by
  have hx : x <+: (List.replicate K a.toWord).flatten := (List.prefix_append x y).trans hperiod
  obtain ⟨M, v, S, b, J, hmaxV, hb, hv, _, hstart, hend, _⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      Z L x T hretained a ha K hx hlong
  have hML := hmax.left_eq_of_shared_long_prefix m n hm hn hbound r hr hprev
    A Z L x y R T M v S hretained hmaxV a ha K hperiod hlong hstart hend
  rw [hML] at hmaxV hend
  have hnewWord := ((isMaximalRankOccurrence_iff n r Z L v S).mp hmaxV).2.1
  have htail : x ++ T = v ++ S := by
    apply List.append_cancel_left (as := L)
    simpa only [List.append_assoc] using hretained.symm.trans hnewWord
  have hxv : x <+: v := List.prefix_of_prefix_length_le (List.prefix_append x T) ⟨S, htail.symm⟩
      (by omega)
  have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb x K J hx (hxv.trans
      hv) hlong
  rw [← hroot] at hv
  have hAgroup : A = FreeGroup.mk L * FreeGroup.mk (x ++ y) * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r A L (x ++ y) R).mp hmax).2.1
  have hZgroup : Z = FreeGroup.mk L * FreeGroup.mk v * FreeGroup.mk S := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hnewWord
  have hdiagram := canonicalForm_turn_mul_of_retained_left_context (hprev (r - 1) le_rfl)
    A B C Z (FreeGroup.mk L) (FreeGroup.mk (x ++ y)) (FreeGroup.mk R) (FreeGroup.mk v)
    (FreeGroup.mk S) ((a ^ n)⁻¹) hAgroup hZ hZgroup hB
  refine ⟨v, S, J, hmaxV, hv, hxv, (isRankTurn_iff n r Z _).mpr ?_⟩
  refine ⟨?_, L, v, S, a, J, hmaxV, ha, hv, hdiagram.symm⟩
  rw [hZ]
  exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) (A * C)

end BurnsideX.Proof
