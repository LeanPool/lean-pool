/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProductCancellation
public import LeanPool.BurnsideX.Proof.Turns.CancelledPreparation
public import LeanPool.BurnsideX.Proof.Turns.SingleTriangleInverseTurn

/-! # The actual product-turn diagram when the old occurrence is cancelled -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The cancellation branch of the first merging diagram. A short
retained prefix forces a new long negative occurrence in the turned product;
its actual inverse turn recovers the original product normal form. -/
theorem isRankTurnAtLeast_product_of_short_retained_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C p q X d₁ d₂ d₃ a : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (hC : C ∈ canonicalWords n (r - 1))
    (hreal : TriangleRealizes n (r - 1) A C p q X d₁ d₂ d₃)
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlong : 61 * a.toWord.length ≤ u.length)
    (hshort : (u.take (p.toWord.length - L.length)).length < 31 * a.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    IsRankTurnAtLeast n r ((n : ℚ) - 61)
      (rankCanonicalForm n (r - 1) (B * C)) (rankCanonicalForm n (r - 1) (A * C)) := by
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨s, c, T, husc, hwordC, hsShort, _⟩ := exists_cancelled_rank_suffix_of_short_product_prefix
    m n hm hn hbound r hr hprev A C p q X d₁ d₂ d₃ a hreal ha L u R K hwordA hu hlong hshort
  obtain ⟨p', e₁, e₂, e₃, w, htri, hL, hwordY, hwordW,
      hwLong⟩ := exists_cancelled_product_preparation
    m n hm hn hbound r hr hprev A B C a hA hC ha L u R s c T hmax K hu husc hwordC hlong hsShort hB
  have hsPeriod : s <+: (List.replicate K a.toWord).flatten :=
    (show s <+: u from ⟨c, husc.symm⟩).trans hu
  have hsN : s <+: (List.replicate n a.toWord).flatten :=
    prefix_replicate_of_prefix_length_le a.toWord s K n hsPeriod
      (hsShort.le.trans (Nat.mul_le_mul_right a.toWord.length (by omega : 46 ≤ n)))
  have hturn := exists_inverse_product_turn_of_long_remainder m n hm hn hbound r hr hprev
    (rankCanonicalForm n (r - 1) (B * C)) p' e₁ e₂ e₃ a
    (rankCanonicalForm_mem (hprev (r - 1) le_rfl) (B * C)) ha htri s w T hsN hwordY hwordW hwLong
  have hAg : A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hwordA
  have hCg : C = (FreeGroup.mk R)⁻¹ * (FreeGroup.mk c)⁻¹ * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord] using congrArg
        FreeGroup.mk hwordC
  have husg : FreeGroup.mk u = FreeGroup.mk s * FreeGroup.mk c := by
    simpa only [← FreeGroup.mul_mk] using congrArg FreeGroup.mk husc
  have hAnorm : A = rankCanonicalForm n (r - 1) (FreeGroup.mk L * 1 * FreeGroup.mk u *
      FreeGroup.mk R) := by
    rw [mul_one, ← hAg, (hprev (r - 1) le_rfl).fixed A hA]
  have hnormal := canonicalForm_mul_of_cancelled_suffix (hprev (r - 1) le_rfl)
    A C (FreeGroup.mk L) 1 (FreeGroup.mk u) (FreeGroup.mk R) (FreeGroup.mk c) (FreeGroup.mk T)
    (FreeGroup.mk s) hAnorm hCg husg
  have hLg : FreeGroup.mk L = p' * e₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hL
  have htarget : rankCanonicalForm n (r - 1) (p' * e₁ * FreeGroup.mk s * FreeGroup.mk T) =
      rankCanonicalForm n (r - 1) (A * C) := by
    simpa only [mul_one, hLg] using hnormal.symm
  rw [htarget] at hturn
  exact hturn

end BurnsideX.Proof
