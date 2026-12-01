/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InverseProductNormalization
public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.ART.Turns.ComplementLength
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # The actual inverse turn after the cancelled product's correcting triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long negative remainder after one correcting triangle determines
an actual maximal occurrence whose inverse turn recovers the normalized target.
The period at each retained cut is identified before inserting its relator. -/
theorem exists_inverse_product_turn_of_long_remainder (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (Y p d₁ d₂ d₃ a : FreeGroup (Fin m)) (hY : Y ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (s w R : List (Fin m × Bool)) (hs : s <+: (List.replicate n a.toWord).flatten)
    (hwordY : Y.toWord = p.toWord ++ d₃.toWord ++ w ++ R)
    (hwordW : ((a ^ n)⁻¹ * FreeGroup.mk s).toWord = d₂.toWord ++ w)
    (hlong : (n - 61) * a.toWord.length < w.length) :
    IsRankTurnAtLeast n r ((n : ℚ) - 61) Y
      (rankCanonicalForm n (r - 1) (p * d₁ * FreeGroup.mk s * FreeGroup.mk R)) := by
  let W := (a ^ n)⁻¹ * FreeGroup.mk s
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hsize := hs.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      Nat.cast_id] at hsize
  have hWprefix := (complement_prefix_and_length a hcyc n s n hs hsize W rfl).1
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨c, hc, hclen, hwc, hconjC⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    a⁻¹ hainv d₂.toWord w n (by simpa only [W, hwordW] using hWprefix)
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hwlong : 16 * c.toWord.length ≤ w.length := by
    rw [hclen']
    exact (Nat.mul_le_mul_right a.toWord.length (by omega : 16 ≤ n - 61)).trans hlong.le
  have hseedWord : Y.toWord = (p.toWord ++ d₃.toWord) ++ w ++ R := hwordY
  obtain ⟨L, v, T, b, J, hmax, hb, hv, hblen, hstart, hend, hsub⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      Y (p.toWord ++ d₃.toWord) w R hseedWord c hc n hwc hwlong
  have hmaxWord := ((isMaximalRankOccurrence_iff n r Y L v T).mp hmax).2.1
  obtain ⟨v₁, v₂, hleft, hright, hwhole⟩ := exists_pieces_of_literal_interval_containment
    Y.toWord (p.toWord ++ d₃.toWord) w R L v T hseedWord hmaxWord hstart hend
  have hwCut : v₁ ++ w <+: (List.replicate J b.toWord).flatten :=
    (show v₁ ++ w <+: v from ⟨v₂, hwhole.symm⟩).trans hv
  obtain ⟨d, hd, _, hwd, hconjD⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    b hb v₁ w J hwCut
  have hcd := eq_of_aligned_rank_periods_long n r (by omega) hr c d hc hd w n J hwc hwd hwlong
  have hnegative : (FreeGroup.mk v₁)⁻¹ * b ^ n * FreeGroup.mk v₁ = d₂⁻¹ * a⁻¹ ^ n * d₂ := by
    calc
      _ = d ^ n := hconjD n
      _ = c ^ n := congrArg (fun z : FreeGroup (Fin m) => z ^ n) hcd.symm
      _ = _ := by simpa only [FreeGroup.mk_toWord] using (hconjC n).symm
  have hphase : (FreeGroup.mk v₁)⁻¹ * (b ^ n)⁻¹ * FreeGroup.mk v₁ = d₂⁻¹ * a ^ n * d₂ := by
    simpa only [mul_inv_rev, inv_inv, inv_pow, mul_assoc] using congrArg Inv.inv hnegative
  have hleftG : p * d₃ = FreeGroup.mk L * FreeGroup.mk v₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hrightG : FreeGroup.mk R = FreeGroup.mk v₂ * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk] using congrArg FreeGroup.mk hright
  have hmodified : FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk T =
      p * d₃ * (d₂⁻¹ * a ^ n * d₂) * FreeGroup.mk w * FreeGroup.mk R := by
    calc
      _ = (FreeGroup.mk L * FreeGroup.mk v₁) *
          ((FreeGroup.mk v₁)⁻¹ * (b ^ n)⁻¹ * FreeGroup.mk v₁) * FreeGroup.mk w *
          (FreeGroup.mk v₂ * FreeGroup.mk T) := by
        simp only [hwhole, ← FreeGroup.mul_mk, mul_assoc, mul_inv_cancel_left]
      _ = _ := by rw [← hleftG, hphase, ← hrightG]
  have hWgroup : W = d₂ * FreeGroup.mk w := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, W] using congrArg FreeGroup.mk hwordW
  have hrecover := canonicalForm_inverse_complement_one_triangle n (r - 1) (hprev (r - 1) le_rfl)
    p (FreeGroup.mk R) d₁ d₂ d₃ a (FreeGroup.mk s) W (FreeGroup.mk w) hD rfl hWgroup
  have htarget : rankCanonicalForm n (r - 1) (p * d₁ * FreeGroup.mk s * FreeGroup.mk R) =
      rankCanonicalForm n (r - 1) (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk
          T) := by
    rw [hmodified]
    exact hrecover.symm
  have hblen' : b.toWord.length = a.toWord.length := hblen.trans hclen'
  have hmeasure : ((n : ℚ) - 61) * b.toWord.length ≤ (v.length : ℚ) := by
    have hlen : (n - 61) * a.toWord.length ≤ v.length := hlong.le.trans hsub.length_le
    rw [hblen']
    have hq : (((n - 61 : ℕ) : ℚ) * a.toWord.length) ≤ (v.length : ℚ) := by exact_mod_cast hlen
    simpa only [Nat.cast_sub (show 61 ≤ n by omega), Nat.cast_ofNat] using hq
  exact (isRankTurnAtLeast_iff n r ((n : ℚ) - 61) Y _).mpr
    ⟨hY, L, v, T, b, J, hmax, hb, hv, hmeasure, htarget⟩

end BurnsideX.Proof
