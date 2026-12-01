/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ReverseDiagramCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramReflection
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Right-side backward correspondence by reflecting the forward diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reflect the actual forward diagram to pull a long right-hand output
occurrence back to the source. The right context stays exactly fixed; the
root may rotate, but its length and a sixteen-period common suffix are
preserved. No upper bound on a processed complementary occurrence is used. -/
theorem exists_old_right_occurrence_of_forward_complement_diagram (m n : ℕ)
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
    (p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiag : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p d₁ d₂ d₃ e root middle tail observer a.toWord.length)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z T : List (Fin m × Bool)) (J : ℕ)
    (hmaxZ : IsMaximalRankOccurrence n r B M z T)
    (hz : z <+: (List.replicate J c.toWord).flatten)
    (hzlong : 47 * c.toWord.length ≤ z.length)
    (horder : observer.1.length < M.length) :
    ∃ oldLeft old : List (Fin m × Bool), ∃ d : FreeGroup (Fin m), ∃ I : ℕ,
    ∃ x : List (Fin m × Bool),
      IsMaximalRankOccurrence n r A oldLeft old T ∧ d ^ n ∈ relators n r ∧
      d.toWord.length = c.toWord.length ∧ old <+: (List.replicate I d.toWord).flatten ∧
      x <:+ z ∧ x <:+ old ∧ 16 * c.toWord.length ≤ x.length ∧
      z.length < x.length + 31 * c.toWord.length ∧
      z.length < old.length + 31 * c.toWord.length ∧ T.length < R.length := by
  obtain ⟨aInv, KInv, haInv, haInvLen, huInv, _, _, _,
    pInv, dInv₁, dInv₂, dInv₃, eInv, rootInv, middleInv, tailInv, hInvDiag⟩ :=
    exists_reflected_rank_complement_diagram m n hm hn hbound r hr hprev
      A B a hA ha L u R K hmax hu hlo hhi hB p d₁ d₂ d₃ e root middle tail observer hDiag
  obtain ⟨cInv, JInv, hcInv, hcInvLen, hzInv⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev c hc z J hz
  have hmaxInv := hmax.inv m n hm hn hbound r hprev
  have hmaxZInv := hmaxZ.inv m n hm hn hbound r hprev
  have hhiInv : (FreeGroup.invRev u).length ≤ (n - 46) * aInv.toWord.length := by
    simpa only [FreeGroup.invRev_length, haInvLen] using hhi
  have hzInvLong : 47 * cInv.toWord.length ≤ (FreeGroup.invRev z).length := by
    simpa only [FreeGroup.invRev_length, hcInvLen] using hzlong
  have hends := (show IsMaximalRankOccurrence _ _ _ _ _ _ from hDiag.maximal).end_lt_of_start_lt B
      observer.1 observer.2.1 observer.2.2
    M z T hmaxZ horder
  have hwordO := congrArg List.length
    ((isMaximalRankOccurrence_iff n r B observer.1 observer.2.1 observer.2.2).mp hDiag.maximal).2.1
  have hwordZ := congrArg List.length
    ((isMaximalRankOccurrence_iff n r B M z T).mp hmaxZ).2.1
  simp only [List.length_append] at hwordO hwordZ
  have hrevOrder : (FreeGroup.invRev T).length < (FreeGroup.invRev observer.2.2).length := by
    simp only [FreeGroup.invRev_length]
    omega
  obtain ⟨oldInv, oldRightInv, IInv, xInv, hOldInv, hOldPeriodInv, hxZInv, hxOldInv,
    hxLongInv, _, htraceLossInv, hlengthLossInv, hcontextInv⟩ :=
    exists_old_left_occurrence_of_forward_complement_diagram
      m n hm hn hbound r hr hprev A⁻¹ B⁻¹ aInv haInv
        (FreeGroup.invRev R) (FreeGroup.invRev u) (FreeGroup.invRev L) KInv
        hmaxInv huInv hhiInv pInv dInv₁ dInv₂ dInv₃ eInv rootInv middleInv tailInv
        (FreeGroup.invRev observer.2.2, FreeGroup.invRev observer.2.1, FreeGroup.invRev observer.1)
        hInvDiag cInv hcInv (FreeGroup.invRev T) (FreeGroup.invRev z) (FreeGroup.invRev M)
        JInv hmaxZInv hzInv hzInvLong hrevOrder
  obtain ⟨d, I, hd, hdLen, hOldPeriod⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev cInv hcInv oldInv IInv hOldPeriodInv
  have hOld := hOldInv.inv m n hm hn hbound r hprev
  refine ⟨FreeGroup.invRev oldRightInv, FreeGroup.invRev oldInv, d, I, FreeGroup.invRev xInv,
    ?_, hd, hdLen.trans hcInvLen, hOldPeriod, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inv_inv, FreeGroup.invRev_invRev] using hOld
  · simpa only [FreeGroup.invRev_invRev] using invRev_isPrefix hxZInv
  · exact invRev_isPrefix hxOldInv
  · simpa only [FreeGroup.invRev_length, hcInvLen] using hxLongInv
  · simpa only [FreeGroup.invRev_length, hcInvLen] using htraceLossInv
  · simpa only [FreeGroup.invRev_length, hcInvLen] using hlengthLossInv
  · simpa only [FreeGroup.invRev_length] using hcontextInv

end BurnsideX.Proof
