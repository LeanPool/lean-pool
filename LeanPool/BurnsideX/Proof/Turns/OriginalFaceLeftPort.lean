/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OriginalFaceRightPort
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionSides

/-! # Comparing left boundary cuts before and after a turn -/

@[expose] public section
namespace BurnsideX.Proof
open ART
section
variable {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)

include hm hn hbound hprev in
private theorem bare_body_lengths_eq_of_end_in_common_prefix
    (A B : FreeGroup (Fin m)) (P T₁ T₂ L u R L' v S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂)
    (hmaxA : IsMaximalRankOccurrence n r A L u R)
    (hmaxB : IsMaximalRankOccurrence n r B L' v S)
    (hstart : L' = L) (hinside : L.length + u.length < P.length) : u.length = v.length := by
  obtain ⟨tail, _, _, _, htransfer⟩ := exists_maximalRankOccurrence_in_common_prefix
    m n hm hn hbound r hprev A B P T₁ T₂ L u R hwordA hwordB hmaxA hinside
  have heq := maximalRankOccurrence_start_injOn n r B
    (x₁ := (L, u, tail ++ T₂)) (x₂ := (L', v, S)) htransfer hmaxB
    (congrArg List.length hstart.symm)
  exact congrArg (fun o => o.2.1.length) heq


include hm hn hbound hr hprev in
/-- Reflect the bare right-face port through the actual inverse alphabet. -/
theorem bare_left_growth_has_positioned_port
    (A B a b c : FreeGroup (Fin m))
    (L u R P z S M v T : List (Fin m × Bool))
    (K J H : ℕ)
    (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hzMax : IsMaximalRankOccurrence n r A P z S)
    (hvMax : IsMaximalRankOccurrence n r B M v T)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten)
    (hv : v <+: (List.replicate H c.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (hObs : 47 * b.toWord.length ≤ z.length)
    (hord : L.length < P.length) (hsuffix : T = S)
    (hperiod : b.toWord.length = c.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hGrow : z.length + 30 * c.toWord.length < v.length) :
    ∃ o : List (Fin m × Bool), o <+: v ∧ o.HasPeriod a.toWord.length ∧
      15 * c.toWord.length < o.length ∧
      a.toWord.length < 15 * c.toWord.length ∧ o.length < c.toWord.length + a.toWord.length ∧
      v.length < z.length + (15 * c.toWord.length + o.length) := by
  let a' := (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let b' := (FreeGroup.mk z)⁻¹ * b⁻¹ * FreeGroup.mk z
  let c' := (FreeGroup.mk v)⁻¹ * c⁻¹ * FreeGroup.mk v
  have haInv := inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev a ha u K hu
  have hbInv := inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev b hb z J hz
  have hcInv := inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev c hc v H hv
  obtain ⟨ka, hka⟩ := haInv.2.2.1
  obtain ⟨kb, hkb⟩ := hbInv.2.2.1
  obtain ⟨kc, hkc⟩ := hcInv.2.2.1
  have hrInv := BurnsideX.Proof.IsMaximalRankOccurrence.inv m n hm hn hbound r hprev hzMax
  have htInv := BurnsideX.Proof.IsMaximalRankOccurrence.inv m n hm hn hbound r hprev huMax
  have hpostInv := BurnsideX.Proof.IsMaximalRankOccurrence.inv m n hm hn hbound r hprev hvMax
  have hEnd := IsMaximalRankOccurrence.end_lt_of_start_lt A L u R P z S huMax hzMax hord
  have hWord : A.toWord.length = L.length + u.length + R.length := by
    rw [((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1, List.length_append,
      List.length_append]
  have hWord₂ : A.toWord.length = P.length + z.length + S.length := by
    rw [((isMaximalRankOccurrence_iff n r A P z S).mp hzMax).2.1, List.length_append,
      List.length_append]
  have hOrder : S.length < R.length := by
    apply Nat.lt_of_not_ge
    intro h
    have hbad := Nat.add_lt_add_of_lt_of_le hEnd h
    rw [← hWord, ← hWord₂] at hbad
    exact (Nat.lt_irrefl _) hbad
  have hOrder' : (FreeGroup.invRev S).length < (FreeGroup.invRev R).length := by
    simpa only [FreeGroup.invRev_length] using hOrder
  have hpa : a'.toWord.length = a.toWord.length := haInv.2.1
  have hpb : b'.toWord.length = b.toWord.length := hbInv.2.1
  have hpc : c'.toWord.length = c.toWord.length := hcInv.2.1
  have h := bare_right_growth_has_positioned_port hm hn hbound hr hprev
    A⁻¹ B⁻¹ a' b' c' (FreeGroup.invRev R) (FreeGroup.invRev u) (FreeGroup.invRev L)
    (FreeGroup.invRev S) (FreeGroup.invRev z) (FreeGroup.invRev P)
    (FreeGroup.invRev T) (FreeGroup.invRev v) (FreeGroup.invRev M)
    ka kb kc (canonicalWords_inv (hprev (r-1) le_rfl) _ hA)
    haInv.1 hbInv.1 hcInv.1 htInv hrInv hpostInv hka hkb hkc
    (by simpa only [hpa, FreeGroup.invRev_length] using hlo)
    (by simpa only [hpa, FreeGroup.invRev_length] using hhi)
    (by simpa only [hpb, FreeGroup.invRev_length] using hObs)
    hOrder' (congrArg FreeGroup.invRev hsuffix) (hpb.trans (hperiod.trans hpc.symm))
    (rank_turn_output_inv m n hm hn hbound r hr hprev B a L u R ha K hu hB)
    (by simpa only [hpc, FreeGroup.invRev_length] using hGrow)
  obtain ⟨o,ho,hPer,hLong,hShort,hFine,hBudget⟩ := h
  exact ⟨FreeGroup.invRev o,
    by simpa only [FreeGroup.invRev_invRev] using invRev_isSuffix ho,
    by simpa only [hpa] using hasPeriod_invRev _ _ hPer,
    by simpa only [hpc, FreeGroup.invRev_length] using hLong,
    by simpa only [hpa,hpc] using hShort,
    by simpa only [hpa,hpc,FreeGroup.invRev_length] using hFine,
    by simpa only [hpc,FreeGroup.invRev_length] using hBudget⟩

end
end BurnsideX.Proof
