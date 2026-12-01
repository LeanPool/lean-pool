/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # Maximal prolongation preserves the conjugated relator at the ACTUAL cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Extend the positioned trace and retain its conjugated n-th power,
rather than merely the length of its period. The intervening left piece
determines the rotation of the maximal occurrence's aligned root. -/
theorem exists_maximal_rank_trace_with_same_conjugated_power_and_cuts (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (P z T : List (Fin m × Bool))
    (hword : A.toWord = P ++ z ++ T) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hz : z <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ z.length) :
    ∃ L u R : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L u R ∧ b ^ n ∈ relators n r ∧
      u <+: (List.replicate J b.toWord).flatten ∧
      b.toWord.length = a.toWord.length ∧
      (15 : ℚ) * b.toWord.length ≤ u.length ∧
      ∃ before after : List (Fin m × Bool), P = L ++ before ∧ T = after ++ R ∧
        u = before ++ z ++ after ∧
        (∀ N, (FreeGroup.mk before)⁻¹ * b ^ N * FreeGroup.mk before = a ^ N) ∧
        (∀ N, FreeGroup.mk L * b ^ N * (FreeGroup.mk L)⁻¹ =
          FreeGroup.mk P * a ^ N * (FreeGroup.mk P)⁻¹) := by
  obtain ⟨L, u, R, b, J, hmax, hb, hu, hblen, hstart, hend, hzu⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length
      m n hm hn hbound r hr hprev A P z T hword a ha K hz hlo
  have hwhole := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨v₁, v₂, hleft, hright, hsplit⟩ := exists_pieces_of_literal_interval_containment
    A.toWord P z T L u R hword hwhole hstart hend
  have hvz : v₁ ++ z <+: (List.replicate J b.toWord).flatten := by
    apply (show v₁ ++ z <+: u from ⟨v₂, hsplit.symm⟩).trans hu
  obtain ⟨d, hd, _, hzd, hconj⟩ := exists_rank_period_at_cut
    m n hm hn hbound r hr hprev b hb v₁ z J hvz
  have had : a = d := eq_of_aligned_rank_periods_long n r (by omega) hr
    a d ha hd z K J hz hzd hlo
  have hcut (N : ℕ) : (FreeGroup.mk v₁)⁻¹ * b ^ N * FreeGroup.mk v₁ = a ^ N := by
    simpa only [had] using hconj N
  have hphase (N : ℕ) : FreeGroup.mk P * a ^ N * (FreeGroup.mk P)⁻¹ =
      FreeGroup.mk L * b ^ N * (FreeGroup.mk L)⁻¹ := by
    rw [hleft, ← FreeGroup.mul_mk, ← hcut N]
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have hlen : 15 * b.toWord.length ≤ u.length := by
    rw [hblen]
    exact (by omega : 15 * a.toWord.length ≤ z.length).trans hzu.length_le
  refine ⟨L, u, R, b, J, hmax, hb, hu, hblen, ?_, v₁, v₂,
    hleft, hright, hsplit, hcut, fun N => (hphase N).symm⟩
  exact_mod_cast hlen

/-- Preserve the original export as the projection at the specified n-th
power of the same retained maximal trace. -/
theorem exists_maximal_rank_trace_with_same_conjugated_power (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (P z T : List (Fin m × Bool))
    (hword : A.toWord = P ++ z ++ T) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hz : z <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ z.length) :
    ∃ L u R : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L u R ∧ b ^ n ∈ relators n r ∧
      u <+: (List.replicate J b.toWord).flatten ∧
      (15 : ℚ) * b.toWord.length ≤ u.length ∧
      FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹ =
        FreeGroup.mk P * a ^ n * (FreeGroup.mk P)⁻¹ := by
  obtain ⟨L, u, R, b, J, hmax, hb, hu, _hlen, hlong, before, after,
    _hleft, _hright, _hbody, _hcut, hphase⟩ :=
    exists_maximal_rank_trace_with_same_conjugated_power_and_cuts
      m n hm hn hbound r hr hprev A a P z T hword ha K hz hlo
  exact ⟨L, u, R, b, J, hmax, hb, hu, hlong, hphase n⟩

/-- A positioned long trace realizes an actual turn whenever its conjugated
relator has the supplied old class. The actual maximal extension and all
its cuts are retained; no equality of chosen containing occurrences is
assumed. This is the class-cancellation deduction from the previous theorem. -/
theorem exists_rank_turn_of_long_trace_and_conjugated_power_class (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a relator : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (P z T : List (Fin m × Bool)) (hword : A.toWord = P ++ z ++ T)
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hz : z <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ z.length)
    (hClass : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk P * a ^ n * (FreeGroup.mk P)⁻¹) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i)) relator)
    (hB : B = rankCanonicalForm n (r - 1) (relator⁻¹ * A)) :
    ∃ L u R : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L u R ∧ b ^ n ∈ relators n r ∧
      u <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      z.length ≤ u.length ∧
      B = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
      IsRankTurn n r A B ∧
      ∃ before after : List (Fin m × Bool), P = L ++ before ∧ T = after ++ R ∧
        u = before ++ z ++ after ∧
        (∀ N, (FreeGroup.mk before)⁻¹ * b ^ N * FreeGroup.mk before = a ^ N) ∧
        (∀ N, FreeGroup.mk L * b ^ N * (FreeGroup.mk L)⁻¹ =
          FreeGroup.mk P * a ^ N * (FreeGroup.mk P)⁻¹) := by
  let old := hprev (r - 1) le_rfl
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  obtain ⟨L, u, R, b, J, hmax, hb, hu, hlen, _hlong,
    before, after, hleft, hright, hbody, hcut, hphase⟩ :=
    exists_maximal_rank_trace_with_same_conjugated_power_and_cuts
      m n hm hn hbound r hr hprev A a P z T hword ha K hz hlo
  have hMaxWord := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hAgroup : A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk, ← hMaxWord, FreeGroup.mk_toWord]
  have hInput : FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R =
      (FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹)⁻¹ * A := by
    rw [hAgroup]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have hPhaseClass : f (FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹) = f relator := by
    rw [hphase n]
    exact hClass
  have hInputsClass : f (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) =
      f (relator⁻¹ * A) := by
    rw [hInput]
    simp only [map_mul, map_inv, hPhaseClass]
  have hOutput : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) :=
    hB.trans ((old.classify _ _).mpr hInputsClass).symm
  refine ⟨L, u, R, b, J, hmax, hb, hu, hlen, ?_, hOutput, ?_,
    before, after, hleft, hright, hbody, hcut, hphase⟩
  · have h := congrArg List.length hbody
    simp only [List.length_append] at h
    omega
  · exact (isRankTurn_iff n r A B).mpr ⟨hA, L, u, R, b, J, hmax, hb, hu, hOutput⟩

end BurnsideX.Proof
