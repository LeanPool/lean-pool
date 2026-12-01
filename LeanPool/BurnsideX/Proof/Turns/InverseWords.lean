/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Measured
public import LeanPool.BurnsideX.Proof.Turns.Inversion
public import LeanPool.BurnsideX.Proof.Turns.SuffixDecomposition

/-! # Inverting both endpoint words of an actual designated turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverting the explicit normal-form expression retains the designated
occurrence and selects the period at its old right endpoint. -/
theorem exists_inverted_designated_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L u R : List (Fin m × Bool)) (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ∃ c : FreeGroup (Fin m), ∃ J : ℕ, c ^ n ∈ relators n r ∧ c.toWord.length = a.toWord.length ∧
      FreeGroup.invRev u <+: (List.replicate J c.toWord).flatten ∧
      B⁻¹ = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (FreeGroup.invRev R) * (c ^ n)⁻¹ *
          FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L)) := by
  obtain ⟨b, k, t, hb, hblen, ht, _, hword, hconj⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev a ha u K hu
  have husuffix : u <:+ (List.replicate (k + 1) b.toWord).flatten := by
    obtain ⟨P, hP⟩ := ht
    refine ⟨P, ?_⟩
    rw [hword, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hinvPeriod : FreeGroup.invRev u <+: (List.replicate (k + 1) b⁻¹.toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isSuffix husuffix
  have hbinv : b⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (b ^ n) hb
  have hphase : (FreeGroup.mk u)⁻¹ * a ^ n = b ^ n * (FreeGroup.mk u)⁻¹ := by
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using
      congrArg (· * (FreeGroup.mk u)⁻¹) (hconj n)
  have hmodified : FreeGroup.mk (FreeGroup.invRev R) * (b⁻¹ ^ n)⁻¹ *
      FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L) =
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)⁻¹ := by
    calc
      _ = (FreeGroup.mk R)⁻¹ * (b ^ n * (FreeGroup.mk u)⁻¹) * (FreeGroup.mk L)⁻¹ := by
        simp only [← FreeGroup.inv_mk, inv_pow, inv_inv, mul_assoc]
      _ = (FreeGroup.mk R)⁻¹ * ((FreeGroup.mk u)⁻¹ * a ^ n) * (FreeGroup.mk L)⁻¹ := by rw [← hphase]
      _ = _ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
  have hBInv : B⁻¹ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (FreeGroup.invRev R) * (b⁻¹ ^ n)⁻¹ *
        FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L)) := by
    rw [hmodified, (hprev (r - 1) le_rfl).inv, ← hB]
  exact ⟨b⁻¹, k + 1, hbinv, by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      hblen,
    hinvPeriod, hBInv⟩

/-- Inversion preserves a designated turn and its measure threshold. Its
period and explicit output are supplied by the same inverted witness. -/
theorem IsRankTurnAtLeast.inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {μ : ℚ} {A B : FreeGroup (Fin m)} (h : IsRankTurnAtLeast n r μ A B) :
    IsRankTurnAtLeast n r μ A⁻¹ B⁻¹ := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ := (isRankTurnAtLeast_iff n r μ A B).mp h
  obtain ⟨c, J, hc, hclen, hperiod, houtput⟩ := exists_inverted_designated_turn
    m n hm hn hbound r hr hprev B a ha L u R K hu hB
  refine (isRankTurnAtLeast_iff n r μ A⁻¹ B⁻¹).mpr ⟨canonicalWords_inv (hprev (r - 1) le_rfl) A hA,
    FreeGroup.invRev R, FreeGroup.invRev u, FreeGroup.invRev L, c, J,
    hmax.inv m n hm hn hbound r hprev, hc, hperiod, ?_, houtput⟩
  simpa only [FreeGroup.invRev_length, hclen] using hmeasure

/-- The same inversion law for an unmeasured actual turn, using its own
designated occurrence with the harmless lower threshold zero. -/
theorem IsRankTurn.inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A B : FreeGroup (Fin m)} (h : IsRankTurn n r A B) : IsRankTurn n r A⁻¹ B⁻¹ := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hB⟩ := (isRankTurn_iff n r A B).mp h
  have hmeasured : IsRankTurnAtLeast n r 0 A B := (isRankTurnAtLeast_iff n r 0 A B).mpr
    ⟨hA, L, u, R, a, K, hmax, ha, hu, by
      simpa only [zero_mul] using Nat.cast_nonneg (α := ℚ) u.length, hB⟩
  exact (hmeasured.inv m n hm hn hbound r hr hprev).isRankTurn

end BurnsideX.Proof
