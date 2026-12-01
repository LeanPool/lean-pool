/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.InversePeriodPhase

/-! # Literal side and face inversion for certification -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverting an actual turn uses the period aligned at the old occurrence's
right endpoint. Its displayed formula is therefore an actual turn formula. -/
theorem rank_turn_output_inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B a : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    let b := (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    B⁻¹ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (FreeGroup.invRev R) * (b ^ n)⁻¹ *
        FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L)) := by
  obtain ⟨_, _, _, hpower⟩ := inverse_rank_fractional_period_properties
    m n hm hn hbound r hr hprev a ha u K hu
  dsimp only
  rw [hpower n]
  have hmodified : FreeGroup.mk (FreeGroup.invRev R) *
      ((FreeGroup.mk u)⁻¹ * (a ^ n)⁻¹ * FreeGroup.mk u)⁻¹ *
        FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L) =
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)⁻¹ := by
    simp only [← FreeGroup.inv_mk, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [hmodified, (hprev (r - 1) le_rfl).inv, ← hB]

/-- Inverting a transported mark swaps the caps and reverses the ordered
labels. Every face field is proved for the explicit endpoint-aligned roots. -/
theorem rank_turn_occurrence_transport_inv
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    (E : Fin N → Fin N → Prop) (i j : Fin N) (d : ℕ) (B : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a b : FreeGroup (Fin m)) (core P Q P' Q' : List (Fin m × Bool))
    (h : RankTurnOccurrenceTransportHypotheses m n r E i j d B x a core P Q y b P' Q') :
    RankTurnOccurrenceTransportHypotheses m n r (fun s t => E s.rev t.rev) i.rev j.rev d B⁻¹
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
      ((FreeGroup.mk x.2.1)⁻¹ * a⁻¹ * FreeGroup.mk x.2.1)
      (FreeGroup.invRev core) (FreeGroup.invRev Q) (FreeGroup.invRev P)
      (FreeGroup.invRev y.2.2, FreeGroup.invRev y.2.1, FreeGroup.invRev y.1)
      ((FreeGroup.mk y.2.1)⁻¹ * b⁻¹ * FreeGroup.mk y.2.1)
      (FreeGroup.invRev Q') (FreeGroup.invRev P') := by
  obtain ⟨K, hfrac⟩ := h.fractional
  obtain ⟨hrel, hlen, hperiod, _⟩ := inverse_rank_fractional_period_properties
    m n hm hn hbound r hr hprev b h.relator y.2.1 K hfrac
  refine {
    maximal := (show IsMaximalRankOccurrence _ _ _ _ _ _ from h.maximal).inv m n hm hn hbound r
        hprev
    relator := hrel
    fractional := hperiod
    period_length := hlen.trans h.period_length
    core_decomposition := ?_
    before_context := ?_
    after_context := ?_
    noninteracting := ?_
    length_lower_change := ?_
    length_upper_change := ?_ }
  · simpa only [FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev h.core_decomposition
  · intro hji
    obtain ⟨hR, hQ⟩ := h.after_context (Fin.rev_lt_rev.mp hji)
    exact ⟨congrArg FreeGroup.invRev hR, congrArg FreeGroup.invRev hQ⟩
  · intro hij
    obtain ⟨hL, hP⟩ := h.before_context (Fin.rev_lt_rev.mp hij)
    exact ⟨congrArg FreeGroup.invRev hL, congrArg FreeGroup.invRev hP⟩
  · intro hnot
    have hnot' : ¬ E i j := by simpa only [Fin.rev_rev] using hnot
    obtain ⟨hbody, hroot, hP, hQ⟩ := h.noninteracting hnot'
    exact ⟨congrArg FreeGroup.invRev hbody, by rw [hbody, hroot],
      congrArg FreeGroup.invRev hQ, congrArg FreeGroup.invRev hP⟩
  · simpa only [FreeGroup.invRev_length] using h.length_lower_change
  · simpa only [FreeGroup.invRev_length] using h.length_upper_change

end BurnsideX.Proof
