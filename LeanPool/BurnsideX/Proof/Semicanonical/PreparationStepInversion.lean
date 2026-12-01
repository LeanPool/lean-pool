/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationMiddleInversion
public import LeanPool.BurnsideX.Proof.Turns.InverseFractionalComplement
public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords
public import LeanPool.BurnsideX.Proof.Rank.TriangleSymmetry

/-! # Reflect one actual selected product-preparation step -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reverse every actual cut of the same step. The period is aligned at
the old right endpoint, and its raw complement is exactly the old inverse.
All three geometric alternatives retain that same designated target. -/
theorem RankProductPreparationStepHypotheses.inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {threshold : ℚ} {H C P Q R P' Q' R' : FreeGroup (Fin m)}
    (h : RankProductPreparationStepHypotheses m n s threshold H C P Q R P' Q' R') :
    RankProductPreparationStepHypotheses m n s threshold
      H⁻¹ C⁻¹ R⁻¹ Q⁻¹ P⁻¹ R'⁻¹ Q'⁻¹ P'⁻¹ := by
  refine {
    canonical := canonicalWords_inv (hprev (s - 1) le_rfl) H h.canonical
    source := ?_
    output := ?_
    retained_prefix := ?_
    suffix := ?_
    prefix_strict := ?_
    suffix_strict := ?_
    rank_two_middle := ?_
    witness := ?_ }
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc]
      using congrArg FreeGroup.invRev h.source
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc]
      using congrArg FreeGroup.invRev h.output
  · simpa only [FreeGroup.toWord_inv] using invRev_isSuffix h.suffix
  · simpa only [FreeGroup.toWord_inv] using invRev_isPrefix h.retained_prefix
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using h.suffix_strict
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using h.prefix_strict
  · intro hsTwo
    subst s
    obtain ⟨D, z, E, hshape⟩ := h.rank_two_middle rfl
    exact ⟨FreeGroup.invRev E, FreeGroup.invRev z, FreeGroup.invRev D,
      hshape.inv m n hm hn hbound hprev⟩
  · obtain ⟨L₀, u, R₀, x, y, a, K, hmax, ha, hu, hmeasure,
      hC, hP, hR, hsplit, hx, hy, hgeometry⟩ := h.witness
    obtain ⟨c, J, hc, hclen, hperiod, hcomp⟩ :=
      exists_inverse_fractional_complement_period m n hm hn hbound s (by omega)
        hprev a ha u K hu
    have hcompWord : ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord =
        FreeGroup.invRev ((a ^ n)⁻¹ * FreeGroup.mk u).toWord := by
      rw [← hcomp, FreeGroup.toWord_inv]
    have hcompLength : ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord.length =
        ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length := by
      rw [hcompWord, FreeGroup.invRev_length]
    have hexpression : FreeGroup.mk (FreeGroup.invRev R₀) * (c ^ n)⁻¹ *
        FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L₀) =
        (FreeGroup.mk L₀ * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R₀)⁻¹ := by
      calc
        _ = FreeGroup.mk (FreeGroup.invRev R₀) *
            ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)) *
              FreeGroup.mk (FreeGroup.invRev L₀) := by simp only [mul_assoc]
        _ = (FreeGroup.mk R₀)⁻¹ * ((a ^ n)⁻¹ * FreeGroup.mk u)⁻¹ *
            (FreeGroup.mk L₀)⁻¹ := by rw [← hcomp]; simp only [← FreeGroup.inv_mk]
        _ = _ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
    have hCinv : C⁻¹ = rankCanonicalForm n (s - 1)
        (FreeGroup.mk (FreeGroup.invRev R₀) * (c ^ n)⁻¹ *
          FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L₀)) := by
      rw [hexpression, (hprev (s - 1) le_rfl).inv, ← hC]
    refine ⟨FreeGroup.invRev R₀, FreeGroup.invRev u, FreeGroup.invRev L₀,
      FreeGroup.invRev y, FreeGroup.invRev x, c, J,
      hmax.inv m n hm hn hbound s hprev, hc, hperiod, ?_, hCinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [FreeGroup.invRev_length, hclen] using hmeasure
    · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
        congrArg FreeGroup.invRev hR
    · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
        congrArg FreeGroup.invRev hP
    · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc] using
        congrArg FreeGroup.invRev hsplit
    · intro hempty
      apply hy
      have hlen := congrArg List.length hempty
      exact List.length_eq_zero_iff.mp (by
        simpa only [FreeGroup.invRev_length, List.length_nil] using hlen)
    · intro hempty
      apply hx
      have hlen := congrArg List.length hempty
      exact List.length_eq_zero_iff.mp (by
        simpa only [FreeGroup.invRev_length, List.length_nil] using hlen)
    · rcases hgeometry with hdelete | hshort | htwo
      · obtain ⟨hdelete, hP', hR', hQ'⟩ := hdelete
        have hlen := congrArg List.length hdelete
        simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
        have hproperties := root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc
        obtain ⟨J', _hremPeriod, hnewDelete, _hremPrefix⟩ :=
          positive_complement_word_prefix_and_deletion c hproperties.2
            (fun he => hproperties.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp he))
            n J (FreeGroup.invRev u) hperiod (by
              rw [FreeGroup.invRev_length, hclen]
              omega) ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)) rfl
        refine Or.inl ⟨hnewDelete, ?_, ?_, ?_⟩
        · simp only [FreeGroup.toWord_inv, hR']
        · simp only [FreeGroup.toWord_inv, hP']
        · rw [FreeGroup.toWord_inv, hQ']
          exact hcompWord.symm
      · obtain ⟨hshort, D, E, hQ', hDfree, hEfree, hSelected⟩ := hshort
        refine Or.inr (Or.inl ⟨?_, E⁻¹, D⁻¹, ?_,
          hEfree.inv_upto hprev, hDfree.inv_upto hprev, ?_⟩)
        · rw [hcompLength, hclen]
          exact hshort
        · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
            congrArg FreeGroup.invRev hQ'
        · rcases hSelected with hFree | ⟨d, hdFree, hLeft⟩ | ⟨e, heFree, hRight⟩
          · exact Or.inl (rank_marker_free_word_inv (by omega) (by omega) hprev Q' hFree)
          · refine Or.inr (Or.inr ⟨d⁻¹, hdFree.inv_upto hprev, ?_⟩)
            simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
              congrArg FreeGroup.invRev hLeft
          · refine Or.inr (Or.inl ⟨e⁻¹, heFree.inv_upto hprev, ?_⟩)
            simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
              congrArg FreeGroup.invRev hRight
      · obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hd, he, hne,
          hL₀, hR₀, hraw, hQ'⟩ := htwo
        refine Or.inr (Or.inr ⟨e₂⁻¹, e₁⁻¹, e₃⁻¹, d₂⁻¹, d₁⁻¹, d₃⁻¹,
          FreeGroup.invRev middle, he.reverse hprev, hd.reverse hprev, ?_, ?_, ?_, ?_, ?_⟩)
        · intro hempty
          apply hne
          have hlen := congrArg List.length hempty
          exact List.length_eq_zero_iff.mp (by
            simpa only [FreeGroup.invRev_length, List.length_nil] using hlen)
        · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
            congrArg FreeGroup.invRev hR₀
        · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
            congrArg FreeGroup.invRev hL₀
        · rw [hcompWord]
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc] using
            congrArg FreeGroup.invRev hraw
        · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc] using
            congrArg FreeGroup.invRev hQ'

end BurnsideX.Proof
