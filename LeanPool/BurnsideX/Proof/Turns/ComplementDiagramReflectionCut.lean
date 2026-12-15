/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramReflection
public import LeanPool.BurnsideX.Proof.Turns.ComplementCutDisplacement

/-! # The signed physical displacement of a reflected complement diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reflect an actual complement, retaining the signed displacement of its
new left cut. It is the old right displacement, expressed through the whole
output and raw complement lengths. Correcting witnesses need not agree. -/
theorem exists_reflected_rank_complement_diagram_with_displacement (m n : ℕ)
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
    (p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ : FreeGroup (Fin m))
    (middle₀ tail₀ : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hOld : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer a.toWord.length) :
    ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
      c ^ n ∈ relators n r ∧ c.toWord.length = a.toWord.length ∧
      FreeGroup.invRev u <+: (List.replicate J c.toWord).flatten ∧
      c = (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u ∧
      ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord =
        FreeGroup.invRev ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
      B⁻¹ = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (FreeGroup.invRev R) * (c ^ n)⁻¹ *
          FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L)) ∧
      ∃ p d₁ d₂ d₃ e root : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n r (FreeGroup.invRev R)
          ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord
          B⁻¹ p d₁ d₂ d₃ e root middle tail
          (FreeGroup.invRev observer.2.2, FreeGroup.invRev observer.2.1,
            FreeGroup.invRev observer.1) c.toWord.length ∧
        (p.toWord.length : ℤ) + d₃.toWord.length - d₂.toWord.length =
          (B.toWord.length : ℤ) - ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length -
            ((p₀.toWord.length : ℤ) + d₀₃.toWord.length - d₀₂.toWord.length) := by
  obtain ⟨c, J, hc, hclen, hperiod, hphase, hrawWord, hBInv,
    _, _, _, _, _, root, _, _, hReflected⟩ := exists_reflected_rank_complement_diagram
      m n hm hn hbound r hr hprev A B a hA ha L u R K hmax hu hlo hhi hB
        p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer hOld
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, hL, hR, hraw, hword,
    hcontainsStart, hcontainsEnd⟩ := exists_full_rank_complement_diagram
      m n hm hn hbound r hr hprev A B a hA ha L u R K hmax hu hlo hhi hB
        p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer hOld
  have hFresh : RankComplementDiagramHypotheses m n r L
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord B p d₁ d₂ d₃ e₁ root₀
      middle (e₃.toWord ++ q.toWord) observer a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hraw
    word := by simpa only [List.append_assoc] using hword
    maximal := hOld.maximal
    relator := hOld.relator
    fractional := hOld.fractional
    period_length := hOld.period_length
    contains_start := hcontainsStart
    contains_end := hcontainsEnd }
  have haInv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  obtain ⟨hVprefix, hVlen⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n u K hu hulen
    ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
  have hsplit : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a⁻¹.toWord.length ≤ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hBcan : B ∈ canonicalWords n (r - 1) := by
    rw [hB]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  have hdisplacement := rank_complement_diagram_left_displacement_eq m n hm hn hbound r hr hprev
    a⁻¹ haInv L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord n hVprefix hVlong B hBcan
      p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ p d₁ d₂ d₃ e₁ root₀
      middle₀ tail₀ middle (e₃.toWord ++ q.toWord) observer observer
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hOld)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
  have hwordLen := congrArg List.length hword
  have hrawLen := congrArg List.length hraw
  have hmaxLen := congrArg List.length
    ((isMaximalRankOccurrence_iff n r B observer.1 observer.2.1 observer.2.2).mp hOld.maximal).2.1
  simp only [List.length_append] at hwordLen hrawLen hmaxLen
  refine ⟨c, J, hc, hclen, hperiod, hphase, hrawWord, hBInv,
    q⁻¹, e₂⁻¹, e₁⁻¹, e₃⁻¹, d₂⁻¹, root, FreeGroup.invRev middle,
    d₃⁻¹.toWord ++ p⁻¹.toWord, ?_, ?_⟩
  · exact {
      triangle := hE.inv hprev
      free_right := hD.free.2.1.inv_upto hprev
      left := by
        simpa only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv] using
          congrArg FreeGroup.invRev hR
      raw := by
        rw [hrawWord, hraw]
        simp only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv, List.append_assoc]
      word := by
        simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
      maximal := hReflected.maximal
      relator := hReflected.relator
      fractional := hReflected.fractional
      period_length := hReflected.period_length
      contains_start := by
        dsimp only
        simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
        omega
      contains_end := by
        dsimp only
        simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
        omega }
  · simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega

end BurnsideX.Proof
