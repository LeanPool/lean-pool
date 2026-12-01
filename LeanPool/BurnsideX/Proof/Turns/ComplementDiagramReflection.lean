/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramRealization
public import LeanPool.BurnsideX.Proof.Turns.SuffixDecomposition
public import LeanPool.BurnsideX.Proof.Rank.TriangleInversion

/-! # Reflecting an actual designated complement with its endpoint-aligned target -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverting an actual complement reflects both correcting triangles and
the marked maximal interval. The inverted target root is selected at the
old endpoint and its phase is proved explicitly. No inverse-output uniqueness
or upper bound on the complementary observer is used. -/
theorem exists_reflected_rank_complement_diagram (m n : ℕ)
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
            FreeGroup.invRev observer.1) c.toWord.length := by
  obtain ⟨bEnd, k, t, hbEnd, hbEndLen, ht, _, huword, hconj⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev a ha u K hu
  let c := bEnd⁻¹
  have hc : c ^ n ∈ relators n r := by
    simpa only [c, inv_pow] using relators_inv_of_core n r (by omega) hr hprev (bEnd ^ n) hbEnd
  have hclen : c.toWord.length = a.toWord.length := by
    simpa only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hbEndLen
  have husuffix : u <:+ (List.replicate (k + 1) bEnd.toWord).flatten := by
    obtain ⟨P, hP⟩ := ht
    refine ⟨P, ?_⟩
    rw [huword, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hinvPeriod : FreeGroup.invRev u <+: (List.replicate (k + 1) c.toWord).flatten := by
    simpa only [c, invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isSuffix husuffix
  have hcphase : c = (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u := by
    simpa only [c, pow_one, mul_inv_rev, inv_inv, mul_assoc] using (congrArg Inv.inv (hconj 1)).symm
  have hcn : c ^ n = (FreeGroup.mk u)⁻¹ * (a ^ n)⁻¹ * FreeGroup.mk u := by
    simpa only [c, inv_pow, mul_inv_rev, inv_inv, mul_assoc] using (congrArg Inv.inv (hconj n)).symm
  have hrawGroup : (c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u) =
      ((a ^ n)⁻¹ * FreeGroup.mk u)⁻¹ := by
    rw [hcn]
    simp only [← FreeGroup.inv_mk, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  have hrawWord : ((c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u)).toWord =
      FreeGroup.invRev ((a ^ n)⁻¹ * FreeGroup.mk u).toWord := by
    rw [hrawGroup, FreeGroup.toWord_inv]
  have hmodified : FreeGroup.mk (FreeGroup.invRev R) * (c ^ n)⁻¹ *
      FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L) =
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)⁻¹ := by
    rw [hcn]
    simp only [← FreeGroup.inv_mk, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hBInv : B⁻¹ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (FreeGroup.invRev R) * (c ^ n)⁻¹ *
        FreeGroup.mk (FreeGroup.invRev u) * FreeGroup.mk (FreeGroup.invRev L)) := by
    rw [hmodified, (hprev (r - 1) le_rfl).inv, ← hB]
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, hL, hR, hraw, hword,
    hcontainsStart, hcontainsEnd⟩ := exists_full_rank_complement_diagram
      m n hm hn hbound r hr hprev A B a hA ha L u R K hmax hu hlo hhi hB
      p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer hOld
  obtain ⟨I, hOldPeriod⟩ := hOld.fractional
  obtain ⟨root, H, hroot, hrootLen, hrootPeriod⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev root₀ hOld.relator observer.2.1 I hOldPeriod
  have hwordLen := congrArg List.length hword
  have hmaxLen := congrArg List.length
    ((isMaximalRankOccurrence_iff n r B observer.1 observer.2.1 observer.2.2).mp hOld.maximal).2.1
  simp only [List.length_append] at hwordLen hmaxLen
  refine ⟨c, k + 1, hc, hclen, hinvPeriod, hcphase, hrawWord, hBInv,
    q⁻¹, e₂⁻¹, e₁⁻¹, e₃⁻¹, d₂⁻¹, root, FreeGroup.invRev middle,
    d₃⁻¹.toWord ++ p⁻¹.toWord, ?_⟩
  exact {
    triangle := hE.inv hprev
    free_right := hD.free.2.1.inv_upto hprev
    left := by
      simpa only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv] using
        congrArg FreeGroup.invRev hR
    raw := by
      rw [hrawWord, hraw]
      simp only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv, List.append_assoc]
    word := by simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
    maximal := (show IsMaximalRankOccurrence _ _ _ _ _ _ from hOld.maximal).inv m n hm hn hbound r
        hprev
    relator := hroot
    fractional := ⟨H, hrootPeriod⟩
    period_length := (hrootLen.trans hOld.period_length).trans hclen.symm
    contains_start := by
      dsimp only
      simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      omega
    contains_end := by
      dsimp only
      simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      omega }

end BurnsideX.Proof
