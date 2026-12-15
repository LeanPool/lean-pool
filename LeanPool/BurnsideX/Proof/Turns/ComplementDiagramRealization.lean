/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.Correspondence

/-! # Realizing a given maximal complement with full two-triangle geometry -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Refresh the same source turn to recover both actual correcting
triangles, while retaining the supplied maximal complement. Witness
independence identifies its positioned interval with the fresh prolongation;
no uniqueness from the inverse output is assumed. -/
theorem exists_full_rank_complement_diagram (m n : ℕ)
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
    (hDiag : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer a.toWord.length) :
    ∃ p q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧ IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧
      L = p.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ q.toWord ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
      B.toWord = p.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ q.toWord ∧
      observer.1.length ≤ p.toWord.length + d₃.toWord.length ∧
      p.toWord.length + d₃.toWord.length + middle.length ≤ observer.1.length + observer.2.1.length
          := by
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨B₁, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', _, hforward, hD, hE,
    hL, hR, hVword, hwordB, hvlong, huN, _⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev a A ha hA L u R
      hmax K hu hlo hhi
  have hB₁ : B₁ = B := hforward.trans hB.symm
  rw [hB₁] at hwordB
  have hframeA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨M, v₁, v₂, T, b, J, hmaxV, hb, hv, hblen, hcapL, _,
    _, _, _, _⟩ := exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE
      u v' hframeA hwordB huN rfl hVword (by omega) hvlong
  have hcapLen := congrArg List.length hcapL
  simp only [List.length_append] at hcapLen
  have hFresh : RankComplementDiagramHypotheses m n r L V.toWord
      B p d₁ d₂ d₃ e₁ b v' (e₃.toWord ++ q.toWord) (M, v₁ ++ v' ++ v₂, T) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hVword
    word := by simpa only [List.append_assoc] using hwordB
    maximal := hmaxV
    relator := hb
    fractional := ⟨J, hv⟩
    period_length := hblen
    contains_start := by dsimp only; omega
    contains_end := by dsimp only; simp only [List.length_append]; omega }
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  obtain ⟨hVprefix, hVlen⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n u K hu hulen V rfl
  have hn46 : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a⁻¹.toWord.length ≤ V.toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hBcan : B ∈ canonicalWords n (r - 1) := by
    rw [hB]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  obtain ⟨hsame, _⟩ := rank_complement_witness_data_eq m n hm hn hbound r hr hprev
    a⁻¹ hainv L V.toWord n hVprefix hVlong B hBcan
    p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ p d₁ d₂ d₃ e₁ b
    middle₀ tail₀ v' (e₃.toWord ++ q.toWord) observer (M, v₁ ++ v' ++ v₂, T)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hDiag)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
  refine ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hD, hE, hL, hR, hVword, hwordB, ?_, ?_⟩
  · simpa only [hsame] using hFresh.contains_start
  · simpa only [hsame] using hFresh.contains_end

end BurnsideX.Proof
