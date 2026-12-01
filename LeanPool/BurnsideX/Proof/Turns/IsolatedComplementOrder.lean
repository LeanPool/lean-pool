/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.Proof.Turns.Isolation
public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface
public import LeanPool.BurnsideX.Proof.Turns.ComplementNeighbourOrder

/-! # A passive left occurrence stays before the designated new complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A passive left occurrence stays before an actual maximal complement
when it has forty-seven periods or is isolated from the turned target.
In the isolated case its entire sixteen-period word survives. Both cases
share one fresh Type-2 construction; the passive side has no upper bound. -/
theorem left_occurrence_start_lt_designated_complement (m n : ℕ)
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
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r)
    (P z T : List (Fin m × Bool)) (Jz : ℕ)
    (hz : z <+: (List.replicate Jz b.toWord).flatten)
    (hzlong : 16 * b.toWord.length ≤ z.length)
    (hmaxZ : IsMaximalRankOccurrence n r A P z T) (horder : P.length < L.length)
    (hboundary : 47 * b.toWord.length ≤ z.length ∨
      IsRankIsolatedToRight n r A (P, z, T) (L, u, R))
    (Y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hY : IsMaximalRankOccurrence n r B Y.1 Y.2.1 Y.2.2) (hYstart : Y.1 = P)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiag : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer a.toWord.length) :
    Y.1.length < observer.1.length := by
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
  obtain ⟨M, v₁, v₂, R₀, c, J, hmaxV, hc, hv, hclen, hcapL, _,
    hshortL, _, _, _⟩ := exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE
      u v' hframeA hwordB huN rfl hVword (by omega) hvlong
  have hcapLen := congrArg List.length hcapL
  simp only [List.length_append] at hcapLen
  have hFresh : RankComplementDiagramHypotheses m n r L V.toWord
      B p d₁ d₂ d₃ e₁ c v' (e₃.toWord ++ q.toWord) (M, v₁ ++ v' ++ v₂, R₀) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hVword
    word := by simpa only [List.append_assoc] using hwordB
    maximal := hmaxV
    relator := hc
    fractional := ⟨J, hv⟩
    period_length := hclen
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
    p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ p d₁ d₂ d₃ e₁ c
    middle₀ tail₀ v' (e₃.toWord ++ q.toWord) observer (M, v₁ ++ v' ++ v₂, R₀)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hDiag)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
  rcases hboundary with hlongZ | hisolated
  · have hmaxTarget : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u
        (e₂.toWord ++ q.toWord) := by simpa only [hL, hR] using hmax
    have hbefore := left_corresponding_occurrence_start_lt_complement
      m n hm hn hbound r hr hprev A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b c
        hA ha hb hc hD hE u v' P z T M v₁ v₂ R₀ Jz J
        hframeA hwordB hmaxTarget hmaxZ huN hz rfl hVword hlo hvlong hlongZ
        hmaxV hv hclen (by simpa only [← hL] using horder) hcapL hshortL Y hY hYstart
    simpa only [hsame] using hbefore
  · obtain ⟨_, _, gap, d, hd, hLgap, hTgap, hgap⟩ :=
      (isRankIsolatedToRight_iff n r A (P, z, T) (L, u, R)).mp hisolated
    dsimp only at hLgap hTgap
    have hwordZ := ((isMaximalRankOccurrence_iff n r A P z T).mp hmaxZ).2.1
    obtain ⟨S, _, _, hhead, hnew⟩ := exists_unchanged_occurrence_before_isolating_gap
      m n hm hn hbound r hr hprev A B d₁ d P z gap (u ++ R) p.toWord
        (d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)
        (by simpa only [hTgap, List.append_assoc] using hwordZ)
        (by simpa only [List.append_assoc] using hwordB) (hL.symm.trans hLgap)
        (by simpa only [hTgap, List.append_assoc] using hmaxZ) hD.free.1 hd hgap
    have hheadLen := congrArg List.length hhead
    simp only [List.length_append] at hheadLen
    have hbefore := hmaxV.starts_before_of_long_prefix_before_short_cap
      m n hm hn hbound r hr hprev B M (v₁ ++ v' ++ v₂) R₀ P z
        (S ++ (d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)) z hnew
        c b hc hb J Jz v₁.length hv hz (List.prefix_refl z) hzlong
        (by rw [hclen]; omega) (by simp only [List.length_append]; omega) (by omega)
    have hYeq : (P, z, S ++ (d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)) = Y :=
      maximalRankOccurrence_start_injOn n r B hnew hY (by
        change P.length = Y.1.length
        rw [hYstart])
    have hYleft : Y.1 = P := congrArg Prod.fst hYeq.symm
    simpa only [hYleft, hsame] using hbefore

end BurnsideX.Proof
