/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementPairCutRecovery
public import LeanPool.BurnsideX.Proof.Turns.DesignatedComplement

/-! # Constructing the full positioned pair from a bounded side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The designated-complement construction retains its actual Type-2
diagram as well as its inverse turn. Both marked sides and their positions
belong to that same construction. -/
theorem exists_bounded_marked_complement_pair (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ B : FreeGroup (Fin m), ∃ observer : List (Fin m × Bool) ×
      List (Fin m × Bool) × List (Fin m × Bool), ∃ b : FreeGroup (Fin m),
      RankMarkedComplementPairHypotheses m n r A B (L, u, R) observer a b := by
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', _hturn, hforward, hD, hE,
    hL, hR, hvword, hwordB, hvlong, huN, _hbudget⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev a A ha hA L u R
      hmax K hu hlo hhi
  have hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨M, v₁, v₂, T, b, J, hmaxV, hb, hv, hblen, hleft, hright,
    _hctx, _hretained, _hotherBudget, _hbudgetHi⟩ := exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B a ((a ^ n)⁻¹ * FreeGroup.mk u)
        p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v' hwordA hwordB huN rfl hvword
        (by omega) hvlong
  have hinverse := canonicalForm_inverse_of_long_complement m n hm hn hbound r hr hprev
    A a ((a ^ n)⁻¹ * FreeGroup.mk u) p q d₁ d₂ d₃ e₁ e₂ e₃ b
      hA ha hb hD hE u v' M v₁ v₂ T J hwordA huN rfl hvword hvlong hv hleft hright
  have hcapLen := congrArg List.length hleft
  simp only [List.length_append] at hcapLen
  refine ⟨B, (M, v₁ ++ v' ++ v₂, T), b, {
    source_canonical := hA
    target_canonical := ?_
    original_maximal := hmax
    original_relator := ha
    original_fractional := ⟨K, hu⟩
    original_lower := hlo
    original_upper := hhi
    observer_maximal := hmaxV
    observer_relator := hb
    observer_fractional := ⟨J, hv⟩
    period_length := hblen
    observer_lower := ?_
    forward := hforward
    backward := hinverse.symm
    diagram := ?_ }⟩
  · rw [hforward]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  · dsimp only
    simp only [List.length_append]
    omega
  · refine ⟨p, d₁, d₂, d₃, e₁, v', e₃.toWord ++ q.toWord, {
      triangle := hD
      free_right := hE.free.1
      left := hL
      raw := hvword
      word := by simpa only [List.append_assoc] using hwordB
      maximal := hmaxV
      relator := hb
      fractional := ⟨J, hv⟩
      period_length := hblen
      contains_start := ?_
      contains_end := ?_ }⟩
    · dsimp only
      omega
    · dsimp only
      simp only [List.length_append]
      omega

/-- A bounded observer has an actual reverse diagram recovering the
original marked side. The two independent constructions are identified at
their positioned inverse cuts, using the stored forward pair. -/
theorem RankMarkedComplementPairHypotheses.exists_reverse_diagram
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A B : FreeGroup (Fin m)}
    {original observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {a b : FreeGroup (Fin m)}
    (h : RankMarkedComplementPairHypotheses m n r A B original observer a b)
    (hupper : observer.2.1.length ≤ (n - 46) * b.toWord.length) :
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r observer.1
        ((b ^ n)⁻¹ * FreeGroup.mk observer.2.1).toWord A p d₁ d₂ d₃ e a
          middle tail original b.toWord.length := by
  obtain ⟨K, hperiod⟩ := h.observer_fractional
  obtain ⟨C, recovered, c, hreverse⟩ := exists_bounded_marked_complement_pair
    m n hm hn hbound r hr hprev B b h.target_canonical h.observer_relator
      observer.1 observer.2.1 observer.2.2 K h.observer_maximal hperiod
      (by simpa only [h.period_length] using h.observer_lower) hupper
  have hC : C = A := hreverse.forward.trans h.backward.symm
  rw [hC] at hreverse
  have hdata := rank_marked_complement_pair_inverse_data_eq m n hm hn hbound r hr hprev
    A B original observer recovered a b c h hreverse
  obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hdiagram⟩ := hreverse.diagram
  exact ⟨p, d₁, d₂, d₃, e, middle, tail, by
    simpa only [← hdata.1, ← hdata.2] using hdiagram⟩

end BurnsideX.Proof
