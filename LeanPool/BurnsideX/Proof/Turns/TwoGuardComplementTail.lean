/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProlongationTriangleSides
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramRealization
public import LeanPool.BurnsideX.Proof.Turns.SeparatedGuardRetention

/-! # Two source guards bound the same complement observer before the retained guard ends -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_second_guard_with_actual_complement_end_before_guard_end (m n : ℕ)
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
      B p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer a.toWord.length)
    (c d : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r)
    (before between tail : List (Fin m × Bool))
    (hGuards : R = before ++ (List.replicate 15 c.toWord).flatten ++ between ++
      (List.replicate 15 d.toWord).flatten ++ tail) :
    ∃ outputPrefix : List (Fin m × Bool),
      B.toWord = outputPrefix ++ (List.replicate 15 d.toWord).flatten ++ tail ∧
        observer.1.length + observer.2.1.length < outputPrefix.length + 15 * d.toWord.length := by
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, hL, hR, hRaw, hWord,
    hStart, hEnd⟩ := exists_full_rank_complement_diagram m n hm hn hbound r hr hprev
      A B a hA ha L u R K hmax hu hlo hhi hB
      p₀ d₀₁ d₀₂ d₀₃ e₀ root₀ middle₀ tail₀ observer hDiag
  have hObsWord := ((isMaximalRankOccurrence_iff n r B observer.1
    observer.2.1 observer.2.2).mp hDiag.maximal).2.1
  obtain ⟨capL, capR, hCapL, hCapR, hBody⟩ :=
    exists_pieces_of_literal_interval_containment B.toWord (p.toWord ++ d₃.toWord)
      middle (e₃.toWord ++ q.toWord) observer.1 observer.2.1 observer.2.2
      (by simpa only [List.append_assoc] using hWord) hObsWord
      (by simpa only [List.length_append] using hStart)
      (by simpa only [List.length_append] using hEnd)
  have huLen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have huN := prefix_replicate_of_prefix_length_le a.toWord u K n hu huLen
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨hRawPrefix, hSum⟩ := complement_prefix_and_length a hcyc n u K hu huLen
    ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
  have hDSub : d₂.toWord <:+: ((a ^ n)⁻¹ * FreeGroup.mk u).toWord :=
    ⟨[], middle ++ e₁.toWord, by simpa only [List.nil_append, List.append_assoc] using hRaw.symm⟩
  have hESub : e₁.toWord <:+: ((a ^ n)⁻¹ * FreeGroup.mk u).toWord :=
    ⟨d₂.toWord ++ middle, [], by simpa only [List.append_nil] using hRaw.symm⟩
  have hDShort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a⁻¹ d₂ hainv 15 n hD.free.2.1 d₂.toWord
      (List.infix_refl _) (hDSub.trans hRawPrefix.isInfix)
  have hEShort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a⁻¹ e₁ hainv 15 n hE.free.1 e₁.toWord
      (List.infix_refl _) (hESub.trans hRawPrefix.isInfix)
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hDShort hEShort
  have hRawLen := congrArg List.length hRaw
  simp only [List.length_append] at hRawLen
  have hN : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hMidLen : a.toWord.length ≤ middle.length := by omega
  obtain ⟨J, hPeriod⟩ := hDiag.fractional
  have hPeriodBody : List.HasPeriod observer.2.1 a.toWord.length := by
    simpa only [hDiag.period_length] using
      (hasPeriod_flatten_replicate root₀.toWord J).infix hPeriod.isInfix
  have hCapPeriod : List.HasPeriod (middle ++ capR) a.toWord.length := by
    rw [hBody] at hPeriodBody
    exact hPeriodBody.infix ⟨capL, [], by simp only [List.append_nil, List.append_assoc]⟩
  have hFrame : A.toWord = (p.toWord ++ d₁.toWord) ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hCapSide := right_prolongation_prefix_of_triangle_side m n hm hn hbound r hr hprev
    A a ((a ^ n)⁻¹ * FreeGroup.mk u) e₁ e₂ e₃ hA ha hE
      (p.toWord ++ d₁.toWord) u q.toWord middle d₂.toWord capR hFrame huN rfl
      hRaw (by omega) hMidLen hCapPeriod ⟨observer.2.2, hCapR.symm⟩
  have hCapAvoid : ¬(List.replicate 15 d.toWord).flatten <:+: capR := by
    rcases hCapSide with hSide | hSide
    · exact not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₁ hE.free.1
        capR hSide.isInfix d hd
    · exact not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE.free.2.2
        capR hSide.isInfix d hd
  obtain ⟨rest, _hRest, _hRestNe, hQ⟩ := second_guard_retained_after_avoiding_prefix
    e₂.toWord q.toWord before (List.replicate 15 c.toWord).flatten between
      (List.replicate 15 d.toWord).flatten tail
      (by simpa only [List.append_assoc] using hR.symm.trans hGuards)
      (not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₂ hE.free.2.1
        e₂.toWord (List.infix_refl _) c hc)
  let outputPrefix := p.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ rest ++ between
  have hOutput : B.toWord = outputPrefix ++ (List.replicate 15 d.toWord).flatten ++ tail := by
    simpa only [outputPrefix, hQ, List.append_assoc] using hWord
  refine ⟨outputPrefix, hOutput, ?_⟩
  by_contra hNot
  have hLength := congrArg List.length (hObsWord.symm.trans hOutput)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
  have hSuffix : observer.2.2.length ≤ tail.length := by omega
  have hCapLength := congrArg List.length hCapR
  rw [hQ] at hCapLength
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hCapLength
  apply hCapAvoid
  exact isInfix_of_literal_interval_containment (e₃.toWord ++ q.toWord)
    (e₃.toWord ++ rest ++ between) (List.replicate 15 d.toWord).flatten tail
    [] capR observer.2.2
    (by rw [hQ]; simp only [List.append_assoc])
    (by simpa only [List.nil_append] using hCapR)
    (by simp only [List.length_nil]; omega)
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)

end BurnsideX.Proof
