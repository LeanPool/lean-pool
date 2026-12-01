/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProlongationBound
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport

/-! # Constructing the bounded maximal prolongation of a Type-2 middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A retained complement of at least sixteen periods has a maximal
prolongation. Each added side is shorter than fifteen periods, and its total
length satisfies the exact complement budget used in greedy descent. -/
theorem exists_bounded_maximal_complement_prolongation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a v p q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (ha : a ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (u v' : List (Fin m × Bool))
    (hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord)
    (hwordB : B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (hulen : 15 * a.toWord.length ≤ u.length)
    (hvlen : 16 * a.toWord.length ≤ v'.length) :
    ∃ L v₁ v₂ R : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r B L (v₁ ++ v' ++ v₂) R ∧
      b ^ n ∈ relators n r ∧ (v₁ ++ v' ++ v₂) <+: (List.replicate J b.toWord).flatten ∧
      b.toWord.length = a.toWord.length ∧
      p.toWord ++ d₃.toWord = L ++ v₁ ∧ e₃.toWord ++ q.toWord = v₂ ++ R ∧
      v₁.length < 15 * a.toWord.length ∧ v₂.length < 15 * a.toWord.length ∧
      (v₁ ++ v' ++ v₂).length < v'.length + 30 * a.toWord.length ∧
      u.length + (v₁ ++ v' ++ v₂).length < (n + 30) * a.toWord.length := by
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
  have hsize := hu.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hsize
  obtain ⟨hvprefix, hsum⟩ := complement_prefix_and_length a hcyc n u n hu hsize v hv
  have hvsub : v' <:+: v.toWord := ⟨d₂.toWord, e₁.toWord, hvword.symm⟩
  obtain ⟨c, K, hc, hclen, hvphase⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a⁻¹ hainv v' n (hvsub.trans hvprefix.isInfix)
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hseedword : B.toWord = (p.toWord ++ d₃.toWord) ++ v' ++ (e₃.toWord ++ q.toWord) := by
    simpa only [List.append_assoc] using hwordB
  obtain ⟨L, w, R, b, J, hmax, hb, hwprefix, hblen, hstart, hend, _⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length
      m n hm hn hbound r hr hprev B (p.toWord ++ d₃.toWord) v' (e₃.toWord ++ q.toWord)
        hseedword c hc K hvphase (by simpa only [hclen'] using hvlen)
  have hmaxword := ((isMaximalRankOccurrence_iff n r B L w R).mp hmax).2.1
  obtain ⟨v₁, v₂, hleft, hright, hwhole⟩ := exists_pieces_of_literal_interval_containment
    B.toWord (p.toWord ++ d₃.toWord) v' (e₃.toWord ++ q.toWord) L w R
      hseedword hmaxword hstart hend
  have hblen' : b.toWord.length = a.toWord.length := hblen.trans hclen'
  have hperiod : List.HasPeriod (v₁ ++ v' ++ v₂) a.toWord.length := by
    have h := (hasPeriod_flatten_replicate b.toWord J).infix hwprefix.isInfix
    simpa only [hwhole, hblen'] using h
  have hvsmall : a.toWord.length ≤ v'.length := by omega
  have hleftperiod : List.HasPeriod (v₁ ++ v') a.toWord.length := hperiod.infix
    ⟨[], v₂, by simp only [List.nil_append]⟩
  have hrightperiod : List.HasPeriod (v' ++ v₂) a.toWord.length := hperiod.infix
    ⟨v₁, [], by simp only [List.append_nil, List.append_assoc]⟩
  have hv₁period : v₁ <:+: (List.replicate J b.toWord).flatten := by
    apply List.IsInfix.trans _ hwprefix.isInfix
    rw [hwhole]
    exact ⟨[], v' ++ v₂, by simp only [List.nil_append, List.append_assoc]⟩
  have hv₂period : v₂ <:+: (List.replicate J b.toWord).flatten := by
    apply List.IsInfix.trans _ hwprefix.isInfix
    rw [hwhole]
    exact ⟨v₁ ++ v', [], by simp only [List.append_nil]⟩
  have hleftbound := left_prolongation_length_lt_fifteen m n hm hn hbound r hr hprev
    A a b v d₁ d₂ d₃ hA ha hb hblen' hD p.toWord u (e₂.toWord ++ q.toWord)
      v' e₁.toWord v₁ (by simpa only [List.append_assoc] using hwordA)
        hu hv hvword hulen hvsmall hleftperiod ⟨L, hleft.symm⟩ J hv₁period
  have hrightbound := right_prolongation_length_lt_fifteen m n hm hn hbound r hr hprev
    A a b v e₁ e₂ e₃ hA ha hb hblen' hE (p.toWord ++ d₁.toWord) u q.toWord
      v' d₂.toWord v₂ hwordA hu hv hvword hulen hvsmall hrightperiod ⟨R, hright.symm⟩ J hv₂period
  have htotal : (v₁ ++ v' ++ v₂).length < v'.length + 30 * a.toWord.length := by
    simp only [List.length_append]
    omega
  have hmiddlelen : v'.length ≤ v.toWord.length := hvsub.length_le
  have hbudget : u.length + (v₁ ++ v' ++ v₂).length < (n + 30) * a.toWord.length := by
    rw [Nat.add_mul]
    omega
  refine ⟨L, v₁, v₂, R, b, J, ?_, hb, ?_, hblen', hleft, hright,
    hleftbound, hrightbound, htotal, hbudget⟩
  · simpa only [hwhole] using hmax
  · simpa only [hwhole] using hwprefix

end BurnsideX.Proof
