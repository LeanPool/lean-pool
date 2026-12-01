/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RetainedPrefixBound
public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.Proof.Turns.InverseTurn

/-! # One long interior turn stays in the required semicanonical band -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Turning an occurrence above half the exponent plus fifteen, in the
interior range, increases the ambient bound by at most 31. The retained
complement's maximal prolongation satisfies the sharper complement budget. -/
theorem exists_bounded_long_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ θ : ℚ) (hθ : (n : ℚ) / 2 + 15 ≤ θ) (hθκ : θ ≤ κ)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hboundedL : ¬HasLargeRankPower n r κ (FreeGroup.mk L))
    (hboundedR : ¬HasLargeRankPower n r κ (FreeGroup.mk R))
    (hlo : θ * a.toWord.length ≤ (u.length : ℚ))
    (hhi : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ B : FreeGroup (Fin m), ∃ M v T : List (Fin m × Bool),
    ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          R) ∧
      ¬HasLargeRankPower n r (κ + 31) B ∧
      IsMaximalRankOccurrence n r B M v T ∧ b ^ n ∈ relators n r ∧
      v <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      (n - 30) * a.toWord.length < u.length + v.length ∧
      (v.length : ℚ) < ((n : ℚ) + 30 - θ) * a.toWord.length ∧
      A = rankCanonicalForm n (r - 1)
        (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk T) ∧
      (∀ η : ℚ, (n : ℚ) / 2 + 15 ≤ η → ¬HasLargeRankPower n r η (FreeGroup.mk L) →
        ¬HasLargeRankPower n r (η + 31) (FreeGroup.mk (M ++ v))) ∧
      (∃ P X V Y S : List (Fin m × Bool), ∃ s : FreeGroup (Fin m), ∃ N : ℕ,
        B.toWord = P ++ X ++ V ++ Y ++ S ∧ P.length ≤ L.length ∧ S <:+ R ∧
        ¬HasLargeRankPower n r κ (FreeGroup.mk S) ∧ s ^ n ∈ relators n r ∧
        V <+: (List.replicate N s.toWord).flatten ∧ 16 * s.toWord.length ≤ V.length ∧
        M.length ≤ P.length + X.length ∧ P.length + X.length + V.length ≤ M.length + v.length ∧
        (∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
          ¬(List.replicate 15 d.toWord).flatten <:+: X) ∧
        (∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
          ¬(List.replicate 15 d.toWord).flatten <:+: Y)) := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hθ16 : (16 : ℚ) ≤ θ := by linarith only [hnQ, hθ]
  have hκ : 0 ≤ κ := (by norm_num : (0 : ℚ) ≤ 16).trans (hθ16.trans hθκ)
  have hulo : 16 * a.toWord.length ≤ u.length := by
    have hq := (mul_le_mul_of_nonneg_right hθ16 (Nat.cast_nonneg a.toWord.length)).trans hlo
    exact_mod_cast hq
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE, hL, hR,
    hvword, hwordB, hvlong, huN, hseedBudget⟩ := exists_long_type_two_rank_turn m n hm hn hbound r
        hr hprev
      a A ha hA L u R hmax K hu hulo hhi
  have hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using ((isMaximalRankOccurrence_iff n r A L u R).mp
        hmax).2.1
  obtain ⟨M, v₁, v₂, T, b, J, hmaxB, hb, hvB, hblen, hleft, hright,
      _, _, _, hbudget⟩ := exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr
          hprev
    A B a ((a ^ n)⁻¹ * FreeGroup.mk u) p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v'
    hwordA hwordB huN rfl hvword (by omega) hvlong
  have hbudgetQ : (u.length : ℚ) + (v₁ ++ v' ++ v₂).length < ((n : ℚ) + 30) * a.toWord.length := by
    exact_mod_cast hbudget
  have hcomplement : ((v₁ ++ v' ++ v₂).length : ℚ) < ((n : ℚ) + 30 - θ) * a.toWord.length := by
    rw [sub_mul]
    linarith only [hbudgetQ, hlo]
  have hcentral : ((v₁ ++ v' ++ v₂).length : ℚ) ≤ κ * b.toWord.length := by
    rw [hblen]
    have hnum : (n : ℚ) + 30 - θ ≤ κ := by linarith only [hθ, hθκ]
    exact hcomplement.le.trans (mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _))
  have hpL : p.toWord <:+: (FreeGroup.mk L).toWord := by
    rw [FreeGroup.toWord_mk, hmax.reduced_parts.1.reduce_eq, hL]
    exact List.infix_append_left
  have hqR : q.toWord <:+: (FreeGroup.mk R).toWord := by
    rw [FreeGroup.toWord_mk, hmax.reduced_parts.2.2.reduce_eq, hR]
    exact List.infix_append_right
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hvperiod : v' <:+: (List.replicate n a⁻¹.toWord).flatten := by
    have hlen := huN.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
        Nat.cast_id] at hlen
    exact (show v' <:+: ((a ^ n)⁻¹ * FreeGroup.mk u).toWord from ⟨d₂.toWord, e₁.toWord,
        hvword.symm⟩).trans
      (complement_prefix_and_length a (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
        n u n huN hlen ((a ^ n)⁻¹ * FreeGroup.mk u) rfl).1.isInfix
  obtain ⟨c, I, hc, hclen, hvseed⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev a⁻¹
      hainv v' n hvperiod
  have hclen' : c.toWord.length = a.toWord.length := by simpa only [FreeGroup.toWord_inv,
      FreeGroup.invRev_length] using hclen
  have hleftlen := congrArg List.length hleft
  have hrightlen := congrArg List.length hright
  simp only [List.length_append] at hleftlen hrightlen
  have hboundedB := not_hasLargeRankPower_of_bounded_retained_middle m n hm hn hbound r hr hprev κ
      hκ
    B p q c b d₃.toWord v' e₃.toWord M (v₁ ++ v' ++ v₂) T hwordB
    (not_hasLargeRankPower_of_infix hboundedL hpL) (not_hasLargeRankPower_of_infix hboundedR hqR)
    hc hb I J hvseed hvB (by simpa only [hclen'] using hvlong) hmaxB (by omega)
    (by simp only [List.length_append]; omega) hcentral
    (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD.free.2.2 d₃.toWord
        (List.infix_refl _))
    (not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE.free.2.2 e₃.toWord
        (List.infix_refl _))
  have hinverse := canonicalForm_inverse_of_long_complement m n hm hn hbound r hr hprev
    A a ((a ^ n)⁻¹ * FreeGroup.mk u) p q d₁ d₂ d₃ e₁ e₂ e₃ b hA ha hb hD hE
    u v' M v₁ v₂ T J hwordA huN rfl hvword hvlong hvB hleft hright
  have hcomplementLower : (n - 30) * a.toWord.length < u.length + (v₁ ++ v' ++ v₂).length := by
    simp only [List.length_append]
    omega
  have hgeometry : ∃ P X V Y S : List (Fin m × Bool), ∃ s : FreeGroup (Fin m), ∃ N : ℕ,
      B.toWord = P ++ X ++ V ++ Y ++ S ∧ P.length ≤ L.length ∧ S <:+ R ∧
      ¬HasLargeRankPower n r κ (FreeGroup.mk S) ∧ s ^ n ∈ relators n r ∧
      V <+: (List.replicate N s.toWord).flatten ∧ 16 * s.toWord.length ≤ V.length ∧
      M.length ≤ P.length + X.length ∧ P.length + X.length + V.length ≤ M.length + (v₁ ++ v' ++
          v₂).length ∧
      (∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r → ¬(List.replicate 15 d.toWord).flatten <:+:
          X) ∧
      (∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r → ¬(List.replicate 15 d.toWord).flatten <:+:
          Y) := by
    have hPlen := congrArg List.length hL
    simp only [List.length_append] at hPlen
    exact ⟨p.toWord, d₃.toWord, v', e₃.toWord, q.toWord, c, I, hwordB, by omega,
      ⟨e₂.toWord, hR.symm⟩, by simpa only [FreeGroup.mk_toWord] using
          not_hasLargeRankPower_of_infix hboundedR hqR,
      hc, hvseed, by simpa only [hclen'] using hvlong, by omega,
      by simp only [List.length_append]; omega,
      not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD.free.2.2 d₃.toWord
          (List.infix_refl _),
      not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE.free.2.2 e₃.toWord
          (List.infix_refl _)⟩
  refine ⟨B, M, v₁ ++ v' ++ v₂, T, b, J, hturn, hforward, hboundedB, hmaxB, hb, hvB, hblen,
      hcomplementLower,
    hcomplement, hinverse.symm, ?_, hgeometry⟩
  intro η hη hleftBound
  have hη0 : 0 ≤ η := by linarith only [hη, hnQ]
  have hcentralη : ((v₁ ++ v' ++ v₂).length : ℚ) ≤ η * b.toWord.length := by
    rw [hblen]
    exact hcomplement.le.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hη, hθ] : (n : ℚ) + 30 - θ ≤ η) (Nat.cast_nonneg _))
  have hmaxWord := ((isMaximalRankOccurrence_iff n r B M (v₁ ++ v' ++ v₂) T).mp hmaxB).2.1
  have hprefixReduced : FreeGroup.IsReduced (M ++ (v₁ ++ v' ++ v₂)) := by
    have hred : FreeGroup.IsReduced ((M ++ (v₁ ++ v' ++ v₂)) ++ T) := by
      rw [← hmaxWord]
      exact FreeGroup.isReduced_toWord
    exact hred.left_of_append
  apply not_hasLargeRankPower_in_prefix_through_retained_middle m n hm hn hbound r hr hprev η hη0
    B p q (FreeGroup.mk (M ++ (v₁ ++ v' ++ v₂))) c b d₃.toWord v' e₃.toWord M (v₁ ++ v' ++ v₂) T
        hwordB
    (by rw [FreeGroup.toWord_mk, hprefixReduced.reduce_eq])
    (not_hasLargeRankPower_of_infix hleftBound hpL) hc hb I J hvseed hvB
    (by simpa only [hclen'] using hvlong) hmaxB (by omega)
    (by simp only [List.length_append]; omega) hcentralη
    (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD.free.2.2 d₃.toWord
        (List.infix_refl _))
    (not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE.free.2.2 e₃.toWord
        (List.infix_refl _))

end BurnsideX.Proof
