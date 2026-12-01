/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.FreeMiddleCost
public import LeanPool.BurnsideX.Proof.Semicanonical.RetainedMiddleCost
public import LeanPool.BurnsideX.Proof.Turns.Prolongation
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # Cost decrease for the actual two-triangle complement geometry -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual Type-2 geometry gives unit descent, whether its retained
complement is short or has a long maximal prolongation. -/
theorem rankOccurrenceCost_decreases_of_complement_turn (m n : ℕ)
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
    (hmax : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u (e₂.toWord ++ q.toWord))
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length) :
    rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hulen := hu.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hulen
  have h15 : 15 * a.toWord.length ≤ u.length := by
    have h78 : 78 * a.toWord.length ≤ u.length := by exact_mod_cast hcounted
    omega
  have hcomplement := (complement_prefix_and_length a haprop.2 n u n hu hulen v hv).1
  have hvperiod : v' <:+: (List.replicate n a⁻¹.toWord).flatten :=
    (show v' <:+: v.toWord from ⟨d₂.toWord, e₁.toWord, hvword.symm⟩).trans hcomplement.isInfix
  by_cases hlong : 16 * a.toWord.length ≤ v'.length
  · obtain ⟨L, v₁, v₂, R, b, J, hnewmax, hb, hprefix, hblen, hleft, hright,
        _, _, _, hbudget⟩ := exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B a v p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE
        u v' hwordA hwordB hu hv hvword h15 hlong
    have hainv : a⁻¹ ^ n ∈ relators n r := by
      simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
    obtain ⟨d, M, hd, hdlen, hseed⟩ := exists_aligned_rank_period
      m n hm hn hbound r hr hprev a⁻¹ hainv v' n hvperiod
    have hdlen' : d.toWord.length = a.toWord.length := by
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hdlen
    have hleftlen := congrArg List.length hleft
    simp only [List.length_append] at hleftlen
    have hcentralLong : 16 * b.toWord.length ≤ (v₁ ++ v' ++ v₂).length := by
      rw [hblen]
      simp only [List.length_append]
      omega
    have hcost := rankOccurrenceCost_retained_middle_bound m n hm hn hbound r hr hprev A B
      p.toWord d₁.toWord u e₂.toWord q.toWord d₃.toWord v' e₃.toWord L (v₁ ++ v' ++ v₂) R
      hwordA hwordB hmax hnewmax a b d ha hb hd n J M hu hprefix hseed hcounted hcentralLong
      (by simpa only [hdlen'] using hlong) (by omega)
      (by simp only [List.length_append]; omega)
      (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD.free.2.2 d₃.toWord
          (List.infix_refl _))
      (not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE.free.2.2 e₃.toWord
          (List.infix_refl _))
    have hsum : (u.length : ℚ) / a.toWord.length +
        ((v₁ ++ v' ++ v₂).length : ℚ) / b.toWord.length < (n : ℚ) + 30 := by
      rw [hblen, ← add_div]
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hapos)).mpr
      exact_mod_cast hbudget
    exact greedy_retained_middle_drop (n : ℚ) ((u.length : ℚ) / a.toWord.length)
      (((v₁ ++ v' ++ v₂).length : ℚ) / b.toWord.length)
      (rankOccurrenceCost n r A) (rankOccurrenceCost n r B) hlarge hsum hcost
  · apply rankOccurrenceCost_free_middle_decreases m n hm hn hbound r hr hprev A B
      p.toWord d₁.toWord u e₂.toWord q.toWord (d₃.toWord ++ v' ++ e₃.toWord)
      hwordA (by simpa only [List.append_assoc] using hwordB) hmax a ha n hu hcounted hlarge
    exact not_rank_power_fortysix_in_short_inverse_middle m n hm hn hbound r hr hprev
      a d₃ e₃ ha hD.free.2.2 hE.free.2.2 d₃.toWord v' e₃.toWord (List.infix_refl _)
      (List.infix_refl _) n hvperiod (by omega)

end BurnsideX.Proof
