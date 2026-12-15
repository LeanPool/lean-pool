/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InverseTurn
public import LeanPool.BurnsideX.Proof.Turns.Prolongation
public import LeanPool.BurnsideX.Proof.Turns.TypeTwo

/-! # Quantitative reversible turns for bounded maximal occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An occurrence between fifteen and n−46 periods has a reversible actual
turn. Both designated turn formulas and the inverse occurrence's period are
retained, together with the two-sided complement-length budget. -/
theorem exists_reversible_rank_turn_of_bounded_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 15 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ B : FreeGroup (Fin m), ∃ L₀ w R₀ : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      B = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
      IsRankTurn n r A B ∧ IsRankTurn n r B A ∧
      IsMaximalRankOccurrence n r B L₀ w R₀ ∧ b ^ n ∈ relators n r ∧
      w <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      A = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L₀ * (b ^ n)⁻¹ * FreeGroup.mk w * FreeGroup.mk R₀) ∧
      (n - 30) * a.toWord.length < u.length + w.length ∧
      u.length + w.length < (n + 30) * a.toWord.length := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hane : a.toWord ≠ [] := fun h => haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨k, c, hc, hcshort, hdecomp⟩ := PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  have hhi30 : u.length ≤ (n - 30) * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (by omega))
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE, _, hL, hR,
      hvword, hwordB, hloss⟩ := exists_type_two_rank_turn m n hm hn hbound r hr hprev
    a A v ha hA L u R c hmax k hc hcshort hdecomp hlo hhi30 rfl
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  have huN := prefix_replicate_of_prefix_length_le a.toWord u K n hu hulen
  have hsum := (complement_prefix_and_length a haprop.2 n u K hu hulen v rfl).2
  have hn46 : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hlong : 16 * a.toWord.length ≤ v'.length := by omega
  have hAword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hframeA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using hAword
  obtain ⟨L₀, v₁, v₂, R₀, b, J, hmaxB, hb, hperiod, hblen, hleft, hright, _, _, _, hupper⟩ :=
    exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr hprev
      A B a v p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v' hframeA hwordB huN rfl hvword hlo hlong
  have hinverse : A = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L₀ * (b ^ n)⁻¹ * FreeGroup.mk (v₁ ++ v' ++ v₂) * FreeGroup.mk R₀) :=
    (canonicalForm_inverse_of_long_complement m n hm hn hbound r hr hprev
      A a v p q d₁ d₂ d₃ e₁ e₂ e₃ b hA ha hb hD hE u v' L₀ v₁ v₂ R₀ J
      hframeA huN rfl hvword hlong hperiod hleft hright).symm
  have hback : IsRankTurn n r B A := (isRankTurn_iff n r B A).mpr
    ⟨hturn.mem_canonicalWords (hprev (r - 1) le_rfl), L₀, v₁ ++ v' ++ v₂, R₀, b, J,
      hmaxB, hb, hperiod, hinverse⟩
  refine ⟨B, L₀, v₁ ++ v' ++ v₂, R₀, b, J, ?_, hturn, hback, hmaxB, hb, hperiod,
    hblen, hinverse, ?_, hupper⟩
  · simpa only [v, mul_assoc] using hforward
  · have hn30 : n * a.toWord.length = (n - 30) * a.toWord.length + 30 * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 30 ≤ n by omega)]
    simp only [List.length_append]
    omega

end BurnsideX.Proof
