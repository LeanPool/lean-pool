/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ComplementTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.NoMiddleCost
public import LeanPool.BurnsideX.Proof.Turns.NearNegative
public import LeanPool.BurnsideX.Proof.Turns.NearNonnegative

/-! # Actual decreasing turns in the remaining near-boundary window -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The short-complement window is exhausted by retained Type 2 and the
two no-middle forms. Each actual output has the proved unit cost decrease. -/
theorem exists_decreasing_near_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K k : ℕ)
    (b : List (Fin m × Bool)) (hb : b <+: a.toWord) (hbshort : b.length < a.toWord.length)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : k < n + 15) (hnear : (n - 30) * a.toWord.length < u.length)
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length) :
    ∃ B : FreeGroup (Fin m), IsRankTurn n r A B ∧
      rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  have hlen : u.length = k * a.toWord.length + b.length := by
    rw [hdecomp, List.length_append]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
        Nat.cast_id]
  have hk15 : 15 ≤ k := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k ≤ 14 by omega)
    have hlower := Nat.mul_le_mul_right a.toWord.length (show 15 ≤ n - 30 by omega)
    omega
  have finish (B p q d₃ e₃ : FreeGroup (Fin m)) (s : ℕ)
      (hD : IsPowerFreeModulo n (r - 1) 15 d₃) (hE : IsPowerFreeModulo n (r - 1) 15 e₃)
      (hp : p.toWord <+: L) (hs : s ≤ k) (hs30 : s < 30)
      (hq : q.toWord <:+ (List.replicate s a.toWord).flatten ++ b ++ R)
      (hcases : (∃ X : List (Fin m × Bool), X ≠ [] ∧ X <+: d₃.toWord ∧
          B.toWord = p.toWord ++ X ++ e₃.toWord ++ q.toWord) ∨
        ∃ P : List (Fin m × Bool), P <+: L ∧ B.toWord = P ++ e₃.toWord ++ q.toWord) :
      rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
    rcases hcases with ⟨X, _, hX, hB⟩ | ⟨P, hP, hB⟩
    · exact rankOccurrenceCost_decreases_of_no_middle_output m n hm hn hbound r hr hprev
        A B L u R p.toWord X e₃.toWord q.toWord b hmax hp hB a ha K k s hu hdecomp hbshort hs hs30
            hq
        hcounted hlarge
        (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD X hX.isInfix)
        (not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE e₃.toWord
            (List.infix_refl _))
    · exact rankOccurrenceCost_decreases_of_no_middle_output m n hm hn hbound r hr hprev
        A B L u R P [] e₃.toWord q.toWord b hmax hP
        (by simpa only [List.append_nil] using hB) a ha K k s hu hdecomp hbshort hs hs30 hq
            hcounted hlarge
        (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD []
          ⟨[], d₃.toWord, by simp only [List.nil_append]⟩)
        (not_rank_power_fifteen_in_free_fragment n r (by omega) hr e₃ hE e₃.toWord
            (List.infix_refl _))
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  by_cases hkn : k < n
  · obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, hturn, _, hD, hE, hL, hq, _, hcases⟩ :=
      exists_near_negative_turn_output m n hm hn hbound r hr hprev a A v ha hA L u R b hmax
        k hb hbshort hk15 hkn hdecomp rfl
    refine ⟨B, hturn, ?_⟩
    rcases hcases with ⟨v', _, hR, hvword, hB, _⟩ | hcases
    · have hulen : u.length ≤ n * a.toWord.length := by
        have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ n by omega)
        simp only [Nat.add_mul, one_mul] at hmul
        omega
      have huN := prefix_replicate_of_prefix_length_le a.toWord u K n hu hulen
      have hAword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
      exact rankOccurrenceCost_decreases_of_complement_turn m n hm hn hbound r hr hprev
        A B a v p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v'
        (by simpa only [hL, hR, List.append_assoc] using hAword) hB
        (by simpa only [hL, hR] using hmax) huN rfl hvword hcounted hlarge
    · exact finish B p q d₃ e₃ 14 hD.free.2.2 hE.free.2.2 ⟨d₁.toWord, hL.symm⟩
        (by omega) (by omega) hq hcases
  · have hnk : n ≤ k := by omega
    obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, hturn, _, hD, hE, hL, hq, _, hcases⟩ :=
      exists_near_nonnegative_turn_output m n hm hn hbound r hr hprev a A v ha hA L u R b hmax
        k hb hnk hk hdecomp rfl
    exact ⟨B, hturn, finish B p q d₃ e₃ (15 + k - n) hD.free.2.2 hE.free.2.2
      ⟨d₁.toWord, hL.symm⟩ (by omega) (by omega) hq hcases⟩

end BurnsideX.Proof
