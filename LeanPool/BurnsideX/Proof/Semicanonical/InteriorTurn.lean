/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ComplementTurn
public import LeanPool.BurnsideX.Proof.Turns.TypeTwo

/-! # Actual decreasing turns throughout the interior length range -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The constructed interior Type-2 turn satisfies the actual cost descent
estimate, with no assumed triangle or occurrence matching. -/
theorem exists_decreasing_interior_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length)
    (hhi : u.length ≤ (n - 30) * a.toWord.length) :
    ∃ B : FreeGroup (Fin m), IsRankTurn n r A B ∧
      rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  have hlo : 15 * a.toWord.length ≤ u.length := by
    have h78 : 78 * a.toWord.length ≤ u.length := by exact_mod_cast hcounted
    omega
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, _, hD, hE, _, hL, hR, hvword, hB, _⟩ :=
    exists_type_two_rank_turn m n hm hn hbound r hr hprev a A v ha hA L u R b hmax
      k hb hbshort hdecomp hlo hhi rfl
  have huK : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hdecomp, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have huN : u <+: (List.replicate n a.toWord).flatten :=
    prefix_replicate_of_prefix_length_le a.toWord u (k + 1) n huK
      (hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 30)))
  have hAword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  refine ⟨B, hturn, ?_⟩
  apply rankOccurrenceCost_decreases_of_complement_turn m n hm hn hbound r hr hprev
    A B a v p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v'
      (by simpa only [hL, hR, List.append_assoc] using hAword) hB
      (by simpa only [hL, hR] using hmax) huN rfl hvword hcounted hlarge

end BurnsideX.Proof
