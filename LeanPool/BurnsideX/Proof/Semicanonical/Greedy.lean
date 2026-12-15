/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Existence
public import LeanPool.BurnsideX.Proof.Semicanonical.UnchangedTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.InteriorTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.NearTurn

/-!
# Greedy semicanonical existence from the actual occurrence cost

All four actual turn-output forms have cost estimates. Nonnegative cost and
unit descent give finite semicanonical chains from explicit preceding-rank laws.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A large maximal occurrence has an actual turn decreasing the cost by at
least one. Positive, interior, and near-boundary output cases are all proved. -/
theorem exists_rankTurn_decreasing_cost (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (μ : ℚ) (hμ : (n : ℚ) / 2 + 9 * 15 ≤ μ)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hlarge : HasLargeRankPower n r μ A) :
    ∃ B : FreeGroup (Fin m), IsRankTurn n r A B ∧
      rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  have hhalf : (0 : ℚ) ≤ (n : ℚ) / 2 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hbase : (78 : ℚ) ≤ (n : ℚ) / 2 + 9 * 15 :=
    (by norm_num : (78 : ℚ) ≤ 9 * 15).trans (by
      simpa only [zero_add] using add_le_add hhalf (le_refl ((9 : ℚ) * 15)))
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ := hlarge.exists_maximal_occurrence
    m n hm hn hbound r hr hprev μ ((by norm_num : (16 : ℚ) ≤ 78).trans (hbase.trans hμ)) A
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  have hapos : (0 : ℚ) < a.toWord.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hane)
  have hlarge' : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length :=
    hμ.trans_lt ((lt_div_iff₀ hapos).mpr hmeasure)
  have hcounted : (78 : ℚ) * a.toWord.length ≤ u.length :=
    (mul_le_mul_of_nonneg_right (hbase.trans hμ) (Nat.cast_nonneg _)).trans hmeasure.le
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ := PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  by_cases hk : n + 15 ≤ k
  · exact exists_decreasing_unchanged_rank_turn m n hm hn hbound r hr hprev A hA L u R hmax
      a ha k b hb hdecomp hk hlarge'
  · by_cases hhi : u.length ≤ (n - 30) * a.toWord.length
    · exact exists_decreasing_interior_rank_turn m n hm hn hbound r hr hprev A hA L u R hmax
        a ha k b hb hbshort hdecomp hcounted hlarge' hhi
    · exact exists_decreasing_near_rank_turn m n hm hn hbound r hr hprev A hA L u R hmax
        a ha K k b hb hbshort hu hdecomp (by omega) (by omega) hcounted hlarge'

/-- The actual nonnegative cost and proved one-turn estimate give the paper's
finite semicanonical chain in the same rank-r quotient class. -/
theorem exists_semicanonical_rankTurn_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (μ : ℚ) (hμ : (n : ℚ) / 2 + 9 * 15 ≤ μ)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r μ B ∧ Relation.ReflTransGen (IsRankTurn n r) A B ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) B =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A := by
  apply exists_semicanonical_chain_of_decreasing_turns (hprev (r - 1) le_rfl)
    μ (rankOccurrenceCost n r) (fun X _ => rankOccurrenceCost_nonneg n r (by omega) hr X)
    (fun X hX hbad => exists_rankTurn_decreasing_cost m n hm hn hbound r hr hprev μ hμ X hX hbad)
    A hA

end BurnsideX.Proof
