/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorNormalizationIngredients
public import LeanPool.BurnsideX.Proof.Rank.GeometryPeriodicIngredients
public import LeanPool.BurnsideX.Proof.Rank.PeriodicTwoPassNormalization

/-! # Periodic certification locality, shared with the power branch

The two locality conclusions are developed in the same frontier unit. One
transfers existing winner choices across a mixed periodic window; the other
normalizes a whole fixed-context periodic family uniformly. Neither assumes
new-rank gluing, prefix triangles, or a new-rank power theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, the quantitative part of `scan_changing_power_subword`.
Preceding-rank gluing supplies canonical membership and reducedness separately.
The output excludes large powers by locating them in a left end, right end,
or three-period interior; the sharp canonical bound is an explicit input. -/
theorem rank_mixed_period_bound_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (L₁ R₁ L₂ R₂ : FreeGroup (Fin m))
    (hred₁ : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced
      (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n (r + 1))
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n (r + 1))
    (N : ℕ) (hN : 15 ≤ N)
    (hmixed : L₁ * a ^ N * R₂ ∈ canonicalWords n r)
    (hred : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)) :
    ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 154) (L₁ * a ^ N * R₂) := by
  intro hlarge
  obtain ⟨b, hbprim, hbcyc, hb, K, u, hperiod, hu, hlong⟩ :=
    (hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 154) _).mp hlarge
  have hwhere := rank_large_mixed_period_in_original_window m n hm hn hbound r hr
    triangles hprev a L₁ R₁ L₂ R₂ ha hnot hred₁ hred₂ hcan₁ hcan₂ N hN
    hmixed hred b hb K u hperiod hu hlong
  have hthreshold : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 154 := by
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    linarith only [hnQ]
  rcases hwhere with hleft | hright
  · apply hset.bounded _ hcan₁
    exact ((hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 154) _).mpr
      ⟨b, hbprim, hbcyc, hb, K, u, hperiod, hleft, hlong⟩).mono_threshold hthreshold
  · apply hset.bounded _ hcan₂
    exact ((hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 154) _).mpr
      ⟨b, hbprim, hbcyc, hb, K, u, hperiod, hright, hlong⟩).mono_threshold hthreshold

/-- Higher, periodic certification/context locality in the gluing case.
Every deciding context in the mixed word comes from one of its two canonical
end windows, or a periodic interior shared by them. Thus it is already a
winner. This statement asserts a fixed point, not an assumed canonical set
closure or a new global realization. -/
theorem rank_periodic_fixed_point_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (L₁ R₁ L₂ R₂ : FreeGroup (Fin m))
    (hred₁ : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced
      (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n (r + 1))
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n (r + 1))
    (N : ℕ) (hN : 15 ≤ N)
    (hmixed : L₁ * a ^ N * R₂ ∈ canonicalWords n r)
    (hred : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord))
    (hscan : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 154) (L₁ * a ^ N * R₂)) :
    rankCanonicalForm n (r + 1) (L₁ * a ^ N * R₂) = L₁ * a ^ N * R₂ := by
  have hwinner := rank_mixed_period_self_winner m n hm hn hbound r hr triangles hprev
    hnormal a L₁ R₁ L₂ R₂ ha hnot hred₁ hred₂ hcan₁ hcan₂ N hN hmixed hred hscan
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  exact rankCanonicalForm_eq_winner_output_of_margin_succ m n hm hn hbound r hr
    triangles hprev hlaws hnormal _ _ hmixed hscan hwinner

/-- Higher, the uniform fixed-context `periodic_can_subword` statement shared
with the bounded-power branch. All exponents beyond ONE common onset are
controlled; the resulting period and caps are chosen before that exponent.
The input period is primitive here. Consumers with a proper power must make
their primitive-root sampling and regrouping explicit. -/
theorem exists_rank_periodic_normalization_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (Nbase : ℕ) (hbase : 15 ≤ Nbase)
    (hscan : ∀ N, Nbase ≤ N →
      FreeGroup.IsReduced (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) ∧
        L * a ^ N * R ∈ canonicalWords n r ∧
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ N * R)) :
    ∃ b : FreeGroup (Fin m), ∃ γ N₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      IsConj
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) a)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) b) ∧
      ∀ N, N₀ ≤ N → (rankCanonicalForm n (r + 1) (L * a ^ N * R)).toWord =
        W.toWord ++ (List.replicate (N - γ) b.toWord).flatten ++ Z.toWord := by
  exact exists_periodic_normalization_of_two_actual_winner_passes
    m n hm hn hbound r hr triangles hprev hnormal a L R ha hnot Nbase hbase hscan

end BurnsideX.Proof
