/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Relation.ForcedPrefix
public import LeanPool.BurnsideX.Proof.Semicanonical.DominantPreparationTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.DominantSeamOtherOccurrences
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationTermination
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Matching preparation histories before their common bounded fork -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The wide auxiliary band leaves forty-six and a half periods below the bound on
the common preparation fork. -/
theorem preparation_wide_band_add_le {n : ℕ} (hn : 491 ≤ n) {κ : ℚ}
    (hκ : κ ≤ (n : ℚ) / 2 + 77) : κ + 46 + 1 / 2 ≤ (n : ℚ) - 122 :=
  auxiliary_preparation_wide_source_reserve_le ((Nat.le_add_right 491 0).trans hn) hκ

/-- Two actual preparation histories for the same input product have a
common mu-bounded word, followed by directed high paths to both endpoints.
The reserve uses the bound on the original factors; the two terminal
preparation bands are supplied independently. -/
theorem exists_common_bounded_fork_of_product_preparations_of_budgets
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ μ : ℚ) (hmin : 94 ≤ κ) (hreserve : κ + 46 + 1 / 2 ≤ μ)
    (η η' : ℚ) (hκη : κ ≤ η) (hκη' : κ ≤ η')
    (hη : η + 46 ≤ μ) (hη' : η' + 46 ≤ μ)
    (hcontinue : κ + 46 ≤ (n : ℚ) - 46)
    {A B p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s η A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n s η' A B p' q' X' C' L' Q' R' U' V') :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s μ Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C' := by
  have hκ32 : (32 : ℚ) ≤ κ :=
    (Nat.cast_le.mpr (Nat.le_add_right 32 62)).trans hmin
  have h1546 : (15 : ℚ) ≤ 46 := Nat.cast_le.mpr (Nat.le_add_right 15 31)
  have h139 : (139 : ℚ) ≤ κ + 46 := calc
    (139 : ℚ) ≤ 140 := Nat.cast_le.mpr (Nat.le_succ 139)
    _ = 94 + 46 := Nat.cast_add 94 46
    _ ≤ κ + 46 := add_le_add hmin le_rfl
  have hθ (ζ : ℚ) (hκζ : κ ≤ ζ) (N k : ℕ) :
      κ + 46 ≤ (if k + 1 < N then (n : ℚ) - 46 else ζ + 46) := by
    by_cases hk : k + 1 < N
    · rw [ite_eq_left hk]
      exact hcontinue
    · rw [ite_eq_right hk]
      exact add_le_add hκζ le_rfl
  obtain ⟨N, F, P, M, S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    hstates, hfree, hsteps⟩ := h.selected_run
  obtain ⟨N', F', P', M', S', hF'₀, _hP'₀, _hS'₀, hFN', _hPN', _hMN', _hSN',
    _hstates', _hfree', hsteps'⟩ := h'.selected_run
  obtain ⟨e₁, e₂, e₃, hreal⟩ := h.old_triangle
  obtain ⟨_htri, hleft, hright, _hred, _hword⟩ :=
    (triangleRealizes_iff n (s - 1) A B p q X e₁ e₂ e₃).mp hreal
  have hpA : p.toWord <+: A.toWord :=
    ⟨e₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hqB : q.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ e₂.toWord, hright.symm⟩
  have hN : ¬HasLargeRankPower n s μ (F N) := by
    rw [hFN]
    exact fun hlarge => h.bounded (hlarge.mono_threshold hη)
  have hN' : ¬HasLargeRankPower n s μ (F' N') := by
    rw [hFN']
    exact fun hlarge => h'.bounded (hlarge.mono_threshold hη')
  obtain ⟨k, hk, hk', heq, hsmall⟩ := exists_common_stopping_index F F' N N'
    (fun W => ¬HasLargeRankPower n s μ W)
    (hF₀.trans hF'₀.symm) hN hN' (by
      intro i hi hi' hbad heq
      have hlarge : HasLargeRankPower n s μ (F i) := Classical.not_not.mp hbad
      obtain ⟨_hcan, _hword, hprefix, hsuffix, _hmiddle⟩ := hstates i (Nat.le_of_lt hi)
      have hP := not_hasLargeRankPower_of_infix hA (hprefix.trans hpA).isInfix
      have hS := not_hasLargeRankPower_of_infix hB (hsuffix.trans hqB).isInfix
      have hstep := hsteps i hi
      have hstep' := hsteps' i hi'
      rw [← heq] at hstep'
      exact hstep.target_eq_of_large_source_and_turn_above_seam_allowance hm hn hbound hs hprev κ μ
        _ _ hκ32 hreserve (hθ η hκη N i)
        ((add_le_add le_rfl h1546).trans (hθ η' hκη' N' i))
        hstep'.measured hP hS (hfree i hi) hlarge)
  have hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) (F k) (F N) :=
    reflTransGen_of_finite_history F N (fun i hi =>
    (hsteps i hi).measured.mono_threshold (h139.trans (hθ η hκη N i))) k hk
  have hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) (F' k) (F' N') :=
    reflTransGen_of_finite_history F' N' (fun i hi =>
    (hsteps' i hi).measured.mono_threshold (h139.trans (hθ η' hκη' N' i))) k hk'
  exact ⟨F k, (hstates k hk).1, hsmall,
    by simpa only [hFN] using hpath,
    by simpa only [← heq, hFN'] using hpath'⟩

/-- The current wide band supplies the independent factor reserve and
terminal budgets for two actual preparation histories. -/
theorem exists_common_bounded_fork_of_product_preparations_with_bands
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    (η η' : ℚ) (hκη : κ ≤ η) (hκη' : κ ≤ η')
    (hη : η ≤ (n : ℚ) / 2 + 77) (hη' : η' ≤ (n : ℚ) / 2 + 77)
    {A B p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s η A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n s η' A B p' q' X' C' L' Q' R' U' V') :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 122) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C' := by
  have hreserve : κ + 46 + 1 / 2 ≤ (n : ℚ) - 122 :=
    preparation_wide_band_add_le hbound hmax
  have hEnd (ζ : ℚ) (hζ : ζ ≤ (n : ℚ) / 2 + 77) : ζ + 46 ≤ (n : ℚ) - 122 :=
    (le_add_of_nonneg_right (div_nonneg zero_le_one zero_le_two)).trans
      (preparation_wide_band_add_le hbound hζ)
  have hcontinue : κ + 46 ≤ (n : ℚ) - 46 :=
    (hEnd κ hmax).trans
      (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_add_right 46 76)) _)
  exact exists_common_bounded_fork_of_product_preparations_of_budgets hm hn hbound hs hprev
    κ ((n : ℚ) - 122) hmin hreserve η η' hκη hκη' (hEnd η hη) (hEnd η' hη')
    hcontinue hA hB h h'

/-- Two actual preparation histories for the same input product have a
common mu-bounded word, followed by directed high paths to both endpoints.
Their earlier, possibly unbounded words are compared by forced seam turns. -/
theorem exists_common_bounded_fork_of_product_preparations
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    {A B p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s κ A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n s κ A B p' q' X' C' L' Q' R' U' V') :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 122) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C' := by
  exact exists_common_bounded_fork_of_product_preparations_with_bands hm hn hbound hs hprev
    κ hmin hmax κ κ le_rfl le_rfl hmax hmax hA hB h h'

end BurnsideX.Proof
