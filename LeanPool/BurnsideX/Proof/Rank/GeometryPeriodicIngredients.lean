/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicNoInteriorOutputCuts
public import LeanPool.BurnsideX.Proof.Rank.PeriodicInteriorOutputCuts
public import LeanPool.BurnsideX.Proof.Powers.CyclicPowerOccurrence
public import LeanPool.BurnsideX.Proof.Powers.CyclicContexts
public import LeanPool.BurnsideX.Proof.Rank.GeometryMixedWinnerRun

/-! # Positioned periodic windows and actual winner outputs

This is the next shared periodic frontier. The domain-alignment statement is
explicitly eventual and restricted to one fixed-context family. It does not
upgrade winner agreement to every word in the working mu band.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Higher, the positioned periodic-window argument. The SAME literal long
fractional word in the mixed window occurs in an original end window. Its
rank period, phase and measure have not been replaced by a length estimate. -/
theorem rank_large_mixed_period_in_original_window
    (a L₁ R₁ L₂ R₂ : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (hred₁ : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced
      (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (_hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n (r + 1))
    (_hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n (r + 1))
    (N : ℕ) (hN : 15 ≤ N)
    (hmixed : L₁ * a ^ N * R₂ ∈ canonicalWords n r)
    (hred : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord))
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1))
    (K : ℕ) (u : List (Fin m × Bool))
    (hperiod : u <:+: (List.replicate K b.toWord).flatten)
    (hu : u <:+: (L₁ * a ^ N * R₂).toWord)
    (hlong : ((n : ℚ) - 154) * b.toWord.length < (u.length : ℚ)) :
    u <:+: (L₁ * a ^ 15 * R₁).toWord ∨
      u <:+: (L₂ * a ^ 15 * R₂).toWord := by
  have hword := toWord_mul_pow_mul_of_reduced L₁ a R₂ N hred
  have hword₁ := toWord_mul_pow_mul_of_reduced L₁ a R₁ 15 hred₁
  have hword₂ := toWord_mul_pow_mul_of_reduced L₂ a R₂ 15 hred₂
  have hwhere := rank_fractional_trace_in_three_period_windows m n hm hn hbound r hr
    triangles hprev a L₁ R₂ ha hnot N hN hmixed hred b hb K u hperiod
      (by rwa [hword] at hu) hlong
  have hsplit₂ : (List.replicate 15 a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate 13 a.toWord).flatten := by
    rw [show 15 = 2 + 13 by omega, List.replicate_add, List.flatten_append]
  have hsplit₂' : (List.replicate 15 a.toWord).flatten =
      (List.replicate 13 a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten := by
    rw [show 15 = 13 + 2 by omega, List.replicate_add, List.flatten_append]
  have hsplit₃ : (List.replicate 15 a.toWord).flatten =
      (List.replicate 3 a.toWord).flatten ++ (List.replicate 12 a.toWord).flatten := by
    rw [show 15 = 3 + 12 by omega, List.replicate_add, List.flatten_append]
  rcases hwhere with hleft | hright | hmiddle
  · apply Or.inl
    rw [hword₁, hsplit₂]
    exact hleft.trans ⟨[], (List.replicate 13 a.toWord).flatten ++ R₁.toWord,
      by simp only [List.nil_append, List.append_assoc]⟩
  · apply Or.inr
    rw [hword₂, hsplit₂']
    exact hright.trans ⟨L₂.toWord ++ (List.replicate 13 a.toWord).flatten, [],
      by simp only [List.append_nil, List.append_assoc]⟩
  · apply Or.inl
    rw [hword₁, hsplit₃]
    exact hmiddle.trans ⟨L₁.toWord, (List.replicate 12 a.toWord).flatten ++ R₁.toWord,
      by simp only [List.append_assoc]⟩

include hm hn hbound hr hprev in
/-- Higher, all deciding certification windows in the mixed word are inherited
from the two original canonical windows or their shared periodic interior.
This is an actual self-output of the fixed-sequence winner process. -/
theorem rank_mixed_period_self_winner
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (a L₁ R₁ L₂ R₂ : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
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
    IsRankWinnerOutput n (r + 1) (L₁ * a ^ N * R₂) (L₁ * a ^ N * R₂) := by
  classical
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L₁ * a ^ N * R₂) :=
    fun h => hscan (h.mono_threshold (by linarith))
  obtain ⟨B, houtput⟩ := hlaws.exists_output _
    (by simpa only [Nat.add_sub_cancel] using hmixed) hmu
  obtain ⟨_, _, J, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
    familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
    sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum,
    corners, choice, hRun, hB⟩ := (isRankWinnerOutput_iff n (r + 1) _ B).mp houtput
  have hprevS : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles :=
    fun i hi => hprev i (by omega)
  have hfalse := rank_mixed_period_run_choice_false m n hm hn hbound (r + 1)
    (by omega) triangles hprevS (L₁ * a ^ N * R₂)
      (by simpa only [Nat.add_sub_cancel] using hmixed) hscan hnormal
      a L₁ R₁ L₂ R₂ N hN ha hnot hred₁ hred₂ hcan₁ hcan₂ rfl hred
      J lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice hRun
  have hmask : Finset.univ.filter (fun i : Fin J => choice i.val = true) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hbit
    rw [hfalse i] at hbit
    cases hbit
  have hBeq : B = L₁ * a ^ N * R₂ := by rw [hB, hmask, hRun.family.source]
  rwa [hBeq] at houtput

end BurnsideX.Proof
