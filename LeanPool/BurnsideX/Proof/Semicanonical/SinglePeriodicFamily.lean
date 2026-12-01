/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.FreeCapPeriodicOccurrence

/-! # The actual complete family has at most one label in a free-cap periodic word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem RankCertificationFamilyHypotheses.card_le_one_of_periodic_middle
    {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    (h : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (D P F a : FreeGroup (Fin m))
    (hword : A.toWord = D.toWord ++ P.toWord ++ F.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hF : IsPowerFreeModulo n (s - 1) 15 F)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hP : P.toWord <:+: (List.replicate K a.toWord).flatten) : N ≤ 1 := by
  obtain ⟨M, v, S, _, hunique⟩ := exists_maximal_middle_containing_all_long_occurrences
    m n hm hn hbound s hs hprev A D P F a hword hD hF ha K hP
  have hleft (j : Fin N) : (familyOcc ∅ j).1 = M := by
    have hj : j ∈ (Finset.univ : Finset (Fin N)) \ ∅ := by simp only [Finset.sdiff_empty,
      Finset.mem_univ]
    have hstage := h.stage ∅
    obtain ⟨J, hperiod⟩ := hstage.fractional j hj
    have hmax := hstage.maximal j hj
    rw [h.source] at hmax
    have hlong : 78 * (familyRoots ∅ j).toWord.length ≤ (familyOcc ∅ j).2.1.length := by
      rw [hstage.period_length j hj]
      exact (h.original_bounds j).1
    exact (hunique (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
      (familyRoots ∅ j) J hmax (hstage.relator j hj) hperiod hlong).1
  by_contra hN
  let j₀ : Fin N := ⟨0, by omega⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  have hlt := h.ordered (show j₀ < j₁ from (by change (0 : ℕ) < 1; omega))
  change (familyOcc ∅ j₀).1.length < (familyOcc ∅ j₁).1.length at hlt
  rw [hleft j₀, hleft j₁] at hlt
  exact lt_irrefl _ hlt

end BurnsideX.Proof
