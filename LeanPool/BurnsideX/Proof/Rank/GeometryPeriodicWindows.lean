/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryStageInterface
public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlap
public import LeanPool.BurnsideX.ART.Word.PeriodicWindows

/-! # Literal periodic-window localization -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Freely reduced displayed contexts compute the word of their group product. -/
theorem toWord_mul_pow_mul_of_reduced {m : ℕ} (L a R : FreeGroup (Fin m)) (N : ℕ)
    (hred : FreeGroup.IsReduced
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord)) :
    (L * a ^ N * R).toWord = L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord := by
  have hgroup : FreeGroup.mk
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) = L * a ^ N * R := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  rw [← hgroup, FreeGroup.toWord_mk, hred.reduce_eq]

/-- A different rank-periodic trace in a primitive periodic window
is confined to two end copies or three interior copies. This local statement
does not refer to the two original canonical end windows used in gluing. -/
theorem rank_fractional_trace_in_three_period_windows_without_measure (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (N : ℕ) (hN : 15 ≤ N) (hcan : L * a ^ N * R ∈ canonicalWords n r)
    (hred : FreeGroup.IsReduced
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord))
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1))
    (K : ℕ) (u : List (Fin m × Bool))
    (hperiod : u <:+: (List.replicate K b.toWord).flatten)
    (hu : u <:+: (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord)) :
    u <:+: L.toWord ++ (List.replicate 2 a.toWord).flatten ∨
      u <:+: (List.replicate 2 a.toWord).flatten ++ R.toWord ∨
      u <:+: (List.replicate 3 a.toWord).flatten := by
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hnotOld : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hrel⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hrel⟩⟩)
  have hword := toWord_mul_pow_mul_of_reduced L a R N hred
  have hmiddle : (List.replicate N a.toWord).flatten <:+:
      (L * a ^ N * R).toWord := ⟨L.toWord, R.toWord, hword.symm⟩
  have hcanPeriod := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨L * a ^ N * R, hcan, (flatten_replicate_prefix a.toWord hN).isInfix.trans hmiddle⟩
  have hcanPeriod' : IsCyclicallyCanonical n ((r + 1) - 1) a := by
    simpa only [Nat.add_sub_cancel] using hcanPeriod
  apply infix_two_end_windows_or_three_copies L.toWord a.toWord R.toWord u N (by omega) hu
  · intro hcopies
    exact not_two_periods_in_new_relator_power m n hm hn hbound (r + 1) (by omega)
      hprevCore a b ha hcanPeriod' hnot hb K (hcopies.trans hperiod)
  · intro hinside
    exact new_relator_overlap_lt_two_periods m n hm hn hbound (r + 1) (by omega)
      hprevCore a b ha hcanPeriod' hnot hb N K u hinside hperiod

/-- Retain the original threshold-specific interface; localization itself
needs no lower measure assumption. -/
theorem rank_fractional_trace_in_three_period_windows (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (N : ℕ) (hN : 15 ≤ N) (hcan : L * a ^ N * R ∈ canonicalWords n r)
    (hred : FreeGroup.IsReduced
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord))
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1))
    (K : ℕ) (u : List (Fin m × Bool))
    (hperiod : u <:+: (List.replicate K b.toWord).flatten)
    (hu : u <:+: (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord))
    (_hlong : ((n : ℚ) - 154) * b.toWord.length < (u.length : ℚ)) :
    u <:+: L.toWord ++ (List.replicate 2 a.toWord).flatten ∨
      u <:+: (List.replicate 2 a.toWord).flatten ++ R.toWord ∨
      u <:+: (List.replicate 3 a.toWord).flatten := by
  exact rank_fractional_trace_in_three_period_windows_without_measure m n hm hn hbound r hr
    triangles hprev a L R ha hnot N hN hcan hred b hb K u hperiod hu

end BurnsideX.Proof
