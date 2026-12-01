/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationWordMasks

/-! # Two-label cap effects witnessed by unequal actual profile rows -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include hSigned hTables

/-- Unequal left-neighbour rows are witnessed by an actual
one-sided cap-length effect in a two-label corner. No mutual interaction
or physical tie independence is inferred from the scalar difference. -/
theorem rank_certification_left_row_ne_cap_effect (i j : Fin N) (hij : i ⋖ j)
    (own : Bool) (hne : cost j false own false ≠ cost j true own false) :
    ∃ T : Finset (Fin N), T ⊆ {j} ∧ i ∉ T ∧
      ((signedLeft T j).length ≠ (signedLeft (insert i T) j).length ∨
        (signedRight T j).length ≠ (signedRight (insert i T) j).length) := by
  classical
  let T : Finset (Fin N) := if own then {j} else ∅
  have hi : i ∉ T := by cases own <;> simp [T, ne_of_lt hij.lt]
  have hsub : T ⊆ {j} := by cases own <;> simp [T]
  have hzero := hTables.represents j own ∅ false false (Finset.empty_subset _)
    (by intro k hk; simp) (by intro k hk; simp)
  have hone := hTables.represents j own {i} true false
    (by
      intro k hk
      have hki : k = i := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_erase.mpr ⟨ne_of_lt hij.lt, Finset.mem_univ i⟩)
    (by
      intro k hk
      have hki : k = i := hk.unique_left hij
      simp only [Finset.mem_singleton, hki, iff_self])
    (by
      intro k hk
      have hki : k ≠ i := ne_of_gt (hij.lt.trans hk.lt)
      simp only [Finset.mem_singleton, hki, Bool.false_eq_true, iff_self])
  have hcorner : (if own then insert j ({i} : Finset (Fin N)) else {i}) = insert i T := by
    cases own <;> simp [T, Finset.pair_comm]
  have hzero' : ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) =
      cost j false own false := by
    simpa only [T, Finset.insert_empty] using hzero
  have hone' : ((signedOcc (insert i T) j).2.1.length : ℚ) / (lengths j : ℚ) =
      cost j true own false := by simpa only [hcorner] using hone
  have hlengthNe : (signedOcc T j).2.1.length ≠ (signedOcc (insert i T) j).2.1.length := by
    intro hlen
    apply hne
    rw [← hzero', ← hone', hlen]
  have hBefore := congrArg List.length (hSigned.core_decomposition T j)
  have hAfter := congrArg List.length (hSigned.core_decomposition (insert i T) j)
  have hjiNe : j ≠ i := ne_of_gt hij.lt
  simp only [List.length_append] at hBefore
  simp only [Finset.mem_insert, hjiNe, false_or, List.length_append] at hAfter
  refine ⟨T, hsub, hi, ?_⟩
  by_cases hleft : (signedLeft T j).length = (signedLeft (insert i T) j).length
  · right
    intro hright
    exact hlengthNe (by omega)
  · exact Or.inl hleft

/-- Unequal right-neighbour rows are witnessed by an actual
one-sided cap-length effect in a two-label corner. No mutual interaction
or physical tie independence is inferred from the scalar difference. -/
theorem rank_certification_right_row_ne_cap_effect (i j : Fin N) (hji : j ⋖ i)
    (own : Bool) (hne : cost j false own false ≠ cost j false own true) :
    ∃ T : Finset (Fin N), T ⊆ {j} ∧ i ∉ T ∧
      ((signedLeft T j).length ≠ (signedLeft (insert i T) j).length ∨
        (signedRight T j).length ≠ (signedRight (insert i T) j).length) := by
  classical
  let T : Finset (Fin N) := if own then {j} else ∅
  have hi : i ∉ T := by cases own <;> simp [T, ne_of_gt hji.lt]
  have hsub : T ⊆ {j} := by cases own <;> simp [T]
  have hzero := hTables.represents j own ∅ false false (Finset.empty_subset _)
    (by intro k hk; simp) (by intro k hk; simp)
  have hone := hTables.represents j own {i} false true
    (by
      intro k hk
      have hki : k = i := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_erase.mpr ⟨ne_of_gt hji.lt, Finset.mem_univ i⟩)
    (by
      intro k hk
      have hki : k ≠ i := ne_of_lt (hk.lt.trans hji.lt)
      simp only [Finset.mem_singleton, hki, Bool.false_eq_true, iff_self])
    (by
      intro k hk
      have hki : k = i := hk.unique_right hji
      simp only [Finset.mem_singleton, hki, iff_self])
  have hcorner : (if own then insert j ({i} : Finset (Fin N)) else {i}) = insert i T := by
    cases own <;> simp [T, Finset.pair_comm]
  have hzero' : ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) =
      cost j false own false := by
    simpa only [T, Finset.insert_empty] using hzero
  have hone' : ((signedOcc (insert i T) j).2.1.length : ℚ) / (lengths j : ℚ) =
      cost j false own true := by simpa only [hcorner] using hone
  have hlengthNe : (signedOcc T j).2.1.length ≠ (signedOcc (insert i T) j).2.1.length := by
    intro hlen
    apply hne
    rw [← hzero', ← hone', hlen]
  have hBefore := congrArg List.length (hSigned.core_decomposition T j)
  have hAfter := congrArg List.length (hSigned.core_decomposition (insert i T) j)
  have hjiNe : j ≠ i := ne_of_lt hji.lt
  simp only [List.length_append] at hBefore
  simp only [Finset.mem_insert, hjiNe, false_or, List.length_append] at hAfter
  refine ⟨T, hsub, hi, ?_⟩
  by_cases hleft : (signedLeft T j).length = (signedLeft (insert i T) j).length
  · right
    intro hright
    exact hlengthNe (by omega)
  · exact Or.inl hleft

end

end BurnsideX.Proof
