/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationWordMasks

/-! # A nonconstant neighbour row changes an actual two-label body -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Unequal right-neighbour values have a literal body-length witness
at a corner supported on the observer's own label. -/
theorem rank_certification_right_row_ne_body_effect {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (i j : Fin N) (hji : j ⋖ i) (own : Bool)
    (hne : cost j false own false ≠ cost j false own true) :
    ∃ T : Finset (Fin N), T ⊆ {j} ∧ i ∉ T ∧
      (signedOcc T j).2.1.length ≠ (signedOcc (insert i T) j).2.1.length := by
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
  refine ⟨T, hsub, hi, ?_⟩
  intro hlen
  exact hne (by rw [← hzero', ← hone', hlen])

end BurnsideX.Proof
