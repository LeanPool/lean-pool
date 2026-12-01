/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Actual processed rows and their thirty-one-period reserve -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include h

/-- Every actual corner is represented by a row of its own signed
orientation. Erasing the own label fixes its two neighbour bits. -/
theorem RankCertificationMeasureTablesHypotheses.exists_row_at_corner
    (T : Finset (Fin N)) (j : Fin N) :
    ∃ l q : Bool, ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) =
      cost j l (if j ∈ T then true else false) q := by
  classical
  let S := T.erase j
  let l : Bool := if ∃ k : Fin N, k ⋖ j ∧ k ∈ S then true else false
  let q : Bool := if ∃ k : Fin N, j ⋖ k ∧ k ∈ S then true else false
  have hsub : S ⊆ Finset.univ.erase j := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
  have hmask : (if (if j ∈ T then true else false) then insert j S else S) = T := by
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte, S, Finset.insert_erase hj]
    · simp [hj, S]
  have hrow := h.represents j (if j ∈ T then true else false) S l q hsub
  rw [hmask] at hrow
  refine ⟨l, q, hrow ?_ ?_⟩
  · intro k hkj
    constructor
    · intro hk
      simpa [l] using (show ∃ a : Fin N, a ⋖ j ∧ a ∈ S from ⟨k, hkj, hk⟩)
    · intro hl
      have hex : ∃ a : Fin N, a ⋖ j ∧ a ∈ S := by simpa [l] using hl
      obtain ⟨a, haj, ha⟩ := hex
      have hka : k = a := hkj.unique_left haj
      simpa only [hka] using ha
  · intro k hjk
    constructor
    · intro hk
      simpa [q] using (show ∃ a : Fin N, j ⋖ a ∧ a ∈ S from ⟨k, hjk, hk⟩)
    · intro hq
      have hex : ∃ a : Fin N, j ⋖ a ∧ a ∈ S := by simpa [q] using hq
      obtain ⟨a, hja, ha⟩ := hex
      have hka : k = a := hjk.unique_right hja
      simpa only [hka] using ha

/-- An original row bounded by n-123 leaves more than 93 periods on its
opposite side, and the strict diameter 62 leaves more than 31 in every row. -/
theorem RankCertificationMeasureTablesHypotheses.processed_cost_gt_thirtyone
    (j : Fin N) (hsmall : cost j false false false ≤ (n : ℚ) - 123)
    (l q : Bool) : 31 < cost j l true q := by
  have hbudget := (h.complement_budget j false false).1
  have hdiameter := (h.diameter j true l q false false).2
  linarith

/-- The numerical reserve bounds the SAME actual processed occurrence,
independently of which other labels have already been turned. -/
theorem RankCertificationMeasureTablesHypotheses.processed_length_gt_thirtyone
    (j : Fin N) (hsmall : cost j false false false ≤ (n : ℚ) - 123)
    (T : Finset (Fin N)) (hj : j ∈ T) :
    31 * lengths j < (signedOcc T j).2.1.length := by
  obtain ⟨l, q, hrow⟩ := h.exists_row_at_corner T j
  simp only [hj, ↓reduceIte] at hrow
  have hbound := h.processed_cost_gt_thirtyone j hsmall l q
  rw [← hrow] at hbound
  have hmul := (lt_div_iff₀ (by exact_mod_cast h.period_pos j :
    (0 : ℚ) < lengths j)).mp hbound
  exact_mod_cast hmul

end

end BurnsideX.Proof
