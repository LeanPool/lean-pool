/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonFaceReferenceRow

/-! # The value at a prescribed actual common reference row -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Prescribing the actual neighbour bits fixes the common reference
value, including missing-neighbour boundaries. -/
theorem rank_common_reference_value_at_row {m n N M : ℕ}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (i : Fin N) (j : Fin M) (base : Finset (Fin M))
    (hperiod : lengths i = otherLengths j)
    (hmarks : ∀ own : Bool, signedOcc (if own then {i} else ∅) i =
      otherSignedOcc (base ∆ (if own then {j} else ∅)) j)
    (reference : Bool × Bool)
    (hleft : ∀ k, k ⋖ j → (k ∈ base ↔ reference.1 = true))
    (hright : ∀ k, j ⋖ k → (k ∈ base ↔ reference.2 = true)) (own : Bool) :
    otherCost j reference.1 (if j ∈ base then !own else own) reference.2 =
      cost i false own false := by
  classical
  have hmask : base ∆ (if own then {j} else ∅) =
      if (if j ∈ base then !own else own) then insert j (base.erase j) else base.erase j := by
    apply Finset.ext
    intro k
    cases own <;> by_cases hj : j ∈ base <;> by_cases hk : k = j <;>
      simp [Finset.mem_symmDiff, hj, hk, Finset.erase_eq_of_notMem]
  have hrow := hOtherTables.represents j (if j ∈ base then !own else own)
    (base.erase j) reference.1 reference.2
    (by intro k hk; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩)
    (by
      intro k hk
      constructor
      · intro hmem; exact (hleft k hk).mp (Finset.mem_erase.mp hmem).2
      · intro hbit; exact Finset.mem_erase.mpr ⟨ne_of_lt hk.lt, (hleft k hk).mpr hbit⟩)
    (by
      intro k hk
      constructor
      · intro hmem; exact (hright k hk).mp (Finset.mem_erase.mp hmem).2
      · intro hbit; exact Finset.mem_erase.mpr ⟨ne_of_gt hk.lt, (hright k hk).mpr hbit⟩)
  have hold := hTables.represents i own ∅ false false (Finset.empty_subset _)
    (by intro k _; simp only [Finset.notMem_empty, Bool.false_eq_true])
    (by intro k _; simp only [Finset.notMem_empty, Bool.false_eq_true])
  calc
    _ = ((otherSignedOcc (base ∆ (if own then {j} else ∅)) j).2.1.length : ℚ) /
        (otherLengths j : ℚ) := by rw [hmask]; exact hrow.symm
    _ = ((signedOcc (if own then {i} else ∅) i).2.1.length : ℚ) / (lengths i : ℚ) := by
      rw [← hmarks own, hperiod]
    _ = _ := by simpa only [Finset.insert_empty] using hold

end BurnsideX.Proof
