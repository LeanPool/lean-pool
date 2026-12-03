/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed criterion family -/

@[expose] public section
namespace Freely290

/-- The representation implication of a packed residue criterion.
Its predicate and congruence proof can be computed before the implication is supplied. -/
class PackedCriterionFamily (B : ShiftTernary) (m mask : ℕ) : Prop where
  /-- The family used in this certificate. -/
  family : ∀ {n : ℕ}, packedNormResidueGood mask m (n : ℤ) = true →
    (Represents oneTwoFiveNeighborThirtySeven n ∨ Represents twoTwoThreeCrossThirtySeven n) →
    Represents B.toQuadraticForm' n

/-- The indexed forms or coordinate frames used in packed criterion from family. -/
def packedCriterionFromFamily (B : ShiftTernary) (m mask : ℕ)
    [h : PackedCriterionFamily B m mask] : DetSeventyFourLocalCriterion B m where
  good := packedNormResidueGood mask m
  congr x y he := by simp only [packedNormResidueGood,he]
  family := h.family

/-- A representation criterion supplies the family implication at its packed predicate. -/
theorem packedCriterionFamilyOf {B : ShiftTernary} {m mask : ℕ}
    (D : DetSeventyFourLocalCriterion B m)
    (hg : D.good = packedNormResidueGood mask m) : PackedCriterionFamily B m mask := by
  refine ⟨?_⟩
  intro n hn hr
  exact D.family (by simpa only [hg] using hn) hr

end Freely290
