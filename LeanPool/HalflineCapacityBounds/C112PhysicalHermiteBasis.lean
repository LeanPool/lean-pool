/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalBlockBinding
public import LeanPool.HalflineCapacityBounds.C112HermiteBasis

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open scoped InnerProductSpace

namespace C112.Hermite
open C112

/-- The literal full-line Hermite basis in the dimensionless physical
momentum coordinate u, through the source's x′ rescaling. -/
def physicalHermiteBasis : HilbertBasis ℕ ℂ FullLine :=
  HilbertBasis.ofRepr (inputScale.symm.trans actualHermiteBasis.repr)

@[simp] theorem physicalHermiteBasis_apply (n : ℕ) :
    physicalHermiteBasis n = inputScale (orbital n) := by
  rw [← (physicalHermiteBasis).repr_symm_single, physicalHermiteBasis]
  change inputScale (actualHermiteBasis.repr.symm _) = _
  rw [actualHermiteBasis.repr_symm_single, actualHermiteBasis_apply]

theorem physicalHermiteBasis_sameParity (m n : ℕ) (h : m % 2 = n % 2) :
    ⟪physicalHermiteBasis m, correctedBackflow (physicalHermiteBasis n)⟫_ℂ =
      -(1 / 2 : ℂ) * ⟪physicalHermiteBasis m, physicalHermiteBasis n⟫_ℂ := by
  have hi := (orthonormal_iff_ite.mp physicalHermiteBasis.orthonormal) m n
  rw [hi, physicalHermiteBasis_apply, physicalHermiteBasis_apply, correctedBackflow_sameParity
    m n h]
  split <;> ring

theorem physicalHermiteBasis_even_odd (j t : ℕ) :
    ⟪physicalHermiteBasis (2 * j), correctedBackflow (physicalHermiteBasis (2 * t + 1))⟫_ℂ =
      hermiteThreeAngleEntry j t := by
  rw [physicalHermiteBasis_apply, physicalHermiteBasis_apply, correctedBackflow_even_odd_entry]


end C112.Hermite
