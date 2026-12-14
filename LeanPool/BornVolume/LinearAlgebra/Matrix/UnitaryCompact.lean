/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Algebra.Star.Unitary

/-!
# Compactness and measurability of the matrix unitary group

`Matrix.unitaryGroup ι ℂ` is compact: it is closed in `Matrix ι ι ℂ` (`isClosed_unitary`) and
bounded (each entry has modulus at most `1`, because the columns are unit vectors), and
`Matrix ι ι ℂ` is a finite-dimensional normed space, hence proper. It is a topological group by
Mathlib's `Topology/Algebra/Star/Unitary.lean`. This file also gives it the Borel σ-algebra of
its subspace topology, which is what Mathlib's Haar measure needs.

## Main results

- `Matrix.UnitaryGroup.val_norm_apply_le_one`, `Matrix.UnitaryGroup.val_norm_le_one`: entry and
  elementwise-norm bounds.
- `Matrix.UnitaryGroup.instCompactSpace`, `instMeasurableSpace`, `instBorelSpace`.
-/

@[expose] public section

open scoped Matrix.Norms.Elementwise

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a unitary matrix `A`, the sum of squared moduli of any column
equals 1. This is the j-th diagonal entry of `star A * A = 1`. -/
lemma sum_norm_sq_col (A : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ k : ι, ‖A.val k j‖ ^ 2 = 1 := by
  -- Start from the unitarity identity `star A.val * A.val = 1`.
  have h_unit : (star A.val : Matrix ι ι ℂ) * A.val
                  = (1 : Matrix ι ι ℂ) :=
    Unitary.coe_star_mul_self A
  -- Evaluate at (j, j): the (j,j) entry equals 1.
  have h_jj : ((star A.val : Matrix ι ι ℂ) * A.val) j j = 1 := by
    rw [h_unit, Matrix.one_apply_eq]
  -- Expand the matrix product:
  --   ∑ k, (star A.val) j k * A.val k j = 1.
  rw [Matrix.mul_apply] at h_jj
  -- Use Matrix.star_apply : (star M) j k = star (M k j), so the LHS
  -- becomes ∑ k, star (A.val k j) * A.val k j.
  -- For complex numbers, star z * z = ↑(‖z‖²) (as a complex coercion of a real).
  have h_eq : ∀ k : ι,
      (star A.val : Matrix ι ι ℂ) j k * A.val k j
        = ((‖A.val k j‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [Matrix.star_apply]
    exact_mod_cast Complex.conj_mul' (A.val k j)
  rw [Finset.sum_congr rfl (fun k _ => h_eq k)] at h_jj
  -- Now h_jj : (∑ k, ↑(‖A.val k j‖^2 : ℝ) : ℂ) = 1
  -- Push the cast: ↑(∑ ‖A k j‖²) = 1, so ∑ ‖A k j‖² = 1.
  rw [← Complex.ofReal_sum] at h_jj
  exact_mod_cast h_jj

/-- Each entry of a unitary matrix has modulus ≤ 1. Follows from
`sum_norm_sq_col`: `‖A_ij‖² ≤ ∑_k ‖A_kj‖² = 1`. -/
lemma val_norm_apply_le_one (A : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖A.val i j‖ ≤ 1 := by
  have h_sum : ∑ k : ι, ‖A.val k j‖ ^ 2 = 1 := sum_norm_sq_col A j
  have h_i_le : ‖A.val i j‖ ^ 2 ≤ ∑ k, ‖A.val k j‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖A.val k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h_sum] at h_i_le
  -- h_i_le : ‖A.val i j‖² ≤ 1
  have h_nn : 0 ≤ ‖A.val i j‖ := norm_nonneg _
  nlinarith

/-- The L∞-elementwise matrix norm of a unitary matrix is ≤ 1. -/
lemma val_norm_le_one (A : Matrix.unitaryGroup ι ℂ) :
    ‖A.val‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  exact fun i j => val_norm_apply_le_one A i j

/-- The unitary group is bounded as a subset of `Matrix ι ι ℂ`. -/
lemma isBounded_underlyingSet :
    Bornology.IsBounded
      (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  refine Metric.isBounded_iff.mpr ⟨2, ?_⟩
  rintro A hA B hB
  rw [dist_eq_norm]
  calc ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
    _ ≤ 1 + 1 := add_le_add (val_norm_le_one ⟨A, hA⟩) (val_norm_le_one ⟨B, hB⟩)
    _ = 2 := by norm_num

/-- The unitary group is closed in `Matrix ι ι ℂ`.
Mathlib generic via `isClosed_unitary` (requires T1 ambient, ContinuousStar,
ContinuousMul — all satisfied for `Matrix _ _ ℂ`). -/
lemma isClosed_underlyingSet :
    IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
  isClosed_unitary

/-- The matrix unitary group is compact.

Routes through `Metric.isCompact_iff_isClosed_isBounded` on the
finite-dim normed `Matrix ι ι ℂ` (proper via
`FiniteDimensional.proper_rclike`), discharging `IsClosed` via
`isClosed_underlyingSet` and `IsBounded` via `isBounded_underlyingSet`. -/
instance instCompactSpace : CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  have : ProperSpace (Matrix ι ι ℂ) :=
    FiniteDimensional.proper_rclike ℂ _
  have h_compact :
      IsCompact ((Matrix.unitaryGroup ι ℂ : Submonoid _) :
        Set (Matrix ι ι ℂ)) :=
    Metric.isCompact_of_isClosed_isBounded
      isClosed_underlyingSet isBounded_underlyingSet
  exact isCompact_iff_compactSpace.mp h_compact

/-- The matrix unitary group carries the Borel σ-algebra induced from
its subspace topology. -/
noncomputable instance instMeasurableSpace :
    MeasurableSpace (Matrix.unitaryGroup ι ℂ) :=
  borel _

instance instBorelSpace : BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩

end Matrix.UnitaryGroup
