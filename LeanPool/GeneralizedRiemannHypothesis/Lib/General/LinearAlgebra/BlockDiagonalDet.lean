/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.PsiBasic

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `sq_le_norm_det_blockDiagPart` adapts `Matrix.IsHermitian.det_abs` from
-- `Mathlib/Analysis/Matrix/Order.lean`.

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: |det| of the block diagonal part of g in U(p,q) is at least (‖g‖/2)². -/

@[expose] public section

namespace GRH

open Matrix Norms.L2Operator ComplexOrder MatrixOrder CStarAlgebra Finset Real Unitary Complex U
  CStarRing Sgn
variable {n} [Fintype.{0} n] {ε} (σ) (g : @USign n _ ε)

lemma norm_det_blockDiagPart : ‖(blockDiagPart ε g).det‖ = ‖principalMinor g (ε · =
  σ)‖ ^ 2 := by rw [twoBlockTriangular_det₀ _ (ε · =
  σ), (_ : _ * _ = principalMinor g (ε · = σ) * principalMinor g (ε · ≠ σ)),
  principalMinor_compl] <;> congr 2 <;> aesop (add simp [blockDiagPart, sq])

@[simp] lemma U.principalMinor_sign_ne_zero : principalMinor g (ε · = σ) ≠ 0 :=
  (by simpa [·] using norm_det_blockDiagPart σ g)

lemma sq_le_norm_det_blockDiagPart [Nonempty n] :
  (‖g.val.val‖ / 2) ^ 2 ≤ ‖(blockDiagPart ε g).det‖ := by
  have ⟨k, z, hz, _⟩ := exists_polar g
  have := (cosh_log <| hz.eigenvalues_pos ·)
  have block : blockDiagPart ε z = hz.1.cfc fun x ↦ 2⁻¹ * (x + x⁻¹) := by
    rw [← hz.1.cfc_eq, cfc_const_mul .., cfc_add .., cfc_id' .., cfc_inv_id _]
    simp [blockDiagPart_eq, inv_mat, hz.1.eq, ← ext_iff]
  simp_all only [Set.mem_range, Subtype.exists, Subgroup.coe_mul, Units.val_mul, mem_iff, star,
    ← maxCompactU.coe_inv, isUnit_iff_ne_zero, ne_eq, GeneralLinearGroup.det_ne_zero,
    not_false_eq_true, nonsing_inv_mul, one_classical, mul_nonsing_inv, and_self,
    norm_mem_unitary_mul, ← mem_maxCompactU, SetLike.coe_mem, blockDiagPart_mul,
    IsHermitian.cfc, coe_algebraMap, det_mul, det_map, det_diagonal, Function.comp_apply,
    U.norm_det, norm_prod, norm_real, norm_mul, _root_.norm_inv, Real.norm_ofNat,
    norm_eq_abs, one_mul, ge_iff_le]
  have ⟨⟨i, _⟩, j, _⟩ := hz.1.spectrum_real_eq_range_eigenvalues ▸ And.intro
    (norm_mem_spectrum_of_nonneg z.val.val) (spectrum.inv₀_mem (norm_inv z ▸
    norm_mem_spectrum_of_nonneg _ (CFC.inv_nonneg_of_nonneg _)))
  grw [← subset_univ {i, j}, (by simp : ∀ a, ‖a‖ ≤ ‖a‖ + ‖a‖⁻¹)] <;> grind [one_le_cosh, sq]

end GRH
