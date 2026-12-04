/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteDiagonal
public import LeanPool.HalflineCapacityBounds.C112HermiteBlockEntry
public import LeanPool.HalflineCapacityBounds.C112HermiteTraceCancellation

/-! The exact (A.3) entries and (A.6) diagonals give the summable
weighted-block perturbation in (A.8). -/

@[expose] public section

noncomputable section

namespace C112

open InnerProductSpace
open scoped InnerProductSpace

/-- The weighted even/odd cross operator for block s, before the exceptional
row is removed at the physical inclusion. -/
def weightedHermiteCross (s : Fin 3) (U : HermiteL2 →L[ℂ] HermiteL2) :
    HermiteL2 →L[ℂ] HermiteL2 := hermiteA s * U * hermiteD s

theorem weightedHermiteCross_entry (s : Fin 3) (U : HermiteL2 →L[ℂ] HermiteL2)
    (hU : ∀ j t, ⟪hermiteBasis j, U (hermiteBasis t)⟫_ℂ = (hermiteKernel j t : ℂ))
    (j t : ℕ) :
    ⟪hermiteBasis j, weightedHermiteCross s U (hermiteBasis t)⟫_ℂ =
      (hermiteEvenWeight s j : ℂ) * (hermiteKernel j t : ℂ) * (hermiteOddWeight s t : ℂ) := by
  change ⟪hermiteBasis j, hermiteA s (U (hermiteD s (hermiteBasis t)))⟫_ℂ = _
  rw [hermiteD_basis, map_smul, map_smul, inner_smul_right, hermiteBasis_inner, hermiteA_apply,
    ← hermiteBasis_inner, hU]
  ring

/-- Actual rank-one expansion of the residual after subtracting the
unweighted cross-block operator. -/
def weightedHermiteCrossExpansion (s : Fin 3) (U : HermiteL2 →L[ℂ] HermiteL2)
    (hU : ∀ j t, ⟪hermiteBasis j, U (hermiteBasis t)⟫_ℂ = (hermiteKernel j t : ℂ)) :
    RankOneExpansion (((Unit ⊕ ℕ) ⊕ ℕ) ⊕ ℕ) (weightedHermiteCross s U - U) := by
  have hComm := hermite_commutator hermiteBasis hermiteBasis hermiteJ U
    (fun j => (hermiteEvenAmplitude j : ℂ)) (fun t => (hermiteOddAmplitude t : ℂ))
    hermiteAlpha hermiteBeta hermiteJ_left hermiteJ_basis
    (by
      intro j t
      rw [hU, hermiteKernel]
      push_cast
      norm_num)
    hermiteAlpha_inner hermiteBeta_inner
  exact hermitePerturbationRankOneExpansion hermiteBasis hermiteBasis hermiteJ U
    (hermiteA s) (hermiteD s) (hermiteRa s) (hermiteRb s) (hermiteWeightCorrection s : ℂ)
    hermiteAlpha hermiteBeta (fun j => (hermiteEvenResidual s j : ℂ))
    (fun t => (hermiteOddResidual s t : ℂ)) (hermiteA_decomp s) (hermiteD_decomp s) hComm
    (hermiteRa_coeff_summable s) (hermiteRb_coeff_summable s) (hermiteRa_basis s)
    (hermiteRb_basis s) hermiteJ_sq_summable hermiteJ_adjoint_sq_summable

end C112

end

end
