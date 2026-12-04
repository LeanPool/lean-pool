/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112ContinuumConclusion
public import LeanPool.HalflineCapacityBounds.C112HermiteBlockEquation
public import LeanPool.HalflineCapacityBounds.C112AppendixABlockFiniteTrace
public import LeanPool.HalflineCapacityBounds.C112HermiteEmbeddings
public import LeanPool.HalflineCapacityBounds.C112HermiteCrossBlockUnitary
public import LeanPool.HalflineCapacityBounds.C112PhysicalHermiteBasis
public import LeanPool.HalflineCapacityBounds.C112PhysicalPositiveTrials

/-! C112 v0.6 Theorem 1 and the physical bounded-band compression of Proposition 1. -/

@[expose] public section


noncomputable section

namespace C112

open InnerProductSpace Hermite Hilbert
open scoped InnerProductSpace ENNReal ComplexOrder

private theorem signCrossBlock_kernel (j t : ℕ) :
    ⟪hermiteBasis j, signCrossBlock (hermiteBasis t)⟫_ℂ = (hermiteKernel j t : ℂ) := by
  rw [hermiteBasis_single, hermiteBasis_single, signCrossBlock_entry, ← real_sign_kernel]
  push_cast
  norm_num

private theorem selected_even (j : ℕ) :
    hermiteEvenPhysical (evenHermiteBlock j) ((j + 1) / 3) ∧
      hermiteFullEvenIndex (evenHermiteBlock j) ((j + 1) / 3) = 2 * j := by
  constructor
  · change 1 ≤ 3 * ((j + 1) / 3) + (j + 1) % 3
    omega
  · change 2 * (3 * ((j + 1) / 3) + (j + 1) % 3 - 1) = 2 * j
    omega

private theorem selected_odd (t : ℕ) :
    hermiteFullOddIndex (oddHermiteBlock t) (t / 3) = 2 * t + 1 := by
  change 2 * (3 * (t / 3) + t % 3) + 1 = 2 * t + 1
  omega

private theorem evenEmbedding_adjoint_even (s : Fin 3) (j : ℕ) :
    (hermiteEvenEmbedding physicalHermiteBasis s).adjoint (physicalHermiteBasis (2 * j)) =
      if s = evenHermiteBlock j then hermiteBasis ((j + 1) / 3) else 0 := by
  by_cases hs : s = evenHermiteBlock j
  · subst s
    rw [ite_eq_left rfl, hermiteBasis_single]
    simpa only [(selected_even j).2] using
      hermiteEvenEmbedding_adjoint_selected physicalHermiteBasis _ _ (selected_even j).1
  · rw [ite_eq_right hs]
    apply hermiteEvenEmbedding_adjoint_absent
    intro k hk hh
    have hm := hermiteFullEvenIndex_injective hk (selected_even j).1
      (hh.trans (selected_even j).2.symm)
    exact hs hm.1

private theorem evenEmbedding_adjoint_odd (s : Fin 3) (t : ℕ) :
    (hermiteEvenEmbedding physicalHermiteBasis s).adjoint (physicalHermiteBasis (2 * t + 1)) =
      0 := by
  apply hermiteEvenEmbedding_adjoint_absent
  intro j _ hj
  unfold hermiteFullEvenIndex at hj
  omega

private theorem oddEmbedding_adjoint_even (s : Fin 3) (j : ℕ) :
    (hermiteOddEmbedding physicalHermiteBasis s).adjoint (physicalHermiteBasis (2 * j)) = 0 := by
  apply hermiteOddEmbedding_adjoint_absent
  intro t ht
  unfold hermiteFullOddIndex at ht
  omega

private theorem oddEmbedding_adjoint_odd (s : Fin 3) (t : ℕ) :
    (hermiteOddEmbedding physicalHermiteBasis s).adjoint (physicalHermiteBasis (2 * t + 1)) =
      if s = oddHermiteBlock t then hermiteBasis (t / 3) else 0 := by
  by_cases hs : s = oddHermiteBlock t
  · subst s
    rw [ite_eq_left rfl, hermiteBasis_single]
    simpa only [selected_odd t] using
      hermiteOddEmbedding_adjoint_selected physicalHermiteBasis (oddHermiteBlock t) (t / 3)
  · rw [ite_eq_right hs]
    apply hermiteOddEmbedding_adjoint_absent
    intro k hk
    have hm := hermiteFullOddIndex_injective (hk.trans (selected_odd t).symm)
    exact hs hm.1

/-- Appendix A.5 on the actual physical corrected bounded operator. -/
theorem correctedBackflow_hermite_blocks :
    correctedBackflow = (-(1 / 2 : ℂ)) •
      (1 + ∑ s : Fin 3, blockOffDiagonal (hermiteEvenEmbedding physicalHermiteBasis s)
        (hermiteOddEmbedding physicalHermiteBasis s) (weightedHermiteCross s signCrossBlock)) := by
  exact eq_weightedHermiteBlocks_of_entries physicalHermiteBasis correctedBackflow
    C112.correctedBackflow_selfAdjoint
    (hermiteEvenEmbedding physicalHermiteBasis) (hermiteOddEmbedding physicalHermiteBasis)
    signCrossBlock signCrossBlock_kernel evenEmbedding_adjoint_even evenEmbedding_adjoint_odd
    oddEmbedding_adjoint_even oddEmbedding_adjoint_odd
    (fun j k => physicalHermiteBasis_sameParity (2 * j) (2 * k) (by omega))
    (fun j k => physicalHermiteBasis_sameParity (2 * j + 1) (2 * k + 1) (by omega))
    physicalHermiteBasis_even_odd

private theorem weighted_sum_minus
    (U W : HermiteL2 →L[ℂ] HermiteL2) : U + (W - U) = W := by
  abel

private theorem weightedBlock_remainder_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (U : HermiteL2 →L[ℂ] HermiteL2) :
    (-(1 / 2 : ℂ)) • (1 + ∑ s : Fin 3,
      blockOffDiagonal (hermiteEvenEmbedding b s) (hermiteOddEmbedding b s)
        (U + (weightedHermiteCross s U - U))) =
    (-(1 / 2 : ℂ)) • (1 + ∑ s : Fin 3,
      blockOffDiagonal (hermiteEvenEmbedding b s) (hermiteOddEmbedding b s)
        (weightedHermiteCross s U)) := by
  apply congrArg (fun A : H →L[ℂ] H => (-(1 / 2 : ℂ)) • (1 + A))
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (blockOffDiagonal (hermiteEvenEmbedding b s) (hermiteOddEmbedding b s))
    (weighted_sum_minus U (weightedHermiteCross s U))

private theorem finiteTrace_of_hermite_blocks
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (U : HermiteL2 →L[ℂ] HermiteL2) (hU : ‖U‖ ≤ 1)
    (hK : ∀ j t, ⟪hermiteBasis j, U (hermiteBasis t)⟫_ℂ = (hermiteKernel j t : ℂ))
    (hblocks : D = (-(1 / 2 : ℂ)) •
      (1 + ∑ s : Fin 3, blockOffDiagonal (hermiteEvenEmbedding b s)
        (hermiteOddEmbedding b s) (weightedHermiteCross s U))) :
    positiveParticleTrace b (positiveOperatorPart D) ≠ ∞ := by
  let R (s : Fin 3) := weightedHermiteCross s U - U
  have hdecomp : D = (-(1 / 2 : ℂ)) • (1 + ∑ s : Fin 3,
      blockOffDiagonal (hermiteEvenEmbedding b s) (hermiteOddEmbedding b s) (U + R s)) :=
    hblocks.trans (weightedBlock_remainder_eq b U).symm
  let X (s : Fin 3) : RankOneExpansion (((Unit ⊕ ℕ) ⊕ ℕ) ⊕ ℕ) (R s) :=
    weightedHermiteCrossExpansion s U hK
  exact finitePositiveTrace_of_lifted_hermite_blocks b D hD
    (hermiteEvenEmbedding b) (hermiteOddEmbedding b)
    (hermiteEvenEmbedding_norm_le b) (hermiteOddEmbedding_norm_le b)
    (fun s => hermiteEvenOddEmbedding_orthogonal b s s)
    (hermiteEmbedding_cover b) (fun _ => U) R (fun _ => hU) X hdecomp

/-- The genuine positive trace of the corrected continuum operator is finite. -/
theorem correctedBackflow_finite_positiveTrace :
    positiveParticleTrace physicalHermiteBasis (positiveOperatorPart correctedBackflow) ≠ ∞ :=
  finiteTrace_of_hermite_blocks physicalHermiteBasis correctedBackflow
    C112.correctedBackflow_selfAdjoint signCrossBlock norm_signCrossBlock_le_one
    signCrossBlock_kernel correctedBackflow_hermite_blocks

private theorem actual_positivePart_positive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →L[ℂ] H) : (positiveOperatorPart D).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)

/-- C112 v0.6 Theorem 1 for the actual physical operators. The Hilbert basis
arguments are arbitrary and the traces are basis independent. -/
theorem continuumTheoremOne_verified {ι κ : Type*}
    (c : HilbertBasis κ ℂ FullLine) (b : HilbertBasis ι ℂ PositiveMomentumL2) :
    positiveParticleTrace b (positiveOperatorPart ordinaryBackflow) ≤
      positiveParticleTrace c (positiveOperatorPart correctedBackflow) ∧
      ContinuumBackflowConclusion c correctedBackflow ∧
      ContinuumBackflowConclusion b ordinaryBackflow := by
  have hp : (positiveOperatorPart correctedBackflow).IsPositive :=
    actual_positivePart_positive correctedBackflow
  have hc : positiveParticleTrace c (positiveOperatorPart correctedBackflow) ≠ ∞ := by
    rw [positiveParticleTrace_basis_independent c physicalHermiteBasis hp]
    exact correctedBackflow_finite_positiveTrace
  exact continuumTheoremOne c b hc ordinaryBackflow_positive_trials

end C112

end
