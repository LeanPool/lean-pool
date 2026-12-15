/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126NegLogFiniteLimitPilot
public import LeanPool.CyclicCompressionKMS.C126ModularHSSupermatrixJoinDraft

/-!
C126 / 017a: exact faithful binary specialization of negative-log compression.

The matrices below are the accepted literal rectangular and modular matrices.
Every mean, strict-PD, isometry and compression fact is derived from positive
weights and strict-PD input families. No commutation or normalization of the
weights is assumed. This is a matrix-order statement for faithful inputs;
logarithm trace identities and singular-state limits are separate objectives.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker Matrix.Norms.L2Operator
open Matrix C126ModularHSCertificatesDraft
open C126ModularHSSupermatrixJoinDraft

namespace C126FaithfulModularNegLogCompressionDraft

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The exact literal `V`, `M` and `K` satisfy the negative-log compression
inequality. All prerequisite positivity and matrix equations are conclusions;
the caller supplies only positive weights and strict-PD block families. -/
theorem faithful_modular_neg_log_compression
    (q : Fin 2 → ℝ) (Ri Si : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i)
    (hRi : ∀ i, (Ri i).PosDef) (hSi : ∀ i, (Si i).PosDef) :
    let V := mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)
    let M := blockModularMatrix Si Ri
    let K := modular (weighted q Si) (weighted q Ri)
    (weighted q Ri).PosDef ∧ (weighted q Si).PosDef ∧
      M.PosDef ∧ K.PosDef ∧
      Vᴴ * V = 1 ∧ Vᴴ * M * V = K ∧
      -(CFC.log K) ≤ Vᴴ * (-(CFC.log M)) * V := by
  dsimp only
  have hR : (weighted q Ri).PosDef := weighted_posDef q Ri hq hRi
  have hS : (weighted q Si).PosDef := weighted_posDef q Si hq hSi
  have hM : (blockModularMatrix Si Ri).PosDef :=
    C126ModularHSSupermatrixPosDefDraft.blockModularMatrix_posDef Si Ri hSi hRi
  have hK : (modular (weighted q Si) (weighted q Ri)).PosDef :=
    C126ModularHSSupermatrixPosDefDraft.modular_posDef
      (weighted q Si) (weighted q Ri) hS hR
  obtain ⟨hV, hcomp⟩ := faithful_matrix_isometry_and_compression q Ri Si hq hRi
  refine ⟨hR, hS, hM, hK, hV, hcomp, ?_⟩
  have hneg := C126NegLogFiniteLimitPilot.neg_log_compression_le
    (blockModularMatrix Si Ri)
    (mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)) hM hV
  rw [hcomp] at hneg
  exact hneg

end C126FaithfulModularNegLogCompressionDraft
