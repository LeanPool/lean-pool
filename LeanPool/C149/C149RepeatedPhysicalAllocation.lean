/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedDirectSum
public import LeanPool.C149.C149QubitFaithfulExactLower

/-! The actual finite-block lower construction. Equal weights give the literal
repeated two-eigenvalue helper. Exact finite input costs and actual channel
output costs average before any asymptotic or profile supremum is taken. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedPhysicalAllocation
open C149.RepeatedDirectSum
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.NoisyProfileIndexTransport
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki C149.PhysicalHS
open C149.TwoEigenvalueGeometricWrapper

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H]

theorem pairSum_exact [Nonempty I]
    (tau : Matrix H H ℂ) (P : I → PSDPair H) (x : I → ℝ)
    (hC : ∀ i, (P i).comparison.PosDef) (hR : ∀ i, (P i).reference.PosDef)
    (hP : ∀ i, P i ∈ admissiblePairs tau .exact (x i)) :
    pairSum P ∈ admissiblePairs (averageMatrix (fun _ : I => tau)) .exact
      ((Fintype.card I : ℝ)⁻¹ * ∑ i, x i) := by
  refine ⟨?_,?_,?_⟩
  · change helperMarginal (inputSum (fun i => (P i).comparison)) = _
    rw [helperMarginal_inputSum]
    congr 1
    funext i
    exact (hP i).1
  · change helperMarginal (inputSum (fun i => (P i).reference)) = _
    rw [helperMarginal_inputSum]
    congr 1
    funext i
    exact (hP i).2.1
  · apply (extendedInputCost_eq_finite_iff _ _).mpr
    refine ⟨C003B.TracialAllState.kernelSupported_of_posDef (inputSum_posDef _ hR),?_⟩
    change quantumRelEntropy (inputSum _) (inputSum _) = _
    rw [quantumRelEntropy_inputSum _ _ hC hR]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact ((extendedInputCost_eq_finite_iff _ _).mp (hP i).2.2).2

/-- Reindex the two blocks of size `N` from a product index to disjoint sum indices. -/
def blockHelperEquiv (N : ℕ) : (Fin 2 × Fin N) ≃ Fin N ⊕ Fin N where
  toFun x := if x.1=0 then .inl x.2 else .inr x.2
  invFun | .inl i => (0,i) | .inr i => (1,i)
  left_inv := by rintro ⟨b,i⟩; fin_cases b <;> simp
  right_inv := by intro i; cases i <;> simp

/-- The helper has precisely p/N and q/N, with multiplicity N each. -/
theorem averageHelper_reindex (N : ℕ) (p q : ℝ) :
    Matrix.reindex (blockHelperEquiv N) (blockHelperEquiv N)
      (averageMatrix (fun _ : Fin N => C149.DRE44OnePlane.tau p q)) =
      repeatedHelper N p q := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i=j <;>
        simp [blockHelperEquiv, averageMatrix, Matrix.reindex_apply,
          Matrix.blockDiagonal_apply, repeatedHelper,
          C149.DRE44OnePlane.tau, C149.DRE44OnePlane.liftR,
          C149.DRE43LocalCandidate.dMat, hij, div_eq_mul_inv, mul_comm]
    | inr j =>
      by_cases hij : i=j <;>
        simp [blockHelperEquiv, averageMatrix, Matrix.reindex_apply,
          Matrix.blockDiagonal_apply, repeatedHelper,
          C149.DRE44OnePlane.tau, C149.DRE44OnePlane.liftR,
          C149.DRE43LocalCandidate.dMat, hij]
  | inr i =>
    cases j with
    | inl j =>
      by_cases hij : i=j <;>
        simp [blockHelperEquiv, averageMatrix, Matrix.reindex_apply,
          Matrix.blockDiagonal_apply, repeatedHelper,
          C149.DRE44OnePlane.tau, C149.DRE44OnePlane.liftR,
          C149.DRE43LocalCandidate.dMat, hij]
    | inr j =>
      by_cases hij : i=j <;>
        simp [blockHelperEquiv, averageMatrix, Matrix.reindex_apply,
          Matrix.blockDiagonal_apply, repeatedHelper,
          C149.DRE44OnePlane.tau, C149.DRE44OnePlane.liftR,
          C149.DRE43LocalCandidate.dMat, hij, div_eq_mul_inv, mul_comm]

/-- The normalized block-diagonal sum of the physical pairs, with the helper reindexed into two
disjoint blocks of size `N`. -/
def repeatedPair (N : ℕ) (P : Fin N → PSDPair (Fin 2)) :
    PSDPair (Fin N ⊕ Fin N) := pairReindex (blockHelperEquiv N) (pairSum P)

theorem repeatedPair_exact {N : ℕ} (hN : 0 < N) (p q : ℝ)
    (P : Fin N → PSDPair (Fin 2)) (x : Fin N → ℝ)
    (hC : ∀ i, (P i).comparison.PosDef) (hR : ∀ i, (P i).reference.PosDef)
    (hP : ∀ i, P i ∈ admissiblePairs (C149.DRE44OnePlane.tau p q) .exact (x i)) :
    repeatedPair N P ∈ admissiblePairs (repeatedHelper N p q) .exact
      ((N:ℝ)⁻¹ * ∑ i, x i) := by
  let : NeZero N := ⟨hN.ne'⟩
  have h := pairReindex_admissible (blockHelperEquiv N)
    (averageMatrix (fun _ : Fin N => C149.DRE44OnePlane.tau p q)) .exact _ _
      (pairSum_exact _ P x hC hR hP)
  simpa only [repeatedPair, averageHelper_reindex, Fintype.card_fin] using h

theorem noisyOutputValue_repeatedPair {N : ℕ} (hN : 0 < N)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hs0 : sigma0.PosSemidef) (hs1 : sigma1.PosSemidef)
    (P : Fin N → PSDPair (Fin 2))
    (hCO : ∀ i, (preparedOutput sigma0 sigma1
      (physicalLabelBlock (P i).comparison 0)
      (physicalLabelBlock (P i).comparison 1)).PosDef)
    (hRO : ∀ i, (preparedOutput sigma0 sigma1
      (physicalLabelBlock (P i).reference 0)
      (physicalLabelBlock (P i).reference 1)).PosDef) :
    noisyOutputValue sigma0 sigma1 (repeatedPair N P) =
      (N:ℝ)⁻¹ * ∑ i, noisyOutputValue sigma0 sigma1 (P i) := by
  let : NeZero N := ⟨hN.ne'⟩
  rw [repeatedPair, noisyOutputValue_pairReindex _ _ _ hs0 hs1,
    noisyOutputValue_pairSum sigma0 sigma1 P hCO hRO, Fintype.card_fin]

end C149.RepeatedPhysicalAllocation
