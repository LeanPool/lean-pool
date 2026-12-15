/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126SubaddDirectPSDHelperPilot
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyConcavityDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyFlaggedBlockDraft

/-! Private typed pinching join. The generic pinching proof body is copied unchanged
from the preserved full draft; explicit DecidableEq parameterization aligns the
classical and product index instances. A named direct diagonal probability function
isolates the product-sum conversion from the marginal eigenbasis construction. -/

@[expose] public section

noncomputable section
namespace C126QuantumEntropy.SubadditivityDraft
open Matrix C126TypedCyclicDraft
open scoped BigOperators Kronecker ComplexOrder MatrixOrder ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {A B : Type} [Fintype A] [Fintype B]


/-- The same trace-CFC spectral identity, retaining the caller's equality instance. -/
theorem entropy_eq_spectral_sum_decidable [DecidableEq A]
    (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    entropy X = ∑ i, Real.negMulLog (hX.eigenvalues i) := by
  rw [entropy, hX.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- The entropy of a PSD matrix is bounded above by the Shannon expression
of its diagonal in ANY actual unitary basis. The independent spectral basis,
literal overlap formula, and both stochastic sums are derived, not premises. -/
theorem entropy_le_unitary_diagonal_sum [DecidableEq A] (X : Matrix A A ℂ)
    (hX : X.PosSemidef) (U : Matrix.unitaryGroup A ℂ) :
    entropy X ≤ ∑ i,
      Real.negMulLog ((Unitary.conjStarAlgAut ℂ _ (star U) X i i).re) := by
  let W := star U * hX.isHermitian.eigenvectorUnitary
  have hrow (i : A) :
      (∑ j, overlapWeight W i j * Real.negMulLog (hX.isHermitian.eigenvalues j)) ≤
      Real.negMulLog ((Unitary.conjStarAlgAut ℂ _ (star U) X i i).re) := by
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (fun j (_ : j ∈ (Finset.univ : Finset A)) => overlapWeight_nonneg W i j)
      (overlapWeight_row_sum W i)
      (fun j (_ : j ∈ (Finset.univ : Finset A)) => hX.eigenvalues_nonneg j)
    rw [diagonal_in_unitary_basis X hX.isHermitian U i]
    simpa only [smul_eq_mul, W] using hj
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [sum_overlap_apply] at hs
  simpa only [entropy_eq_spectral_sum_decidable X hX.isHermitian] using hs

lemma unitary_diagonal_nonneg [DecidableEq A] (X : Matrix A A ℂ)
    (hX : X.PosSemidef) (U : Matrix.unitaryGroup A ℂ) (i : A) :
    0 ≤ (Unitary.conjStarAlgAut ℂ _ (star U) X i i).re := by
  rw [diagonal_in_unitary_basis X hX.isHermitian U i]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (overlapWeight_nonneg _ _ _) (hX.eigenvalues_nonneg j)

/-- A named probability function for an arbitrary typed bipartite unitary. -/
def bipartiteDiagonalProbability (X : Matrix (A × B) (A × B) ℂ)
    (W : Matrix.unitaryGroup (A × B) ℂ) : A → B → ℝ :=
  fun a b => (Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
    (star W) X (a,b) (a,b)).re

/-- Product-index sum conversion before specializing the actual unitary. -/
theorem entropy_le_bipartite_probability (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (W : Matrix.unitaryGroup (A × B) ℂ) :
    entropy X ≤ ∑ a, ∑ b, Real.negMulLog (bipartiteDiagonalProbability X W a b) := by
  have h := entropy_le_unitary_diagonal_sum (A := A × B) X hX W
  rw [Fintype.sum_prod_type] at h
  exact h

/-- The literal joint diagonal probability in an actual tensor unitary basis. -/
def productDiagonalProbability (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) : A → B → ℝ :=
  bipartiteDiagonalProbability X (productUnitary U V)

/-- Pinching with a named probability function and explicit finite-sum target. -/
theorem entropy_le_product_probability (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (U : Matrix.unitaryGroup A ℂ)
    (V : Matrix.unitaryGroup B ℂ) :
    entropy X ≤ ∑ a, ∑ b, Real.negMulLog (productDiagonalProbability X U V a b) := by
  exact entropy_le_bipartite_probability X hX (productUnitary U V)

end C126QuantumEntropy.SubadditivityDraft
