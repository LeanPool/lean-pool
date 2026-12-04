/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112VenueModel

public import LeanPool.HalflineCapacityBounds.HilbertCompactSpectral
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-! Full genuine Hilbert eigenbasis of a positive finite-particle-trace density,
including its zero eigenspace, and actual trace as a sum with multiplicity.
The compact selfadjoint spectral theorem is established prior mathematics. -/

@[expose] public section

noncomputable section
open InnerProductSpace Module Module.End
open scoped ComplexOrder ENNReal Topology
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}


/-- Every collected vector belongs to its actual eigenspace. -/
theorem densityEigenvector_eigen (G : H →L[ℂ] H) (i : DensityEigenIndex G) :
    G (densityEigenvector G i) = i.1 • densityEigenvector G i := by
  exact mem_eigenspace_iff.mp (densityEigenspaceBasis G i.1 i.2).property

/-- The local Hilbert bases form one orthonormal family, using the actual
symmetry of the bounded density operator for cross-eigenspace orthogonality. -/
theorem orthonormal_densityEigenvector (G : H →L[ℂ] H) (hG : G.IsPositive) :
    Orthonormal ℂ (densityEigenvector G) := by
  exact hG.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun μ => (densityEigenspaceBasis G μ).orthonormal)

/-- Collected local bases are dense in the complete ambient Hilbert space,
using derived compactness rather than a given full spectral basis. -/
theorem dense_span_densityEigenvector (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    (Submodule.span ℂ (Set.range (densityEigenvector G))).topologicalClosure = ⊤ := by
  let K := Submodule.span ℂ (Set.range (densityEigenvector G))
  have heach (μ : ℂ) : eigenspace G.toLinearMap μ ≤ K.topologicalClosure := by
    have hmap := (Submodule.span ℂ (Set.range (densityEigenspaceBasis G μ))).topologicalClosure_map
      (eigenspace G.toLinearMap μ).subtypeL
    rw [(densityEigenspaceBasis G μ).dense_span, Submodule.map_top,
      Submodule.toLinearMap_subtypeL, Submodule.range_subtype] at hmap
    apply hmap.trans
    apply Submodule.topologicalClosure_mono
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩
  have hiSup : (⨆ μ : ℂ, eigenspace G.toLinearMap μ) ≤ K.topologicalClosure :=
    iSup_le heach
  have hclosure := Submodule.topologicalClosure_mono hiSup
  rw [eigenspaces_dense_of_positiveParticleTrace_ne_top b hG hfinite,
    K.isClosed_topologicalClosure.submodule_topologicalClosure_eq] at hclosure
  exact top_le_iff.mp hclosure

/-- Full genuine Hilbert basis of the actual positive density's eigenvectors.
The kernel is included; neither countability nor finite dimension is assumed. -/
def densityEigenBasis (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H}
    (hG : G.IsPositive) (hfinite : positiveParticleTrace b G ≠ ∞) :
    HilbertBasis (DensityEigenIndex G) ℂ H :=
  HilbertBasis.mk (orthonormal_densityEigenvector G hG)
    (by rw [dense_span_densityEigenvector b hG hfinite])

@[simp] theorem densityEigenBasis_apply (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (hfinite : positiveParticleTrace b G ≠ ∞)
    (i : DensityEigenIndex G) : densityEigenBasis b hG hfinite i = densityEigenvector G i := by
  simp only [densityEigenBasis, HilbertBasis.coe_mk]

/-- Every collected index really is an eigenvalue: local basis vectors
are unit and nonzero. No false eigenvalues enter from empty eigenspaces. -/
theorem densityEigenIndex_hasEigenvalue (G : H →L[ℂ] H) (i : DensityEigenIndex G) :
    HasEigenvalue G.toLinearMap i.1 := by
  refine hasEigenvalue_of_hasEigenvector (x := densityEigenvector G i) ⟨?_, ?_⟩
  · exact (densityEigenspaceBasis G i.1 i.2).property
  · intro hz
    have hn := (densityEigenspaceBasis G i.1).orthonormal.norm_eq_one i.2
    have hz' : densityEigenspaceBasis G i.1 i.2 = 0 := by
      apply Subtype.ext
      exact hz
    simp [hz'] at hn


/-- Genuine symmetry makes every collected eigenvalue real. -/
theorem densityOccupation_coe (G : H →L[ℂ] H) (hG : G.IsPositive)
    (i : DensityEigenIndex G) : (densityOccupation G i : ℂ) = i.1 := by
  exact RCLike.conj_eq_iff_re.mp
    (hG.isSymmetric.conj_eigenvalue_eq_self (densityEigenIndex_hasEigenvalue G i))

/-- The complete Hilbert basis diagonalizes the actual bounded density, with
real occupations derived rather than supplied. -/
theorem densityEigenBasis_eigen (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H}
    (hG : G.IsPositive) (hfinite : positiveParticleTrace b G ≠ ∞)
    (i : DensityEigenIndex G) :
    G (densityEigenBasis b hG hfinite i) =
      (densityOccupation G i : ℂ) • densityEigenBasis b hG hfinite i := by
  rw [densityEigenBasis_apply, densityOccupation_coe G hG]
  exact densityEigenvector_eigen G i

/-- An eigenbasis diagonal expectation is its actual real occupation. -/
theorem particleDiagonal_densityEigenBasis (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) (i : DensityEigenIndex G) :
    particleDiagonal (densityEigenBasis b hG hfinite) G i = densityOccupation G i := by
  unfold particleDiagonal
  rw [densityEigenBasis_eigen b hG hfinite, inner_smul_right,
    inner_self_eq_norm_sq_to_K, (densityEigenBasis b hG hfinite).orthonormal.norm_eq_one i]
  simp

/-- The actual positive occupations are nonnegative, without a Pauli upper
bound assumption. -/
theorem densityOccupation_nonneg (G : H →L[ℂ] H) (hG : G.IsPositive)
    (i : DensityEigenIndex G) : 0 ≤ densityOccupation G i := by
  have hn : ‖densityEigenvector G i‖ = 1 :=
    (densityEigenspaceBasis G i.1).orthonormal.norm_eq_one i.2
  have hp := hG.re_inner_nonneg_right (densityEigenvector G i)
  rw [densityEigenvector_eigen, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hp
  simpa [densityOccupation] using hp

/-- For the genuine Pauli density, the actual basis occupations are in [0,1]. -/
theorem densityOccupation_pauli_bounds (G : H →L[ℂ] H) (hG : G.IsPositive)
    (hc : (1 - G).IsPositive) (i : DensityEigenIndex G) :
    0 ≤ densityOccupation G i ∧ densityOccupation G i ≤ 1 := by
  exact (positive_contraction_eigenvalue_bounds hG hc
    (densityEigenIndex_hasEigenvalue G i)).2

/-- The genuine positive particle trace is the sum of actual real eigenvalues
with full Hilbert multiplicity, including zero modes. Basis independence is
already proved for the original trace, so this does not redefine the trace. -/
theorem positiveParticleTrace_eq_tsum_densityOccupation (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    positiveParticleTrace b G =
      ∑' i : DensityEigenIndex G, ENNReal.ofReal (densityOccupation G i) := by
  rw [positiveParticleTrace_basis_independent b (densityEigenBasis b hG hfinite) hG]
  unfold positiveParticleTrace
  apply tsum_congr
  intro i
  rw [particleDiagonal_densityEigenBasis b hG hfinite]

/-- The real eigenvalue sum is summable and equals the finite genuine trace's
real value. This is available for subsequent integer-trace arguments. -/
theorem summable_densityOccupation_of_trace_ne_top (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    Summable (densityOccupation G) := by
  have hfin : (∑' i : DensityEigenIndex G,
      ENNReal.ofReal (densityOccupation G i)) ≠ ∞ := by
    rwa [← positiveParticleTrace_eq_tsum_densityOccupation b hG hfinite]
  have h := ENNReal.summable_toReal hfin
  simpa only [ENNReal.toReal_ofReal (densityOccupation_nonneg G hG _)] using h

/-- Exact real sum of actual eigenvalues with multiplicity. -/
theorem tsum_densityOccupation_eq_trace_toReal (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    (∑' i : DensityEigenIndex G, densityOccupation G i) = (positiveParticleTrace b G).toReal := by
  rw [positiveParticleTrace_eq_tsum_densityOccupation b hG hfinite,
    ← ENNReal.ofReal_tsum_of_nonneg (densityOccupation_nonneg G hG)
      (summable_densityOccupation_of_trace_ne_top b hG hfinite), ENNReal.toReal_ofReal]
  exact tsum_nonneg (densityOccupation_nonneg G hG)

end C112.Hilbert

end
