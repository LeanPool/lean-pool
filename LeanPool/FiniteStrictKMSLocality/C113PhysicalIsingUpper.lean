/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalBoundaryJump
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalThermalModes
public import LeanPool.FiniteStrictKMSLocality.C113PrimitivePhysicalFlow
public import LeanPool.FiniteStrictKMSLocality.C113GibbsSylvester

/-! The primitive left-boundary construction on the physical Ising chain. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

namespace C113.JW

/-- Theorem 1's physical attainment for a left boundary of any allowed width.
The centered linear-Majorana jump has the three normalizations in (14). The
canonical strict-KMS completion converges on the complete physical matrix state space. -/
theorem exists_physical_ising_primitive_boundary {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    ∃ (L B : SpinMatrix (n + 1)) (v : Fin (2 * n + 1 + 1) → ℂ),
      let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
      let jumps : PUnit → SpinMatrix (n + 1) := fun _ => L
      L = majoranaCombination (physicalMajorana n) v ∧
      (∀ i, 2 * k ≤ i.val → v i = 0) ∧
      L ≠ 0 ∧ L ∈ spinLocalSubspace (spinInterval (n + 1) 0 k) ∧ L.trace = 0 ∧
      Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 ∧
      L * Lᴴ + Lᴴ * L = (2 : ℂ) • (1 : SpinMatrix (n + 1)) ∧
      ‖L‖ ≤ Real.sqrt 2 ∧ M * Lᴴ = L * M ∧
      B.IsHermitian ∧
      B * M + M * B =
        (Complex.I / 2) • (jumpIntensity jumps * M - M * jumpIntensity jumps) ∧
      (∀ X, generator B jumps (gamma M X) = gamma M (generatorAdjoint B jumps X)) ∧
      generator B jumps (M * M) = 0 ∧
      (∀ Y : SpinMatrix (n + 1), Y.trace = 1 →
        Tendsto (fun t : ℝ => exp ((t : ℂ) • stateGeneratorVecCoordinate B jumps) *ᵥ Matrix.vec Y)
          atTop (𝓝 (Matrix.vec ((M * M).trace⁻¹ • (M * M))))) := by
  let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
  have hM : M.PosDef := KMSCovariance.gibbsWeight_posDef β (physicalHamiltonian_hermitian h J)
  obtain ⟨v, hcoeff, hlocal, htrace, hrev, hHS, hCAR, hnorm, hm⟩ :=
    exists_physical_self_reversed_boundary_jump h J β hh hJ hβ hcut hwide
  let L := majoranaCombination (physicalMajorana n) v
  have hL0 : L ≠ 0 := by
    intro he
    change Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 at hHS
    simp [he] at hHS
  have hrev' : M * Lᴴ = L * M := by
    have he : (M * Lᴴ) * M⁻¹ = L := hrev
    calc
      M * Lᴴ = (M * Lᴴ) * M⁻¹ * M :=
        (Matrix.nonsing_inv_mul_cancel_right M (M * Lᴴ)
          ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)).symm
      _ = L * M := by rw [he]
  obtain ⟨B, hB, hSyl, hK, hstat, hlim⟩ :=
    canonical_oneJump_physical_primitive_of_all_modes hM L hrev'
      (physicalThermalFrequency h J β) (physicalJacobiModes (physicalGamma h J) β v)
      (physicalThermalEigenoperator h J β)
      (physicalThermalFrequency_injective h J β hh hJ hβ) hm
      (physicalThermalEigenoperator_gibbs h J β)
      (physicalMajoranaCombination_modalExpansion h J β v)
      (physicalThermalEigenoperators_generate h J β)
  exact ⟨L, B, v, rfl, hcoeff, hL0, hlocal, htrace, hHS, hCAR, hnorm, hrev',
    hB, hSyl, hK, hstat, hlim⟩

end C113.JW
