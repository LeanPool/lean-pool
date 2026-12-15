/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113IsingReflection
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalBoundaryJump
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalThermalModes
public import LeanPool.FiniteStrictKMSLocality.C113PrimitivePhysicalFlow
public import LeanPool.FiniteStrictKMSLocality.C113GibbsSylvester
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! The primitive right-boundary construction by spin reflection. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

namespace C113.JW

/-- The physical right-string Majoranas are obtained by reversing the physical
site order, so the terminal X or Y is followed by the Z string to its right. -/
noncomputable def rightPhysicalMajorana (n : ℕ) (r : Fin (2 * n + 1 + 1)) :
    SpinMatrix (n + 1) :=
  spinReflection (n + 1) (physicalMajorana n r)

private noncomputable def spinReflectionStar (n : ℕ) :
    SpinMatrix n ≃⋆ₐ[ℂ] SpinMatrix n :=
  StarAlgEquiv.ofAlgEquiv (spinReflection n) (fun M ↦ spinReflection_conjTranspose M)

private theorem spinReflection_preserves_norm {n : ℕ} (M : SpinMatrix n) :
    ‖spinReflection n M‖ = ‖M‖ :=
  StarAlgEquiv.norm_map (spinReflectionStar n) M

private theorem spinReflection_generate {n d : ℕ} (v : Fin d → SpinMatrix n)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    Algebra.adjoin ℂ (Set.range (spinReflection n ∘ v)) = ⊤ := by
  let f := (spinReflection n).toAlgHom
  have he : Set.range (spinReflection n ∘ v) = f '' Set.range v :=
    Set.range_comp f v
  rw [he, ← AlgHom.map_adjoin, hv, Algebra.map_top, AlgHom.range_eq_top]
  exact (spinReflection n).surjective

private theorem fin_rev_twice {n : ℕ} (g : Fin n → ℝ) :
    (g ∘ Fin.rev) ∘ Fin.rev = g := by
  funext i
  simp

/-- The normalized right-string linear-Majorana jump at any width above
the half-chain threshold has a primitive canonical strict-KMS completion.
Convergence holds for every trace-one matrix on the full physical state space. -/
theorem exists_physical_ising_primitive_right_boundary {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    ∃ v : Fin (2 * n + 1 + 1) → ℂ, ∃ B : SpinMatrix (n + 1),
      let L := majoranaCombination (rightPhysicalMajorana n) v
      let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
      let jumps : PUnit → SpinMatrix (n + 1) := fun _ ↦ L
      (∀ i, 2 * k ≤ i.val → v i = 0) ∧
      L ≠ 0 ∧ L ∈ spinLocalSubspace (spinInterval (n + 1) (n + 1 - k) (n + 1)) ∧
      L.trace = 0 ∧ Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 ∧
      L * Lᴴ + Lᴴ * L = (2 : ℂ) • (1 : SpinMatrix (n + 1)) ∧
      ‖L‖ ≤ Real.sqrt 2 ∧ M * Lᴴ = L * M ∧
      B.IsHermitian ∧
      B * M + M * B =
        (Complex.I / 2) • (jumpIntensity jumps * M - M * jumpIntensity jumps) ∧
      (∀ X, generator B jumps (gamma M X) = gamma M (generatorAdjoint B jumps X)) ∧
      generator B jumps (M * M) = 0 ∧
      (∀ Y : SpinMatrix (n + 1), Y.trace = 1 →
        Tendsto (fun t : ℝ ↦ exp ((t : ℂ) • stateGeneratorVecCoordinate B jumps) *ᵥ Matrix.vec Y)
          atTop (𝓝 (Matrix.vec ((M * M).trace⁻¹ • (M * M))))) := by
  let hR := h ∘ Fin.rev
  let JR := J ∘ Fin.rev
  have hhR : ∀ i, 0 < hR i := fun i ↦ hh i.rev
  have hJR : ∀ i, 0 < JR i := fun i ↦ hJ i.rev
  have hreflect : hR ∘ Fin.rev = h := fin_rev_twice h
  have Jreflect : JR ∘ Fin.rev = J := fin_rev_twice J
  obtain ⟨v, hv, hlocal, htrace, hrev, hHS, hCAR, hnorm, hm⟩ :=
    exists_physical_self_reversed_boundary_jump hR JR β hhR hJR hβ hcut hwide
  let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
  let MR := exp ((-β / 2 : ℝ) • physicalHamiltonian hR JR)
  let L₀ := majoranaCombination (physicalMajorana n) v
  let L := spinReflection (n + 1) L₀
  have hLdef : L = majoranaCombination (rightPhysicalMajorana n) v := by
    simp only [L, L₀, majoranaCombination, rightPhysicalMajorana, map_sum, map_smul]
  have hM : M.PosDef := KMSCovariance.gibbsWeight_posDef β (physicalHamiltonian_hermitian h J)
  have hMR : MR.PosDef := KMSCovariance.gibbsWeight_posDef β (physicalHamiltonian_hermitian hR JR)
  have hMreflect : spinReflection (n + 1) MR = M := by
    simp only [MR, M, spinReflection_exp, spinReflection_real_smul,
      spinReflection_physicalHamiltonian, hreflect, Jreflect]
  have hrev' : MR * L₀ᴴ = L₀ * MR := by
    change (MR * L₀ᴴ) * MR⁻¹ = L₀ at hrev
    calc
      MR * L₀ᴴ = (MR * L₀ᴴ) * MR⁻¹ * MR :=
        (Matrix.nonsing_inv_mul_cancel_right MR (MR * L₀ᴴ)
          ((Matrix.isUnit_iff_isUnit_det MR).mp hMR.isUnit)).symm
      _ = L₀ * MR := by rw [hrev]
  have hrevRight : M * Lᴴ = L * M := by
    simpa only [L, map_mul, spinReflection_conjTranspose, hMreflect] using
      congrArg (spinReflection (n + 1)) hrev'
  let freq := physicalThermalFrequency hR JR β
  let a := physicalJacobiModes (physicalGamma hR JR) β v
  let v₀ := physicalThermalEigenoperator hR JR β
  let w := spinReflection (n + 1) ∘ v₀
  have hw (i : Fin (2 * n + 1 + 1)) : M * w i * M⁻¹ = freq i • w i := by
    have he := congrArg (spinReflection (n + 1)) (physicalThermalEigenoperator_gibbs hR JR β i)
    rw [spinReflection_physical_gibbs hR JR β] at he
    simpa only [hreflect, Jreflect, map_smul, M, freq, w, v₀, Function.comp_apply] using he
  have hsum : L = ∑ j, a j • w j := by
    simpa only [map_sum, map_smul, L, a, w, v₀, Function.comp_apply] using congrArg
      (spinReflection (n + 1)) (physicalMajoranaCombination_modalExpansion hR JR β v)
  obtain ⟨B, hB, hSyl, hK, hstat, hlim⟩ :=
    canonical_oneJump_physical_primitive_of_all_modes hM L hrevRight freq a w
      (physicalThermalFrequency_injective hR JR β hhR hJR hβ) hm hw hsum
      (spinReflection_generate v₀ (physicalThermalEigenoperators_generate hR JR β))
  have hL0 : L ≠ 0 := by
    intro hzero
    have hz : L₀ = 0 := by
      apply (spinReflection (n + 1)).injective
      rw [map_zero]
      exact hzero
    change Real.sqrt ((L₀ᴴ * L₀).trace.re / (2 : ℝ) ^ (n + 1)) = 1 at hHS
    simp [hz] at hHS
  have hlocalRight : L ∈ spinLocalSubspace (spinInterval (n + 1) (n + 1 - k) (n + 1)) :=
    (spinReflection_mem_interval_iff (Nat.zero_le k) hcut L₀).mpr hlocal
  have htraceRight : L.trace = 0 := by simpa only [L, spinReflection_trace] using htrace
  have hHSRight : Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 := by
    simpa only [L, ← spinReflection_conjTranspose, ← map_mul, spinReflection_trace] using hHS
  have hCARRight : L * Lᴴ + Lᴴ * L = (2 : ℂ) • (1 : SpinMatrix (n + 1)) := by
    simpa only [L, map_add, map_mul, map_smul, map_one, spinReflection_conjTranspose] using
      congrArg (spinReflection (n + 1)) hCAR
  have hnormRight : ‖L‖ ≤ Real.sqrt 2 := by
    simpa only [L, spinReflection_preserves_norm] using hnorm
  refine ⟨v, B, ?_⟩
  dsimp only
  rw [← hLdef]
  exact ⟨hv, hL0, hlocalRight, htraceRight, hHSRight, hCARRight, hnormRight, hrevRight,
    hB, hSyl, hK, hstat, hlim⟩

end C113.JW
