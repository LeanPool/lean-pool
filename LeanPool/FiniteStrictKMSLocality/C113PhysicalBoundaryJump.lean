/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWBoundaryAttainment
public import LeanPool.FiniteStrictKMSLocality.C113JWNormalization
public import LeanPool.FiniteStrictKMSLocality.C113JWNormalizeCoefficients
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalSpinLocality

/-! Self-reversed physical one-jump baths on the left boundary. -/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace C113.JW

private theorem physicalMajorana_local_left {n k : ℕ} (i : Fin (2 * n + 1 + 1))
    (hi : i.val < 2 * k) :
    physicalMajorana n i ∈ spinLocalSubspace (spinInterval (n + 1) 0 k) := by
  let r : Fin (2 * (n + 1)) := Fin.cast (by omega) i
  change jwMajoranaMatrix (n + 1) r ∈ _
  rw [jwMajoranaMatrix]
  apply Submodule.smul_mem
  apply pauliWord_mem_spinLocalSubspace (p := (jwMajoranaX r, jwMajoranaZ r))
  intro s hs
  have hks : k ≤ s.val := by
    by_contra h
    exact hs ⟨Nat.zero_le _, Nat.lt_of_not_ge h⟩
  have hrv : r.val = i.val := rfl
  have hx : s ≠ jwMajoranaSite r := by
    intro he
    have hv := congrArg Fin.val he
    change s.val = r.val / 2 at hv
    omega
  have hz : ¬ 2 * s.val + 1 ≤ r.val := by omega
  exact ⟨by simp [jwMajoranaX_apply, hx], by simp [jwMajoranaZ_apply, hz]⟩

/-- The attained boundary coefficients give a centered operator supported on the
actual first k spin sites, fixed by modular reversal and nonzero in every mode. -/
theorem exists_physical_self_reversed_boundary_jump {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    ∃ v : Fin (2 * n + 1 + 1) → ℂ,
      let L := majoranaCombination (physicalMajorana n) v
      let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
      (∀ i, 2 * k ≤ i.val → v i = 0) ∧
      L ∈ spinLocalSubspace (spinInterval (n + 1) 0 k) ∧ L.trace = 0 ∧
      M * Lᴴ * M⁻¹ = L ∧
      Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 ∧
      L * Lᴴ + Lᴴ * L = (2 : ℂ) • (1 : SpinMatrix (n + 1)) ∧
      ‖L‖ ≤ Real.sqrt 2 ∧ ∀ i, physicalJacobiModes (physicalGamma h J) β v i ≠ 0 := by
  obtain ⟨w, hw, _, hfix, hm⟩ := exists_JW_boundary_coefficients (physicalGamma h J) β
    (physicalGamma_pos hh hJ) hβ (q := 2 * k) (by omega) (by omega) (by omega)
  have hw0 : w ≠ 0 := by
    intro hz
    exact hm 0 (by simp [hz])
  obtain ⟨a, ha, hnorm⟩ := exists_positive_coefficient_normalization hw0
  let v : Fin (2 * n + 1 + 1) → ℂ := a • w
  have hv (i : Fin (2 * n + 1 + 1)) (hi : 2 * k ≤ i.val) : v i = 0 := by
    simp [v, hw i hi]
  have hvNorm : (∑ i, v i * star (v i)) = 1 := by
    simpa [v, Complex.real_smul] using hnorm
  have hfix' : coefficientReversal (physicalGamma h J) β v = v := by
    rw [show v = a • w from rfl, map_smul, hfix]
  have hm' (i : Fin (2 * n + 1 + 1)) :
      physicalJacobiModes (physicalGamma h J) β v i ≠ 0 := by
    change physicalJacobiModes (physicalGamma h J) β ((a : ℂ) • w) i ≠ 0
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (hm i)
  refine ⟨v, hv, ?_, physicalMajoranaCombination_trace_zero n v, ?_,
    physicalMajoranaCombination_normalized_hilbertSchmidt n v hvNorm,
    physicalMajoranaCombination_normalized_car n v hvNorm,
    physicalMajoranaCombination_norm_le_sqrt_two n v hvNorm, hm'⟩
  · unfold majoranaCombination
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < 2 * k
    · exact Submodule.smul_mem _ _ (physicalMajorana_local_left i hi)
    · rw [hv i (Nat.le_of_not_gt hi), zero_smul]
      exact Submodule.zero_mem _
  · have he := physical_gibbs_reversal_linear h J β v
    have hrew : exp (skewJacobi (physicalGamma h J) β) *ᵥ (fun i => star (v i)) = v := hfix'
    simpa only [hrew] using he

end C113.JW
