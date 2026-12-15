/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalRestriction
public import LeanPool.FiniteStrictKMSLocality.C113ThermalTail

/-!
DRE11 Eq. (4) for actual finite Hermitian chain completions. This module joins
the proved factorial real-time telescopes, the exact singular thermal integral,
and the proved scalar cutoff estimate; no desired error bound is a premise.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator
namespace C113.ThermalRestriction
noncomputable section
open C113.ThermalSpectral C113.ThermalTail
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One cut satisfies the source's uniform (up-to-two-cut) f_R bound. Onsite
norms remain unrestricted and no extensive Hamiltonian norm enters. -/
theorem chain_restriction_bound {Q : Matrix n n ℂ} {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (c : Chain Q J) {R M : ℕ}
    (hR : 1 ≤ R) (hRM : R - 1 ≤ M) :
    ‖completion (c.hermitian M) β Q - completion (c.hermitian (R - 1)) β Q‖ ≤
      ‖Q‖ * f R (β * J) := by
  have hi : IntegrableOn (fun t : ℝ ↦
      min 2 (∑ m ∈ Ico R (M + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
        Real.sinh (2 * Real.pi * t / β)) (Ioi 0) := by
    have ht := integrableOn_tailKernel (M := M) hβ hJ hR (by norm_num : (0 : ℝ) ≤ 1)
    change IntegrableOn (fun t : ℝ ↦ tailKernel β J R M 1 t) (Ioi 0) at ht
    simpa only [tailKernel, one_mul] using ht
  calc
    _ ≤ ‖Q‖ * ((2 / β) * ∫ t : ℝ in Ioi 0, tailKernel β J R M 1 t) := by
      simpa only [tailKernel, one_mul] using
        chain_restriction_integral_bound hβ hJ.le c hR hRM hi
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (scalar_cutoff_bound hβ hJ hR (by norm_num : (0 : ℝ) ≤ 1) (by norm_num))
      (norm_nonneg Q)

/-- Source Eq. (4) after two actual opposite-direction cuts. The exact source
radius convention keeps R−1 extensions and starts both removed tails at R.
Their intermediate restriction is identified by an actual Hamiltonian equality. -/
theorem paired_chains_restriction_bound {Q : Matrix n n ℂ} {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (right left : Chain Q J) {R M₁ M₂ : ℕ}
    (hR : 1 ≤ R) (hRM₁ : R - 1 ≤ M₁) (hRM₂ : R - 1 ≤ M₂)
    (hjoin : right.H (R - 1) = left.H M₂) :
    ‖completion (right.hermitian M₁) β Q - completion (left.hermitian (R - 1)) β Q‖ ≤
      ‖Q‖ * f R (β * J) := by
  have hi : IntegrableOn (fun t : ℝ ↦
      min 2 (2 * ∑ m ∈ Ico R (max M₁ M₂ + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
        Real.sinh (2 * Real.pi * t / β)) (Ioi 0) := by
    exact integrableOn_tailKernel hβ hJ hR (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ ‖Q‖ * ((2 / β) * ∫ t : ℝ in Ioi 0,
        tailKernel β J R (max M₁ M₂) 2 t) :=
      paired_chains_restriction_integral_bound hβ hJ.le right left hR hRM₁ hRM₂ hjoin hi
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (scalar_cutoff_bound hβ hJ hR (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))
      (norm_nonneg Q)

end
end C113.ThermalRestriction
