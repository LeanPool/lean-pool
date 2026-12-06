/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWPhysical

/-! Linear Majorana combinations and their thermal reversal. -/

@[expose] public section

open scoped BigOperators Matrix
open NormedSpace

noncomputable section

namespace C113
namespace JW

/-- The linear combination of the Majorana family with the given coefficients. -/
def majoranaCombination {ι B : Type*} [Fintype ι] [AddCommMonoid B] [Module ℂ B]
    (c : ι → B) (v : ι → ℂ) : B :=
  ∑ i, v i • c i

private theorem star_binarySign (a : ZMod 2) : star (binarySign a) = binarySign a := by
  unfold binarySign
  split <;> simp

private theorem pauliWord_adjoint {n : ℕ} (x z : SpinConfig n) :
    (pauliWordMatrix x z)ᴴ = binarySign (spinDot z x) • pauliWordMatrix x z := by
  ext u v
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply]
  unfold pauliWordMatrix
  have symm (a b : SpinConfig n) (h : a = x + b) : b = x + a := by
    have hx : x + x = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (x i)
    rw [h, ← add_assoc, hx, zero_add]
  by_cases h : u = x + v
  · rw [ite_eq_left (symm u v h), ite_eq_left h, star_binarySign]
    conv_lhs =>
      rw [h, spinDot_add_right, binarySign_add]
    rfl
  · have hv : v ≠ x + u := fun h' => h (symm v u h')
    rw [ite_eq_right hv, ite_eq_right h, star_zero, smul_zero]

theorem physicalMajorana_hermitian (n : ℕ) (j : Fin (2 * n + 1 + 1)) :
    (physicalMajorana n j).IsHermitian := by
  let r : Fin (2 * (n + 1)) := Fin.cast (by omega) j
  change (jwMajoranaMatrix (n + 1) r)ᴴ = jwMajoranaMatrix (n + 1) r
  rw [jwMajoranaMatrix, Matrix.conjTranspose_smul, pauliWord_adjoint, spinDot_jwMajorana,
    jwMajoranaZ_apply]
  have he : 2 * (jwMajoranaSite r).val + 1 ≤ r.val ↔ r.val % 2 = 1 := by
    change 2 * (r.val / 2) + 1 ≤ r.val ↔ _
    omega
  by_cases h : r.val % 2 = 1
  · simp [h, he.mpr h, jwMajoranaPhase]
  · simp [h, mt he.mp h, jwMajoranaPhase]

/-- Adjoint acts on linear Majoranas by coefficient conjugation. -/
theorem physicalMajoranaCombination_adjoint (n : ℕ) (v : Fin (2 * n + 1 + 1) → ℂ) :
    (majoranaCombination (physicalMajorana n) v)ᴴ =
      majoranaCombination (physicalMajorana n) (fun i => star (v i)) := by
  change star (∑ i, v i • physicalMajorana n i) = _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [star_smul, (physicalMajorana_hermitian n i).star_eq]

/-- Actual thermal conjugation on any linear physical Majorana input. -/
theorem physical_gibbs_linear {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (v : Fin (2 * n + 1 + 1) → ℂ) :
    let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
    M * majoranaCombination (physicalMajorana n) v * M⁻¹ =
      majoranaCombination (physicalMajorana n) ((exp (skewJacobi (physicalGamma h J) β)) *ᵥ v) := by
  dsimp only [majoranaCombination]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc,
    physical_gibbs_conjugation_inv h J β, Matrix.mulVec, dotProduct, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- Reversal of a physical linear jump acts by multiplying the conjugated
coefficient vector by R. -/
theorem physical_gibbs_reversal_linear {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (v : Fin (2 * n + 1 + 1) → ℂ) :
    let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
    M * (majoranaCombination (physicalMajorana n) v)ᴴ * M⁻¹ =
      majoranaCombination (physicalMajorana n)
        ((exp (skewJacobi (physicalGamma h J) β)) *ᵥ (fun i => star (v i))) := by
  rw [physicalMajoranaCombination_adjoint]
  exact physical_gibbs_linear h J β _

end JW
end C113
