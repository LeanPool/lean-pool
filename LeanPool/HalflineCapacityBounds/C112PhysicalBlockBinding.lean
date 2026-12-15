/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalThreeAngle
public import LeanPool.HalflineCapacityBounds.C112HermiteOrthonormal
public import LeanPool.HalflineCapacityBounds.C112HermiteBlockEntry

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite
open C112

private lemma angle_sum (m n : ℕ) :
    1 + conj (phase 1) ^ m * phase 1 ^ n + conj (phase (-1)) ^ m * phase (-1) ^ n =
      3 * hermiteThreeAngleFactor m n := by
  let a := 2 * (Real.pi : ℂ) * Complex.I / 3
  let w := hermiteThirdRoot
  let d := w ^ ((n : ℤ) - (m : ℤ))
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hBackward : phase (-1) = w := phase_backward_exp
  have hW : w ^ 3 = 1 := by
    rw [← hBackward]
    exact phase_cube (-1) (by norm_num)
  have hForward : phase 1 = w⁻¹ := by
    rw [phase_forward_exp, Complex.exp_neg]
    rfl
  have hc : conj w = w⁻¹ := by
    change conj (Complex.exp a) = (Complex.exp a)⁻¹
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    dsimp [a]
    have h2 : conj (2 : ℂ) = 2 := by
      simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2 : ℝ)
    have h3 : conj (3 : ℂ) = 3 := by
      simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (3 : ℝ)
    rw [map_div₀, map_mul, map_mul, h2, h3, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hci : conj (w⁻¹) = w := by rw [map_inv₀, hc, inv_inv]
  have hd : d ≠ 0 := zpow_ne_zero _ hw
  have he₂ : (w⁻¹) ^ m * w ^ n = d := by
    dsimp only [d]
    rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv, mul_comm]
  have he₁ : w ^ m * (w⁻¹) ^ n = d⁻¹ := by
    rw [← he₂, mul_inv]
    simp only [← inv_pow, inv_inv]
  have he₃ : d ^ 3 = 1 := by
    change (w ^ ((n : ℤ) - (m : ℤ))) ^ (3 : ℤ) = 1
    have hi : w ^ (3 : ℤ) = 1 := by exact_mod_cast hW
    rw [← zpow_mul, mul_comm, zpow_mul, hi, one_zpow]
  have he₄ : d⁻¹ = d ^ 2 := by
    calc
      _ = d⁻¹ * d ^ 3 := by rw [he₃,mul_one]
      _ = _ := by rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [hForward, hBackward, hc, hci, he₁, he₂, he₄]
  change 1 + d ^ 2 + d = 3 * ((1 + d + d ^ 2) / 3)
  ring

/-- The actual corrected observable has exactly the three-angle residue
selection in the physical scaled Hermite modes. -/
theorem correctedBackflow_residue_matrix (m n : ℕ) :
    ⟪inputScale (orbital m), correctedBackflow (inputScale (orbital n))⟫_ℂ =
      (if m % 3 = n % 3 then (3 : ℂ) else 0) * ⟪orbital m, positiveMomentum (orbital n)⟫_ℂ -
        2*⟪orbital m, orbital n⟫_ℂ := by
  rw [correctedBackflow_hermite_matrix, angle_sum, hermiteThreeAngleResidues]
  split <;> ring

private lemma p_eq (j : ℕ) : p j = hermiteEvenAmplitude j := by
  have hp : (Real.sqrt (Real.sqrt Real.pi))⁻¹ = Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_nonneg,
      Real.rpow_neg Real.pi_nonneg]
    norm_num
  simp only [p, hermiteEvenAmplitude, hp, c, centralWeight, Nat.centralBinom_eq_two_mul_choose]

/-- The actual normalized-integral A.3 amplitudes agree with the scalar
kernel used in the weighted block and trace-cancellation proofs. -/
theorem real_sign_kernel (j t : ℕ) :
    p j * r t / (2 * ((t : ℝ) - j + 1 / 2)) = hermiteKernel j t := by
  simp only [r, hermiteKernel, hermiteOddAmplitude, p_eq]

/-- Exact off-diagonal element of the actual corrected observable, using the
same three-angle entry and scalar weight model as the Appendix A.1 block. -/
theorem correctedBackflow_even_odd_entry (j t : ℕ) :
    ⟪inputScale (orbital (2 * j)), correctedBackflow (inputScale (orbital (2 * t + 1)))⟫_ℂ =
      hermiteThreeAngleEntry j t := by
  have hi := (orthonormal_iff_ite.mp actualHermite_orthonormal) (2 * j) (2 * t + 1)
  rw [ite_eq_right (show 2 * j ≠ 2 * t + 1 by omega)] at hi
  rw [correctedBackflow_hermite_matrix, angle_sum, hi, mul_zero, sub_zero]
  have h := positiveMomentum_orbital_inner (2 * j) (2 * t + 1)
  rw [hi, zero_add, sign_inner_A3, real_sign_kernel] at h
  unfold hermiteThreeAngleEntry
  linear_combination ((3 / 2 : ℂ) * hermiteThreeAngleFactor (2 * j) (2 * t + 1)) * h

/-- The literal selected physical entry agrees with (A.5), including the
punctured even sector in the exceptional block. -/
theorem correctedBackflow_selected_entry
    (s : Fin 3) (j t : ℕ) (h : hermiteEvenPhysical s j) :
    ⟪inputScale (orbital (2 * hermiteEvenIndex s j)), correctedBackflow
      (inputScale (orbital (2 * hermiteOddIndex s t + 1)))⟫_ℂ =
        -((hermiteEvenWeight s j : ℂ) * (hermiteKernel j t : ℂ) *
          (hermiteOddWeight s t : ℂ)) / 2 := by
  rw [correctedBackflow_even_odd_entry, hermiteThreeAngleEntry_selected s j t h]

/-- The orthonormal Hermite matrix in each same-parity sector is the
diagonal −I/2 required by the physical three-angle blocks. -/
theorem correctedBackflow_sameParity (m n : ℕ) (h : m % 2 = n % 2) :
    ⟪inputScale (orbital m), correctedBackflow (inputScale (orbital n))⟫_ℂ =
      if m = n then (-1 / 2 : ℂ) else 0 := by
  have hi := (orthonormal_iff_ite.mp actualHermite_orthonormal) m n
  have he := positiveMomentum_orbital_inner m n
  rw [correctedBackflow_residue_matrix]
  by_cases hm : m = n
  · subst n
    simp only [ite_true] at hi ⊢
    rw [hi, sign_inner_sameParity m m rfl, add_zero] at he
    rw [hi]
    linear_combination (3 / 2 : ℂ) * he
  · simp only [hm, ite_false] at hi ⊢
    rw [hi, sign_inner_sameParity m n h, zero_add] at he
    have hP := (mul_eq_zero.mp he).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    rw [hi, hP]
    ring

/-- Self-adjointness of the exact corrected physical observable. -/
theorem correctedBackflow_selfAdjoint : IsSelfAdjoint correctedBackflow := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  unfold correctedBackflow
  rw [map_sub, map_sub, (leftProjectionAt_selfAdjoint 1).adjoint_eq,
    (leftProjectionAt_selfAdjoint (-1)).adjoint_eq,
    (lineCut_selfAdjoint (Set.Iio (0 : ℝ)) measurableSet_Iio).adjoint_eq]

theorem correctedBackflow_odd_even_entry (j t : ℕ) :
    ⟪inputScale (orbital (2 * t + 1)), correctedBackflow (inputScale (orbital (2 * j)))⟫_ℂ =
      conj (hermiteThreeAngleEntry j t) := by
  rw [← correctedBackflow_even_odd_entry, inner_conj_symm]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp correctedBackflow_selfAdjoint
  exact (hs (inputScale (orbital (2 * t + 1))) (inputScale (orbital (2 * j)))).symm


end C112.Hermite
