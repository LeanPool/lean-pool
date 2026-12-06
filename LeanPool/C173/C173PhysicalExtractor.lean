/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173CollectiveCommutator
public import LeanPool.C173.C173ScalarExtractor
import Mathlib.Tactic.Ring

/-! The literal C173 extractor in the original polynomial diffusion representation. -/

@[expose] public section

open MvPolynomial

namespace C173.PhysicalExtractor

open C173CollectiveCommutator
open ScalarExtractor (b coupling force rowSum)

variable {ι : Type*} [Fintype ι]

noncomputable section

private theorem partial_force [DecidableEq ι] (K : ι → ι → ℝ) (g h : ι → ℝ) (i j : ι) :
    pderiv i (force K g h j) = C (K j i) +
      (if j = i then C (3 * g j) * X j ^ 2 else 0) := by
  have hc : pderiv i (coupling K j) = C (K j i) := by
    simp [coupling, map_sum, pderiv_X, Pi.single_apply]
  simp only [force, map_add, hc, pderiv_C_mul, pderiv_pow, Nat.cast_ofNat,
    Nat.reduceSub, pderiv_X, Pi.single_apply, pderiv_C, add_zero]
  split
  · simp_all only [mul_one, map_mul, map_ofNat]
    ring
  · simp_all only [mul_zero, add_zero]

private theorem collective_force (K : ι → ι → ℝ) (g h : ι → ℝ) (i : ι) :
    collective (force K g h i) = C (rowSum K i) + C (3 * g i) * X i ^ 2 := by
  classical
  simp only [collective, LinearMap.sum_apply, Derivation.coeFn_coe, partial_force,
    Finset.sum_add_distrib, rowSum, map_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private theorem partial_force_sum (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hK : ∀ i j, K i j = K j i) (i : ι) :
    pderiv i (∑ j, force K g h j) = C (rowSum K i) + C (3 * g i) * X i ^ 2 := by
  classical
  simp only [map_sum, partial_force, Finset.sum_add_distrib, rowSum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg C (hK j i)
  · simp

/-- The physical, untransformed commutator `B` is multiplication by the printed `b`. -/
theorem physical_B (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    comm (physicalOp T (force K g h))
        (comm (physicalOp T (force K g h)) (mulOp readout)) = mulOp (b T K g h) := by
  have hj (i : ι) : collective (force K g h i) = pderiv i (∑ j, force K g h j) := by
    rw [collective_force, partial_force_sum K g h hK]
  rw [physical_comm_twice T (force K g h) hj]
  congr 1
  simp only [physicalOp, LinearMap.add_apply, LinearMap.smul_apply, laplacian,
    firstOrder, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    partial_force_sum K g h hK, b]
  change (-T) • (∑ i, pderiv i (C (rowSum K i) + C (3 * g i) * X i ^ 2)) +
    (∑ i, force K g h i * (C (rowSum K i) + C (3 * g i) * X i ^ 2)) = _
  simp only [pderiv_C_mul, map_add, pderiv_C, zero_add, pderiv_pow, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, pderiv_X_self, mul_one, Algebra.smul_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [MvPolynomial.algebraMap_eq, map_mul, map_neg, map_ofNat]
  ring

private theorem transformed_comm_A_mul (T : ℝ) (p : Poly ι) :
    ScalarExtractor.comm (ScalarExtractor.transformedA T) (LinearMap.mulLeft ℝ p) =
      mulOp ((-2 * T) • collective p) := by
  let F : ι → Poly ι := fun _ ↦ 0
  have h := physical_comm_A_mul T F p
  rw [physical_comm_readout T F] at h
  have hF : (∑ j, F j) = 0 := by simp [F]
  have h0 : mulOp (0 : Poly ι) = 0 := by
    apply LinearMap.ext
    intro f
    change (0 : Poly ι) * f = 0
    exact zero_mul f
  rw [hF, h0, add_zero] at h
  have hD : ScalarExtractor.collective.toLinearMap = (collective : Op ι) := by
    apply LinearMap.ext
    intro f
    change ScalarExtractor.collective f = collective f
    rw [ScalarExtractor.collective_eq_sum_pderiv]
    simp only [collective, LinearMap.sum_apply, Derivation.coeFn_coe]
  have hM : LinearMap.mulLeft ℝ p = mulOp p := by
    apply LinearMap.ext
    intro f
    rfl
  rw [ScalarExtractor.transformedA, hD, hM]
  exact h

/-- The literal original diffusion word equals the quadratic-plus-constant of Eq. (10). -/
theorem physical_E (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    let H := physicalOp T (force K g h)
    let A := comm H (mulOp readout)
    (-(1 : ℝ) / 1440) • comm A (comm A (comm A (comm H A))) =
      mulOp ((∑ i, C (T ^ 3 * (g i) ^ 2) * X i ^ 2) +
        C (2 * T ^ 3 / 15 * ∑ i, g i * rowSum K i)) := by
  dsimp only
  rw [physical_B T K g h hK]
  simp only [physical_comm_A_mul]
  have h := ScalarExtractor.extracted_operator T K g h
  have hM (p : Poly ι) : LinearMap.mulLeft ℝ p = mulOp p := by
    apply LinearMap.ext
    intro f
    rfl
  simp only [transformed_comm_A_mul, ← hM] at h ⊢
  exact h

end

end C173.PhysicalExtractor
