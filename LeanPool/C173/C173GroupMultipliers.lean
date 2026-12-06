/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PhysicalWords
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A group multipliers for the physical C173 generator

Equation (A2) updates the quadratic weights by pointwise multiplication.
Equation (A4) extracts the linear and cubic members of one fixed group and
recursively produces its higher literal power-sum multipliers.
-/

@[expose] public section

open MvPolynomial C173CollectiveCommutator C173.PhysicalWords
open scoped BigOperators

namespace C173.GroupMultipliers

variable {ι : Type*} [Fintype ι]

/-- A polynomial power sum with arbitrary real site weights. -/
noncomputable def weightedPower (n : ℕ) (w : ι → ℝ) : Poly ι :=
  ∑ i, C (w i) * X i ^ n

/-- The literal power sum on a fixed finite subset of sites. -/
noncomputable def groupPower (J : Finset ι) (n : ℕ) : Poly ι :=
  ∑ i ∈ J, X i ^ n

private noncomputable def groupWeights (J : Finset ι) (i : ι) : ℝ := by
  classical
  exact if i ∈ J then 1 else 0

private theorem groupPower_eq_weightedPower (J : Finset ι) (n : ℕ) :
    groupPower J n = weightedPower n (groupWeights J) := by
  classical
  have hJ : Finset.univ.filter (fun i ↦ i ∈ J) = J := by
    ext i
    simp
  calc
    groupPower J n = ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ J), (X i : Poly ι) ^ n := by
      rw [hJ, groupPower]
    _ = _ := by
      rw [Finset.sum_filter, weightedPower]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ J <;> simp [groupWeights, hi]

private theorem partial_weightedPower (n : ℕ) (w : ι → ℝ) (i : ι) :
    pderiv i (weightedPower n w) = C ((n : ℝ) * w i) * X i ^ (n - 1) := by
  classical
  simp only [weightedPower, map_sum, pderiv_C_mul, pderiv_pow]
  rw [Finset.sum_eq_single i]
  · simp only [pderiv_X_self, mul_one, map_mul, map_natCast]
    ring
  · intro j _ hij
    rw [pderiv_X_of_ne hij, mul_zero, mul_zero]
  · simp

/-- The printed carré du champ gives the complete weighted power-sum commutator. -/
theorem physical_weightedPower_double (T : ℝ) (F : ι → Poly ι) (n m : ℕ) (a b : ι → ℝ) :
    comm (comm (physicalOp T F) (mulOp (weightedPower n a))) (mulOp (weightedPower m b)) =
      (-2 * T * (n : ℝ) * (m : ℝ)) •
        mulOp (weightedPower (n - 1 + (m - 1)) (fun i ↦ a i * b i)) := by
  rw [physical_double_mul]
  apply LinearMap.ext
  intro p
  change ((-2 * T) • ∑ i, pderiv i (weightedPower n a) * pderiv i (weightedPower m b)) * p =
    (-2 * T * (n : ℝ) * (m : ℝ)) •
      (weightedPower (n - 1 + (m - 1)) (fun i ↦ a i * b i) * p)
  simp only [partial_weightedPower]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, weightedPower,
    Finset.mul_sum]
  apply congrArg (· * p)
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_neg, map_ofNat, pow_add]
  ring

/-- The unnormalized `-8T` update in (A2), including the constant in `E`. -/
theorem physical_quadratic_update (T : ℝ) (F : ι → Poly ι) (c : ℝ) (a b : ι → ℝ) :
    comm (comm (physicalOp T F) (mulOp (weightedQuadratic a + C c)))
        (mulOp (weightedQuadratic b)) =
      (-8 * T) • mulOp (weightedQuadratic (fun i ↦ a i * b i)) := by
  calc
    _ = comm (comm (physicalOp T F) (mulOp (weightedPower 2 a)))
        (mulOp (weightedPower 2 b)) := by
      simp only [physical_double_mul, map_add, pderiv_C, add_zero, weightedQuadratic, weightedPower]
    _ = _ := by
      rw [physical_weightedPower_double]
      have hc : -2 * T * (2 : ℝ) * (2 : ℝ) = -8 * T := by ring
      simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, hc, weightedPower,
        weightedQuadratic]

/-- The normalized (A2) step sends the `k`th quadratic weights to the next powers. -/
theorem physical_A2_update (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι) (c : ℝ)
    (a : ι → ℝ) (k : ℕ) :
    (-8 * T)⁻¹ • (comm (comm (physicalOp T F) (mulOp (weightedQuadratic a + C c)))
        (mulOp (weightedQuadratic (fun i ↦ a i ^ k)))) =
      mulOp (weightedQuadratic (fun i ↦ a i ^ (k + 1))) := by
  rw [physical_quadratic_update, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) hT), one_smul]
  simp only [pow_succ, mul_comm]

omit [Fintype ι] in
private theorem groupWeights_square (J : Finset ι) (i : ι) :
    groupWeights J i * groupWeights J i = groupWeights J i := by
  classical
  by_cases hi : i ∈ J <;> simp [groupWeights, hi]

private theorem readout_eq_weightedPower :
    (readout : Poly ι) = weightedPower 1 (fun _ ↦ 1) := by
  simp only [readout, weightedPower, map_one, one_mul, pow_one]

/-- The first numerator in (A4), namely `[A, K₂]`, reads off the linear group sum. -/
theorem physical_group_linear (T : ℝ) (F : ι → Poly ι) (J : Finset ι) :
    comm (comm (physicalOp T F) (mulOp readout)) (mulOp (groupPower J 2)) =
      (-4 * T) • mulOp (groupPower J 1) := by
  rw [readout_eq_weightedPower, groupPower_eq_weightedPower J 2, physical_weightedPower_double,
    groupPower_eq_weightedPower J 1]
  have hc : -2 * T * (1 : ℝ) * (2 : ℝ) = -4 * T := by ring
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, hc, one_mul]

/-- The last numerator in (A4), with the literal `-6Tk` normalization. -/
theorem physical_group_power_recurrence (T : ℝ) (F : ι → Poly ι) (J : Finset ι) (k : ℕ)
    (hk : 3 ≤ k) :
    comm (comm (physicalOp T F) (mulOp (groupPower J 3))) (mulOp (groupPower J k)) =
      (-6 * T * (k : ℝ)) • mulOp (groupPower J (k + 1)) := by
  simp only [groupPower_eq_weightedPower, physical_weightedPower_double, Nat.cast_ofNat,
    Nat.reduceSub, groupWeights_square]
  have hn : 2 + (k - 1) = k + 1 := by omega
  rw [hn]
  have hc : -2 * T * (3 : ℝ) * (k : ℝ) = -6 * T * (k : ℝ) := by ring
  rw [hc]

private theorem weightedPower_const_mul (n : ℕ) (c : ℝ) (w : ι → ℝ) :
    weightedPower n (fun i ↦ c * w i) = c • weightedPower n w := by
  simp only [weightedPower, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum,
    map_mul, mul_assoc]

omit [Fintype ι] in
private theorem mulOp_smul (c : ℝ) (p : Poly ι) : mulOp (c • p) = c • mulOp p := by
  apply LinearMap.ext
  intro q
  change (c • p) * q = c • (p * q)
  simp only [Algebra.smul_def, mul_assoc]

/-- Once `W₃ = M_(∑ gᵢ² xᵢ³)` is supplied, its commutator with the group's
quadratic generator gives the second numerator in (A4). -/
theorem physical_group_cubic_projection (T : ℝ) (F : ι → Poly ι) (J : Finset ι)
    (g : ι → ℝ) (gJ : ℝ) (hgJ : ∀ i ∈ J, g i = gJ) :
    comm (comm (physicalOp T F) (mulOp (groupPower J 2)))
        (mulOp (weightedPower 3 (fun i ↦ g i ^ 2))) =
      (-12 * T * gJ ^ 2) • mulOp (groupPower J 3) := by
  rw [groupPower_eq_weightedPower J 2, physical_weightedPower_double,
    groupPower_eq_weightedPower J 3]
  have hw : (fun i ↦ groupWeights J i * g i ^ 2) = (fun i ↦ gJ ^ 2 * groupWeights J i) := by
    classical
    funext i
    by_cases hi : i ∈ J <;> simp [groupWeights, hi, hgJ]
  rw [hw, weightedPower_const_mul, mulOp_smul, smul_smul]
  have hc : -2 * T * (2 : ℝ) * (3 : ℝ) * gJ ^ 2 = -12 * T * gJ ^ 2 := by ring
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, hc]

/-- The first formula in (A4), including its normalization. -/
theorem physical_A4_linear (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι) (J : Finset ι) :
    (-4 * T)⁻¹ • comm (comm (physicalOp T F) (mulOp readout)) (mulOp (groupPower J 2)) =
      mulOp (groupPower J 1) := by
  rw [physical_group_linear, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) hT), one_smul]

/-- The middle formula in (A4) from the supplied cubic multiplier. -/
theorem physical_A4_cubic (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι) (J : Finset ι)
    (g : ι → ℝ) (gJ : ℝ) (hJ : gJ ≠ 0) (hgJ : ∀ i ∈ J, g i = gJ) :
    (-12 * T * gJ ^ 2)⁻¹ • comm (comm (physicalOp T F) (mulOp (groupPower J 2)))
        (mulOp (weightedPower 3 (fun i ↦ g i ^ 2))) = mulOp (groupPower J 3) := by
  have hscalar : -12 * T * gJ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hT) (pow_ne_zero 2 hJ)
  rw [physical_group_cubic_projection T F J g gJ hgJ, smul_smul,
    inv_mul_cancel₀ hscalar, one_smul]

/-- The recursive formula in (A4) with its exact inverse factor. -/
theorem physical_A4_higher (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι) (J : Finset ι)
    (k : ℕ) (hk : 3 ≤ k) :
    (-6 * T * (k : ℝ))⁻¹ •
      comm (comm (physicalOp T F) (mulOp (groupPower J 3))) (mulOp (groupPower J k)) =
        mulOp (groupPower J (k + 1)) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscalar : -6 * T * (k : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hT) hkR
  rw [physical_group_power_recurrence T F J k hk, smul_smul,
    inv_mul_cancel₀ hscalar, one_smul]

end C173.GroupMultipliers
