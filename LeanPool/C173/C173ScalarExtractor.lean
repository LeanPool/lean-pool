/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The polynomial scalar extractor for C173, §3.2 and Appendix A. -/

@[expose] public section

open MvPolynomial

namespace C173.ScalarExtractor

noncomputable section

variable {ι : Type*}

local notation "P" => MvPolynomial ι ℝ

/-- Differentiation in the direction whose entries are all one. -/
def collective : Derivation ℝ P P :=
  mkDerivation ℝ (fun _ : ι ↦ 1)

@[simp] private theorem collective_X (i : ι) : collective (X i) = 1 := by
  simp only [collective, mkDerivation_X]

/-- The collective derivation really is the sum of the formal coordinate derivatives. -/
theorem collective_eq_sum_pderiv [Fintype ι] (p : P) :
    collective p = ∑ j, pderiv j p := by
  classical
  have hD : (collective : Derivation ℝ P P) = ∑ j, pderiv j := by
    apply derivation_ext (R := ℝ) (σ := ι) (A := P)
    intro i
    change collective (X i) =
      (((∑ j, pderiv j : Derivation ℝ P P) : P →ₗ[ℝ] P) (X i))
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, collective_X]
    simp [Pi.single_apply]
  rw [hD]
  change (((∑ j, pderiv j : Derivation ℝ P P) : P →ₗ[ℝ] P) p) = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem collective_mul (p q : P) :
    collective (p * q) = collective p * q + p * collective q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q, add_comm]

private theorem collective_pow (p : P) (n : ℕ) :
    collective (p ^ n) = (n : P) * p ^ (n - 1) * collective p := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem collective_C_mul (r : ℝ) (p : P) :
    collective (C r * p) = C r * collective p := by
  rw [collective_mul, derivation_C, zero_mul, zero_add]

private theorem collective_numeral (n : ℕ) :
    collective (n : P) = 0 :=
  Derivation.map_natCast collective n

variable [Fintype ι]

/-- The manuscript row sums `r = K 1`. -/
def rowSum (K : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, K i j

/-- The linear coordinate `(Kx)ᵢ`. -/
def coupling (K : ι → ι → ℝ) (i : ι) : P := ∑ j, C (K i j) * X j

private theorem collective_coupling (K : ι → ι → ℝ) (i : ι) :
    collective (coupling K i) = C (rowSum K i) := by
  simp only [coupling, rowSum, map_sum, collective_C_mul, collective_X, mul_one]

/-- The force coordinate `(Kx + gx³ + h)ᵢ` in Eqs. (8) and (9). -/
def force (K : ι → ι → ℝ) (g h : ι → ℝ) (i : ι) : P :=
  coupling K i + C (g i) * X i ^ 3 + C (h i)

/-- The polynomial multiplying in `B`, before the third collective derivative. -/
def b (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) : P :=
  ∑ i, (force K g h i * (C (rowSum K i) + C (3 * g i) * X i ^ 2) -
    C (6 * T * g i) * X i)

private theorem collective_force (K : ι → ι → ℝ) (g h : ι → ℝ) (i : ι) :
    collective (force K g h i) = C (rowSum K i) + C (3 * g i) * X i ^ 2 := by
  simp only [force, map_add, collective_coupling, collective_C_mul, collective_pow,
    collective_X, derivation_C, mul_one, add_zero, map_mul, map_ofNat]
  norm_num
  ring

/-- The potential multiplier in the transformed Hamiltonian in Eq. (8). -/
def transformedPotential (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) : P :=
  C ((4 * T)⁻¹) * (∑ i, force K g h i ^ 2) -
    C ((2 : ℝ)⁻¹) * (C (∑ i, K i i) + ∑ i, C (3 * g i) * X i ^ 2)

/-- Appendix A's identity `b = 2T D U` for the printed potential. -/
theorem scaled_collective_potential (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) :
    C (2 * T) * collective (transformedPotential T K g h) = b T K g h := by
  have hforce : (C (2 * T) : P) * C ((4 * T)⁻¹) * 2 = 1 := by
    rw [← map_ofNat C, ← map_mul, ← map_mul, ← C_1]
    congr 1
    field_simp
    ring
  have hdiv : (C (2 * T) : P) * C ((2 : ℝ)⁻¹) = C T := by
    rw [← map_mul]
    congr 1
    ring
  simp only [transformedPotential, b, map_sub, collective_C_mul, map_add, map_sum,
    collective_pow, collective_X, derivation_C, Finset.sum_const_zero, zero_add, mul_one,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hdiv, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← mul_assoc, hforce, one_mul, collective_force]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← map_ofNat C, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    ring

omit [Fintype ι] in
private theorem third_derivative_term (x l : P) (G R H c : ℝ)
    (hx : collective x = 1) (hl : collective l = C R) :
    collective (collective (collective
      ((l + C G * x ^ 3 + C H) * (C R + C (3 * G) * x ^ 2) - C c * x))) =
      C (180 * G ^ 2) * x ^ 2 + C (24 * G * R) := by
  simp only [map_add, map_sub, collective_mul, collective_pow,
    derivation_C, hx, hl, zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero,
    map_pow, map_mul, map_ofNat, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    show collective (2 : P) = 0 from collective_numeral 2,
    show collective (3 : P) = 0 from collective_numeral 3]
  norm_num
  ring

/-- Equation (9), for any finite coordinate set, with both coefficients exact.
The formal polynomial identity allows arbitrary real entries of `K`, `g`, and `h`. -/
theorem third_collective_b (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    collective (collective (collective (b T K g h))) =
      (∑ i, C (180 * (g i) ^ 2) * X i ^ 2) + C (24 * ∑ i, g i * rowSum K i) := by
  simp only [b, force, map_sum, third_derivative_term _ _ _ _ _ _ (collective_X _)
    (collective_coupling _ _)]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, map_sum, map_mul, mul_assoc]

local notation "Op" => Module.End ℝ P

/-- Formal operator commutator with the manuscript's order `AB - BA`. -/
def comm (A B : Op) : Op := A * B - B * A

/-- Formal transformed operator `A = -2TD`. -/
def transformedA (T : ℝ) : Op := (-2 * T) • collective.toLinearMap

omit [Fintype ι] in
private theorem comm_A_mul (T : ℝ) (p : P) :
    comm (transformedA T) (LinearMap.mulLeft ℝ p) =
      LinearMap.mulLeft ℝ (C (-2 * T) * collective p) := by
  apply LinearMap.ext
  intro q
  simp only [comm, transformedA, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    collective_mul, ← C_mul']
  ring

/-- Equation (10) on the polynomial domain. The word normalization retains its
minus sign and its factor `1440`, including the resulting additive constant. -/
theorem extracted_operator (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    (-(1 : ℝ) / 1440) • comm (transformedA T)
      (comm (transformedA T) (comm (transformedA T) (LinearMap.mulLeft ℝ (b T K g h)))) =
      LinearMap.mulLeft ℝ
        ((∑ i, C (T ^ 3 * (g i) ^ 2) * X i ^ 2) + C (2 * T ^ 3 / 15 * ∑ i, g i * rowSum K i)) := by
  simp only [comm_A_mul, collective_C_mul, third_collective_b]
  have hscale : (C (-(1 : ℝ) / 1440) : P) * C (-2 * T) * C (-2 * T) * C (-2 * T) =
      C (T ^ 3 / 180) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    ring
  have hnormalize :
      C (T ^ 3 / 180) *
        ((∑ i, C (180 * (g i) ^ 2) * X i ^ 2) + C (24 * ∑ i, g i * rowSum K i)) =
      (∑ i, C (T ^ 3 * (g i) ^ 2) * X i ^ 2) + C (2 * T ^ 3 / 15 * ∑ i, g i * rowSum K i) := by
    rw [mul_add, Finset.mul_sum, ← map_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← map_mul]
      congr 2
      ring
    · congr 1
      ring
  apply LinearMap.ext
  intro q
  simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, ← C_mul', ← mul_assoc]
  rw [hscale, hnormalize]

end

end C173.ScalarExtractor
