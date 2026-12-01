/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The sech-orthonormal polynomials and the Laplace kernel

Definitions and algebra behind the Laplace box majorant
(`SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace`).

* `SoS.AntiConcentration.sechPoly k = L_k`: `L_0 = 1`, `L_1 = 2x`,
  `(k + 2) L_{k+2} = 2x L_{k+1} - (k + 1) L_k`, orthonormal for `sech(πx) dx`.
* `SoS.AntiConcentration.sechCoef j = a_j = 4^{-j} C(2j, j)` and
  `SoS.AntiConcentration.oddCoef j = c_j = 1/((2j + 1) a_j)`, with `a_j² ≤ 1/(j + 1)`,
  `a_j² ≥ 1/(4j)` for `j ≥ 1`, and `c_j² ≤ 2/(j + 1)`.
* `SoS.AntiConcentration.laplaceKernel n = K_n = ∑_{j ≤ n} a_j²`, with `K_{2^M} ≥ (M + 1)/8`, and
  `SoS.AntiConcentration.sechKernelPoly n = P_n = K_n⁻¹ ∑_{j ≤ n} (-1)^j a_j L_{2j}`.
* The shears (`SoS.AntiConcentration.evenShear j = E_j`,
  `SoS.AntiConcentration.oddShear (j + 1) = O_j`): `L_{2j} = (-1)^j a_j E_j`,
  `L_{2j+1} = (-1)^j c_j O_j`, `O_j = O_{j-1} + 2 a_j² x E_j`, `E_{j+1} = E_j - 2 c_j² x O_j`,
  so `P_n = K_n⁻¹ ∑_{j ≤ n} a_j² E_j`.
* `P_n(x) = P⁺_n(-x²)` for a polynomial `P⁺_n` (`SoS.AntiConcentration.posKernel`) of degree at
  most `n` with nonnegative coefficients, `P⁺_n(0) = 1`, and `P⁺_{2^M}(μ²) ≤ e^{6μ(M + 1)}`.

**Proof.** `E_j(x) = A_j(-x²)` and `O_j(x) = x B_j(-x²)`, where `B_j = B_{j-1} + 2 a_j² A_j` and
`A_{j+1} = A_j + 2 c_j² y B_j` have nonnegative coefficients; the relations with `L_k` follow from
`a_{j+1} = (2j + 1)/(2j + 2) a_j` by induction. At `y = μ²` the sum `A_j + μ B_{j-1}` grows by the
factors `(1 + 2 a_j² μ)(1 + 2 c_j² μ) ≤ e^{2μ(a_j² + c_j²)}`, and
`∑_{j < 2^M} (a_j² + c_j²) ≤ 3 H_{2^M} ≤ 3(M + 1)`.
-/

@[expose] public section

namespace SoS.AntiConcentration

open Polynomial Finset

/-! ### The orthonormal polynomials -/

/-- The orthonormal polynomials `L_k` of the weight `sech(πx)`: `L_0 = 1`, `L_1 = 2x`, and
`(k + 2) L_{k+2} = 2x L_{k+1} - (k + 1) L_k`. -/
noncomputable def sechPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 2 * X
  | k + 2 => C ((k + 2 : ℝ)⁻¹) * (C 2 * X * sechPoly (k + 1) - C ((k : ℝ) + 1) * sechPoly k)

theorem sechPoly_zero : sechPoly 0 = 1 := rfl

theorem sechPoly_one : sechPoly 1 = C 2 * X := rfl

theorem sechPoly_add_two (k : ℕ) : sechPoly (k + 2) =
    C ((k + 2 : ℝ)⁻¹) * (C 2 * X * sechPoly (k + 1) - C ((k : ℝ) + 1) * sechPoly k) := rfl

/-- The three-term recurrence `x L_0 = L_1/2`. -/
theorem X_mul_sechPoly_zero : X * sechPoly 0 = C (1 / 2) * sechPoly 1 := by
  apply Polynomial.funext
  intro x
  simp only [sechPoly_zero, sechPoly_one, eval_mul, eval_X, eval_one, eval_C]
  ring

/-- The three-term recurrence `x L_{k+1} = ((k + 2)/2) L_{k+2} + ((k + 1)/2) L_k`. -/
theorem X_mul_sechPoly_succ (k : ℕ) : X * sechPoly (k + 1) =
    C (((k : ℝ) + 2) / 2) * sechPoly (k + 2) + C (((k : ℝ) + 1) / 2) * sechPoly k := by
  apply Polynomial.funext
  intro x
  simp only [sechPoly_add_two, eval_mul, eval_sub, eval_add, eval_X, eval_C]
  field_simp
  ring

/-! ### Coefficients -/

/-- `a_j = 4^{-j} C(2j, j)`; `L_{2j}(0) = (-1)^j a_j`. -/
noncomputable def sechCoef (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4 ^ j

/-- `c_j = 1/((2j + 1) a_j)`. -/
noncomputable def oddCoef (j : ℕ) : ℝ := ((2 * j + 1) * sechCoef j)⁻¹

theorem sechCoef_zero : sechCoef 0 = 1 := by
  simp [sechCoef]

theorem sechCoef_pos (j : ℕ) : 0 < sechCoef j := by
  have := Nat.centralBinom_pos j
  unfold sechCoef
  positivity

theorem sechCoef_succ (j : ℕ) :
    sechCoef (j + 1) = sechCoef j * ((2 * j + 1) / (2 * j + 2)) := by
  have h := Nat.succ_mul_centralBinom_succ j
  have h' : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * j.centralBinom := by
    exact_mod_cast h
  have hc : ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * j.centralBinom / (j + 1) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact h'
  rw [sechCoef, sechCoef, hc, pow_succ]
  field_simp
  ring

theorem oddCoef_zero : oddCoef 0 = 1 := by
  simp [oddCoef, sechCoef_zero]

/-- `a_j² ≤ 1/(j + 1)`. -/
theorem sq_sechCoef_le (j : ℕ) : sechCoef j ^ 2 ≤ ((j : ℝ) + 1)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  induction j with
  | zero => simp [sechCoef_zero]
  | succ j ih =>
    rw [sechCoef_succ, mul_pow, div_pow]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have ha := sq_nonneg (sechCoef j)
    have key : ((j + 1 : ℕ) + 1 : ℝ) * (2 * j + 1) ^ 2 ≤ ((j : ℝ) + 1) * (2 * j + 2) ^ 2 := by
      push_cast
      nlinarith
    calc _ = sechCoef j ^ 2 * ((((j + 1 : ℕ) : ℝ) + 1) * (2 * j + 1) ^ 2) / (2 * j + 2) ^ 2 := by
          ring
      _ ≤ sechCoef j ^ 2 * (((j : ℝ) + 1) * (2 * j + 2) ^ 2) / (2 * j + 2) ^ 2 := by gcongr
      _ = ((j : ℝ) + 1) * sechCoef j ^ 2 := by field_simp
      _ ≤ 1 := ih

/-- `a_j² ≥ 1/(4j)` for `j ≥ 1`. -/
theorem inv_le_sq_sechCoef {j : ℕ} (hj : 1 ≤ j) : (4 * j : ℝ)⁻¹ ≤ sechCoef j ^ 2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [← one_div, div_le_iff₀ (by positivity), mul_comm]
  induction j, hj using Nat.le_induction with
  | base => norm_num [sechCoef_succ, sechCoef_zero]
  | succ j hj ih =>
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    rw [sechCoef_succ, mul_pow, div_pow]
    push_cast
    have ha := sq_nonneg (sechCoef j)
    have key : 4 * (j : ℝ) * (2 * j + 2) ^ 2 ≤ 4 * ((j : ℝ) + 1) * (2 * j + 1) ^ 2 := by nlinarith
    calc (1 : ℝ) ≤ 4 * j * sechCoef j ^ 2 := ih hj0
      _ = sechCoef j ^ 2 * (4 * j * (2 * j + 2) ^ 2) / (2 * j + 2) ^ 2 := by field_simp
      _ ≤ sechCoef j ^ 2 * (4 * ((j : ℝ) + 1) * (2 * j + 1) ^ 2) / (2 * j + 2) ^ 2 := by gcongr
      _ = _ := by ring

/-- `c_j² ≤ 2/(j + 1)`. -/
theorem sq_oddCoef_le (j : ℕ) : oddCoef j ^ 2 ≤ 2 / ((j : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [oddCoef_zero]
  · have h := inv_le_sq_sechCoef hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ha := sechCoef_pos j
    rw [oddCoef, inv_pow, mul_pow]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ 2 / (j + 1) * ((2 * j + 1) ^ 2 * (4 * j : ℝ)⁻¹) := by
          rw [← div_eq_mul_inv, div_mul_div_comm, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := by gcongr

/-- `(2j + 1) a_j²` is antitone, i.e. `r_j = c_j/a_j` is monotone. -/
theorem mul_sq_sechCoef_succ_le (j : ℕ) :
    (2 * (j + 1 : ℕ) + 1) * sechCoef (j + 1) ^ 2 ≤ (2 * j + 1) * sechCoef j ^ 2 := by
  rw [sechCoef_succ, mul_pow, div_pow]
  push_cast
  have ha := sq_nonneg (sechCoef j)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have key : (2 * (j : ℝ) + 3) * (2 * j + 1) ^ 2 ≤ (2 * j + 1) * (2 * j + 2) ^ 2 := by nlinarith
  calc (2 * ((j : ℝ) + 1) + 1) * (sechCoef j ^ 2 * ((2 * j + 1) ^ 2 / (2 * j + 2) ^ 2))
      = sechCoef j ^ 2 * ((2 * (j : ℝ) + 3) * (2 * j + 1) ^ 2) / (2 * j + 2) ^ 2 := by ring
    _ ≤ sechCoef j ^ 2 * ((2 * j + 1) * (2 * j + 2) ^ 2) / (2 * j + 2) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- `(2j + 1) a_j² ≤ 1`, i.e. `r_j = c_j/a_j ≥ 1`. -/
theorem mul_sq_sechCoef_le_one (j : ℕ) : (2 * j + 1) * sechCoef j ^ 2 ≤ 1 := by
  induction j with
  | zero => simp [sechCoef_zero]
  | succ j ih => exact (mul_sq_sechCoef_succ_le j).trans ih

/-- `(2j + 1) a_j² ≥ 1/2`, i.e. `r_j = c_j/a_j ≤ 2`. -/
theorem half_le_mul_sq_sechCoef (j : ℕ) : 1 / 2 ≤ (2 * j + 1) * sechCoef j ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [sechCoef_zero]
  · have h := inv_le_sq_sechCoef hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    calc (1 : ℝ) / 2 ≤ (2 * j + 1) * (4 * j : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
      _ ≤ _ := by gcongr

/-- `H_{2^M} ≤ M + 1`. -/
theorem sum_range_two_pow_inv_le (M : ℕ) : ∑ j ∈ range (2 ^ M), ((j : ℝ) + 1)⁻¹ ≤ M + 1 := by
  have h := harmonic_le_one_add_log (2 ^ M)
  have hH : ((harmonic (2 ^ M) : ℚ) : ℝ) = ∑ j ∈ range (2 ^ M), ((j : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  have hlog : Real.log ((2 ^ M : ℕ) : ℝ) ≤ M := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  rw [← hH]
  linarith

/-! ### The kernel -/

/-- `K_n = ∑_{j ≤ n} a_j²`. -/
noncomputable def laplaceKernel (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), sechCoef j ^ 2

/-- `P_n = K_n⁻¹ ∑_{j ≤ n} (-1)^j a_j L_{2j}`, the Christoffel–Darboux kernel of the
`L_k` at `0` normalized by `P_n(0) = 1`. -/
noncomputable def sechKernelPoly (n : ℕ) : ℝ[X] :=
  C (laplaceKernel n)⁻¹ * ∑ j ∈ range (n + 1), C ((-1) ^ j * sechCoef j) * sechPoly (2 * j)

theorem one_le_laplaceKernel (n : ℕ) : 1 ≤ laplaceKernel n := by
  have h := single_le_sum (f := fun j ↦ sechCoef j ^ 2) (fun j _ ↦ sq_nonneg _)
    (mem_range.2 (Nat.succ_pos n))
  unfold laplaceKernel
  simpa [sechCoef_zero] using h

theorem laplaceKernel_pos (n : ℕ) : 0 < laplaceKernel n :=
  zero_lt_one.trans_le (one_le_laplaceKernel n)

/-- `K_{2^M} ≥ (M + 1)/8`. -/
theorem le_laplaceKernel (M : ℕ) : ((M : ℝ) + 1) / 8 ≤ laplaceKernel (2 ^ M) := by
  set n := 2 ^ M
  have hsum : (1 / 4 : ℝ) * ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ ≤
      ∑ j ∈ range n, sechCoef (j + 1) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have h := inv_le_sq_sechCoef (Nat.succ_pos j)
    push_cast at h
    calc (1 / 4 : ℝ) * ((j : ℝ) + 1)⁻¹ = (4 * ((j : ℝ) + 1))⁻¹ := by field_simp
      _ ≤ _ := h
  have hH := log_add_one_le_harmonic n
  have hH' : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ := by simp [harmonic]
  have hlog : (M : ℝ) / 2 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc (M : ℝ) / 2 ≤ M * Real.log 2 := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      _ = Real.log ((n : ℕ) : ℝ) := by
          rw [show n = 2 ^ M from rfl, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      _ ≤ _ := Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [laplaceKernel, sum_range_succ', sechCoef_zero]
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  linarith

/-- The number `n = 2^M`, `M = ⌊1/(aδ)⌋`, of terms of the Laplace box majorant. -/
noncomputable def laplaceIndex (a δ : ℝ) : ℕ := 2 ^ ⌊1 / (a * δ)⌋₊

/-- `1/K_n < 8aδ` for `n = 2^{⌊1/(aδ)⌋}`. -/
theorem inv_laplaceKernel_lt {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (laplaceKernel (laplaceIndex a δ))⁻¹ < 8 * a * δ := by
  have hK := le_laplaceKernel ⌊1 / (a * δ)⌋₊
  have hM := Nat.lt_floor_add_one (1 / (a * δ))
  have hK0 := laplaceKernel_pos (laplaceIndex a δ)
  rw [inv_lt_comm₀ hK0 (by positivity)]
  have h1 : (8 * a * δ)⁻¹ = 1 / (a * δ) / 8 := by field_simp
  rw [h1, laplaceIndex]
  linarith

/-! ### Shears -/

/-- The pair `(A_j, B_{j-1})`: `A_0 = 1`, `B_{-1} = 0`, `B_j = B_{j-1} + 2 a_j² A_j`, and
`A_{j+1} = A_j + 2 c_j² y B_j`. -/
noncomputable def shearPair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | j + 1 =>
    ((shearPair j).1 + C (2 * oddCoef j ^ 2) * X *
        ((shearPair j).2 + C (2 * sechCoef j ^ 2) * (shearPair j).1),
      (shearPair j).2 + C (2 * sechCoef j ^ 2) * (shearPair j).1)

/-- `E_j(x) = A_j(-x²) = (-1)^j L_{2j}(x)/a_j`. -/
noncomputable def evenShear (j : ℕ) : ℝ[X] := (shearPair j).1.comp (-X ^ 2)

/-- `O_{j-1}(x) = x B_{j-1}(-x²) = (-1)^{j-1} L_{2j-1}(x)/c_{j-1}`, with `O_{-1} = 0`. -/
noncomputable def oddShear (j : ℕ) : ℝ[X] := X * (shearPair j).2.comp (-X ^ 2)

theorem evenShear_zero : evenShear 0 = 1 := by
  simp [evenShear, shearPair]

theorem oddShear_zero : oddShear 0 = 0 := by
  simp [oddShear, shearPair]

/-- `O_j = O_{j-1} + 2 a_j² x E_j`. -/
theorem oddShear_succ (j : ℕ) :
    oddShear (j + 1) = oddShear j + C (2 * sechCoef j ^ 2) * X * evenShear j := by
  simp only [oddShear, evenShear, shearPair, add_comp, mul_comp, C_comp]
  ring

/-- `E_{j+1} = E_j - 2 c_j² x O_j`. -/
theorem evenShear_succ (j : ℕ) :
    evenShear (j + 1) = evenShear j - C (2 * oddCoef j ^ 2) * X * oddShear (j + 1) := by
  simp only [oddShear, evenShear, shearPair, add_comp, mul_comp, C_comp, X_comp]
  ring

private theorem sechPoly_two_mul_and (j : ℕ) :
    sechPoly (2 * j) = C ((-1) ^ j * sechCoef j) * evenShear j ∧
      sechPoly (2 * j + 1) = C ((-1) ^ j * oddCoef j) * oddShear (j + 1) := by
  induction j with
  | zero =>
    refine ⟨by simp [sechPoly_zero, evenShear_zero, sechCoef_zero], ?_⟩
    rw [oddShear_succ, oddShear_zero, evenShear_zero]
    simp [sechPoly_one, sechCoef_zero, oddCoef_zero]
  | succ j ih =>
    have ha := (sechCoef_pos j).ne'
    have h1 : sechPoly (2 * (j + 1)) =
        C ((-1) ^ (j + 1) * sechCoef (j + 1)) * evenShear (j + 1) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, sechPoly_add_two, ih.1, ih.2, evenShear_succ]
      apply Polynomial.funext
      intro x
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      rw [sechCoef_succ, oddCoef]
      push_cast
      field_simp
      ring
    refine ⟨h1, ?_⟩
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, sechPoly_add_two,
      show 2 * j + 1 + 1 = 2 * (j + 1) by ring, h1, ih.2, oddShear_succ (j + 1)]
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
    rw [oddCoef, oddCoef, sechCoef_succ]
    push_cast
    field_simp
    ring

/-- `L_{2j} = (-1)^j a_j E_j`. -/
theorem sechPoly_two_mul (j : ℕ) :
    sechPoly (2 * j) = C ((-1) ^ j * sechCoef j) * evenShear j :=
  (sechPoly_two_mul_and j).1

/-- `P_n = K_n⁻¹ ∑_{j ≤ n} a_j² E_j`. -/
theorem sechKernelPoly_eq_sum (n : ℕ) : sechKernelPoly n =
    C (laplaceKernel n)⁻¹ * ∑ j ∈ range (n + 1), C (sechCoef j ^ 2) * evenShear j := by
  rw [sechKernelPoly]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sechPoly_two_mul, ← mul_assoc, ← C_mul]
  congr 2
  have h : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination sechCoef j ^ 2 * h

/-! ### The positive form -/

/-- `P⁺_n = K_n⁻¹ ∑_{j ≤ n} a_j² A_j`, so that `P_n(x) = P⁺_n(-x²)`. -/
noncomputable def posKernel (n : ℕ) : ℝ[X] :=
  C (laplaceKernel n)⁻¹ * ∑ j ∈ range (n + 1), C (sechCoef j ^ 2) * (shearPair j).1

theorem sechKernelPoly_eq_comp (n : ℕ) : sechKernelPoly n = (posKernel n).comp (-X ^ 2) := by
  rw [sechKernelPoly_eq_sum, posKernel, mul_comp, C_comp, Polynomial.sum_comp]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp]
  rfl

private theorem coeff_nonneg_add_C_mul {p q : ℝ[X]} {c : ℝ} (hp : ∀ k, 0 ≤ p.coeff k)
    (hc : 0 ≤ c) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p + C c * q).coeff k := by
  rw [coeff_add, coeff_C_mul]
  exact add_nonneg (hp k) (mul_nonneg hc (hq k))

private theorem coeff_X_mul_nonneg {q : ℝ[X]} (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) :
    0 ≤ (X * q).coeff k := by
  rcases k with _ | k
  · rw [coeff_X_mul_zero]
  · rw [coeff_X_mul]
    exact hq k

private theorem coeff_shearPair_nonneg (j : ℕ) :
    (∀ k, 0 ≤ (shearPair j).1.coeff k) ∧ ∀ k, 0 ≤ (shearPair j).2.coeff k := by
  induction j with
  | zero => exact ⟨fun k ↦ by simp [shearPair, coeff_one]; split_ifs <;> norm_num,
      fun k ↦ by simp [shearPair]⟩
  | succ j ih =>
    have hB := coeff_nonneg_add_C_mul (c := 2 * sechCoef j ^ 2) ih.2 (by positivity) ih.1
    refine ⟨fun k ↦ ?_, hB⟩
    simp only [shearPair]
    rw [mul_assoc]
    exact coeff_nonneg_add_C_mul (c := 2 * oddCoef j ^ 2) ih.1 (by positivity)
      (coeff_X_mul_nonneg hB) k

theorem coeff_posKernel_nonneg (n k : ℕ) : 0 ≤ (posKernel n).coeff k := by
  rw [posKernel, coeff_C_mul, finsetSum_coeff]
  have := laplaceKernel_pos n
  refine mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ ?_)
  rw [coeff_C_mul]
  exact mul_nonneg (sq_nonneg _) ((coeff_shearPair_nonneg j).1 k)

private theorem natDegree_shearPair_le (j : ℕ) :
    (shearPair j).1.natDegree ≤ j ∧ (shearPair j).2.natDegree ≤ j := by
  induction j with
  | zero => simp [shearPair]
  | succ j ih =>
    have hB : ((shearPair j).2 + C (2 * sechCoef j ^ 2) * (shearPair j).1).natDegree ≤ j :=
      (natDegree_add_le _ _).trans (max_le ih.2 ((natDegree_C_mul_le _ _).trans ih.1))
    refine ⟨?_, hB.trans (Nat.le_succ j)⟩
    simp only [shearPair]
    refine (natDegree_add_le _ _).trans (max_le (ih.1.trans (Nat.le_succ j)) ?_)
    rw [mul_assoc]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    have := natDegree_X_le (R := ℝ)
    omega

theorem natDegree_posKernel_le (n : ℕ) : (posKernel n).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
  refine (natDegree_C_mul_le _ _).trans ((natDegree_shearPair_le j).1.trans ?_)
  simp only [mem_range] at hj
  omega

private theorem eval_zero_shearPair (j : ℕ) : (shearPair j).1.eval 0 = 1 := by
  induction j with
  | zero => simp [shearPair]
  | succ j ih => simp [shearPair, ih]

theorem eval_zero_posKernel (n : ℕ) : (posKernel n).eval 0 = 1 := by
  simp only [posKernel, eval_mul, eval_C, eval_finsetSum, eval_zero_shearPair, mul_one]
  exact inv_mul_cancel₀ (laplaceKernel_pos n).ne'

/-- `A_j(μ²) + μ B_{j-1}(μ²) ≤ e^{2μ ∑_{i < j} (a_i² + c_i²)}` for `μ ≥ 0`. -/
private theorem eval_shearPair_le {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) :
    0 ≤ (shearPair j).1.eval (μ ^ 2) ∧ 0 ≤ (shearPair j).2.eval (μ ^ 2) ∧
      (shearPair j).1.eval (μ ^ 2) + μ * (shearPair j).2.eval (μ ^ 2) ≤
        Real.exp (2 * μ * ∑ i ∈ range j, (sechCoef i ^ 2 + oddCoef i ^ 2)) := by
  induction j with
  | zero => simp [shearPair]
  | succ j ih =>
    obtain ⟨he, hb, hs⟩ := ih
    rw [sum_range_succ, mul_add (2 * μ), Real.exp_add]
    simp only [shearPair, eval_add, eval_mul, eval_C, eval_X]
    set e := (shearPair j).1.eval (μ ^ 2)
    set b := (shearPair j).2.eval (μ ^ 2)
    set A := sechCoef j ^ 2
    set c := oddCoef j ^ 2
    have hA : 0 ≤ A := sq_nonneg _
    have hc : 0 ≤ c := sq_nonneg _
    have hb' : 0 ≤ b + 2 * A * e := by positivity
    refine ⟨by positivity, hb', ?_⟩
    have h2 : 0 ≤ 2 * c * μ * e + 2 * A * μ ^ 2 * b + 4 * c * A * μ ^ 3 * b := by positivity
    have h3 : (1 + 2 * c * μ) * (1 + 2 * A * μ) ≤ Real.exp (2 * μ * (A + c)) := by
      rw [show 2 * μ * (A + c) = 2 * c * μ + 2 * A * μ by ring, Real.exp_add]
      have := Real.add_one_le_exp (2 * c * μ)
      have := Real.add_one_le_exp (2 * A * μ)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h5 : 0 ≤ e + μ * b := by positivity
    calc _ ≤ (1 + 2 * c * μ) * (1 + 2 * A * μ) * (e + μ * b) := by linarith
      _ ≤ Real.exp (2 * μ * (A + c)) * (e + μ * b) := mul_le_mul_of_nonneg_right h3 h5
      _ ≤ Real.exp (2 * μ * (A + c)) *
          Real.exp (2 * μ * ∑ i ∈ range j, (sechCoef i ^ 2 + oddCoef i ^ 2)) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = _ := mul_comm _ _

/-- `P⁺_{2^M}(μ²) ≤ e^{6μ(M + 1)}` for `μ ≥ 0`. -/
theorem eval_sq_posKernel_le {μ : ℝ} (hμ : 0 ≤ μ) (M : ℕ) :
    (posKernel (2 ^ M)).eval (μ ^ 2) ≤ Real.exp (6 * μ * (M + 1)) := by
  set n := 2 ^ M
  have hsum : ∑ i ∈ range n, (sechCoef i ^ 2 + oddCoef i ^ 2) ≤ 3 * (M + 1) := by
    calc _ ≤ ∑ i ∈ range n, 3 * ((i : ℝ) + 1)⁻¹ := sum_le_sum fun i _ ↦ by
          have h1 := sq_sechCoef_le i
          have h2 := sq_oddCoef_le i
          rw [div_eq_mul_inv] at h2
          linarith
      _ ≤ 3 * (M + 1) := by
          rw [← mul_sum]
          have := sum_range_two_pow_inv_le M
          linarith
  have hbd : ∀ j ∈ range (n + 1),
      (shearPair j).1.eval (μ ^ 2) ≤ Real.exp (6 * μ * (M + 1)) := by
    intro j hj
    obtain ⟨he, hb, hs⟩ := eval_shearPair_le hμ j
    have hsub : ∑ i ∈ range j, (sechCoef i ^ 2 + oddCoef i ^ 2) ≤
        ∑ i ∈ range n, (sechCoef i ^ 2 + oddCoef i ^ 2) := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono ?_) fun _ _ _ ↦ by positivity
      simp only [mem_range] at hj
      omega
    have := mul_nonneg hμ hb
    calc _ ≤ _ := le_add_of_nonneg_right this
      _ ≤ _ := hs
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  simp only [posKernel, eval_mul, eval_C, eval_finsetSum]
  have hK := laplaceKernel_pos n
  calc (laplaceKernel n)⁻¹ * ∑ j ∈ range (n + 1), sechCoef j ^ 2 * (shearPair j).1.eval (μ ^ 2)
      ≤ (laplaceKernel n)⁻¹ * ∑ j ∈ range (n + 1), sechCoef j ^ 2 *
          Real.exp (6 * μ * (M + 1)) := by
        gcongr with j hj
        exact hbd j hj
    _ = Real.exp (6 * μ * (M + 1)) := by
        rw [← sum_mul, ← laplaceKernel, inv_mul_cancel_left₀ hK.ne']

end SoS.AntiConcentration
