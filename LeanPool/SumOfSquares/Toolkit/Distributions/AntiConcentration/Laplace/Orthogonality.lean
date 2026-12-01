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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace.Basic
public import LeanPool.SumOfSquares.HyperbolicSecant

/-!
# Orthonormality of the sech polynomials

* **Orthonormality** (`SoS.AntiConcentration.integral_eval_sechPoly_mul_div_cosh`):
  `∫ L_j(x) L_k(x)/cosh(πx) dx = [j = k]`.
* **The kernel** (`SoS.AntiConcentration.integral_eval_sechKernelPoly_sq_div_cosh`):
  `∫ P_n(x)²/cosh(πx) dx = 1/K_n`.

**Proof.** The functional `ℒ(p) = ∫ p(x)/cosh(πx) dx` is linear on real polynomials. The
polynomials `G_0 = 1`, `G_1 = 2x`, `(k + 2) G_{k+2} = 2x G_{k+1} - k G_k` satisfy
`G_{k+1}(x + i/2) = L_{k+1}(x) + i L_k(x)` and `G_{k+1}(0) = 0`, so
`∫ Re p(x + i/2)/cosh(πx) dx = p(0)` (`Real.integral_re_aeval_add_half_I_div_cosh`) for `p = G_k`
gives `ℒ(L_k) = G_k(0) = [k = 0]`. Orthonormality follows by
strong induction on `k` from the three-term recurrence
`x L_k = ((k + 1)/2) L_{k+1} + (k/2) L_{k-1}`, and expanding `P_n²` gives
`ℒ(P_n²) = K_n⁻² ∑_{j ≤ n} a_j² = 1/K_n`.
-/

@[expose] public section

namespace SoS.AntiConcentration

open Polynomial MeasureTheory Finset

/-! ### The sech functional -/

/-- The linear functional `ℒ(p) = ∫ p(x)/cosh(πx) dx`. -/
private noncomputable def sechIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : ℝ, p.eval x / Real.cosh (Real.pi * x)
  map_add' p q := by
    simp only [eval_add, add_div]
    exact integral_add (Real.integrable_eval_div_cosh p Real.pi_pos)
      (Real.integrable_eval_div_cosh q Real.pi_pos)
  map_smul' c p := by
    simp only [smul_eq_C_mul, eval_mul, eval_C, mul_div_assoc, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

private lemma sechIntegral_apply (p : ℝ[X]) :
    sechIntegral p = ∫ x : ℝ, p.eval x / Real.cosh (Real.pi * x) := rfl

private lemma sechIntegral_C_mul (a : ℝ) (p : ℝ[X]) :
    sechIntegral (C a * p) = a * sechIntegral p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-! ### The shifted polynomials -/

/-- `G_0 = 1`, `G_1 = 2x`, `(k + 2) G_{k+2} = 2x G_{k+1} - k G_k`. -/
private noncomputable def shiftPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 2 * X
  | k + 2 => C ((k + 2 : ℝ)⁻¹) * (C 2 * X * shiftPoly (k + 1) - C (k : ℝ) * shiftPoly k)

private lemma shiftPoly_add_two (k : ℕ) : shiftPoly (k + 2) =
    C ((k + 2 : ℝ)⁻¹) * (C 2 * X * shiftPoly (k + 1) - C (k : ℝ) * shiftPoly k) := rfl

private lemma eval_zero_shiftPoly_succ (k : ℕ) : (shiftPoly (k + 1)).eval 0 = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain _ | _ | m := k
    · simp [shiftPoly]
    · simp [shiftPoly_add_two]
    · rw [shiftPoly_add_two (m + 1)]
      simp [ih m (by omega)]

private lemma aeval_shiftPoly_add_two (k : ℕ) (z : ℂ) : aeval z (shiftPoly (k + 2)) =
    ((k : ℂ) + 2)⁻¹ * (2 * z * aeval z (shiftPoly (k + 1)) - k * aeval z (shiftPoly k)) := by
  rw [shiftPoly_add_two]
  simp

private lemma eval_sechPoly_add_two (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * (sechPoly (k + 2)).eval x =
      2 * x * (sechPoly (k + 1)).eval x - ((k : ℝ) + 1) * (sechPoly k).eval x := by
  rw [sechPoly_add_two]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  field_simp

/-- The induction step for `G_{k+1}(x + i/2) = L_{k+1}(x) + i L_k(x)`, with
`a, b, c, d = L_k(x), …, L_{k+3}(x)`. -/
private lemma shift_step (x : ℝ) (k : ℕ) {a b c d : ℝ}
    (h1 : ((k : ℝ) + 2) * c = 2 * x * b - ((k : ℝ) + 1) * a)
    (h2 : ((k : ℝ) + 3) * d = 2 * x * c - ((k : ℝ) + 2) * b) :
    (((k + 1 : ℕ) : ℂ) + 2)⁻¹ * (2 * ((x : ℂ) + Complex.I / 2) * ((c : ℂ) + Complex.I * b) -
      ((k + 1 : ℕ) : ℂ) * ((b : ℂ) + Complex.I * a)) = (d : ℂ) + Complex.I * c := by
  have h1' : ((k : ℂ) + 2) * c = 2 * x * b - ((k : ℂ) + 1) * a := by exact_mod_cast h1
  have h2' : ((k : ℂ) + 3) * d = 2 * x * c - ((k : ℂ) + 2) * b := by exact_mod_cast h2
  have hk : ((k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 3 ≠ 0)
  push_cast
  rw [show (k : ℂ) + 1 + 2 = (k : ℂ) + 3 by ring, inv_mul_eq_iff_eq_mul₀ hk]
  linear_combination (-1 : ℂ) * h2' - Complex.I * h1' + (b : ℂ) * Complex.I_sq

/-- `G_{k+1}(z) = L_{k+1}(x) + i L_k(x)` and `G_{k+2}(z) = L_{k+2}(x) + i L_{k+1}(x)` for
`z = x + i/2`. -/
private lemma aeval_shiftPoly_pair (x : ℝ) (k : ℕ) :
    aeval ((x : ℂ) + Complex.I / 2) (shiftPoly (k + 1)) =
        ((sechPoly (k + 1)).eval x : ℝ) + Complex.I * ((sechPoly k).eval x : ℝ) ∧
      aeval ((x : ℂ) + Complex.I / 2) (shiftPoly (k + 2)) =
        ((sechPoly (k + 2)).eval x : ℝ) + Complex.I * ((sechPoly (k + 1)).eval x : ℝ) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [shiftPoly, sechPoly_zero, sechPoly_one]
      ring
    · rw [aeval_shiftPoly_add_two]
      simp [shiftPoly, sechPoly_add_two, sechPoly_zero, sechPoly_one]
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h2 := eval_sechPoly_add_two (k + 1) x
    push_cast at h2
    rw [aeval_shiftPoly_add_two, ih.1, ih.2]
    exact shift_step x k (eval_sechPoly_add_two k x) (by linear_combination h2)

/-- `G_{k+1}(x + i/2) = L_{k+1}(x) + i L_k(x)`. -/
private lemma aeval_shiftPoly_succ (x : ℝ) (k : ℕ) :
    aeval ((x : ℂ) + Complex.I / 2) (shiftPoly (k + 1)) =
      ((sechPoly (k + 1)).eval x : ℝ) + Complex.I * ((sechPoly k).eval x : ℝ) :=
  (aeval_shiftPoly_pair x k).1

/-- `ℒ(L_k) = [k = 0]`. -/
private lemma sechIntegral_sechPoly (k : ℕ) :
    sechIntegral (sechPoly k) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · have h := Real.integral_re_aeval_add_half_I_div_cosh 1
    simpa [sechIntegral_apply, sechPoly_zero] using h
  · have h := Real.integral_re_aeval_add_half_I_div_cosh (shiftPoly (k + 1))
    simp only [aeval_shiftPoly_succ, eval_zero_shiftPoly_succ] at h
    simpa [sechIntegral_apply] using h

/-! ### Orthonormality -/

/-- The arithmetic of the induction step `g(i + 1, m + 2) = [i + 1 = m + 2]`. -/
private lemma ortho_step (i m : ℕ) :
    ((m : ℝ) + 2)⁻¹ * (2 * (((i : ℝ) + 2) / 2 * (if i + 2 = m + 1 then 1 else 0) +
      ((i : ℝ) + 1) / 2 * (if i = m + 1 then 1 else 0)) -
      ((m : ℝ) + 1) * (if i + 1 = m then 1 else 0)) = if i + 1 = m + 2 then 1 else 0 := by
  by_cases h1 : i + 1 = m
  · subst h1
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    push_cast
    ring
  · by_cases h2 : i = m + 1
    · subst h2
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right h1, ite_eq_left (by omega)]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]
      ring

/-- `ℒ(L_j L_k) = [j = k]`. -/
private lemma sechIntegral_sechPoly_mul (k : ℕ) :
    ∀ j, sechIntegral (sechPoly j * sechPoly k) = if j = k then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j
    obtain _ | _ | m := k
    · rw [sechPoly_zero, mul_one, sechIntegral_sechPoly]
    · rcases j with _ | i
      · rw [sechPoly_zero, one_mul, sechIntegral_sechPoly]
        simp
      · have h : sechPoly (i + 1) * sechPoly 1 = C 2 * (X * sechPoly (i + 1)) := by
          rw [sechPoly_one]
          ring
        rw [h, X_mul_sechPoly_succ, sechIntegral_C_mul, map_add, sechIntegral_C_mul,
          sechIntegral_C_mul, sechIntegral_sechPoly, sechIntegral_sechPoly]
        rcases i with _ | i
        · simp
        · simp
    · have h : sechPoly j * sechPoly (m + 2) = C ((m + 2 : ℝ)⁻¹) *
          (C 2 * (X * sechPoly j * sechPoly (m + 1)) -
            C ((m : ℝ) + 1) * (sechPoly j * sechPoly m)) := by
        rw [sechPoly_add_two]
        ring
      rw [h, sechIntegral_C_mul, map_sub, sechIntegral_C_mul, sechIntegral_C_mul,
        ih m (by omega)]
      rcases j with _ | i
      · rw [X_mul_sechPoly_zero, mul_assoc, sechIntegral_C_mul, ih (m + 1) (by omega)]
        rcases m with _ | m
        · norm_num
        · simp
      · rw [X_mul_sechPoly_succ, add_mul, map_add, mul_assoc, mul_assoc, sechIntegral_C_mul,
          sechIntegral_C_mul, ih (m + 1) (by omega), ih (m + 1) (by omega)]
        exact ortho_step i m

/-- **Orthonormality**: `∫ L_j(x) L_k(x)/cosh(πx) dx = [j = k]`. -/
theorem integral_eval_sechPoly_mul_div_cosh (j k : ℕ) :
    ∫ x : ℝ, (sechPoly j).eval x * (sechPoly k).eval x / Real.cosh (Real.pi * x) =
      if j = k then 1 else 0 := by
  simpa only [sechIntegral_apply, eval_mul] using sechIntegral_sechPoly_mul k j

/-- `ℒ((-1)^i a_i L_{2i} · (-1)^j a_j L_{2j}) = [i = j] a_i²`. -/
private lemma sechIntegral_kernel_term (i j : ℕ) :
    sechIntegral (C ((-1) ^ i * sechCoef i) * sechPoly (2 * i) *
      (C ((-1) ^ j * sechCoef j) * sechPoly (2 * j))) = if i = j then sechCoef i ^ 2 else 0 := by
  rw [show C ((-1) ^ i * sechCoef i) * sechPoly (2 * i) *
      (C ((-1) ^ j * sechCoef j) * sechPoly (2 * j)) =
      C ((-1) ^ i * sechCoef i * ((-1) ^ j * sechCoef j)) *
        (sechPoly (2 * i) * sechPoly (2 * j)) by simp only [C_mul]; ring,
    sechIntegral_C_mul, sechIntegral_sechPoly_mul]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_mul_mul_comm, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul, sq]
  · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]

/-- `∫ P_n(x)²/cosh(πx) dx = 1/K_n`. -/
theorem integral_eval_sechKernelPoly_sq_div_cosh (n : ℕ) :
    ∫ x : ℝ, (sechKernelPoly n).eval x ^ 2 / Real.cosh (Real.pi * x) = (laplaceKernel n)⁻¹ := by
  have hK := (laplaceKernel_pos n).ne'
  have h : sechIntegral (sechKernelPoly n ^ 2) = (laplaceKernel n)⁻¹ ^ 2 * laplaceKernel n := by
    rw [sechKernelPoly, mul_pow, ← C_pow, sechIntegral_C_mul]
    congr 1
    rw [sq, sum_mul_sum, map_sum]
    simp_rw [map_sum, sechIntegral_kernel_term, sum_ite_eq]
    exact sum_congr rfl fun i hi ↦ ite_eq_left hi
  rw [sechIntegral_apply] at h
  simp only [eval_pow] at h
  rw [h]
  field_simp

end SoS.AntiConcentration
