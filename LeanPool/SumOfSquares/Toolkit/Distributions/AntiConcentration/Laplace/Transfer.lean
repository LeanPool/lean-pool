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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise bounds on the Laplace kernel

* `|P_n(x)| ≤ 32 e^{7|x|}` (`SoS.AntiConcentration.abs_eval_sechKernelPoly_le`);
* `|P_{2^M}'(x)| ≤ 32 e^{7|x|} (2(M + 1) + 16|x|)`
  (`SoS.AntiConcentration.abs_eval_derivative_sechKernelPoly_le`);
* `|P_{2^M}''(x)| ≤ 32 e^{7|x|} (16 + (2(M + 1) + 16|x|)²)`
  (`SoS.AntiConcentration.abs_eval_derivative_derivative_sechKernelPoly_le`).

**Proof.** Put `r_j = 1/((2j + 1) a_j²) ∈ [1, 2]` (increasing), `k_j = 2/(2j + 1)`, and
`W_j = (E_j(x), r_j O_{j-1}(x)) ∈ ℂ`. The shears give `W_{j+1} = T W_j` with
`T(u, v) = ((1 - s²) u - s v, d (v + s u))`, `s = k_j x`, `d = r_{j+1}/r_j ≥ 1`, and
`‖T w‖ ≤ d (1 + s²) ‖w‖`. Hence `‖W_j‖ ≤ r_j ∏_{i < j} (1 + k_i² x²) ≤ 2 e^{7|x|}`, since by
Euler's product for `sinh` the product is at most
`∏_{i < j} (1 + 4x²/(i + 1)²) ≤ sinh(2π|x|)/(2π|x|) ≤ e^{2π|x|}`.
Differentiating the shears gives `W'_{j+1} = T W'_j + T₁ W_j` and
`W''_{j+1} = T W''_j + 2 T₁ W'_j + T₂ W_j` with `‖T₁ w‖ ≤ d (k_j + 2k_j²|x|) ‖w‖` and
`‖T₂ w‖ ≤ 2k_j² ‖w‖`, so by induction `‖W'_j‖` and `‖W''_j‖` are at most the bound on `‖W_j‖`
times `∑_{i < j} (k_i + 2k_i²|x|)` and `∑_{i < j} 2k_i² + (∑_{i < j} (k_i + 2k_i²|x|))²`. For
`j ≤ 2^M`, `∑_{i < j} k_i ≤ 2 H_{2^M} ≤ 2(M + 1)` and `∑_{i < j} k_i² ≤ 8`. Finally
`P_n = K_n⁻¹ ∑_{j ≤ n} a_j² E_j` is an average of the `E_j`.
-/

@[expose] public section

namespace SoS.AntiConcentration

open Polynomial Finset Filter Topology

/-! ### Euler's product for `sinh` -/

/-- `sinh s ≤ s e^s`. -/
private lemma sinh_le_mul_exp (s : ℝ) : Real.sinh s ≤ s * Real.exp s := by
  have h1 := Real.add_one_le_exp (-2 * s)
  have h2 : Real.exp (-s) = Real.exp s * Real.exp (-2 * s) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.sinh_eq, h2]
  nlinarith [Real.exp_pos s]

/-- `π t ∏_{j < n} (1 + t²/(j + 1)²) → sinh(π t)`. -/
private lemma tendsto_prod_one_add_sq_div (t : ℝ) :
    Tendsto (fun n : ℕ => Real.pi * t * ∏ j ∈ range n, (1 + t ^ 2 / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.sinh (Real.pi * t))) := by
  have h := (Complex.continuous_im.tendsto _).comp
    (Complex.tendsto_euler_sin_prod (t * Complex.I))
  convert h using 2 with n
  · have hp : ∏ j ∈ range n, (1 - ((t : ℂ) * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) =
        ((∏ j ∈ range n, (1 + t ^ 2 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
      push_cast
      refine prod_congr rfl fun j _ => ?_
      rw [mul_pow, Complex.I_sq]; ring
    rw [Function.comp_apply, hp, show ∀ P : ℝ, (Real.pi : ℂ) * (t * Complex.I) * P =
      ((Real.pi * t * P : ℝ) : ℂ) * Complex.I by intro P; push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
  · rw [← mul_assoc, ← Complex.ofReal_mul, Complex.sin_mul_I, Complex.mul_I_im,
      Complex.sinh_ofReal_re]

/-- `∏_{j < n} (1 + t²/(j + 1)²) ≤ e^{πt}` for `t > 0`. -/
private lemma prod_one_add_sq_div_le_of_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∏ j ∈ range n, (1 + t ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (Real.pi * t) := by
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hmono : Monotone fun n : ℕ =>
      Real.pi * t * ∏ j ∈ range n, (1 + t ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [prod_range_succ]
    have h0 : 0 ≤ ∏ j ∈ range n, (1 + t ^ 2 / ((j : ℝ) + 1) ^ 2) :=
      prod_nonneg fun j _ => by positivity
    have h1 : 0 ≤ t ^ 2 / ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hpt.le h0) h1]
  have h1 := hmono.ge_of_tendsto (tendsto_prod_one_add_sq_div t) n
  exact le_of_mul_le_mul_left (h1.trans (sinh_le_mul_exp _)) hpt

/-- `∏_{j < n} (1 + y²/(j + 1)²) ≤ e^{π|y|}`. -/
private lemma prod_one_add_sq_div_le (y : ℝ) (n : ℕ) :
    ∏ j ∈ range n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (Real.pi * |y|) := by
  rcases (abs_nonneg y).eq_or_lt with h | h
  · simp [abs_eq_zero.mp h.symm]
  · rw [← sq_abs y]
    exact prod_one_add_sq_div_le_of_pos h n

/-! ### The coefficients of the shears -/

/-- `r_j = 1/((2j + 1) a_j²) = c_j/a_j`. -/
private noncomputable def ratio (j : ℕ) : ℝ := ((2 * j + 1) * sechCoef j ^ 2)⁻¹

/-- `k_j = 2/(2j + 1)`. -/
private noncomputable def slope (j : ℕ) : ℝ := 2 / (2 * j + 1)

private lemma ratio_pos (j : ℕ) : 0 < ratio j := by
  have := sechCoef_pos j
  unfold ratio
  positivity

private lemma one_le_ratio (j : ℕ) : 1 ≤ ratio j := by
  have := sechCoef_pos j
  exact (one_le_inv₀ (by positivity)).mpr (mul_sq_sechCoef_le_one j)

private lemma ratio_le_two (j : ℕ) : ratio j ≤ 2 := by
  have := sechCoef_pos j
  have := half_le_mul_sq_sechCoef j
  unfold ratio
  rw [inv_le_comm₀ (by positivity) two_pos]
  linarith

private lemma one_le_ratio_div (j : ℕ) : 1 ≤ ratio (j + 1) / ratio j := by
  have := sechCoef_pos (j + 1)
  rw [one_le_div (ratio_pos j)]
  exact inv_anti₀ (by positivity) (mul_sq_sechCoef_succ_le j)

private lemma slope_nonneg (j : ℕ) : 0 ≤ slope j := by
  unfold slope
  positivity

/-- `2 a_j² r_j = k_j`. -/
private lemma two_mul_sq_sechCoef_mul_ratio (j : ℕ) : 2 * sechCoef j ^ 2 * ratio j = slope j := by
  have := (sechCoef_pos j).ne'
  unfold ratio slope
  field_simp

/-- `2 c_j² = k_j r_j`. -/
private lemma two_mul_sq_oddCoef (j : ℕ) : 2 * oddCoef j ^ 2 = slope j * ratio j := by
  have := (sechCoef_pos j).ne'
  unfold oddCoef ratio slope
  field_simp

/-- `∑_{i < 2^M} k_i ≤ 2(M + 1)`. -/
private lemma sum_slope_le (M : ℕ) : ∑ i ∈ range (2 ^ M), slope i ≤ 2 * (M + 1) := by
  calc ∑ i ∈ range (2 ^ M), slope i ≤ ∑ i ∈ range (2 ^ M), 2 * ((i : ℝ) + 1)⁻¹ :=
        sum_le_sum fun i _ => by
          rw [slope, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ ≤ 2 * (M + 1) := by
        rw [← mul_sum]
        linarith [sum_range_two_pow_inv_le M]

/-- `∑_{i < n} k_i² ≤ 8 - 8/(n + 1)`. -/
private lemma sum_sq_slope_le' (n : ℕ) :
    ∑ i ∈ range n, slope i ^ 2 ≤ 8 - 8 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have h : slope n ^ 2 ≤ 8 / ((n : ℝ) + 1) - 8 / (((n + 1 : ℕ) : ℝ) + 1) := by
      unfold slope
      push_cast
      rw [div_pow, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith

/-- `∑_{i < n} k_i² ≤ 8`. -/
private lemma sum_sq_slope_le (n : ℕ) : ∑ i ∈ range n, slope i ^ 2 ≤ 8 := by
  have : 0 ≤ 8 / ((n : ℝ) + 1) := by positivity
  linarith [sum_sq_slope_le' n]

/-- `∏_{j < J} (1 + k_j² x²) ≤ e^{7|x|}`. -/
private lemma prod_one_add_sq_slope_le (x : ℝ) (J : ℕ) :
    ∏ j ∈ range J, (1 + (slope j * x) ^ 2) ≤ Real.exp (7 * |x|) := by
  calc ∏ j ∈ range J, (1 + (slope j * x) ^ 2)
      ≤ ∏ j ∈ range J, (1 + (2 * x) ^ 2 / ((j : ℝ) + 1) ^ 2) := by
        refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        rw [slope, div_mul_eq_mul_div, div_pow]
        gcongr
        linarith
    _ ≤ Real.exp (Real.pi * |2 * x|) := prod_one_add_sq_div_le _ _
    _ ≤ Real.exp (7 * |x|) := by
        rw [abs_mul, abs_two, Real.exp_le_exp]
        nlinarith [Real.pi_lt_d2, abs_nonneg x]

/-! ### Two-dimensional steps -/

/-- The shear `T(s, d)(u, v) = ((1 - s²) u - s v, d (v + s u))`. -/
private def shear (s d : ℝ) (z : ℂ) : ℂ := ⟨(1 - s ^ 2) * z.re - s * z.im, d * (z.im + s * z.re)⟩

/-- `T₁(u, v) = (-2k²x u - k v, d k u)`, the derivative of the shear in `x`. -/
private def shear₁ (k x d : ℝ) (z : ℂ) : ℂ := ⟨-(2 * k ^ 2 * x * z.re) - k * z.im, d * k * z.re⟩

/-- `T₂(u, v) = (-2k² u, 0)`, the second derivative of the shear in `x`. -/
private def shear₂ (k : ℝ) (z : ℂ) : ℂ := ⟨-(2 * k ^ 2 * z.re), 0⟩

private lemma sq_norm_mk (u v : ℝ) : ‖(⟨u, v⟩ : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

private lemma sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_le_mul_of_sq_le {z w : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖z‖ ^ 2 ≤ c ^ 2 * ‖w‖ ^ 2) : ‖z‖ ≤ c * ‖w‖ := by
  rw [← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) (by positivity) two_ne_zero).mp h

private lemma norm_shear_le (s : ℝ) {d : ℝ} (hd : 1 ≤ d) (z : ℂ) :
    ‖shear s d z‖ ≤ d * (1 + s ^ 2) * ‖z‖ := by
  refine norm_le_mul_of_sq_le (mul_nonneg (by linarith) (by positivity)) ?_
  rw [shear, sq_norm_mk, sq_norm_eq]
  set u := z.re
  set v := z.im
  have h1 : ((1 - s ^ 2) * u - s * v) ^ 2 + (v + s * u) ^ 2 ≤
      (1 + s ^ 2) ^ 2 * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (s * u), sq_nonneg (s * (u - s * v)), sq_nonneg (s * v)]
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ d ^ 2),
    mul_nonneg (sub_nonneg.mpr hd2) (sq_nonneg ((1 - s ^ 2) * u - s * v))]

private lemma norm_shear₁_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) {d : ℝ} (hd : 1 ≤ d) (z : ℂ) :
    ‖shear₁ k x d z‖ ≤ d * (k + 2 * |x| * k ^ 2) * ‖z‖ := by
  have hsplit : shear₁ k x d z = ⟨-(k * z.im), d * k * z.re⟩ + ⟨-(2 * k ^ 2 * x * z.re), 0⟩ := by
    apply Complex.ext <;> simp [shear₁]
    ring
  have h1 : ‖(⟨-(k * z.im), d * k * z.re⟩ : ℂ)‖ ≤ d * k * ‖z‖ := by
    refine norm_le_mul_of_sq_le (mul_nonneg (by linarith) hk) ?_
    rw [sq_norm_mk, sq_norm_eq]
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (sq_nonneg (k * z.im))]
  have h2 : ‖(⟨-(2 * k ^ 2 * x * z.re), 0⟩ : ℂ)‖ ≤ 2 * |x| * k ^ 2 * ‖z‖ := by
    refine norm_le_mul_of_sq_le (by positivity) ?_
    rw [sq_norm_mk, sq_norm_eq, mul_pow, mul_pow, sq_abs]
    nlinarith [sq_nonneg (2 * k ^ 2 * x * z.im)]
  have h3 : 0 ≤ 2 * |x| * k ^ 2 * ‖z‖ := by positivity
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hd h3]

private lemma norm_shear₂_le (k : ℝ) (z : ℂ) : ‖shear₂ k z‖ ≤ 2 * k ^ 2 * ‖z‖ := by
  refine norm_le_mul_of_sq_le (by positivity) ?_
  rw [shear₂, sq_norm_mk, sq_norm_eq]
  nlinarith [sq_nonneg (2 * k ^ 2 * z.im)]

/-! ### The shear recurrences -/

private lemma shear_eq {a c r r₁ k x e o : ℝ} (h1 : 2 * a ^ 2 * r = k)
    (h2 : 2 * c ^ 2 = k * r) (hr : r ≠ 0) :
    (⟨e - 2 * c ^ 2 * (x * (o + 2 * a ^ 2 * (x * e))), r₁ * (o + 2 * a ^ 2 * (x * e))⟩ : ℂ) =
      shear (k * x) (r₁ / r) ⟨e, r * o⟩ := by
  subst h1
  apply Complex.ext
  · simp only [shear]
    linear_combination (-(x * (o + 2 * a ^ 2 * (x * e)))) * h2
  · simp only [shear]
    rw [div_mul_eq_mul_div, eq_div_iff hr]
    ring

private lemma shear_eq₁ {a c r r₁ k x e o e' o' : ℝ} (h1 : 2 * a ^ 2 * r = k)
    (h2 : 2 * c ^ 2 = k * r) (hr : r ≠ 0) :
    (⟨e' - 2 * c ^ 2 * ((o + 2 * a ^ 2 * (x * e)) + x * (o' + 2 * a ^ 2 * (e + x * e'))),
        r₁ * (o' + 2 * a ^ 2 * (e + x * e'))⟩ : ℂ) =
      shear (k * x) (r₁ / r) ⟨e', r * o'⟩ + shear₁ k x (r₁ / r) ⟨e, r * o⟩ := by
  subst h1
  apply Complex.ext
  · simp only [shear, shear₁, Complex.add_re]
    linear_combination
      (-((o + 2 * a ^ 2 * (x * e)) + x * (o' + 2 * a ^ 2 * (e + x * e')))) * h2
  · simp only [shear, shear₁, Complex.add_im]
    field_simp
    ring

private lemma shear_eq₂ {a c r r₁ k x e o e' o' e'' o'' : ℝ} (h1 : 2 * a ^ 2 * r = k)
    (h2 : 2 * c ^ 2 = k * r) (hr : r ≠ 0) :
    (⟨e'' - 2 * c ^ 2 * (2 * (o' + 2 * a ^ 2 * (e + x * e')) +
          x * (o'' + 2 * a ^ 2 * (2 * e' + x * e''))),
        r₁ * (o'' + 2 * a ^ 2 * (2 * e' + x * e''))⟩ : ℂ) =
      shear (k * x) (r₁ / r) ⟨e'', r * o''⟩ + shear₁ k x (r₁ / r) ⟨e', r * o'⟩ +
        shear₁ k x (r₁ / r) ⟨e', r * o'⟩ + shear₂ k ⟨e, r * o⟩ := by
  subst h1
  apply Complex.ext
  · simp only [shear, shear₁, shear₂, Complex.add_re]
    linear_combination (-(2 * (o' + 2 * a ^ 2 * (e + x * e')) +
      x * (o'' + 2 * a ^ 2 * (2 * e' + x * e'')))) * h2
  · simp only [shear, shear₁, shear₂, Complex.add_im]
    field_simp
    ring

private lemma eval_oddShear_succ (x : ℝ) (j : ℕ) : (oddShear (j + 1)).eval x =
    (oddShear j).eval x + 2 * sechCoef j ^ 2 * (x * (evenShear j).eval x) := by
  rw [oddShear_succ]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

private lemma eval_derivative_oddShear_succ (x : ℝ) (j : ℕ) :
    (derivative (oddShear (j + 1))).eval x = (derivative (oddShear j)).eval x +
      2 * sechCoef j ^ 2 * ((evenShear j).eval x + x * (derivative (evenShear j)).eval x) := by
  rw [oddShear_succ]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_add, eval_mul, eval_C, eval_X]
  ring

private lemma eval_derivative_derivative_oddShear_succ (x : ℝ) (j : ℕ) :
    (derivative (derivative (oddShear (j + 1)))).eval x =
      (derivative (derivative (oddShear j))).eval x + 2 * sechCoef j ^ 2 *
        (2 * (derivative (evenShear j)).eval x +
          x * (derivative (derivative (evenShear j))).eval x) := by
  rw [oddShear_succ]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_add, eval_mul, eval_C, eval_X]
  ring

private lemma eval_evenShear_succ (x : ℝ) (j : ℕ) : (evenShear (j + 1)).eval x =
    (evenShear j).eval x - 2 * oddCoef j ^ 2 * (x * (oddShear (j + 1)).eval x) := by
  rw [evenShear_succ]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

private lemma eval_derivative_evenShear_succ (x : ℝ) (j : ℕ) :
    (derivative (evenShear (j + 1))).eval x = (derivative (evenShear j)).eval x -
      2 * oddCoef j ^ 2 * ((oddShear (j + 1)).eval x +
        x * (derivative (oddShear (j + 1))).eval x) := by
  rw [evenShear_succ]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_add, eval_sub, eval_mul, eval_C, eval_X]
  ring

private lemma eval_derivative_derivative_evenShear_succ (x : ℝ) (j : ℕ) :
    (derivative (derivative (evenShear (j + 1)))).eval x =
      (derivative (derivative (evenShear j))).eval x - 2 * oddCoef j ^ 2 *
        (2 * (derivative (oddShear (j + 1))).eval x +
          x * (derivative (derivative (oddShear (j + 1)))).eval x) := by
  rw [evenShear_succ]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one, eval_add, eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- `W^{(m)}_j = (E_j^{(m)}(x), r_j O_{j-1}^{(m)}(x))`. -/
private noncomputable def vec (x : ℝ) (m j : ℕ) : ℂ :=
  ⟨(derivative^[m] (evenShear j)).eval x, ratio j * (derivative^[m] (oddShear j)).eval x⟩

private lemma vec_zero_succ (x : ℝ) (j : ℕ) :
    vec x 0 (j + 1) = shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 0 j) := by
  simp only [vec, Function.iterate_zero, id]
  rw [eval_evenShear_succ, eval_oddShear_succ]
  exact shear_eq (two_mul_sq_sechCoef_mul_ratio j) (two_mul_sq_oddCoef j) (ratio_pos j).ne'

private lemma vec_one_succ (x : ℝ) (j : ℕ) :
    vec x 1 (j + 1) = shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 1 j) +
      shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 0 j) := by
  simp only [vec, Function.iterate_zero, Function.iterate_one, id]
  rw [eval_derivative_evenShear_succ, eval_derivative_oddShear_succ, eval_oddShear_succ]
  exact shear_eq₁ (two_mul_sq_sechCoef_mul_ratio j) (two_mul_sq_oddCoef j) (ratio_pos j).ne'

private lemma vec_two_succ (x : ℝ) (j : ℕ) :
    vec x 2 (j + 1) = shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 2 j) +
      shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j) +
      shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j) + shear₂ (slope j) (vec x 0 j) := by
  simp only [vec, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [eval_derivative_derivative_evenShear_succ, eval_derivative_derivative_oddShear_succ,
    eval_derivative_oddShear_succ]
  exact shear_eq₂ (two_mul_sq_sechCoef_mul_ratio j) (two_mul_sq_oddCoef j) (ratio_pos j).ne'

/-! ### Norm bounds -/

/-- `μ_j = (r_{j+1}/r_j)(1 + k_j² x²)`. -/
private noncomputable def growth (x : ℝ) (j : ℕ) : ℝ :=
  ratio (j + 1) / ratio j * (1 + (slope j * x) ^ 2)

/-- `τ_j = k_j + 2|x| k_j²`. -/
private noncomputable def drift (x : ℝ) (j : ℕ) : ℝ := slope j + 2 * |x| * slope j ^ 2

/-- `Π_J = r_J ∏_{j < J} (1 + k_j² x²)`. -/
private noncomputable def bound (x : ℝ) (J : ℕ) : ℝ :=
  ratio J * ∏ j ∈ range J, (1 + (slope j * x) ^ 2)

private lemma growth_nonneg (x : ℝ) (j : ℕ) : 0 ≤ growth x j :=
  mul_nonneg (zero_le_one.trans (one_le_ratio_div j)) (by positivity)

private lemma drift_nonneg (x : ℝ) (j : ℕ) : 0 ≤ drift x j := by
  have := slope_nonneg j
  unfold drift
  positivity

private lemma bound_nonneg (x : ℝ) (J : ℕ) : 0 ≤ bound x J :=
  mul_nonneg (ratio_pos J).le (prod_nonneg fun j _ => by positivity)

private lemma bound_succ (x : ℝ) (J : ℕ) : bound x (J + 1) = growth x J * bound x J := by
  have := (ratio_pos J).ne'
  unfold bound growth
  rw [prod_range_succ, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff this]
  ring

private lemma bound_le (x : ℝ) (J : ℕ) : bound x J ≤ 2 * Real.exp (7 * |x|) :=
  mul_le_mul (ratio_le_two J) (prod_one_add_sq_slope_le x J)
    (prod_nonneg fun j _ => by positivity) zero_le_two

private lemma norm_vec_zero_succ_le (x : ℝ) (j : ℕ) :
    ‖vec x 0 (j + 1)‖ ≤ growth x j * ‖vec x 0 j‖ := by
  rw [vec_zero_succ]
  exact norm_shear_le _ (one_le_ratio_div j) _

private lemma norm_vec_one_succ_le (x : ℝ) (j : ℕ) :
    ‖vec x 1 (j + 1)‖ ≤ growth x j * ‖vec x 1 j‖ + growth x j * drift x j * ‖vec x 0 j‖ := by
  have hd := one_le_ratio_div j
  have h1 : ‖shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 1 j)‖ ≤
      growth x j * ‖vec x 1 j‖ := norm_shear_le (slope j * x) hd (vec x 1 j)
  have h2 : ‖shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 0 j)‖ ≤
      ratio (j + 1) / ratio j * drift x j * ‖vec x 0 j‖ :=
    norm_shear₁_le (slope_nonneg j) x hd (vec x 0 j)
  have h3 : 0 ≤ ratio (j + 1) / ratio j * drift x j * ‖vec x 0 j‖ :=
    mul_nonneg (mul_nonneg (by linarith) (drift_nonneg x j)) (norm_nonneg _)
  have h4 : ratio (j + 1) / ratio j * drift x j * ‖vec x 0 j‖ ≤
      growth x j * drift x j * ‖vec x 0 j‖ := by
    unfold growth
    nlinarith [mul_nonneg (sq_nonneg (slope j * x)) h3]
  rw [vec_one_succ]
  linarith [norm_add_le (shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 1 j))
    (shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 0 j))]

private lemma norm_vec_two_succ_le (x : ℝ) (j : ℕ) :
    ‖vec x 2 (j + 1)‖ ≤ growth x j * ‖vec x 2 j‖ + 2 * growth x j * drift x j * ‖vec x 1 j‖ +
      growth x j * (2 * slope j ^ 2) * ‖vec x 0 j‖ := by
  have hd := one_le_ratio_div j
  have h1 : ‖shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 2 j)‖ ≤
      growth x j * ‖vec x 2 j‖ := norm_shear_le (slope j * x) hd (vec x 2 j)
  have h2 : ‖shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j)‖ ≤
      ratio (j + 1) / ratio j * drift x j * ‖vec x 1 j‖ :=
    norm_shear₁_le (slope_nonneg j) x hd (vec x 1 j)
  have h3 := norm_shear₂_le (slope j) (vec x 0 j)
  have h4 : 0 ≤ ratio (j + 1) / ratio j * drift x j * ‖vec x 1 j‖ :=
    mul_nonneg (mul_nonneg (by linarith) (drift_nonneg x j)) (norm_nonneg _)
  have h5 : 0 ≤ 2 * slope j ^ 2 * ‖vec x 0 j‖ := by positivity
  have h6 : ratio (j + 1) / ratio j * drift x j * ‖vec x 1 j‖ ≤
      growth x j * drift x j * ‖vec x 1 j‖ := by
    unfold growth
    nlinarith [mul_nonneg (sq_nonneg (slope j * x)) h4]
  have h7 : 2 * slope j ^ 2 * ‖vec x 0 j‖ ≤ growth x j * (2 * slope j ^ 2) * ‖vec x 0 j‖ := by
    unfold growth
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) h5,
      mul_nonneg (mul_nonneg (zero_le_one.trans hd) (sq_nonneg (slope j * x))) h5]
  rw [vec_two_succ]
  have ha := norm_add_le (shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 2 j) +
    shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j) +
    shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j)) (shear₂ (slope j) (vec x 0 j))
  have hb := norm_add_le (shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 2 j) +
    shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j))
    (shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j))
  have hc := norm_add_le (shear (slope j * x) (ratio (j + 1) / ratio j) (vec x 2 j))
    (shear₁ (slope j) x (ratio (j + 1) / ratio j) (vec x 1 j))
  linarith

/-- If `w_{j+1} ≤ μ_j w_j`, `w'_{j+1} ≤ μ_j w'_j + μ_j τ_j w_j`,
`w''_{j+1} ≤ μ_j w''_j + 2 μ_j τ_j w'_j + μ_j ρ_j w_j`, `w_0 ≤ P_0`, `w'_0 = w''_0 = 0`, and
`P_{j+1} = μ_j P_j`, then `w_J ≤ P_J`, `w'_J ≤ P_J ∑_{j < J} τ_j`, and
`w''_J ≤ P_J (∑_{j < J} ρ_j + (∑_{j < J} τ_j)²)`. -/
private lemma seq_bounds {w w₁ w₂ μ τ ρ P : ℕ → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hτ : ∀ j, 0 ≤ τ j)
    (hρ : ∀ j, 0 ≤ ρ j) (hP : ∀ j, 0 ≤ P j) (hPs : ∀ j, P (j + 1) = μ j * P j)
    (h0 : w 0 ≤ P 0) (h₁0 : w₁ 0 = 0) (h₂0 : w₂ 0 = 0) (hw : ∀ j, w (j + 1) ≤ μ j * w j)
    (hw₁ : ∀ j, w₁ (j + 1) ≤ μ j * w₁ j + μ j * τ j * w j)
    (hw₂ : ∀ j, w₂ (j + 1) ≤ μ j * w₂ j + 2 * μ j * τ j * w₁ j + μ j * ρ j * w j) (J : ℕ) :
    w J ≤ P J ∧ w₁ J ≤ P J * ∑ j ∈ range J, τ j ∧
      w₂ J ≤ P J * (∑ j ∈ range J, ρ j + (∑ j ∈ range J, τ j) ^ 2) := by
  induction J with
  | zero => simp [h0, h₁0, h₂0]
  | succ J ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    rw [sum_range_succ, sum_range_succ, hPs]
    have hμτ := mul_nonneg (hμ J) (hτ J)
    have hμρ := mul_nonneg (hμ J) (hρ J)
    have hPτ := mul_nonneg (mul_nonneg (hμ J) (hP J)) (sq_nonneg (τ J))
    refine ⟨(hw J).trans (mul_le_mul_of_nonneg_left i0 (hμ J)), ?_, ?_⟩
    · nlinarith [hw₁ J, mul_le_mul_of_nonneg_left i1 (hμ J), mul_le_mul_of_nonneg_left i0 hμτ]
    · nlinarith [hw₂ J, mul_le_mul_of_nonneg_left i2 (hμ J),
        mul_le_mul_of_nonneg_left i1 (mul_nonneg zero_le_two hμτ),
        mul_le_mul_of_nonneg_left i0 hμρ]

private lemma norm_vec_zero_zero (x : ℝ) : ‖vec x 0 0‖ ≤ bound x 0 := by
  have h : vec x 0 0 = 1 := by
    apply Complex.ext <;> simp [vec, evenShear_zero, oddShear_zero]
  rw [h, norm_one, bound, prod_range_zero, mul_one]
  exact one_le_ratio 0

private lemma vec_one_zero (x : ℝ) : vec x 1 0 = 0 := by
  apply Complex.ext <;> simp [vec, evenShear_zero, oddShear_zero]

private lemma vec_two_zero (x : ℝ) : vec x 2 0 = 0 := by
  apply Complex.ext <;> simp [vec, evenShear_zero, oddShear_zero]

/-- `‖W_J‖ ≤ Π_J`, `‖W'_J‖ ≤ Π_J ∑_{j < J} τ_j`, and
`‖W''_J‖ ≤ Π_J (∑_{j < J} 2k_j² + (∑_{j < J} τ_j)²)`. -/
private lemma norm_vec_le (x : ℝ) (J : ℕ) :
    ‖vec x 0 J‖ ≤ bound x J ∧ ‖vec x 1 J‖ ≤ bound x J * ∑ j ∈ range J, drift x j ∧
      ‖vec x 2 J‖ ≤ bound x J *
        (∑ j ∈ range J, 2 * slope j ^ 2 + (∑ j ∈ range J, drift x j) ^ 2) :=
  seq_bounds (w := fun J => ‖vec x 0 J‖) (w₁ := fun J => ‖vec x 1 J‖)
    (w₂ := fun J => ‖vec x 2 J‖) (ρ := fun j => 2 * slope j ^ 2) (growth_nonneg x)
    (drift_nonneg x) (fun j => by positivity) (bound_nonneg x) (bound_succ x)
    (norm_vec_zero_zero x) (by simp [vec_one_zero]) (by simp [vec_two_zero])
    (norm_vec_zero_succ_le x) (norm_vec_one_succ_le x) (norm_vec_two_succ_le x) J

/-- `∑_{i < j} τ_i ≤ 2(M + 1) + 16|x|` for `j ≤ 2^M`. -/
private lemma sum_drift_le (x : ℝ) {M j : ℕ} (hj : j ≤ 2 ^ M) :
    ∑ i ∈ range j, drift x i ≤ 2 * (M + 1) + 16 * |x| := by
  calc ∑ i ∈ range j, drift x i ≤ ∑ i ∈ range (2 ^ M), drift x i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hj)
          fun i _ _ => drift_nonneg x i
    _ = ∑ i ∈ range (2 ^ M), slope i + 2 * |x| * ∑ i ∈ range (2 ^ M), slope i ^ 2 := by
        simp only [drift]
        rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * (M + 1) + 16 * |x| := by
        nlinarith [sum_slope_le M, sum_sq_slope_le (2 ^ M), abs_nonneg x]

/-- `|E_j(x)| ≤ 2 e^{7|x|}`. -/
private lemma abs_eval_evenShear_le (x : ℝ) (j : ℕ) :
    |(evenShear j).eval x| ≤ 2 * Real.exp (7 * |x|) :=
  (Complex.abs_re_le_norm (vec x 0 j)).trans ((norm_vec_le x j).1.trans (bound_le x j))

/-- An average `K_n⁻¹ ∑_{j ≤ n} a_j² f_j(x)` of values `|f_j(x)| ≤ B` is at most `B`. -/
private lemma abs_eval_average_le {n : ℕ} {x B : ℝ} {f : ℕ → ℝ[X]}
    (hf : ∀ j ∈ range (n + 1), |(f j).eval x| ≤ B) :
    |(C (laplaceKernel n)⁻¹ * ∑ j ∈ range (n + 1), C (sechCoef j ^ 2) * f j).eval x| ≤ B := by
  have hK := laplaceKernel_pos n
  rw [eval_mul, eval_C, eval_finsetSum, abs_mul, abs_inv, abs_of_pos hK, inv_mul_le_iff₀ hK]
  calc |∑ j ∈ range (n + 1), (C (sechCoef j ^ 2) * f j).eval x|
      ≤ ∑ j ∈ range (n + 1), sechCoef j ^ 2 * B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        rw [eval_mul, eval_C, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hf j hj) (sq_nonneg _)
    _ = laplaceKernel n * B := by rw [← sum_mul]; rfl

/-! ### The kernel -/

/-- `|P_n(x)| ≤ 32 e^{7|x|}`. -/
theorem abs_eval_sechKernelPoly_le (n : ℕ) (x : ℝ) :
    |(sechKernelPoly n).eval x| ≤ 32 * Real.exp (7 * |x|) := by
  rw [sechKernelPoly_eq_sum]
  refine abs_eval_average_le fun j _ => (abs_eval_evenShear_le x j).trans ?_
  linarith [Real.exp_pos (7 * |x|)]

/-- `|P_{2^M}'(x)| ≤ 32 e^{7|x|} (2(M + 1) + 16|x|)`. -/
theorem abs_eval_derivative_sechKernelPoly_le (M : ℕ) (x : ℝ) :
    |(derivative (sechKernelPoly (2 ^ M))).eval x| ≤
      32 * Real.exp (7 * |x|) * (2 * (M + 1) + 16 * |x|) := by
  rw [sechKernelPoly_eq_sum]
  simp only [derivative_C_mul, derivative_sum]
  refine abs_eval_average_le fun j hj => ?_
  have hj' : j ≤ 2 ^ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hS0 : 0 ≤ ∑ i ∈ range j, drift x i := sum_nonneg fun i _ => drift_nonneg x i
  calc |(derivative (evenShear j)).eval x|
      ≤ bound x j * ∑ i ∈ range j, drift x i :=
        (Complex.abs_re_le_norm (vec x 1 j)).trans (norm_vec_le x j).2.1
    _ ≤ 2 * Real.exp (7 * |x|) * (2 * (M + 1) + 16 * |x|) :=
        mul_le_mul (bound_le x j) (sum_drift_le x hj') hS0 (by positivity)
    _ ≤ 32 * Real.exp (7 * |x|) * (2 * (M + 1) + 16 * |x|) := by
        gcongr
        norm_num

/-- `|P_{2^M}''(x)| ≤ 32 e^{7|x|} (16 + (2(M + 1) + 16|x|)²)`. -/
theorem abs_eval_derivative_derivative_sechKernelPoly_le (M : ℕ) (x : ℝ) :
    |(derivative (derivative (sechKernelPoly (2 ^ M)))).eval x| ≤
      32 * Real.exp (7 * |x|) * (16 + (2 * (M + 1) + 16 * |x|) ^ 2) := by
  rw [sechKernelPoly_eq_sum]
  simp only [derivative_C_mul, derivative_sum]
  refine abs_eval_average_le fun j hj => ?_
  have hj' : j ≤ 2 ^ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hS0 : 0 ≤ ∑ i ∈ range j, drift x i := sum_nonneg fun i _ => drift_nonneg x i
  have hR : ∑ i ∈ range j, 2 * slope i ^ 2 ≤ 16 := by
    calc ∑ i ∈ range j, 2 * slope i ^ 2 ≤ ∑ i ∈ range (2 ^ M), 2 * slope i ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hj') fun i _ _ => by positivity
      _ ≤ 16 := by
          rw [← mul_sum]
          linarith [sum_sq_slope_le (2 ^ M)]
  have hS := sum_drift_le x hj'
  calc |(derivative (derivative (evenShear j))).eval x|
      ≤ bound x j * (∑ i ∈ range j, 2 * slope i ^ 2 + (∑ i ∈ range j, drift x i) ^ 2) :=
        (Complex.abs_re_le_norm (vec x 2 j)).trans (norm_vec_le x j).2.2
    _ ≤ 2 * Real.exp (7 * |x|) * (16 + (2 * (M + 1) + 16 * |x|) ^ 2) := by
        refine mul_le_mul (bound_le x j) ?_ (by positivity) (by positivity)
        gcongr
    _ ≤ 32 * Real.exp (7 * |x|) * (16 + (2 * (M + 1) + 16 * |x|) ^ 2) := by
        gcongr
        norm_num

end SoS.AntiConcentration
