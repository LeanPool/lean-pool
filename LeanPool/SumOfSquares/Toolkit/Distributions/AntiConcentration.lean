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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Basic
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Hobson

/-!
# Anti-concentration of the Gaussian

A polynomial `q` in one variable is a **box majorant** at scale `δ` if `q ≥ 0` and `q ≥ 1` on
`[-δ, δ]`; then `P(|⟨X, v⟩| ≤ δ) ≤ E q(⟨X, v⟩)`. A random vector `X` is certifiably
anti-concentrated if `E q(⟨X, v⟩) ≤ C δ` has a sum-of-squares proof on the sphere `‖v‖² = 1`.

The box majorant `q_δ = (9/4) P_n²` (`SoS.AntiConcentration.boxMajorant`), with
`n = ⌊1/(8δ²)⌋` (`SoS.AntiConcentration.boxIndex`) and
`P_n(x) = ∑_{j ≤ n} (-1)^j 2^j n!/((n - j)! (2j + 1)!) x^{2j}`
(`SoS.AntiConcentration.boxPoly`), has degree `4n ≤ 1/(2δ²)`
(`SoS.AntiConcentration.totalDegree_boxMajorant_le`, `SoS.AntiConcentration.four_mul_boxIndex_le`)
and `‖q_δ‖₁ ≤ (9/4) e^{1/δ}` (`SoS.AntiConcentration.coeffNorm1_boxMajorant_le`), and:

* `q_δ` is a square (`SoS.AntiConcentration.isSumSq_boxMajorant`);
* `E P_n(g)² = 1/K_n` for `K_n = (2n + 1)!/(4^n (n!)²)` (`SoS.AntiConcentration.boxKernel`,
  `SoS.AntiConcentration.expect_boxPoly_sq`), with `K_n² ≥ n + 1`
  (`SoS.AntiConcentration.le_boxKernel_sq`) and `deg P_n ≤ 2n`
  (`SoS.AntiConcentration.totalDegree_boxPoly_le`);
* `{d - x² ≥ 0} ⊢ d^{m+1} - x^{2(m+1)} ≥ 0` and `d^{m+1} + (-1)^{m+1} x^{2(m+1)} ≥ 0` for
  `0 ≤ d ≤ 1`, in degree `2(m + 1)`, with at most one hypothesis in each term of the proof, and size
  `2(m + 1)` (`SoS.AntiConcentration.derives_C_pow_sub_X_pow`,
  `SoS.AntiConcentration.derives_C_pow_add_C_neg_one_pow_mul_X_pow`);
* the interval certificate of a square (`SoS.AntiConcentration.derives_nine_fourths_mul_sq_sub_one`,
  shared with the Laplace box majorant): for `p(x) = ∑_{j ≤ n} (-1)^j b_j x^{2j}` with `b_0 = 1`,
  `b_j ≥ 0`, and `∑_{j ≥ 1} b_j δ^{2j} ≤ 1/3`, `{δ² - x² ≥ 0} ⊢ (9/4) p² ≥ 1` for `0 < δ ≤ 1`, in
  degree `4n`, with at most one hypothesis in each term of the proof, and size
  `((3/2) S + 1)² + 1 + 6n S`,
  `S = ∑_{j ≤ n} b_j`;
* **The interval bound** (`SoS.Derives.one_le_boxMajorant`): `{δ² - x² ≥ 0} ⊢ q_δ ≥ 1`, in degree
  `4n`, with at most one hypothesis in each term of the proof, and size `16 e^{1/δ}/δ²`, for
  `0 < δ ≤ 1`;
* `E q_δ(g) ≤ 7δ` for a standard Gaussian `g` (`SoS.AntiConcentration.expect_boxMajorant_le`);
* **Gaussian anti-concentration** (`SoS.Derives.gaussian_anti_concentration`):
  `{‖v‖² = 1} ⊢ E_g q_δ(⟨g, v⟩) ≤ 7δ`, in degree `4n` and size
  `7δ + (9/4) e^{1/δ} 2n (4n - 1)!! (|ι| + 1)^{2n}`, for every `δ > 0`.

**Proof.** With the Hermite polynomials `H_k`, `K_n P_n = ∑_{j ≤ n} (-1)^j H_{2j} / (2^j j!)`
(the Christoffel–Darboux kernel at `0`), so orthonormality gives `E P_n(g)² = 1/K_n`, and
`K_n² ≥ n + 1 > 1/(8δ²)`; hence `E q_δ(g) ≤ (9/4) 2√2 δ`. On
`[-δ, δ]`: `P_n = 1 - ∑_{j ≥ 1} (-1)^{j+1} b_j x^{2j}` with `b_j ≥ 0` and
`∑_{j ≥ 1} b_j δ^{2j} ≤ ∑_j 4^{-j} ≤ 1/3`, and the identity
`q - 1 = ((3/2) P_n - 1)² + 3B + ∑_{j even} 3 b_j (δ^{2j} + x^{2j}) +
(δ² - x²) ∑_{j odd} ∑_{ℓ < j} 3 b_j δ^{2(j-1-ℓ)} x^{2ℓ}`, `B = 1/3 - ∑_{j ≥ 1} b_j δ^{2j}`, is the
certificate. On the sphere, `E_g ⟨g, v⟩^{2j} = (2j - 1)!! ‖v‖^{2j}`, so
`E_g q_δ(⟨g, v⟩) - E q_δ(g) = ∑_j β_j (2j - 1)!! (‖v‖^{2j} - 1)` lies in the ideal of
`‖v‖² - 1`.

## References

* [P. Raghavendra and M. Yau, *List decodable learning via sum of squares*][RY20]
* [S. Karmalkar, A. R. Klivans, and P. K. Kothari, *List-decodable linear regression*][KKK19]
* [A. Bakshi and P. K. Kothari, *List-decodable subspace recovery: dimension independent error in
  polynomial time*][BK21]
* [M. Ivkov and P. K. Kothari, *List-decodable covariance estimation*][IK22]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

namespace AntiConcentration

/-- The number `n = ⌊1/(8δ²)⌋` of terms of the box majorant at scale `δ`. -/
noncomputable def boxIndex (δ : ℝ) : ℕ := ⌊1 / (8 * δ ^ 2)⌋₊

/-- `P_n(x) = ∑_{j ≤ n} (-1)^j 2^j n!/((n - j)! (2j + 1)!) x^{2j}`, the Hermite
Christoffel–Darboux kernel at `0`, normalized by `P_n(0) = 1`. -/
noncomputable def boxPoly (n : ℕ) : MvPolynomial (Fin 1) ℝ :=
  ∑ j ∈ range (n + 1),
    C ((-1 : ℝ) ^ j * 2 ^ j * n ! / ((n - j)! * (2 * j + 1)!)) * X 0 ^ (2 * j)

/-- The box majorant `q_δ = (9/4) P_n²`, `n = ⌊1/(8δ²)⌋`. -/
noncomputable def boxMajorant (δ : ℝ) : MvPolynomial (Fin 1) ℝ :=
  C (9 / 4) * boxPoly (boxIndex δ) ^ 2

/-- The box majorant is a square. -/
theorem isSumSq_boxMajorant (δ : ℝ) : IsSumSq (boxMajorant δ) :=
  (isSumSq_C (by norm_num)).mul (IsSumSq.sq _)

/-! ### Coefficients -/

/-- The absolute value `b_j = 2^j n!/((n - j)! (2j + 1)!)` of the coefficient of `x^{2j}` in
`P_n`. -/
private noncomputable def bcoef (n j : ℕ) : ℝ := 2 ^ j * n ! / ((n - j)! * (2 * j + 1)!)

private theorem bcoef_nonneg (n j : ℕ) : 0 ≤ bcoef n j := by
  unfold bcoef
  positivity

private theorem bcoef_zero (n : ℕ) : bcoef n 0 = 1 := by
  simp [bcoef, Nat.factorial_ne_zero]

private theorem boxPoly_eq (n : ℕ) :
    boxPoly n = ∑ j ∈ range (n + 1), C ((-1) ^ j * bcoef n j) * X 0 ^ (2 * j) := by
  refine sum_congr rfl fun j _ ↦ ?_
  rw [bcoef, mul_assoc, mul_div_assoc]

/-! ### The Hermite kernel -/

/-- `K_n = (2n + 1)!/(4^n (n!)²) = ∑_{j ≤ n} h_{2j}(0)²`, the Hermite Christoffel–Darboux kernel at
`0`. -/
noncomputable def boxKernel (n : ℕ) : ℝ := (2 * n + 1)! / (4 ^ n * (n !) ^ 2)

theorem boxKernel_pos (n : ℕ) : 0 < boxKernel n := by
  unfold boxKernel
  positivity

private theorem boxKernel_succ (n : ℕ) :
    boxKernel (n + 1) = boxKernel n * ((2 * n + 3) / (2 * n + 2)) := by
  have h1 : (2 * (n + 1) + 1)! = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1)!) := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]
  rw [boxKernel, boxKernel, h1, Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- `K_n = ∑_{j ≤ n} (2j)!/(4^j (j!)²)`. -/
private theorem sum_central_eq (n : ℕ) :
    ∑ j ∈ range (n + 1), ((2 * j)! : ℝ) / (4 ^ j * (j !) ^ 2) = boxKernel n := by
  induction n with
  | zero => simp [boxKernel]
  | succ n ih =>
    rw [sum_range_succ, ih, boxKernel_succ, boxKernel,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ n]
    push_cast
    field_simp
    ring

/-- `K_n² ≥ n + 1`. -/
theorem le_boxKernel_sq (n : ℕ) : (n : ℝ) + 1 ≤ boxKernel n ^ 2 := by
  induction n with
  | zero => simp [boxKernel]
  | succ n ih =>
    rw [boxKernel_succ, mul_pow, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h : ((n : ℝ) + 2) * (2 * n + 2) ^ 2 ≤ ((n : ℝ) + 1) * (2 * n + 3) ^ 2 := by
      nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (sq_nonneg ((2 : ℝ) * n + 3))]

/-! ### Hermite polynomials -/

open Gaussian (he he_succ)

/-- The telescoping identity `x ∑_{j ≤ n} (-1)^j He_{2j}/(2^j j!) = (-1)^n He_{2n+1}/(2^n n!)`. -/
private theorem X_mul_sum_he (n : ℕ) :
    Polynomial.X * ∑ j ∈ range (n + 1), Polynomial.C ((-1 : ℝ) ^ j / (2 ^ j * j !)) * he (2 * j) =
      Polynomial.C ((-1 : ℝ) ^ n / (2 ^ n * n !)) * he (2 * n + 1) := by
  induction n with
  | zero => simp [he]
  | succ n ih =>
    have hc : ((-1 : ℝ) ^ n / (2 ^ n * n !)) =
        -((-1) ^ (n + 1) / (2 ^ (n + 1) * (n + 1)!)) * (((2 * n + 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [sum_range_succ, mul_add, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring,
      he_succ (2 * n + 1 + 1), Nat.add_sub_cancel, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, hc,
      map_mul, map_neg, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
    push_cast
    ring

/-- The odd coefficients `[x^{2i+1}] He_{2(i+m)+1} = (-1)^m (2m - 1)!! C(2(i+m)+1, 2i+1)`. -/
private theorem coeff_he_odd (i m : ℕ) :
    (he (2 * (i + m) + 1)).coeff (2 * i + 1) =
      (-1) ^ m * ((2 * m - 1)‼ : ℝ) * ((2 * (i + m) + 1).choose (2 * i + 1) : ℝ) := by
  rw [he, Polynomial.coeff_map, show 2 * (i + m) + 1 = 2 * m + (2 * i + 1) by ring,
    Polynomial.coeff_hermite_explicit]
  simp

/-- `P_n` as a polynomial in one indeterminate. -/
private noncomputable def px (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (n + 1), Polynomial.C ((-1) ^ j * bcoef n j) * Polynomial.X ^ (2 * j)

private theorem coeff_px_two_mul (n i : ℕ) :
    (px n).coeff (2 * i) = if i ≤ n then (-1) ^ i * bcoef n i else 0 := by
  rw [px, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Nat.mul_left_cancel_iff two_pos]
  rw [sum_ite_eq]
  simp

private theorem coeff_px_two_mul_add_one (n i : ℕ) : (px n).coeff (2 * i + 1) = 0 := by
  rw [px, Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
  exact fun h ↦ absurd h (by omega)

/-- The coefficient identity behind `x K_n P_n = (-1)^n He_{2n+1}/(2^n n!)`. -/
private theorem boxKernel_mul_bcoef (i m : ℕ) :
    boxKernel (i + m) * ((-1) ^ i * bcoef (i + m) i) =
      (-1) ^ (i + m) / (2 ^ (i + m) * (i + m)!) *
        ((-1) ^ m * ((2 * m - 1)‼ : ℝ) * ((2 * (i + m) + 1).choose (2 * i + 1) : ℝ)) := by
  have hdf := Gaussian.doubleFactorial_two_mul_sub_one_eq m
  have hch : ((2 * (i + m) + 1).choose (2 * i + 1) : ℝ) =
      (2 * (i + m) + 1)! / ((2 * i + 1)! * (2 * m)!) := by
    rw [eq_div_iff (by positivity)]
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * i + 1 ≤ 2 * (i + m) + 1 by omega)
    rw [show 2 * (i + m) + 1 - (2 * i + 1) = 2 * m by omega] at h
    rw [← mul_assoc]
    exact_mod_cast h
  have hneg : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [hdf, hch, boxKernel, bcoef, Nat.add_sub_cancel_left, pow_add, pow_add, pow_add,
    show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num,
    show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
  field_simp
  exact hneg.symm

/-- `x K_n P_n = (-1)^n He_{2n+1}/(2^n n!)`. -/
private theorem X_mul_boxKernel_mul_px (n : ℕ) :
    Polynomial.X * (Polynomial.C (boxKernel n) * px n) =
      Polynomial.C ((-1 : ℝ) ^ n / (2 ^ n * n !)) * he (2 * n + 1) := by
  ext k
  rw [Polynomial.coeff_C_mul]
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · have hodd : (he (2 * n + 1)).coeff (2 * i) = 0 := by
      rw [he, Polynomial.coeff_map, Polynomial.coeff_hermite_of_odd_add (by
        exact ⟨n + i, by ring⟩), map_zero]
    rw [hodd, mul_zero]
    rcases i with _ | i
    · exact Polynomial.coeff_X_mul_zero _
    · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, coeff_px_two_mul_add_one, mul_zero]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_px_two_mul]
    split_ifs with hi
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [coeff_he_odd, boxKernel_mul_bcoef]
    · rw [he, Polynomial.coeff_map, Polynomial.coeff_hermite_of_lt (by omega), map_zero,
        mul_zero, mul_zero]

/-- `K_n P_n = ∑_{j ≤ n} (-1)^j He_{2j}/(2^j j!)`, the Christoffel–Darboux kernel at `0`. -/
private theorem boxKernel_mul_px (n : ℕ) :
    Polynomial.C (boxKernel n) * px n =
      ∑ j ∈ range (n + 1), Polynomial.C ((-1 : ℝ) ^ j / (2 ^ j * j !)) * he (2 * j) :=
  mul_left_cancel₀ Polynomial.X_ne_zero ((X_mul_boxKernel_mul_px n).trans (X_mul_sum_he n).symm)

/-! ### The Gaussian expectation of `P_n²` -/

private theorem boxPoly_eq_aeval (n : ℕ) : boxPoly n = Polynomial.aeval (X 0) (px n) := by
  simp [boxPoly_eq, px, Polynomial.aeval_C, algebraMap_eq]

/-- `K_n P_n = ∑_{j ≤ n} w_j H_{2j}` in the normalized Hermite basis, with
`w_j = (-1)^j √((2j)!)/(2^j j!)`. -/
private theorem boxKernel_mul_boxPoly (n : ℕ) :
    C (boxKernel n) * boxPoly n = ∑ j ∈ range (n + 1),
      C ((-1 : ℝ) ^ j / (2 ^ j * j !) * √((2 * j)! : ℝ)) *
        Gaussian.hermiteMv (Finsupp.single 0 (2 * j)) := by
  have h := congrArg (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ)) (boxKernel_mul_px n)
  rw [map_mul, Polynomial.aeval_C, algebraMap_eq, ← boxPoly_eq_aeval, map_sum] at h
  rw [h]
  refine sum_congr rfl fun j _ ↦ ?_
  have hk : √((2 * j)! : ℝ) ≠ 0 := by positivity
  rw [Gaussian.hermiteMv_single, Gaussian.hermite_eq_C_mul_he]
  simp only [map_mul, Polynomial.aeval_C, algebraMap_eq]
  rw [mul_assoc, ← mul_assoc (C √((2 * j)! : ℝ)), ← map_mul, mul_inv_cancel₀ hk, map_one,
    one_mul]

private theorem single_two_mul_injective :
    Function.Injective fun j : ℕ ↦ Finsupp.single (0 : Fin 1) (2 * j) := fun a b h ↦ by
  have := Finsupp.single_injective (0 : Fin 1) h
  omega

/-- `E P_n(g)² = 1/K_n`. -/
theorem expect_boxPoly_sq (n : ℕ) : Gaussian.expect (boxPoly n ^ 2) = 1 / boxKernel n := by
  have h := Gaussian.expect_sum_C_mul_hermiteMv_sq (R := ℝ)
    ((range (n + 1)).map ⟨_, single_two_mul_injective⟩)
    (fun α ↦ (-1 : ℝ) ^ (α 0 / 2) / (2 ^ (α 0 / 2) * (α 0 / 2)!) * √((α 0)! : ℝ))
  simp only [sum_map, Function.Embedding.coeFn_mk, Finsupp.single_eq_same,
    Nat.mul_div_cancel_left _ two_pos, Algebra.algebraMap_self, map_id] at h
  rw [← boxKernel_mul_boxPoly, mul_pow, ← map_pow, Gaussian.expect_C_mul] at h
  have hw : ∀ j ∈ range (n + 1), ((-1 : ℝ) ^ j / (2 ^ j * j !) * √((2 * j)! : ℝ)) ^ 2 =
      ((2 * j)! : ℝ) / (4 ^ j * (j !) ^ 2) := fun j _ ↦ by
    have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, h4, h1]
    ring
  rw [sum_congr rfl hw, sum_central_eq] at h
  have hK := boxKernel_pos n
  field_simp
  nlinarith [h]

private theorem expect_boxMajorant_eq (δ : ℝ) :
    Gaussian.expect (boxMajorant δ) = 9 / 4 / boxKernel (boxIndex δ) := by
  rw [boxMajorant, Gaussian.expect_C_mul, expect_boxPoly_sq]
  ring

/-- `E q_δ(g) ≤ 7δ` for a standard Gaussian `g`. -/
theorem expect_boxMajorant_le {δ : ℝ} (hδ : 0 < δ) : Gaussian.expect (boxMajorant δ) ≤ 7 * δ := by
  rw [expect_boxMajorant_eq]
  have hK := boxKernel_pos (boxIndex δ)
  have hK2 := le_boxKernel_sq (boxIndex δ)
  have hn : 1 / (8 * δ ^ 2) < boxIndex δ + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hn
  have h1 : (9 : ℝ) ^ 2 < (28 * δ * boxKernel (boxIndex δ)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ 8 * δ ^ 2)]
  have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  rw [div_le_iff₀ hK]
  linarith

/-! ### Coefficient bounds -/

private theorem bcoef_le {n j : ℕ} (hj : j ≤ n) : bcoef n j ≤ (2 * n : ℝ) ^ j / (2 * j + 1)! := by
  have h := Nat.factorial_mul_descFactorial hj
  have h2 : (n.descFactorial j : ℝ) ≤ (n : ℝ) ^ j := by
    exact_mod_cast Nat.descFactorial_le_pow n j
  have h3 : bcoef n j = 2 ^ j * n.descFactorial j / (2 * j + 1)! := by
    rw [bcoef, ← h]
    push_cast
    field_simp
  rw [h3, mul_pow]
  gcongr

/-- `∑_j b_j ≤ e^t` for `2n ≤ t²`. -/
private theorem sum_bcoef_le_exp {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hn : 2 * n ≤ t ^ 2) :
    ∑ j ∈ range (n + 1), bcoef n j ≤ Real.exp t := by
  calc ∑ j ∈ range (n + 1), bcoef n j ≤ ∑ j ∈ range (n + 1), t ^ (2 * j) / (2 * j)! := by
        refine sum_le_sum fun j hj ↦ (bcoef_le (by simpa [Nat.lt_succ_iff] using hj)).trans ?_
        rw [pow_mul]
        have h : ((2 * j)! : ℝ) ≤ (2 * j + 1)! := by
          exact_mod_cast Nat.factorial_le (by omega)
        gcongr
    _ = ∑ k ∈ (range (n + 1)).image (2 * ·), t ^ k / k ! := by
        rw [sum_image fun a _ b _ h ↦ by simpa using h]
    _ ≤ ∑ k ∈ range (2 * n + 1), t ^ k / k ! := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro k hk
        simp only [mem_image, mem_range] at hk ⊢
        omega
    _ ≤ Real.exp t := Real.sum_le_exp_of_nonneg ht _

/-- `∑_{j ≥ 1} b_j δ^{2j} ≤ 1/3` for `8nδ² ≤ 1`. -/
private theorem sum_bcoef_mul_le {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hn : 8 * n * d ≤ 1) :
    ∑ j ∈ range n, bcoef n (j + 1) * d ^ (j + 1) ≤ 1 / 3 := by
  have hterm : ∀ j ∈ range n, bcoef n (j + 1) * d ^ (j + 1) ≤ (1 / 4) ^ (j + 1) := by
    intro j hj
    have hb := bcoef_le (n := n) (j := j + 1) (by simpa using hj)
    have h1 : (1 : ℝ) ≤ (2 * (j + 1) + 1)! := by exact_mod_cast Nat.factorial_pos _
    have h2 : (2 * n : ℝ) ^ (j + 1) / (2 * (j + 1) + 1)! ≤ (2 * n) ^ (j + 1) :=
      div_le_self (by positivity) h1
    calc bcoef n (j + 1) * d ^ (j + 1) ≤ (2 * n) ^ (j + 1) * d ^ (j + 1) := by
          gcongr
          exact hb.trans h2
      _ = (2 * n * d) ^ (j + 1) := by ring
      _ ≤ (1 / 4) ^ (j + 1) := by
          gcongr
          linarith
  refine (sum_le_sum hterm).trans ?_
  have hg := geom_sum_mul (1 / 4 : ℝ) n
  have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  simp only [pow_succ, ← sum_mul]
  nlinarith

/-- An even polynomial `∑_{j ≤ n} c_j x^{2j}` has degree at most `2n`. -/
theorem totalDegree_sum_C_mul_X_pow_two_mul_le (n : ℕ) (c : ℕ → ℝ) :
    (∑ j ∈ range (n + 1), C (c j) * X 0 ^ (2 * j) : MvPolynomial (Fin 1) ℝ).totalDegree ≤
      2 * n := by
  refine totalDegree_finsetSum_le fun j hj ↦ (totalDegree_C_mul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  simp only [mem_range] at hj
  omega

/-- `‖∑_{j ≤ n} (-1)^j b_j x^{2j}‖₁ ≤ ∑_{j ≤ n} b_j` for `b_j ≥ 0`. -/
theorem coeffNorm1_sum_C_neg_one_pow_mul_X_pow_le {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    coeffNorm1 (∑ j ∈ range (n + 1), C ((-1) ^ j * b j) * X 0 ^ (2 * j) :
      MvPolynomial (Fin 1) ℝ) ≤ ∑ j ∈ range (n + 1), b j := by
  refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (hb j)]

private theorem coeffNorm1_boxPoly_le (n : ℕ) :
    coeffNorm1 (boxPoly n) ≤ ∑ j ∈ range (n + 1), bcoef n j := by
  rw [boxPoly_eq]
  exact coeffNorm1_sum_C_neg_one_pow_mul_X_pow_le (bcoef_nonneg n) n

/-- `P_n` has degree at most `2n`. -/
theorem totalDegree_boxPoly_le (n : ℕ) : (boxPoly n).totalDegree ≤ 2 * n := by
  rw [boxPoly_eq]
  exact totalDegree_sum_C_mul_X_pow_two_mul_le n _

/-- The box majorant has degree at most `4n`. -/
theorem totalDegree_boxMajorant_le (δ : ℝ) : (boxMajorant δ).totalDegree ≤ 4 * boxIndex δ := by
  refine (totalDegree_C_mul_le _ _).trans ?_
  refine (totalDegree_pow_le_of_le 2 (totalDegree_boxPoly_le _)).trans ?_
  omega

private theorem boxIndex_le {δ : ℝ} (hδ : 0 < δ) : (boxIndex δ : ℝ) ≤ 1 / (8 * δ ^ 2) :=
  Nat.floor_le (by positivity)

/-- The degree `4n` of the box majorant is at most `1/(2δ²)`. -/
theorem four_mul_boxIndex_le {δ : ℝ} (hδ : 0 < δ) : (4 * boxIndex δ : ℝ) ≤ 1 / (2 * δ ^ 2) := by
  have h := boxIndex_le hδ
  calc (4 * boxIndex δ : ℝ) ≤ 4 * (1 / (8 * δ ^ 2)) := by gcongr
    _ = 1 / (2 * δ ^ 2) := by field_simp; norm_num

private theorem sum_bcoef_boxIndex_le {δ : ℝ} (hδ : 0 < δ) :
    ∑ j ∈ range (boxIndex δ + 1), bcoef (boxIndex δ) j ≤ Real.exp (1 / (2 * δ)) := by
  refine sum_bcoef_le_exp (by positivity) ?_
  have h := boxIndex_le hδ
  calc 2 * (boxIndex δ : ℝ) ≤ 2 * (1 / (8 * δ ^ 2)) := by gcongr
    _ ≤ (1 / (2 * δ)) ^ 2 := by field_simp; norm_num

private theorem sq_sum_bcoef_boxIndex_le {δ : ℝ} (hδ : 0 < δ) :
    (∑ j ∈ range (boxIndex δ + 1), bcoef (boxIndex δ) j) ^ 2 ≤ Real.exp (1 / δ) := by
  have h2 : Real.exp (1 / δ) = Real.exp (1 / (2 * δ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    norm_num
  rw [h2]
  exact pow_le_pow_left₀ (sum_nonneg fun j _ ↦ bcoef_nonneg _ j) (sum_bcoef_boxIndex_le hδ) 2

/-- `‖q_δ‖₁ ≤ (9/4) e^{1/δ}`. -/
theorem coeffNorm1_boxMajorant_le {δ : ℝ} (hδ : 0 < δ) :
    coeffNorm1 (boxMajorant δ) ≤ 9 / 4 * Real.exp (1 / δ) := by
  rw [boxMajorant, coeffNorm1_C_mul, abs_of_pos (by norm_num)]
  gcongr
  exact (coeffNorm1_pow_le_of_le (coeffNorm1_boxPoly_le _) 2).trans (sq_sum_bcoef_boxIndex_le hδ)

/-! ### The interval certificate -/

/-- `{d - x² ≥ 0} ⊢ d^{m+1} - x^{2(m+1)} ≥ 0` for `0 ≤ d ≤ 1`, in degree `2(m + 1)`, with at most
one hypothesis in each term of the proof, and size `2(m + 1)`. -/
theorem derives_C_pow_sub_X_pow {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (m : ℕ) :
    Derives (System.ineqs {C d - X 0 ^ 2} : System (Fin 1)) (2 * (m + 1)) 1 (2 * (m + 1))
      (C (d ^ (m + 1)) - X 0 ^ (2 * (m + 1))) := by
  set G : MvPolynomial (Fin 1) ℝ := ∑ i ∈ range (m + 1), C (d ^ i) * X 0 ^ (2 * (m - i))
    with hGdef
  have hG : G * (C d - X 0 ^ 2) = C (d ^ (m + 1)) - X 0 ^ (2 * (m + 1)) := by
    rw [map_pow, pow_mul, ← geom_sum₂_mul, hGdef]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, pow_mul, show m + 1 - 1 - i = m - i by omega]
  have hGsos : IsSumSq G := IsSumSq.sum fun i _ ↦
    isSumSq_C_mul (pow_nonneg hd0 i) (by rw [pow_mul']; exact IsSumSq.sq _)
  have hGdeg : G.totalDegree ≤ 2 * m := totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_C_mul_le _ _).trans (by rw [totalDegree_X_pow]; omega)
  have hGsize : coeffNorm1 G ≤ m + 1 := by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun i _ ↦ ?_).trans (by simp)
    rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (pow_nonneg hd0 i)]
    exact pow_le_one₀ hd0 hd1
  have hhyp : coeffNorm1 (C d - X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) ≤ 2 := by
    refine (coeffNorm1_sub_le _ _).trans ?_
    rw [coeffNorm1_C, coeffNorm1_X_pow, abs_of_nonneg hd0]
    linarith
  have h := (Derives.of_mem (A := (System.ineqs {C d - X 0 ^ 2} : System (Fin 1))) (k := 2)
    (q := 1) (Set.mem_singleton _) ((totalDegree_sub_le_of_le (totalDegree_C _).le
      (totalDegree_X_pow _ _).le).trans (by simp))).mul_left hGsos
  refine (h.mono (by omega) ?_).congr hG
  have := mul_le_mul hGsize hhyp (coeffNorm1_nonneg _) (by positivity)
  linarith

/-- `{d - x² ≥ 0} ⊢ d^{m+1} + (-1)^{m+1} x^{2(m+1)} ≥ 0` for `0 ≤ d ≤ 1`, in degree `2(m + 1)`,
with at most one hypothesis in each term of the proof, and size `2(m + 1)`. -/
theorem derives_C_pow_add_C_neg_one_pow_mul_X_pow {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (m : ℕ) :
    Derives (System.ineqs {C d - X 0 ^ 2} : System (Fin 1)) (2 * (m + 1)) 1 (2 * (m + 1))
      (C (d ^ (m + 1)) + C ((-1) ^ (m + 1)) * X 0 ^ (2 * (m + 1))) := by
  rcases Nat.even_or_odd (m + 1) with he | ho
  · rw [he.neg_one_pow, map_one, one_mul]
    refine Derives.of_isSumSq _ ((isSumSq_C (pow_nonneg hd0 _)).add
      (by rw [pow_mul']; exact IsSumSq.sq _)) ((totalDegree_add_le_of_le (totalDegree_C _).le
        (totalDegree_X_pow _ _).le).trans (by omega)) ((coeffNorm1_add_le _ _).trans ?_)
    rw [coeffNorm1_C, coeffNorm1_X_pow, abs_of_nonneg (pow_nonneg hd0 _)]
    have := pow_le_one₀ (n := m + 1) hd0 hd1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [ho.neg_one_pow, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
    exact derives_C_pow_sub_X_pow hd0 hd1 m

/-- **The interval certificate** for a square `(9/4) p²`: if `p(x) = ∑_{j ≤ n} (-1)^j b_j x^{2j}`
with `b_0 = 1`, `b_j ≥ 0`, and `∑_{j ≥ 1} b_j δ^{2j} ≤ 1/3`, then `{δ² - x² ≥ 0} ⊢ (9/4) p² ≥ 1`
for `0 < δ ≤ 1`, in degree `4n`, with at most one hypothesis in each term of the proof, and size
`((3/2) S + 1)² + 1 + 6n S`, `S = ∑_{j ≤ n} b_j`: the identity `(9/4) p² - 1 =
((3/2) p - 1)² + 3 (1/3 - ∑_{j ≥ 1} b_j δ^{2j}) + ∑_{j ≥ 1} 3 b_j (δ^{2j} + (-1)^j x^{2j})`. -/
theorem derives_nine_fourths_mul_sq_sub_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ}
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 = 1)
    (hT3 : ∑ j ∈ range n, b (j + 1) * (δ ^ 2) ^ (j + 1) ≤ 1 / 3) :
    Derives (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1)) (4 * n) 1
      ((3 / 2 * ∑ j ∈ range (n + 1), b j + 1) ^ 2 + 1 + 3 * (2 * n) * ∑ j ∈ range (n + 1), b j)
      (C (9 / 4) * (∑ j ∈ range (n + 1), C ((-1) ^ j * b j) * X 0 ^ (2 * j)) ^ 2 - 1) := by
  set P : MvPolynomial (Fin 1) ℝ := ∑ j ∈ range (n + 1), C ((-1) ^ j * b j) * X 0 ^ (2 * j)
    with hPdef
  have hd0 : 0 ≤ δ ^ 2 := by positivity
  have hd1 : δ ^ 2 ≤ 1 := by nlinarith
  set S := ∑ j ∈ range (n + 1), b j with hS
  set T := ∑ j ∈ range n, b (j + 1) * (δ ^ 2) ^ (j + 1) with hT
  have hT0 : 0 ≤ T := sum_nonneg fun j _ ↦ mul_nonneg (hb _) (by positivity)
  set R : MvPolynomial (Fin 1) ℝ :=
    ∑ j ∈ range n, C ((-1) ^ (j + 1) * b (j + 1)) * X 0 ^ (2 * (j + 1)) with hR
  have hP : P = 1 + R := by
    rw [hPdef, hR, sum_range_succ', hb0]
    simp [add_comm]
  -- the square `((3/2) P - 1)²`
  have hsq : coeffNorm1 (C (3 / 2) * P - 1) ≤ 3 / 2 * S + 1 := by
    refine coeffNorm1_sub_le_of_le ?_ coeffNorm1_one.le
    rw [coeffNorm1_C_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (coeffNorm1_sum_C_neg_one_pow_mul_X_pow_le hb n)
      (by norm_num)
  have h1 := Derives.of_isSumSq (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1))
    (k := 4 * n) (q := 1) (IsSumSq.sq (C (3 / 2) * P - 1))
    ((totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_sum_C_mul_X_pow_two_mul_le n _)) totalDegree_one.le)).trans (by omega))
    (coeffNorm1_pow_le_of_le hsq 2)
  -- the constant `3 (1/3 - T)`
  have h2 := Derives.of_isSumSq (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1))
    (k := 4 * n) (q := 1) (isSumSq_C (by linarith : (0 : ℝ) ≤ 3 * (1 / 3 - T)))
    (by rw [totalDegree_C]; omega) (by rw [coeffNorm1_C, abs_of_nonneg (by linarith)])
  -- the terms `3 b_j (δ^{2j} + (-1)^j x^{2j})`, `j ≥ 1`
  have h3 := Derives.sum (range n) fun j hj ↦
    ((derives_C_pow_add_C_neg_one_pow_mul_X_pow hd0 hd1 j).C_mul
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hb (j + 1)))).mono_degree
      (show 2 * (j + 1) ≤ 4 * n by simp only [mem_range] at hj; omega)
  refine ((h1.add (h2.add h3)).mono_size ?_).congr ?_
  · have hsum : ∑ j ∈ range n, 3 * b (j + 1) * (2 * ((j : ℝ) + 1)) ≤ 3 * (2 * n) * S := by
      have hS' : ∑ j ∈ range n, b (j + 1) ≤ S := by
        rw [hS, sum_range_succ' _ n, hb0]
        linarith
      calc ∑ j ∈ range n, 3 * b (j + 1) * (2 * ((j : ℝ) + 1))
          ≤ ∑ j ∈ range n, 3 * (2 * n) * b (j + 1) := by
            refine sum_le_sum fun j hj ↦ ?_
            have : (j : ℝ) + 1 ≤ n := by
              simp only [mem_range] at hj
              exact_mod_cast hj
            have := hb (j + 1)
            nlinarith
        _ ≤ 3 * (2 * n) * S := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left hS' (by positivity)
    linarith
  · have hsum : ∑ j ∈ range n, C (3 * b (j + 1)) *
        (C ((δ ^ 2) ^ (j + 1)) + C ((-1) ^ (j + 1)) * X 0 ^ (2 * (j + 1))) =
        C 3 * C T + C 3 * R := by
      rw [hT, hR, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul]
      ring
    have hc : (C (9 / 4 : ℝ) : MvPolynomial (Fin 1) ℝ) = C (3 / 2) * C (3 / 2) := by
      rw [← map_mul]
      norm_num
    have hc3 : (C (3 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) * 2 = C 3 := by
      rw [show (2 : MvPolynomial (Fin 1) ℝ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
      norm_num
    rw [hsum, show (3 : ℝ) * (1 / 3 - T) = 1 - 3 * T by ring, map_sub, map_one, map_mul, hP]
    have hC3 : (C (3 : ℝ) : MvPolynomial (Fin 1) ℝ) = 3 := map_ofNat C 3
    linear_combination -(1 + R) ^ 2 * hc - (1 + R) * hc3 - hC3

/-- The size bound `((3/2) S + 1)² + 1 + 6n S ≤ 16 e^{1/δ}/δ²` of the interval certificate, for
`S ≤ e^{1/(2δ)}` and `n ≤ 1/(8δ²)`. -/
private theorem interval_size_le {δ S : ℝ} {n : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (n : ℝ) ≤ 1 / (8 * δ ^ 2)) (hS0 : 0 ≤ S) (hS : S ≤ Real.exp (1 / (2 * δ))) :
    (3 / 2 * S + 1) ^ 2 + 1 + 3 * (2 * n) * S ≤ 16 * Real.exp (1 / δ) / δ ^ 2 := by
  set E := Real.exp (1 / (2 * δ))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have h2 : Real.exp (1 / δ) = E ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    norm_num
  set u := 1 / δ ^ 2 with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have hn' : (n : ℝ) ≤ u / 8 := by
    rw [hu]
    convert hn using 1
    field_simp
  rw [h2, mul_div_assoc, ← mul_one_div (E ^ 2), ← hu]
  have h3 : (3 / 2 * S + 1) ^ 2 ≤ (3 / 2 * E + 1) ^ 2 := by gcongr
  have h4 : 3 * (2 * n) * S ≤ 3 * (2 * (u / 8)) * E := by gcongr
  have hE2 : E ≤ E ^ 2 := by nlinarith
  have hE2u : E ^ 2 ≤ E ^ 2 * u := le_mul_of_one_le_right (by positivity) hu1
  nlinarith [mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ u)]

/-! ### Gaussian moments of the box majorant -/

/-- The coefficient `(9/4) a_i a_j`, `a_j = (-1)^j b_j`, of `x^{2(i+j)}` in `q_δ`. -/
private noncomputable def qcoef (n i j : ℕ) : ℝ :=
  9 / 4 * ((-1) ^ i * bcoef n i * ((-1) ^ j * bcoef n j))

private theorem abs_qcoef (n i j : ℕ) : |qcoef n i j| = 9 / 4 * (bcoef n i * bcoef n j) := by
  rw [qcoef, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
    one_pow, one_pow, abs_of_nonneg (bcoef_nonneg n i), abs_of_nonneg (bcoef_nonneg n j),
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
  ring

private theorem boxMajorant_eq_sum (δ : ℝ) :
    boxMajorant δ = ∑ i ∈ range (boxIndex δ + 1), ∑ j ∈ range (boxIndex δ + 1),
      C (qcoef (boxIndex δ) i j) * X 0 ^ (2 * (i + j)) := by
  rw [boxMajorant, boxPoly_eq, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [qcoef, mul_add, pow_add]
  simp only [map_mul]
  ring

private theorem expect_boxMajorant_eq_sum (δ : ℝ) :
    Gaussian.expect (boxMajorant δ) = ∑ i ∈ range (boxIndex δ + 1),
      ∑ j ∈ range (boxIndex δ + 1), qcoef (boxIndex δ) i j * Gaussian.moment1 (2 * (i + j)) := by
  rw [boxMajorant_eq_sum, Gaussian.expect_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Gaussian.expect_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Gaussian.expect_C_mul, Gaussian.expect_X_pow]

/-- `E_g q_δ(⟨g, v⟩) = ∑_{i, j} (9/4) a_i a_j (2(i + j) - 1)!! ‖v‖^{2(i+j)}`. -/
private theorem expect_aeval_boxMajorant {ι : Type*} [Fintype ι] (δ : ℝ) :
    Gaussian.expect (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
      (boxMajorant δ)) = ∑ i ∈ range (boxIndex δ + 1), ∑ j ∈ range (boxIndex δ + 1),
        C (qcoef (boxIndex δ) i j * Gaussian.moment1 (2 * (i + j))) * (∑ i, X i ^ 2) ^ (i + j) := by
  rw [boxMajorant_eq_sum, map_sum, Gaussian.expect_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Gaussian.expect_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, MvPolynomial.algebraMap_apply, algebraMap_eq,
    Gaussian.expect_C_mul, Gaussian.expect_pairing_pow, ← mul_assoc, ← map_mul,
    Gaussian.moment1, ite_eq_left (even_two_mul _)]

/-! ### The sphere certificate -/

/-- `‖∑_{ℓ < m} s^ℓ‖₁ ‖s - 1‖₁ ≤ 2n (N + 1)^{2n}` for `s = ‖v‖²` and `m ≤ 2n`, `n ≥ 1`. -/
private theorem coeffNorm1_geom_sum_mul_le {ι : Type*} [Fintype ι] {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ 2 * n) :
    coeffNorm1 (∑ ℓ ∈ range m, (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ ℓ) *
        coeffNorm1 (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ) ≤
      2 * n * ((Fintype.card ι : ℝ) + 1) ^ (2 * n) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hs : coeffNorm1 (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ≤ N + 1 :=
    coeffNorm1_sum_X_sq.trans_le (by linarith)
  have h1 : coeffNorm1 (∑ ℓ ∈ range m, (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ ℓ) ≤
      m * (N + 1) ^ (2 * n - 1) := by
    refine (coeffNorm1_sum_le_card_mul _ _ fun ℓ hℓ ↦ ?_).trans (by rw [card_range])
    refine (coeffNorm1_pow_le_of_le hs ℓ).trans (pow_le_pow_right₀ (by linarith) ?_)
    simp only [mem_range] at hℓ
    omega
  have h2 : coeffNorm1 (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ) ≤ N + 1 :=
    coeffNorm1_sub_le_of_le coeffNorm1_sum_X_sq.le coeffNorm1_one.le
  have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  calc _ ≤ (m * (N + 1) ^ (2 * n - 1)) * (N + 1) :=
        mul_le_mul h1 h2 (coeffNorm1_nonneg _) (by positivity)
    _ ≤ (2 * n * (N + 1) ^ (2 * n - 1)) * (N + 1) := by gcongr
    _ = 2 * n * (N + 1) ^ (2 * n) := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem abs_qcoef_mul_moment1_le {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |qcoef n i j * Gaussian.moment1 (2 * (i + j))| ≤
      9 / 4 * (bcoef n i * bcoef n j) * ((4 * n - 1)‼ : ℝ) := by
  rw [abs_mul, abs_qcoef, abs_of_nonneg (Gaussian.moment1_nonneg _),
    show 4 * n = 2 * (2 * n) by ring]
  have := mul_nonneg (bcoef_nonneg n i) (bcoef_nonneg n j)
  gcongr
  exact Gaussian.moment1_le (by omega)

/-- The ideal part `r (‖v‖² - 1)` of the sphere certificate, for `n ≥ 1`. -/
private theorem sphere_ideal {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (hn : 0 < boxIndex δ) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (4 * boxIndex δ) 0
      (9 / 4 * Real.exp (1 / δ) * (2 * boxIndex δ * ((4 * boxIndex δ - 1)‼ : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (2 * boxIndex δ)))
      ((-∑ i ∈ range (boxIndex δ + 1), ∑ j ∈ range (boxIndex δ + 1),
        C (qcoef (boxIndex δ) i j * Gaussian.moment1 (2 * (i + j))) *
          ∑ ℓ ∈ range (i + j), (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ ℓ) * (∑ i, X i ^ 2 - 1)) := by
  set n := boxIndex δ with hn'
  set s : MvPolynomial ι ℝ := ∑ i, X i ^ 2 with hs
  have hsd : s.totalDegree ≤ 2 := totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X_pow i 2).le
  refine (Derives.ideal (Set.mem_singleton _) _ ?_).mono_size ?_
  · rw [totalDegree_neg]
    have h1 : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        C (qcoef n i j * Gaussian.moment1 (2 * (i + j))) *
          ∑ ℓ ∈ range (i + j), s ^ ℓ).totalDegree ≤ 4 * n - 2 := by
      refine totalDegree_finsetSum_le fun i hi ↦ totalDegree_finsetSum_le fun j hj ↦
        (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun ℓ hℓ ↦
          (totalDegree_pow_le_of_le ℓ hsd).trans ?_)
      simp only [mem_range] at hi hj hℓ
      omega
    have h2 : (s - 1).totalDegree ≤ 2 :=
      (totalDegree_sub_le_of_le hsd totalDegree_one.le).trans (by simp)
    omega
  · rw [coeffNorm1_neg]
    calc coeffNorm1 (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            C (qcoef n i j * Gaussian.moment1 (2 * (i + j))) * ∑ ℓ ∈ range (i + j), s ^ ℓ) *
          coeffNorm1 (s - 1)
        ≤ (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            |qcoef n i j * Gaussian.moment1 (2 * (i + j))| *
              coeffNorm1 (∑ ℓ ∈ range (i + j), s ^ ℓ)) * coeffNorm1 (s - 1) := by
          gcongr ?_ * _
          refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦
            (coeffNorm1_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_))
          rw [coeffNorm1_C_mul]
      _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            |qcoef n i j * Gaussian.moment1 (2 * (i + j))| *
              (coeffNorm1 (∑ ℓ ∈ range (i + j), s ^ ℓ) * coeffNorm1 (s - 1)) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            9 / 4 * (bcoef n i * bcoef n j) * ((4 * n - 1)‼ : ℝ) *
              (2 * n * ((Fintype.card ι : ℝ) + 1) ^ (2 * n)) := by
          refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
          simp only [mem_range] at hi hj
          exact mul_le_mul (abs_qcoef_mul_moment1_le (by omega) (by omega))
            (coeffNorm1_geom_sum_mul_le hn (by omega))
            (mul_nonneg (coeffNorm1_nonneg _) (coeffNorm1_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num)
              (mul_nonneg (bcoef_nonneg _ _) (bcoef_nonneg _ _))) (by positivity))
      _ = 9 / 4 * (∑ j ∈ range (n + 1), bcoef n j) ^ 2 * (2 * n * ((4 * n - 1)‼ : ℝ) *
            ((Fintype.card ι : ℝ) + 1) ^ (2 * n)) := by
          rw [sq, sum_mul_sum, mul_sum, sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ 9 / 4 * Real.exp (1 / δ) * (2 * n * ((4 * n - 1)‼ : ℝ) *
            ((Fintype.card ι : ℝ) + 1) ^ (2 * n)) := by
          gcongr
          exact sq_sum_bcoef_boxIndex_le hδ

end AntiConcentration

namespace Derives

open AntiConcentration

/-- **The box majorant is at least `1` on `[-δ, δ]`**: `{δ² - x² ≥ 0} ⊢ q_δ ≥ 1`, in degree `4n`,
`n = ⌊1/(8δ²)⌋`, with at most one hypothesis in each term of the proof, and size `16 e^{1/δ}/δ²`,
for `0 < δ ≤ 1`. -/
theorem one_le_boxMajorant {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Derives (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1)) (4 * boxIndex δ) 1
      (16 * Real.exp (1 / δ) / δ ^ 2) (boxMajorant δ - 1) := by
  have hnd : 8 * boxIndex δ * δ ^ 2 ≤ 1 := by
    have h := boxIndex_le hδ
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  rw [boxMajorant, boxPoly_eq]
  exact (derives_nine_fourths_mul_sq_sub_one hδ hδ1 (bcoef_nonneg _) (bcoef_zero _)
    (sum_bcoef_mul_le (by positivity) hnd)).mono_size (interval_size_le hδ hδ1 (boxIndex_le hδ)
      (sum_nonneg fun j _ ↦ bcoef_nonneg _ j) (sum_bcoef_boxIndex_le hδ))

/-- **Gaussian anti-concentration**: `{‖v‖² = 1} ⊢ E_g q_δ(⟨g, v⟩) ≤ 7δ` for the box majorant
`q_δ`, in degree `4n`, `n = ⌊1/(8δ²)⌋`, and size
`7δ + (9/4) e^{1/δ} 2n (4n - 1)!! (|ι| + 1)^{2n}`, for every `δ > 0`.

Known; SoS proofs in [RY20, Lemma 8.4] and [KKK19, Lemma 5.3], in degrees `O(δ⁻⁴)` and `O(δ⁻²
log²(1/δ))`; here degree `1/(2δ²)`, with the constant `7`. [BK21, §1] and [IK22, Fact 3.20] state
degree `O(δ⁻²)`, referring to [BK21, Theorem 6.2], which states degree `O(δ⁻² log⁵(1/δ))`. -/
theorem gaussian_anti_concentration {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (4 * boxIndex δ) 0
      (7 * δ + 9 / 4 * Real.exp (1 / δ) * (2 * boxIndex δ * ((4 * boxIndex δ - 1)‼ : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (2 * boxIndex δ)))
      (C (7 * δ) - Gaussian.expect (aeval (fun _ : Fin 1 ↦
        (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) (boxMajorant δ))) := by
  rw [expect_aeval_boxMajorant]
  set n := boxIndex δ with hn
  set s : MvPolynomial ι ℝ := ∑ i, X i ^ 2 with hs
  set c : ℕ → ℕ → ℝ := fun i j ↦ qcoef n i j * Gaussian.moment1 (2 * (i + j)) with hc
  set E := ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), c i j with hE
  have hEeq : E = Gaussian.expect (boxMajorant δ) := (expect_boxMajorant_eq_sum δ).symm
  have hE7 : E ≤ 7 * δ := hEeq ▸ expect_boxMajorant_le hδ
  set r : MvPolynomial ι ℝ :=
    -∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), C (c i j) * ∑ ℓ ∈ range (i + j), s ^ ℓ with hr
  have hid : r * (s - 1) =
      C E - ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), C (c i j) * s ^ (i + j) := by
    rw [hr, neg_mul, sum_mul, hE, map_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul, map_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, geom_sum_mul]
    ring
  have h1 := Derives.of_isSumSq (System.eqs {s - 1} : System ι) (k := 4 * n) (q := 0)
    (isSumSq_C (sub_nonneg.2 hE7)) (by rw [totalDegree_C]; omega) le_rfl
  have h2 : Derives (System.eqs {s - 1} : System ι) (4 * n) 0
      (9 / 4 * Real.exp (1 / δ) * (2 * n * ((4 * n - 1)‼ : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (2 * n))) (r * (s - 1)) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hr0 : r = 0 := by simp [hr, h0]
      rw [hr0, zero_mul, h0]
      exact Derives.zero _ _ _ (by simp)
    · exact sphere_ideal hδ hpos
  refine ((h1.add h2).mono_size ?_).congr ?_
  · rw [coeffNorm1_C, abs_of_nonneg (sub_nonneg.2 hE7)]
    have := expect_boxMajorant_eq δ
    have := boxKernel_pos n
    have : 0 ≤ E := by
      rw [hEeq, expect_boxMajorant_eq]
      positivity
    linarith
  · rw [hid, map_sub]
    ring

end Derives

end SoS
