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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.AMGM

/-!
# Binary Young forms and the scalar replacement polynomial

* **The binary Young form** (`SoS.isSumSq_young`): for `N` even and positive and `k ≤ N`,
  `Y_{N,k}(x, y) = ((N - k)/N) x^N + (k/N) y^N - x^{N-k} y^k` is a sum of squares in `x` and `y`:
  the inequality of arithmetic and geometric means for `N - k` copies of `x^N` and `k` copies of
  `y^N`, on all of `ℝ²` since `N` is even.
* **The scalar replacement polynomial** (`SoS.isSumSq_replacement`): for `q = 2s`, `s ≥ 2`, `a > 0`
  and `ω > 0` with `a² (1 + ω)^{q-2} ≤ 1`, and `β = a (1 + 1/ω)`,
  `e^q + q a e^{q-1} b + C(q, 2) e^{q-2} b² + β^q b^q - (e + a b)^q` is a sum of squares in `e`
  and `b`: in the binomial expansion of `(e + a b)^q`, the terms of order at least two in `b` are
  together at most `C(q, 2) e^{q-2} b² + β^q b^q`.

**Proof** of the Young form. `N Y_{N,k}(x, y)` is the weighted inequality of arithmetic and
geometric means for powers (`SoS.Derives.amgm_pow_weighted`) for two variables, with exponents
`N - k` and `k`, which holds with no hypotheses for even `N`, at the points `x` and `y`.

**Proof** of the replacement polynomial. With `t = ω/a` and, for `2 ≤ k ≤ q`, the sums of squares

  `J_k = t^{k-2} b² Y_{q-2,k-2}(e, b/t)
    = ((q-k)/(q-2)) t^{k-2} e^{q-2} b² + ((k-2)/(q-2)) t^{k-q} b^q - e^{q-k} b^k`,

the binomial expansion of `(e + a b)^q` gives

  `e^q + q a e^{q-1} b + C(q, 2) e^{q-2} b² + β^q b^q - (e + a b)^q
    = (C(q, 2) - A) e^{q-2} b² + (β^q - B) b^q + ∑_{k=2}^q C(q, k) a^k J_k`,

with `A = ∑_{k=2}^q C(q, k) a^k ((q-k)/(q-2)) t^{k-2}` and
`B = ∑_{k=2}^q C(q, k) a^k ((k-2)/(q-2)) t^{k-q}`. Both leftover coefficients are nonnegative,
and `e^{q-2} b²` and `b^q` are squares. Since `a^k t^{k-2} = a² ω^{k-2}` and
`C(q, k) ≤ C(q, 2) C(q-2, k-2)` (from `C(q, k) C(k, 2) = C(q, 2) C(q-2, k-2)`),

  `A ≤ C(q, 2) a² ∑_k C(q-2, k-2) ω^{k-2} = C(q, 2) a² (1 + ω)^{q-2} ≤ C(q, 2)`.

Since `a^k t^{k-q} = (a/ω)^q ω^k`,

  `B ≤ (a/ω)^q ∑_{k=2}^q C(q, k) ω^k ≤ (a/ω)^q (1 + ω)^q = β^q`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Young

/-! ### Young forms -/

/-- The Young form multiplied by `N`: the weighted inequality of arithmetic and geometric means
for powers (`SoS.Derives.amgm_pow_weighted`) for two variables, with exponents `N - k` and `k`. -/
private theorem isSumSq_young_mul (x y : MvPolynomial σ ℝ) {N k : ℕ} (hN : Even N) (hk : k ≤ N) :
    IsSumSq (C (((N - k : ℕ) : ℝ)) * x ^ N + C (k : ℝ) * y ^ N -
      C (N : ℝ) * x ^ (N - k) * y ^ k) := by
  have h := ((Derives.amgm_pow_weighted (univ : Finset (Fin 2)) ![N - k, k]
    (by simp [Fin.sum_univ_two]; omega) hN).isSumSq_of_empty).map (aeval ![x, y])
  simpa [Fin.sum_univ_two, Fin.prod_univ_two, mul_assoc] using h

/-! ### The scalar replacement polynomial: coefficients -/

/-- `a^{j+2} (ω/a)^j = a² ω^j`. -/
private theorem pow_mul_div_pow {a : ℝ} (ha : a ≠ 0) (ω : ℝ) (j : ℕ) :
    a ^ (j + 2) * (ω / a) ^ j = a ^ 2 * ω ^ j := by
  rw [div_pow, pow_add]
  field_simp

/-- `C(2n+2, j+2) ≤ C(2n+2, 2) C(2n, j)`, from `C(q, k) C(k, 2) = C(q, 2) C(q-2, k-2)`. -/
private theorem choose_le_choose_two_mul {n j : ℕ} :
    (2 * n + 2).choose (j + 2) ≤ (2 * n + 2).choose 2 * (2 * n).choose j := by
  have h := Nat.choose_mul (n := 2 * n + 2) (k := j + 2) (s := 2) (by omega)
  rw [show 2 * n + 2 - 2 = 2 * n by omega, show j + 2 - 2 = j by omega] at h
  rw [← h]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

/-- One term of the coefficient of `e^{q-2} b²`, for `q = 2n + 2` and `t = ω/a`:
`C(q, j+2) a^{j+2} ((q-2-j)/(q-2)) t^j ≤ C(q, 2) a² C(q-2, j) ω^j`. -/
private theorem coeff_term_le {n j : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j) ≤
      ((2 * n + 2).choose 2 : ℝ) * a ^ 2 * (ω ^ j * 1 ^ (2 * n - j) * ((2 * n).choose j : ℝ)) := by
  have hu : ((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
  have hK : ((2 * n + 2).choose (j + 2) : ℝ) ≤
      ((2 * n + 2).choose 2 : ℝ) * ((2 * n).choose j : ℝ) := by
    exact_mod_cast choose_le_choose_two_mul
  have hp : 0 ≤ a ^ 2 * ω ^ j := by positivity
  calc ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
        (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j)
      = ((2 * n + 2).choose (j + 2) : ℝ) * (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) *
          (a ^ 2 * ω ^ j) := by
        rw [← pow_mul_div_pow ha.ne']
        ring
    _ ≤ ((2 * n + 2).choose 2 : ℝ) * ((2 * n).choose j : ℝ) * (a ^ 2 * ω ^ j) :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans hK) hp
    _ = _ := by ring

/-- The coefficient of `e^{q-2} b²` is at most `C(q, 2)`: it is at most
`C(q, 2) a² (1 + ω)^{q-2}`. -/
private theorem sum_coeff_le {n : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * n) ≤ 1) :
    ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j) ≤ ((2 * n + 2).choose 2 : ℝ) :=
  calc _ ≤ ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose 2 : ℝ) * a ^ 2 *
        (ω ^ j * 1 ^ (2 * n - j) * ((2 * n).choose j : ℝ)) :=
        sum_le_sum fun _ _ ↦ coeff_term_le ha hω
    _ = ((2 * n + 2).choose 2 : ℝ) * (a ^ 2 * (1 + ω) ^ (2 * n)) := by
        rw [← mul_sum, add_comm 1 ω, add_pow, mul_assoc]
    _ ≤ ((2 * n + 2).choose 2 : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) h

/-- `∑_{k ≥ 2} C(q, k) ω^k ≤ (1 + ω)^q`, for `q = 2n + 2` and `ω ≥ 0`. -/
private theorem sum_choose_mul_pow_le (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2) ≤
      (1 + ω) ^ (2 * n + 2) := by
  have hb := add_pow ω 1 (2 * n + 2)
  rw [show 2 * n + 2 + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ'] at hb
  rw [add_comm 1 ω, hb, add_assoc]
  have he : ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2) =
      ∑ j ∈ range (2 * n + 1), ω ^ (j + 1 + 1) * 1 ^ (2 * n + 2 - (j + 1 + 1)) *
        ((2 * n + 2).choose (j + 1 + 1) : ℝ) :=
    sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

/-- One term of the coefficient of `b^q`, for `q = 2n + 2` and `t = ω/a`:
`C(q, j+2) a^{j+2} (j/(q-2)) t^j t^{-(q-2)} ≤ (a/ω)^q C(q, j+2) ω^{j+2}`. -/
private theorem coeff_b_term_le {n j : ℕ} (hj : j ≤ 2 * n) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) :
    ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      ((j : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j * (ω / a)⁻¹ ^ (2 * n)) ≤
      (a / ω) ^ (2 * n + 2) * (((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2)) := by
  have hv : (j : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)
  have hp : 0 ≤ ((2 * n + 2).choose (j + 2) : ℝ) * (a ^ 2 * ω ^ j * (a / ω) ^ (2 * n)) := by
    positivity
  have e₁ : ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      ((j : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j * (ω / a)⁻¹ ^ (2 * n)) =
      (j : ℝ) / ((2 * n : ℕ) : ℝ) *
        (((2 * n + 2).choose (j + 2) : ℝ) * (a ^ 2 * ω ^ j * (a / ω) ^ (2 * n))) := by
    rw [inv_div, ← pow_mul_div_pow ha.ne' ω j]
    ring
  have h₂ : a ^ 2 / ω ^ 2 * ω ^ 2 = a ^ 2 := div_mul_cancel₀ _ (by positivity)
  have e₂ : (a / ω) ^ (2 * n + 2) * (((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2)) =
      ((2 * n + 2).choose (j + 2) : ℝ) * (a ^ 2 * ω ^ j * (a / ω) ^ (2 * n)) := by
    rw [pow_add (a / ω) (2 * n) 2, pow_add ω j 2, div_pow a ω 2]
    linear_combination ((a / ω) ^ (2 * n) * ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ j) * h₂
  rw [e₁, e₂]
  exact mul_le_of_le_one_left hp hv

/-- The coefficient of `b^q` is at most `β^q = (a (1 + 1/ω))^q`: it is at most
`(a/ω)^q (1 + ω)^q`. -/
private theorem sum_coeff_b_le (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      ((j : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j * (ω / a)⁻¹ ^ (2 * n)) ≤
      (a * (1 + ω⁻¹)) ^ (2 * n + 2) :=
  calc _ ≤ ∑ j ∈ range (2 * n + 1),
        (a / ω) ^ (2 * n + 2) * (((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2)) :=
        sum_le_sum fun j hj ↦ coeff_b_term_le (Nat.lt_succ_iff.1 (mem_range.1 hj)) ha hω
    _ = (a / ω) ^ (2 * n + 2) *
        ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2) :=
        (mul_sum _ _ _).symm
    _ ≤ (a / ω) ^ (2 * n + 2) * (1 + ω) ^ (2 * n + 2) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le n hω.le) (by positivity)
    _ = (a * (1 + ω⁻¹)) ^ (2 * n + 2) := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring

/-! ### The scalar replacement polynomial: identities -/

/-- One term: `c t^j b² Y(e, b/t)`, with `Y = u e^N + v (b/t)^N - e^{N-j} (b/t)^j`, is
`c u t^j e^N b² + c v t^{j-N} b^{N+2} - c e^{N-j} b^{j+2}`. -/
private theorem term_eq (e b : MvPolynomial σ ℝ) (c u v : ℝ) {t : ℝ} (ht : t ≠ 0) (N j : ℕ) :
    C c * (C (t ^ j) * b ^ 2 *
      (C u * e ^ N + C v * (C t⁻¹ * b) ^ N - e ^ (N - j) * (C t⁻¹ * b) ^ j)) =
      C (c * (u * t ^ j)) * e ^ N * b ^ 2 + C (c * (v * t ^ j * t⁻¹ ^ N)) * b ^ (N + 2) -
        C c * e ^ (N - j) * b ^ (j + 2) := by
  have h₁ : C (t ^ j) * C (t⁻¹ ^ j) = (1 : MvPolynomial σ ℝ) := by
    rw [← C_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, C_1]
  simp only [map_mul, mul_pow, map_pow] at h₁ ⊢
  linear_combination (-(C c * e ^ (N - j) * b ^ (j + 2))) * h₁

/-- The sum of the terms `c_j t^j b² Y_j(e, b/t)`. -/
private theorem sum_eq (e b : MvPolynomial σ ℝ) (c u v : ℕ → ℝ) {t : ℝ} (ht : t ≠ 0)
    (N M : ℕ) :
    ∑ j ∈ range M, C (c j) * (C (t ^ j) * b ^ 2 *
      (C (u j) * e ^ N + C (v j) * (C t⁻¹ * b) ^ N - e ^ (N - j) * (C t⁻¹ * b) ^ j)) =
      C (∑ j ∈ range M, c j * (u j * t ^ j)) * e ^ N * b ^ 2 +
        C (∑ j ∈ range M, c j * (v j * t ^ j * t⁻¹ ^ N)) * b ^ (N + 2) -
        ∑ j ∈ range M, C (c j) * e ^ (N - j) * b ^ (j + 2) := by
  rw [sum_congr rfl fun j _ ↦ term_eq e b (c j) (u j) (v j) ht N j]
  simp only [sum_sub_distrib, sum_add_distrib, map_sum, sum_mul]

/-- The binomial expansion of `(e + a b)^q`, `q = 2n + 2`, with the terms `k ≥ 2` in a sum. -/
private theorem add_pow_eq (e b : MvPolynomial σ ℝ) (a : ℝ) (n : ℕ) :
    (e + C a * b) ^ (2 * n + 2) =
      e ^ (2 * n + 2) + C (2 * ((n + 1 : ℕ) : ℝ) * a) * e ^ (2 * n + 1) * b +
        ∑ j ∈ range (2 * n + 1),
          C (((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2)) * e ^ (2 * n - j) * b ^ (j + 2) := by
  rw [add_comm e, add_pow, show 2 * n + 2 + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ',
    sum_range_succ']
  have hs : ∀ j ∈ range (2 * n + 1), (C a * b) ^ (j + 1 + 1) * e ^ (2 * n + 2 - (j + 1 + 1)) *
      ((2 * n + 2).choose (j + 1 + 1) : MvPolynomial σ ℝ) =
      C (((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2)) * e ^ (2 * n - j) * b ^ (j + 2) :=
    fun j _ ↦ by
      rw [show 2 * n + 2 - (j + 1 + 1) = 2 * n - j by omega]
      simp only [map_mul, map_pow, map_natCast]
      ring
  rw [sum_congr rfl hs, show 2 * n + 2 - (0 + 1) = 2 * n + 1 by omega]
  simp only [zero_add, pow_one, pow_zero, Nat.sub_zero, Nat.choose_one_right,
    Nat.choose_zero_right, map_mul, map_natCast, map_ofNat]
  push_cast
  ring

end Young

open Young in
/-- **The binary Young form** `Y_{N,k}(x, y) = ((N - k)/N) x^N + (k/N) y^N - x^{N-k} y^k` is a sum
of squares, for `N` even and positive and `k ≤ N`. -/
theorem isSumSq_young (x y : MvPolynomial σ ℝ) {N k : ℕ} (hN : Even N) (hN0 : 0 < N) (hk : k ≤ N) :
    IsSumSq (C (((N - k : ℕ) : ℝ) / N) * x ^ N + C ((k : ℝ) / N) * y ^ N -
      x ^ (N - k) * y ^ k) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  convert (isSumSq_C (inv_nonneg.2 (Nat.cast_nonneg N))).mul (isSumSq_young_mul x y hN hk) using 1
  have h1 : C ((N : ℝ)⁻¹) * C (N : ℝ) = (1 : MvPolynomial σ ℝ) := by
    rw [← C_mul, inv_mul_cancel₀ hN', C_1]
  rw [div_eq_mul_inv, div_eq_mul_inv, C_mul, C_mul]
  linear_combination (x ^ (N - k) * y ^ k) * h1

open Young in
/-- **The scalar replacement polynomial**: for `q = 2s`, `s ≥ 2`, `a > 0` and `ω > 0` with
`a² (1 + ω)^{q-2} ≤ 1`, and `β = a (1 + 1/ω)`,
`e^q + q a e^{q-1} b + C(q, 2) e^{q-2} b² + β^q b^q - (e + a b)^q` is a sum of squares. -/
theorem isSumSq_replacement (e b : MvPolynomial σ ℝ) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) :
    IsSumSq (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b +
      C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b ^ (2 * s) - (e + C a * b) ^ (2 * s)) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [show 2 * (n + 1) - 2 = 2 * n by omega] at h
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
    show 2 * n + 2 - 2 = 2 * n by omega]
  have ht : ω / a ≠ 0 := by positivity
  have hsum := sum_eq e b (fun j ↦ ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2))
    (fun j ↦ ((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) (fun j ↦ (j : ℝ) / ((2 * n : ℕ) : ℝ))
    ht (2 * n) (2 * n + 1)
  have hA := sum_coeff_le ha hω h
  have hB := sum_coeff_b_le n ha hω
  have hS := (((isSumSq_C (sub_nonneg.2 hA)).mul (IsSumSq.sq (e ^ n * b))).add
    ((isSumSq_C (sub_nonneg.2 hB)).mul (IsSumSq.sq (b ^ (n + 1))))).add
    (IsSumSq.sum (I := range (2 * n + 1)) fun j hj ↦
      (isSumSq_C (by positivity : (0 : ℝ) ≤ ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2))).mul
        (((isSumSq_C (by positivity : (0 : ℝ) ≤ (ω / a) ^ j)).mul (IsSumSq.sq b)).mul
          (isSumSq_young e (C (ω / a)⁻¹ * b) (even_two_mul n) (by omega)
            (Nat.lt_succ_iff.1 (mem_range.1 hj)))))
  convert hS using 1
  rw [map_sub, map_sub]
  linear_combination (-1 : MvPolynomial σ ℝ) * add_pow_eq e b a n - hsum

end SoS
