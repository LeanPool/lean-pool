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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev's exterior bound and polynomial envelopes

* `Polynomial.Chebyshev.eval_T_real_le_two_mul_pow`: `T_n(y) ≤ (2y)^n` for `y ≥ 1`.
* **Chebyshev's exterior bound** (`Polynomial.Chebyshev.abs_eval_le_mul_eval_T_real`): if
  `deg R ≤ m` and `|R| ≤ M` on `[-L, L]`, then `|R(t)| ≤ M T_m(|t|/L)` for `|t| ≥ L`, so
  `|R(t)| ≤ M (2|t|/L)^m` (`Polynomial.Chebyshev.abs_eval_le_mul_two_mul_div_pow`).
* **Envelopes**: for a real polynomial `R` of degree at most `m` and `b ≥ 0`,
  - if `|R(t)| ≤ c e^{b t²}` for all `t`, then `R(t)² ≤ 2c² ∑_{j ≤ m} (144 b)^j t^{2j}/j!`
    (`Polynomial.sq_eval_le_of_abs_eval_le_exp_sq`);
  - if `|R(t)| ≤ c e^{b |t|}` for all `t`, then `R(t)² ≤ 2c² ∑_{j ≤ m} (12 b t)^{2j}/(2j)!`
    (`Polynomial.sq_eval_le_of_abs_eval_le_exp_abs`).

## Proof sketch

The exterior bound rescales `R` to `[-1, 1]` and applies Mathlib's extremal property of `T_m`
(`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`, Lagrange interpolation at
the extrema `cos(kπ/m)`) to `±R`; `T_{n+1}(y) ≤ 2y T_n(y)` by the recurrence and `T_n(y) ≥ 1`.

For the envelopes let `x = b t²` (resp. `x = b |t|`), so `R(t)² ≤ c² e^{2x}` and the sum is
`S = ∑_{j ≤ m} (144x)^j/j!` (resp. `∑_{j ≤ m} (12x)^{2j}/(2j)!`). A constant `R` has `R² ≤ c²`.
For `m ≥ 1`: if `x ≤ 1`, then `e^{2x} ≤ 2(1 + 144x)` (resp. `2(1 + 72x²)`) `≤ 2S`; if
`1 ≤ x ≤ m`, then the term `j = ⌈x⌉ ≤ 2x` alone is at least `72^j` (resp. `9^j`) `≥ e^{2j}`, by
`j! ≤ j^j`; if `x ≥ m`, then `|R| ≤ c e^m` on `[-L, L]` for `L = √(m/b)` (resp. `m/b`), and the
exterior bound gives `R(t)² ≤ c² e^{2m} (4x/m)^m` (resp. `c² e^{2m} (2x/m)^{2m}`), at most `c²`
times the last term of `S` since `m! ≤ m^m` and `4e² ≤ 144` (resp. `4e ≤ 12`).
-/

@[expose] public section

namespace Polynomial

open Finset Real
open scoped Nat

namespace Chebyshev

private theorem eval_T_real_succ_le {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    (T ℝ (n + 1 : ℕ)).eval y ≤ 2 * y * (T ℝ n).eval y := by
  rcases n with _ | n
  · simp only [zero_add, Nat.cast_one, T_one, eval_X, Nat.cast_zero, T_zero, eval_one, mul_one]
    linarith
  · have h := T_add_two ℝ n
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, h,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
    have := one_le_eval_T_real (n : ℤ) hy
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
    linarith

/-- `T_n(y) ≤ (2y)^n` for `y ≥ 1`. -/
theorem eval_T_real_le_two_mul_pow (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    (T ℝ n).eval y ≤ (2 * y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (T ℝ (n + 1 : ℕ)).eval y ≤ 2 * y * (T ℝ n).eval y := eval_T_real_succ_le hy n
      _ ≤ 2 * y * (2 * y) ^ n := by gcongr
      _ = (2 * y) ^ (n + 1) := by ring

/-- `|R(σy)| ≤ M T_m(y)` for `y ≥ 1`, when `deg R ≤ m` and `|R(σy)| ≤ M` for `y ∈ [-1, 1]`. -/
private theorem abs_eval_mul_le {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) {σ M : ℝ} (hM : 0 < M)
    (h : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |R.eval (σ * y)| ≤ M) {y : ℝ} (hy : 1 ≤ y) :
    |R.eval (σ * y)| ≤ M * (T ℝ m).eval y := by
  set P := Polynomial.C M⁻¹ * R.comp (Polynomial.C σ * X)
  have hP : ∀ x, P.eval x = M⁻¹ * R.eval (σ * x) := fun x ↦ by simp [P]
  have hdeg : P.degree ≤ m := by
    refine degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_))
    calc R.natDegree * (Polynomial.C σ * X).natDegree ≤ m * 1 :=
          Nat.mul_le_mul hR ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = m := mul_one m
  have hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 := fun x hx ↦ by
    rw [hP, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM, mul_one]
    exact h x hx
  have hneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval x| ≤ 1 := fun x hx ↦ by
    rw [eval_neg, abs_neg]
    exact hbnd x hx
  have h1 := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy hdeg hbnd
  have h2 := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy
    (by rwa [degree_neg]) hneg
  simp only [Function.iterate_zero_apply, eval_neg, hP] at h1 h2
  have hu : R.eval (σ * y) = M * (M⁻¹ * R.eval (σ * y)) := by field_simp
  rw [hu, abs_mul, abs_of_pos hM]
  gcongr
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Chebyshev's exterior bound**: if `deg R ≤ m` and `|R| ≤ M` on `[-L, L]`, then
`|R(t)| ≤ M T_m(|t|/L)` for `|t| ≥ L`. -/
theorem abs_eval_le_mul_eval_T_real {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) {L M : ℝ}
    (hL : 0 < L) (h : ∀ s ∈ Set.Icc (-L) L, |R.eval s| ≤ M) {t : ℝ} (ht : L ≤ |t|) :
    |R.eval t| ≤ M * (T ℝ m).eval (|t| / L) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (h 0 ⟨by linarith, hL.le⟩)
  have hy : 1 ≤ |t| / L := by rwa [le_div_iff₀ hL, one_mul]
  rcases hM0.eq_or_lt with hM | hM
  · have hR0 : R = 0 := by
      refine eq_zero_of_infinite_isRoot R
        ((Set.Icc_infinite (by linarith : -L < L)).mono fun s hs ↦ ?_)
      have := h s hs
      rw [← hM] at this
      exact abs_nonpos_iff.1 this
    simp [hR0, ← hM]
  · set σ := if 0 ≤ t then L else -L
    have hσ : σ * (|t| / L) = t := by
      by_cases ht0 : 0 ≤ t
      · simp only [σ, ht0, ↓reduceIte, abs_of_nonneg ht0]
        field_simp
      · simp only [σ, ht0, ↓reduceIte, abs_of_neg (not_le.1 ht0)]
        field_simp
    have hσL : |σ| = L := by
      by_cases ht0 : 0 ≤ t <;> simp [σ, ht0, abs_of_pos hL]
    have key := abs_eval_mul_le hR hM (σ := σ) (fun y hy ↦ h _ ?_) hy
    · rwa [hσ] at key
    · rw [Set.mem_Icc, ← abs_le, abs_mul, hσL]
      have := abs_le.2 ⟨hy.1, hy.2⟩
      nlinarith [abs_nonneg y]

/-- **Chebyshev's exterior bound**, in closed form: if `deg R ≤ m` and `|R| ≤ M` on `[-L, L]`,
then `|R(t)| ≤ M (2|t|/L)^m` for `|t| ≥ L`. -/
theorem abs_eval_le_mul_two_mul_div_pow {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) {L M : ℝ}
    (hL : 0 < L) (h : ∀ s ∈ Set.Icc (-L) L, |R.eval s| ≤ M) {t : ℝ} (ht : L ≤ |t|) :
    |R.eval t| ≤ M * (2 * |t| / L) ^ m := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (h 0 ⟨by linarith, hL.le⟩)
  have hy : 1 ≤ |t| / L := by rwa [le_div_iff₀ hL, one_mul]
  refine (abs_eval_le_mul_eval_T_real hR hL h ht).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (eval_T_real_le_two_mul_pow m hy) hM0

end Chebyshev

/-! ### Envelopes -/

private theorem exp_two_le_eight : exp 2 ≤ 8 := by
  have h := exp_one_lt_d9
  have h2 : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [h2]
  nlinarith [exp_pos 1]

private theorem exp_two_mul_le_two {x : ℝ} (hx : x ≤ 1 / 4) : exp (2 * x) ≤ 2 := by
  have h1 : exp (2 * x) ≤ exp (1 / 2) := exp_le_exp.2 (by linarith)
  have h2 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
  have h3 := exp_one_lt_d9
  nlinarith [exp_pos (1 / 2)]

private theorem exp_two_mul_nat_le (j : ℕ) : exp (2 * j) ≤ 8 ^ j := by
  rw [show 2 * (j : ℝ) = j * 2 by ring, exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le exp_two_le_eight j

/-- `e^{2x} ≤ (144x)^j/j!` for `x ≥ 1` and `j = ⌈x⌉`. -/
private theorem exp_two_mul_le_pow_div_factorial {x : ℝ} (hx : 1 ≤ x) :
    exp (2 * x) ≤ (144 * x) ^ ⌈x⌉₊ / (⌈x⌉₊)! := by
  set j := ⌈x⌉₊
  have hj1 : x ≤ j := Nat.le_ceil x
  have hj2 : (j : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith
  have hfact : (j ! : ℝ) ≤ (2 * x) ^ j :=
    calc (j ! : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
      _ ≤ (2 * x) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hj2 j
  rw [le_div_iff₀ (by positivity)]
  calc exp (2 * x) * j ! ≤ 8 ^ j * (2 * x) ^ j :=
        mul_le_mul ((exp_le_exp.2 (by linarith)).trans (exp_two_mul_nat_le j)) hfact
          (by positivity) (by positivity)
    _ ≤ 72 ^ j * (2 * x) ^ j := by gcongr; norm_num
    _ = (144 * x) ^ j := by rw [← mul_pow]; ring

/-- `e^{2x} ≤ (12x)^{2j}/(2j)!` for `x ≥ 1` and `j = ⌈x⌉`. -/
private theorem exp_two_mul_le_pow_div_factorial_two_mul {x : ℝ} (hx : 1 ≤ x) :
    exp (2 * x) ≤ (12 * x) ^ (2 * ⌈x⌉₊) / (2 * ⌈x⌉₊)! := by
  set j := ⌈x⌉₊
  have hj1 : x ≤ j := Nat.le_ceil x
  have hj2 : (j : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith
  have hfact : ((2 * j)! : ℝ) ≤ (4 * x) ^ (2 * j) :=
    calc ((2 * j)! : ℝ) ≤ ((2 * j : ℕ) : ℝ) ^ (2 * j) := by exact_mod_cast Nat.factorial_le_pow _
      _ ≤ (4 * x) ^ (2 * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
  rw [le_div_iff₀ (by positivity)]
  calc exp (2 * x) * (2 * j)! ≤ 8 ^ j * (4 * x) ^ (2 * j) :=
        mul_le_mul ((exp_le_exp.2 (by linarith)).trans (exp_two_mul_nat_le j)) hfact
          (by positivity) (by positivity)
    _ ≤ 9 ^ j * (4 * x) ^ (2 * j) := by gcongr; norm_num
    _ = (12 * x) ^ (2 * j) := by rw [pow_mul, pow_mul, ← mul_pow]; ring

/-- `e^{2m} (4x/m)^m ≤ (144x)^m/m!` for `m ≥ 1` and `x ≥ 0`. -/
private theorem exp_mul_pow_le_pow_div_factorial {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    exp (2 * m) * (4 * x / m) ^ m ≤ (144 * x) ^ m / m ! := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfact : (m ! : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  rw [le_div_iff₀ (by positivity)]
  calc exp (2 * m) * (4 * x / m) ^ m * m ! ≤ 8 ^ m * (4 * x / m) ^ m * (m : ℝ) ^ m := by
        gcongr
        exact exp_two_mul_nat_le m
    _ = 32 ^ m * x ^ m := by
        rw [div_pow, mul_pow, show (32 : ℝ) = 8 * 4 by norm_num, mul_pow]
        field_simp
    _ ≤ (144 * x) ^ m := by rw [mul_pow]; gcongr; norm_num

/-- `e^{2m} (2x/m)^{2m} ≤ (12x)^{2m}/(2m)!` for `m ≥ 1` and `x ≥ 0`. -/
private theorem exp_mul_pow_le_pow_div_factorial_two_mul {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : 0 ≤ x) : exp (2 * m) * (2 * x / m) ^ (2 * m) ≤ (12 * x) ^ (2 * m) / (2 * m)! := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfact : ((2 * m)! : ℝ) ≤ (2 * m : ℝ) ^ (2 * m) := by
    exact_mod_cast Nat.factorial_le_pow (2 * m)
  have he : exp (2 * m) ≤ 3 ^ (2 * m) := by
    rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
  rw [le_div_iff₀ (by positivity)]
  calc exp (2 * m) * (2 * x / m) ^ (2 * m) * (2 * m)! ≤
        3 ^ (2 * m) * (2 * x / m) ^ (2 * m) * (2 * m : ℝ) ^ (2 * m) := by gcongr
    _ = (12 * x) ^ (2 * m) := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
        ring

private theorem sq_le_mul_exp_two_mul {a c x : ℝ} (h : |a| ≤ c * exp x) :
    a ^ 2 ≤ c ^ 2 * exp (2 * x) :=
  calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    _ ≤ (c * exp x) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) h 2
    _ = c ^ 2 * exp (2 * x) := by rw [mul_pow, ← exp_natCast_mul]; norm_num

/-- `e^{2x} ≤ 2 (1 + a)` for `0 ≤ x ≤ 1` when `a ≥ 3` as soon as `x ≥ 1/4`. -/
private theorem exp_two_mul_le_two_mul_one_add {x a : ℝ} (hx : x ≤ 1) (ha0 : 0 ≤ a)
    (ha : 1 / 4 ≤ x → 3 ≤ a) : exp (2 * x) ≤ 2 * (1 + a) := by
  by_cases hx4 : x ≤ 1 / 4
  · linarith [exp_two_mul_le_two hx4]
  · linarith [(exp_le_exp.2 (by linarith : 2 * x ≤ 2)).trans exp_two_le_eight, ha (by linarith)]

/-- A constant polynomial with `|R(0)| ≤ c` has `R(t)² ≤ c²`. -/
private theorem sq_eval_le_of_natDegree_le_zero {R : ℝ[X]} (hR : R.natDegree ≤ 0) {c : ℝ}
    (h : |R.eval 0| ≤ c) (t : ℝ) : R.eval t ^ 2 ≤ c ^ 2 := by
  have hconst : R.eval t = R.eval 0 := by
    rw [eq_C_of_natDegree_le_zero hR]
    simp
  rw [hconst, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The exterior case of the Gaussian envelope: `R(t)² ≤ c² e^{2m} (4bt²/m)^m` for `bt² ≥ m`. -/
private theorem sq_eval_le_of_le_mul_sq {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) (hm : 0 < m)
    {b c : ℝ} (hb : 0 < b) (h : ∀ t, |R.eval t| ≤ c * exp (b * t ^ 2)) {t : ℝ}
    (ht : m ≤ b * t ^ 2) : R.eval t ^ 2 ≤ c ^ 2 * (exp (2 * m) * (4 * (b * t ^ 2) / m) ^ m) := by
  have hc : 0 ≤ c := by nlinarith [(abs_nonneg _).trans (h 0), exp_pos (b * 0 ^ 2)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set L := √(m / b)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hL2 : L ^ 2 = m / b := Real.sq_sqrt (by positivity)
  have hbound : ∀ s ∈ Set.Icc (-L) L, |R.eval s| ≤ c * exp m := fun s hs ↦ by
    have hs2 : s ^ 2 ≤ m / b := hL2 ▸ sq_le_sq' hs.1 hs.2
    rw [le_div_iff₀ hb] at hs2
    exact (h s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hc)
  have htL : L ≤ |t| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hb]; linarith)
  have hext := Chebyshev.abs_eval_le_mul_two_mul_div_pow hR hL hbound htL
  have e1 : (2 * |t| / L) ^ 2 = 4 * (b * t ^ 2) / m := by
    rw [div_pow, mul_pow, sq_abs, hL2]
    field_simp
    ring
  have e2 : exp (m : ℝ) ^ 2 = exp (2 * m) := by rw [← exp_natCast_mul]; norm_num
  have e3 : ((2 * |t| / L) ^ m) ^ 2 = ((2 * |t| / L) ^ 2) ^ m := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m 2]
  calc R.eval t ^ 2 = |R.eval t| ^ 2 := (sq_abs _).symm
    _ ≤ (c * exp m * (2 * |t| / L) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hext 2
    _ = c ^ 2 * (exp m ^ 2 * ((2 * |t| / L) ^ 2) ^ m) := by rw [mul_pow, mul_pow, e3]; ring
    _ = c ^ 2 * (exp (2 * m) * (4 * (b * t ^ 2) / m) ^ m) := by rw [e1, e2]

/-- The exterior case of the exponential envelope: `R(t)² ≤ c² e^{2m} (2b|t|/m)^{2m}` for
`b|t| ≥ m`. -/
private theorem sq_eval_le_of_le_mul_abs {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) (hm : 0 < m)
    {b c : ℝ} (hb : 0 < b) (h : ∀ t, |R.eval t| ≤ c * exp (b * |t|)) {t : ℝ}
    (ht : m ≤ b * |t|) : R.eval t ^ 2 ≤ c ^ 2 * (exp (2 * m) * (2 * (b * |t|) / m) ^ (2 * m)) := by
  have hc : 0 ≤ c := by nlinarith [(abs_nonneg _).trans (h 0), exp_pos (b * |0|)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set L := (m : ℝ) / b
  have hL : 0 < L := by positivity
  have hbound : ∀ s ∈ Set.Icc (-L) L, |R.eval s| ≤ c * exp m := fun s hs ↦ by
    have hs1 : |s| ≤ m / b := abs_le.2 hs
    rw [le_div_iff₀ hb] at hs1
    exact (h s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hc)
  have htL : L ≤ |t| := by rw [div_le_iff₀ hb]; linarith
  have hext := Chebyshev.abs_eval_le_mul_two_mul_div_pow hR hL hbound htL
  have e1 : 2 * |t| / L = 2 * (b * |t|) / m := by
    simp only [L]
    field_simp
  have e2 : exp (m : ℝ) ^ 2 = exp (2 * m) := by rw [← exp_natCast_mul]; norm_num
  have e3 : ((2 * |t| / L) ^ m) ^ 2 = (2 * |t| / L) ^ (2 * m) := by
    rw [← pow_mul, Nat.mul_comm m 2]
  calc R.eval t ^ 2 = |R.eval t| ^ 2 := (sq_abs _).symm
    _ ≤ (c * exp m * (2 * |t| / L) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hext 2
    _ = c ^ 2 * (exp m ^ 2 * (2 * |t| / L) ^ (2 * m)) := by rw [mul_pow, mul_pow, e3]; ring
    _ = c ^ 2 * (exp (2 * m) * (2 * (b * |t|) / m) ^ (2 * m)) := by rw [e1, e2]

/-- **The Gaussian envelope**: if `deg R ≤ m`, `b ≥ 0`, and `|R(t)| ≤ c e^{b t²}` for all `t`, then
`R(t)² ≤ 2c² ∑_{j ≤ m} (144 b)^j t^{2j}/j!`. -/
theorem sq_eval_le_of_abs_eval_le_exp_sq {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) {b c : ℝ}
    (hb : 0 ≤ b) (h : ∀ t, |R.eval t| ≤ c * exp (b * t ^ 2)) (t : ℝ) :
    R.eval t ^ 2 ≤ 2 * c ^ 2 * ∑ j ∈ range (m + 1), (144 * b) ^ j * t ^ (2 * j) / j ! := by
  set x := b * t ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hS : ∑ j ∈ range (m + 1), (144 * b) ^ j * t ^ (2 * j) / j ! =
      ∑ j ∈ range (m + 1), (144 * x) ^ j / j ! :=
    sum_congr rfl fun j _ ↦ by rw [hx, pow_mul, ← mul_pow, mul_assoc]
  rw [hS]
  set S := ∑ j ∈ range (m + 1), (144 * x) ^ j / (j !)
  have hterm : ∀ j ∈ range (m + 1), 0 ≤ (144 * x) ^ j / (j !) := fun j _ ↦ by positivity
  have hS0 : 0 ≤ S := sum_nonneg hterm
  have hc2 := sq_nonneg c
  have hRt : R.eval t ^ 2 ≤ c ^ 2 * exp (2 * x) := sq_le_mul_exp_two_mul (h t)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := h 0
    rw [zero_pow two_ne_zero, mul_zero, exp_zero, mul_one] at h0
    have := sq_eval_le_of_natDegree_le_zero hR h0 t
    simp only [S, zero_add, sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at hS0 ⊢
    nlinarith
  by_cases hx1 : x ≤ 1
  · have h2 : 1 + 144 * x ≤ S := by
      calc 1 + 144 * x = ∑ j ∈ range 2, (144 * x) ^ j / (j !) := by simp [sum_range_succ]
        _ ≤ S := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j hj _ ↦ hterm j hj
    have he := exp_two_mul_le_two_mul_one_add hx1 (by positivity : 0 ≤ 144 * x)
      fun h ↦ by linarith
    nlinarith [mul_le_mul_of_nonneg_left he hc2, mul_le_mul_of_nonneg_left h2 hc2]
  by_cases hxm : x ≤ m
  · have hj : ⌈x⌉₊ ∈ range (m + 1) := mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_le.2 hxm))
    have h1 := exp_two_mul_le_pow_div_factorial (by linarith : 1 ≤ x)
    have h2 := single_le_sum hterm hj
    nlinarith [mul_le_mul_of_nonneg_left h1 hc2, mul_le_mul_of_nonneg_left h2 hc2]
  have hbpos : 0 < b := by
    rcases hb.eq_or_lt with hb0 | hb0
    · simp [x, ← hb0] at hx1
    · exact hb0
  have h1 := sq_eval_le_of_le_mul_sq hR hm hbpos h (by linarith : (m : ℝ) ≤ b * t ^ 2)
  have h2 := exp_mul_pow_le_pow_div_factorial hm hx0
  have h3 := single_le_sum hterm (self_mem_range_succ m)
  nlinarith [mul_le_mul_of_nonneg_left h2 hc2, mul_le_mul_of_nonneg_left h3 hc2]

/-- **The exponential envelope**: if `deg R ≤ m`, `b ≥ 0`, and `|R(t)| ≤ c e^{b |t|}` for all `t`,
then `R(t)² ≤ 2c² ∑_{j ≤ m} (12 b t)^{2j}/(2j)!`. -/
theorem sq_eval_le_of_abs_eval_le_exp_abs {R : ℝ[X]} {m : ℕ} (hR : R.natDegree ≤ m) {b c : ℝ}
    (hb : 0 ≤ b) (h : ∀ t, |R.eval t| ≤ c * exp (b * |t|)) (t : ℝ) :
    R.eval t ^ 2 ≤ 2 * c ^ 2 * ∑ j ∈ range (m + 1), (12 * b * t) ^ (2 * j) / (2 * j)! := by
  set x := b * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  have hS : ∑ j ∈ range (m + 1), (12 * b * t) ^ (2 * j) / (2 * j)! =
      ∑ j ∈ range (m + 1), (12 * x) ^ (2 * j) / (2 * j)! := sum_congr rfl fun j _ ↦ by
    rw [hx, pow_mul, pow_mul]
    simp only [mul_pow, sq_abs]
    ring
  rw [hS]
  set S := ∑ j ∈ range (m + 1), (12 * x) ^ (2 * j) / (2 * j)!
  have hterm : ∀ j ∈ range (m + 1), 0 ≤ (12 * x) ^ (2 * j) / (2 * j)! := fun j _ ↦ by positivity
  have hS0 : 0 ≤ S := sum_nonneg hterm
  have hc2 := sq_nonneg c
  have hRt : R.eval t ^ 2 ≤ c ^ 2 * exp (2 * x) := sq_le_mul_exp_two_mul (h t)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := h 0
    rw [abs_zero, mul_zero, exp_zero, mul_one] at h0
    have := sq_eval_le_of_natDegree_le_zero hR h0 t
    simp only [S, zero_add, sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at hS0 ⊢
    nlinarith
  by_cases hx1 : x ≤ 1
  · have h2 : 1 + 72 * x ^ 2 ≤ S := by
      calc 1 + 72 * x ^ 2 = ∑ j ∈ range 2, (12 * x) ^ (2 * j) / (2 * j)! := by
            simp [sum_range_succ]
            ring
        _ ≤ S := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j hj _ ↦ hterm j hj
    have he := exp_two_mul_le_two_mul_one_add hx1 (by positivity : 0 ≤ 72 * x ^ 2)
      fun h ↦ by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he hc2, mul_le_mul_of_nonneg_left h2 hc2]
  by_cases hxm : x ≤ m
  · have hj : ⌈x⌉₊ ∈ range (m + 1) := mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_le.2 hxm))
    have h1 := exp_two_mul_le_pow_div_factorial_two_mul (by linarith : 1 ≤ x)
    have h2 := single_le_sum hterm hj
    nlinarith [mul_le_mul_of_nonneg_left h1 hc2, mul_le_mul_of_nonneg_left h2 hc2]
  have hbpos : 0 < b := by
    rcases hb.eq_or_lt with hb0 | hb0
    · simp [x, ← hb0] at hx1
    · exact hb0
  have h1 := sq_eval_le_of_le_mul_abs hR hm hbpos h (by linarith : (m : ℝ) ≤ b * |t|)
  have h2 := exp_mul_pow_le_pow_div_factorial_two_mul hm hx0
  have h3 := single_le_sum hterm (self_mem_range_succ m)
  nlinarith [mul_le_mul_of_nonneg_left h2 hc2, mul_le_mul_of_nonneg_left h3 hc2]

end Polynomial
