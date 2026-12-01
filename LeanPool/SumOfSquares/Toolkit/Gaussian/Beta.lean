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

public import LeanPool.SumOfSquares.Toolkit.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Beta moments

For an `ℝ`-algebra `R`, `SoS.Beta.integral` is the formal integral `𝒥(p) = ∫₀¹ p(t) dt` of a
polynomial `p ∈ R[X]`: the `R`-linear functional with `𝒥(tʳ) = 1/(r + 1)`.

* `SoS.Beta.integral_X_pow_mul_one_sub_X_pow`: the beta integral
  `𝒥(tᵘ (1 - t)ᵛ) = u! v! / (u + v + 1)!`.
* `SoS.Beta.integral_mul_sq_eq`: the beta-moment factorization, for `u = ∑_{h ≤ N} u_h tʰ`,
  `𝒥(tᵐ (1 - t)ᵇ u²) = ∑_{j ≤ N} η_{m,b,j}⁻¹ (∑_{j ≤ h ≤ N} μ_{m,b}(h, j) u_h)²` with the
  positive norms `η` (`SoS.Beta.eta`) and the moments `μ` (`SoS.Beta.mu`). Hence
  `𝒥(tᵐ (1 - t)ᵇ u²)` is a sum of squares in `R` (`SoS.Beta.isSumSq_integral`), and so is
  `𝒥(tᵐ (1 - t)ᵇ Q)` for every sum of squares `Q` (`SoS.Beta.isSumSq_integral_mul`).

The beta integral follows by induction on `v` from `(1 - t)ᵛ⁺¹ = (1 - t)ᵛ - t (1 - t)ᵛ`. For the
factorization, Rodrigues' formula `tᵐ (1 - t)ᵇ pⱼ = (1/j!) (t^(m+j) (1 - t)^(b+j))⁽ʲ⁾` gives the
Jacobi polynomials `pⱼ` of the weight `tᵐ (1 - t)ᵇ`, of degree `j` with
`[tʲ] pⱼ = (-1)ʲ C(m + b + 2j, j)`. Integrating by parts `j` times,
`𝒥(tᵐ (1 - t)ᵇ tʰ pⱼ) = (-1)ʲ μ_{m,b}(h, j)`, which vanishes for `h < j`. So the `pⱼ` are
orthogonal with `𝒥(tᵐ (1 - t)ᵇ pⱼ²) = η_{m,b,j}`, and expanding `u` in the `pⱼ` (by induction on
`N`) gives the factorization.
-/

@[expose] public section

namespace SoS

namespace Beta

open Polynomial Finset
open scoped Nat

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The functional `𝒥(p) = ∫₀¹ p(t) dt` on polynomials with coefficients in an `ℝ`-algebra,
defined on the monomials by `𝒥(tʳ) = 1/(r + 1)`. -/
noncomputable def integral (p : R[X]) : R := p.sum fun r c ↦ ((r : ℝ) + 1)⁻¹ • c

theorem integral_add (p q : R[X]) : integral (p + q) = integral p + integral q :=
  sum_add_index p q _ (fun _ ↦ smul_zero _) fun _ _ _ ↦ smul_add _ _ _

theorem integral_smul (a : R) (p : R[X]) : integral (a • p) = a * integral p := by
  rw [integral, integral, sum_smul_index _ _ _ fun _ ↦ smul_zero _, Polynomial.sum_def,
    Polynomial.sum_def, mul_sum]
  simp_rw [mul_smul_comm]

theorem integral_C_mul (a : R) (p : R[X]) : integral (C a * p) = a * integral p := by
  rw [C_mul', integral_smul]

theorem integral_sub (p q : R[X]) : integral (p - q) = integral p - integral q :=
  map_sub (AddMonoidHom.mk' integral integral_add) p q

theorem integral_sum {ι : Type*} (s : Finset ι) (p : ι → R[X]) :
    integral (∑ i ∈ s, p i) = ∑ i ∈ s, integral (p i) :=
  map_sum (AddMonoidHom.mk' integral integral_add) p s

@[simp]
theorem integral_zero : integral (0 : R[X]) = 0 := sum_zero_index _

theorem integral_monomial (n : ℕ) (a : R) : integral (monomial n a) = ((n : ℝ) + 1)⁻¹ • a :=
  sum_monomial_index _ _ (smul_zero _)

theorem integral_X_pow (n : ℕ) : integral (X ^ n : R[X]) = algebraMap ℝ R ((n : ℝ) + 1)⁻¹ := by
  rw [← monomial_one_right_eq_X_pow, integral_monomial, Algebra.algebraMap_eq_smul_one]

/-- The fundamental theorem of calculus: `𝒥(p') = p(1) - p(0)`. -/
theorem integral_derivative (p : R[X]) : integral (derivative p) = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, integral_add, hp, hq, eval_add, eval_add]; ring
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n =>
      have h : a * ((n : R) + 1) = ((n : ℝ) + 1) • a := by
        rw [Algebra.smul_def, mul_comm]; simp
      rw [derivative_monomial_succ, integral_monomial, h, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul]
      simp

/-- Integration by parts: `𝒥(f g') = f(1) g(1) - f(0) g(0) - 𝒥(f' g)`. -/
theorem integral_mul_derivative (f g : R[X]) :
    integral (f * derivative g) =
      f.eval 1 * g.eval 1 - f.eval 0 * g.eval 0 - integral (derivative f * g) := by
  have h := integral_derivative (f * g)
  rw [derivative_mul, integral_add, eval_mul, eval_mul] at h
  linear_combination h

/-- Integration by parts `j` times: if `W, W', …, W⁽ʲ⁻¹⁾` vanish at `0` and `1`, then
`𝒥(f W⁽ʲ⁾) = (-1)ʲ 𝒥(f⁽ʲ⁾ W)`. -/
theorem integral_mul_iterate_derivative (f W : R[X]) (j : ℕ)
    (hW : ∀ r < j, (derivative^[r] W).eval 0 = 0 ∧ (derivative^[r] W).eval 1 = 0) :
    integral (f * derivative^[j] W) = (-1) ^ j * integral (derivative^[j] f * W) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', integral_mul_derivative, (hW j j.lt_succ_self).1,
      (hW j j.lt_succ_self).2, ih _ fun r hr ↦ hW r (hr.trans j.lt_succ_self),
      ← Function.iterate_succ_apply derivative]
    ring

/-- The recursion `B(u, v + 1) = B(u, v) - B(u + 1, v)` of `B(u, v) = u! v! / (u + v + 1)!`. -/
private theorem beta_succ (u v : ℕ) :
    (u ! * v ! : ℝ) / (u + v + 1)! - ((u + 1)! * v ! : ℝ) / (u + 1 + v + 1)! =
      (u ! * (v + 1)! : ℝ) / (u + (v + 1) + 1)! := by
  rw [show u + 1 + v + 1 = u + v + 1 + 1 by ring, show u + (v + 1) + 1 = u + v + 1 + 1 by ring,
    Nat.factorial_succ (u + v + 1), Nat.factorial_succ u, Nat.factorial_succ v]
  push_cast
  field_simp
  ring

/-- `𝒥(tᵘ (1 - t)ᵛ) = u! v! / (u + v + 1)!`. -/
theorem integral_X_pow_mul_one_sub_X_pow (u v : ℕ) :
    integral (X ^ u * (1 - X) ^ v : R[X]) =
      algebraMap ℝ R ((u ! * v ! : ℝ) / (u + v + 1)!) := by
  induction v generalizing u with
  | zero =>
    rw [pow_zero, mul_one, integral_X_pow, Nat.factorial_succ, Nat.factorial_zero]
    congr 1
    push_cast
    field_simp
  | succ v ih =>
    rw [show (X ^ u * (1 - X) ^ (v + 1) : R[X]) =
        X ^ u * (1 - X) ^ v - X ^ (u + 1) * (1 - X) ^ v by ring,
      integral_sub, ih, ih, ← map_sub, beta_succ]

/-- The norm `η_{m,b,j} = (m + j)! (b + j)! / (j! (m + b + j)! (m + b + 2j + 1))`. -/
noncomputable def eta (m b j : ℕ) : ℝ :=
  ((m + j)! * (b + j)! : ℝ) / (j ! * (m + b + j)! * (m + b + 2 * j + 1))

/-- The moment `μ_{m,b}(h, j) = C(h, j) (m + h)! (b + j)! / (m + b + h + j + 1)!`. -/
noncomputable def mu (m b h j : ℕ) : ℝ :=
  (h.choose j * (m + h)! * (b + j)! : ℝ) / (m + b + h + j + 1)!

/-- The norms are positive, `η_{m,b,j} > 0`. -/
theorem eta_pos (m b j : ℕ) : 0 < eta m b j := by
  unfold eta
  positivity

/-- `η_{m,b,j} = C(m + b + 2j, j) μ_{m,b}(j, j)`. -/
private theorem eta_eq (m b j : ℕ) : eta m b j = (m + b + 2 * j).choose j * mu m b j j := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := m + b + 2 * j) (k := j) (by omega)
  rw [show m + b + 2 * j - j = m + b + j by omega] at h
  have hc : ((m + b + 2 * j).choose j : ℝ) = (m + b + 2 * j)! / (j ! * (m + b + j)!) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast h
  rw [eta, mu, hc, Nat.choose_self, show m + b + j + j + 1 = m + b + 2 * j + 1 by ring,
    Nat.factorial_succ (m + b + 2 * j)]
  push_cast
  field_simp

omit [Algebra ℝ R] in
/-- `(tᵃ (1 - t)ᶜ)⁽ʳ⁾ = t^(a - r) (1 - t)^(c - r) g` for some polynomial `g`, for `r ≤ a, c`. -/
private theorem exists_iterate_derivative_eq {a c r : ℕ} (ha : r ≤ a) (hc : r ≤ c) :
    ∃ g : R[X], derivative^[r] (X ^ a * (1 - X) ^ c) = X ^ (a - r) * (1 - X) ^ (c - r) * g := by
  induction r with
  | zero => exact ⟨1, by simp⟩
  | succ r ih =>
    obtain ⟨g, hg⟩ := ih (by omega) (by omega)
    obtain ⟨a', ha'⟩ : ∃ a', a - r = a' + 1 := ⟨a - (r + 1), by omega⟩
    obtain ⟨c', hc'⟩ : ∃ c', c - r = c' + 1 := ⟨c - (r + 1), by omega⟩
    refine ⟨C ((a' : R) + 1) * (1 - X) * g - C ((c' : R) + 1) * X * g +
      X * (1 - X) * derivative g, ?_⟩
    rw [Function.iterate_succ_apply', hg, ha', hc', show a - (r + 1) = a' by omega,
      show c - (r + 1) = c' by omega]
    simp only [derivative_mul, derivative_pow_succ, derivative_sub, derivative_one, derivative_X]
    ring

omit [Algebra ℝ R] in
/-- The derivatives `(tᵃ (1 - t)ᶜ)⁽ʳ⁾` with `r < a, c` vanish at `0` and `1`. -/
private theorem iterate_derivative_eval_eq_zero {a c r : ℕ} (ha : r < a) (hc : r < c) :
    (derivative^[r] (X ^ a * (1 - X) ^ c : R[X])).eval 0 = 0 ∧
      (derivative^[r] (X ^ a * (1 - X) ^ c : R[X])).eval 1 = 0 := by
  obtain ⟨g, hg⟩ := exists_iterate_derivative_eq (R := R) ha.le hc.le
  rw [hg]
  simp [zero_pow (Nat.sub_ne_zero_of_lt ha), zero_pow (Nat.sub_ne_zero_of_lt hc)]

omit [Algebra ℝ R] in
/-- **Rodrigues' formula**: `(t^(m + j) (1 - t)^(b + j))⁽ʲ⁾ = tᵐ (1 - t)ᵇ g` with `deg g ≤ j`
and `[tʲ] g = (-1)ʲ (m + b + 2j)! / (m + b + j)!`. -/
private theorem exists_rodrigues (m b j : ℕ) :
    ∃ g : R[X], derivative^[j] (X ^ (m + j) * (1 - X) ^ (b + j)) = X ^ m * (1 - X) ^ b * g ∧
      g.natDegree ≤ j ∧ g.coeff j = (-1) ^ j * ((m + b + 2 * j).descFactorial j : R) := by
  obtain ⟨g, hg⟩ := exists_iterate_derivative_eq (R := R) (a := m + j) (c := b + j) (r := j)
    (by omega) (by omega)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hg
  have h1 : (1 - X : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have hpow (c : ℕ) : ((1 - X : R[X]) ^ c).coeff c = (-1) ^ c := by
    have h := coeff_pow_of_natDegree_le (m := c) h1
    rw [mul_one] at h
    rw [h, coeff_sub, coeff_one, coeff_X_one]
    simp
  have hW : (X ^ (m + j) * (1 - X) ^ (b + j) : R[X]).natDegree ≤ m + b + 2 * j :=
    (natDegree_mul_le_of_le (natDegree_X_pow_le _) (natDegree_pow_le_of_le _ h1)).trans (by omega)
  have hD := (natDegree_iterate_derivative (X ^ (m + j) * (1 - X) ^ (b + j) : R[X]) j).trans
    (Nat.sub_le_sub_right hW j)
  have key (d : ℕ) (hd : g.natDegree ≤ d) :
      (X ^ m * (1 - X) ^ b * g).coeff (m + b + d) = (-1) ^ b * g.coeff d := by
    rw [mul_assoc, show m + b + d = b + d + m by ring, coeff_X_pow_mul,
      coeff_mul_add_eq_of_natDegree_le ((natDegree_pow_le_of_le b h1).trans_eq (mul_one b)) hd,
      hpow]
  have hunit : IsUnit ((-1 : R) ^ b) := isUnit_neg_one.pow b
  have hdeg : g.natDegree ≤ j := by
    by_contra! hlt
    have h := key _ le_rfl
    rw [← hg, coeff_eq_zero_of_natDegree_lt (by omega), eq_comm, hunit.mul_right_eq_zero] at h
    rw [leadingCoeff_eq_zero.1 h, natDegree_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  refine ⟨g, hg, hdeg, hunit.mul_left_cancel ?_⟩
  have hWc :
      (X ^ (m + j) * (1 - X) ^ (b + j) : R[X]).coeff (m + b + 2 * j) = (-1) ^ (b + j) := by
    rw [show m + b + 2 * j = b + j + (m + j) by ring, coeff_X_pow_mul, hpow]
  rw [← key j hdeg, ← hg, coeff_iterate_derivative, show m + b + j + j = m + b + 2 * j by ring,
    hWc, nsmul_eq_mul, pow_add]
  ring

/-- `C(h, j) (h - j + m + j)! (b + j)! / (h - j + m + j + b + j + 1)! = μ_{m,b}(h, j)`, with
`h.descFactorial j / j!` for `C(h, j)`. -/
private theorem mu_eq (m b h j : ℕ) :
    (j ! : ℝ)⁻¹ * (h.descFactorial j *
      (((h - j + (m + j))! * (b + j)! : ℝ) / (h - j + (m + j) + (b + j) + 1)!)) = mu m b h j := by
  rcases lt_or_ge h j with hj | hj
  · simp [mu, Nat.descFactorial_eq_zero_iff_lt.2 hj, Nat.choose_eq_zero_of_lt hj]
  · rw [mu, Nat.descFactorial_eq_factorial_mul_choose, show h - j + (m + j) = m + h by omega,
      show m + h + (b + j) + 1 = m + b + h + j + 1 by ring]
    push_cast
    field_simp

/-- The `j`-th orthogonal (Jacobi) polynomial `p` for the weight `tᵐ (1 - t)ᵇ`: `deg p ≤ j`,
`[tʲ] p = (-1)ʲ C(m + b + 2j, j)`, and `𝒥(tᵐ (1 - t)ᵇ tʰ p) = (-1)ʲ μ_{m,b}(h, j)`. -/
private theorem exists_jacobi (m b j : ℕ) :
    ∃ p : R[X], p.natDegree ≤ j ∧
      p.coeff j = algebraMap ℝ R ((-1) ^ j * (m + b + 2 * j).choose j) ∧
      ∀ h, integral (X ^ m * (1 - X) ^ b * X ^ h * p) = algebraMap ℝ R ((-1) ^ j * mu m b h j) := by
  obtain ⟨g, hg, hdeg, hcoeff⟩ := exists_rodrigues (R := R) m b j
  have hsign : ((-1 : R) ^ j) = algebraMap ℝ R ((-1) ^ j) := by simp
  refine ⟨C (algebraMap ℝ R (j ! : ℝ)⁻¹) * g, (natDegree_C_mul_le _ _).trans hdeg, ?_,
    fun h ↦ ?_⟩
  · rw [coeff_C_mul, hcoeff, hsign, ← map_natCast (algebraMap ℝ R), ← map_mul, ← map_mul,
      Nat.descFactorial_eq_factorial_mul_choose]
    congr 1
    push_cast
    field_simp
  · have hW (r : ℕ) (hr : r < j) := iterate_derivative_eval_eq_zero (R := R) (a := m + j)
      (c := b + j) (show r < m + j by omega) (show r < b + j by omega)
    rw [show X ^ m * (1 - X) ^ b * X ^ h * (C (algebraMap ℝ R (j ! : ℝ)⁻¹) * g) =
        C (algebraMap ℝ R (j ! : ℝ)⁻¹) * (X ^ h * (X ^ m * (1 - X) ^ b * g)) by ring,
      integral_C_mul, ← hg, integral_mul_iterate_derivative _ _ _ hW,
      iterate_derivative_X_pow_eq_C_mul, mul_assoc, integral_C_mul, ← mul_assoc (X ^ (h - j)),
      ← pow_add, integral_X_pow_mul_one_sub_X_pow, hsign, ← map_natCast (algebraMap ℝ R),
      ← map_mul, ← map_mul, ← map_mul, ← mu_eq]
    congr 1
    ring

omit [Algebra ℝ R] in
/-- A polynomial whose coefficients vanish from `n` on is `∑_{h < n} u_h tʰ`. -/
private theorem eq_sum_C_mul_X_pow {u : R[X]} {n : ℕ} (hu : ∀ i, n ≤ i → u.coeff i = 0) :
    u = ∑ h ∈ range n, C (u.coeff h) * X ^ h := by
  ext i
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with hi
  · rfl
  · exact hu i (by simpa using hi)

variable {m b : ℕ} {P : ℕ → R[X]}

/-- `μ_{m,b}(h, j) = 0` for `h < j`. -/
private theorem sum_mul_mu_eq_zero (j : ℕ) (f : ℕ → R) :
    ∑ h ∈ range j, f h * algebraMap ℝ R ((-1) ^ j * mu m b h j) = 0 :=
  sum_eq_zero fun h hh ↦ by simp [mu, Nat.choose_eq_zero_of_lt (mem_range.1 hh)]

/-- For a family `P` with `𝒥(tᵐ (1 - t)ᵇ tʰ Pⱼ) = (-1)ʲ μ_{m,b}(h, j)` and `u = ∑_{h < n} u_h tʰ`,
`𝒥(tᵐ (1 - t)ᵇ u Pⱼ) = ∑_{h < n} u_h (-1)ʲ μ_{m,b}(h, j)`. -/
private theorem integral_mul_eq_sum
    (hP : ∀ j h, integral (X ^ m * (1 - X) ^ b * X ^ h * P j) =
      algebraMap ℝ R ((-1) ^ j * mu m b h j))
    (j : ℕ) {n : ℕ} {u : R[X]} (hu : ∀ i, n ≤ i → u.coeff i = 0) :
    integral (X ^ m * (1 - X) ^ b * u * P j) =
      ∑ h ∈ range n, u.coeff h * algebraMap ℝ R ((-1) ^ j * mu m b h j) := by
  conv_lhs => rw [eq_sum_C_mul_X_pow hu, mul_sum, sum_mul, integral_sum]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [show X ^ m * (1 - X) ^ b * (C (u.coeff h) * X ^ h) * P j =
      C (u.coeff h) * (X ^ m * (1 - X) ^ b * X ^ h * P j) by ring, integral_C_mul, hP]

/-- Orthogonality: `𝒥(tᵐ (1 - t)ᵇ u Pⱼ) = 0` when `deg u < j`. -/
private theorem integral_mul_eq_zero
    (hP : ∀ j h, integral (X ^ m * (1 - X) ^ b * X ^ h * P j) =
      algebraMap ℝ R ((-1) ^ j * mu m b h j))
    {j : ℕ} {u : R[X]} (hu : ∀ i, j ≤ i → u.coeff i = 0) :
    integral (X ^ m * (1 - X) ^ b * u * P j) = 0 := by
  rw [integral_mul_eq_sum hP j hu, sum_mul_mu_eq_zero]

/-- The factorization for a family `P` as in `exists_jacobi` and `u = ∑_{h < n} u_h tʰ`:
`𝒥(tᵐ (1 - t)ᵇ u²) = ∑_{j < n} η_{m,b,j}⁻¹ 𝒥(tᵐ (1 - t)ᵇ u Pⱼ)²`. -/
private theorem integral_mul_sq_eq_sum (hdeg : ∀ j, (P j).natDegree ≤ j)
    (hcoeff : ∀ j, (P j).coeff j = algebraMap ℝ R ((-1) ^ j * (m + b + 2 * j).choose j))
    (hP : ∀ j h, integral (X ^ m * (1 - X) ^ b * X ^ h * P j) =
      algebraMap ℝ R ((-1) ^ j * mu m b h j))
    (n : ℕ) {u : R[X]} (hu : ∀ i, n ≤ i → u.coeff i = 0) :
    integral (X ^ m * (1 - X) ^ b * u ^ 2) =
      ∑ j ∈ range n, (eta m b j)⁻¹ • integral (X ^ m * (1 - X) ^ b * u * P j) ^ 2 := by
  induction n generalizing u with
  | zero =>
    obtain rfl : u = 0 := by
      ext i
      simpa using hu i (Nat.zero_le i)
    simp
  | succ n ih =>
    have hPn (j i : ℕ) (hi : j < i) : (P j).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt ((hdeg j).trans_lt hi)
    have hlam : ((-1) ^ n * (m + b + 2 * n).choose n : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos (by omega)).ne')
    have hPP : integral (X ^ m * (1 - X) ^ b * P n * P n) = algebraMap ℝ R (eta m b n) := by
      rw [integral_mul_eq_sum hP n (n := n + 1) (hPn n), sum_range_succ, sum_mul_mu_eq_zero,
        zero_add, hcoeff, ← map_mul, eta_eq]
      congr 1
      rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    obtain ⟨c, hc⟩ : ∃ c : R, ∀ i, n ≤ i → (u - C c * P n).coeff i = 0 := by
      refine ⟨algebraMap ℝ R ((-1) ^ n * (m + b + 2 * n).choose n)⁻¹ * u.coeff n,
        fun i hi ↦ ?_⟩
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_sub, coeff_C_mul, hu i hi, hPn n i hi, mul_zero, sub_zero]
      · rw [coeff_sub, coeff_C_mul, hcoeff, mul_right_comm, ← map_mul, inv_mul_cancel₀ hlam,
          map_one, one_mul, sub_self]
    obtain ⟨v, hv, rfl⟩ : ∃ v : R[X], (∀ i, n ≤ i → v.coeff i = 0) ∧ u = v + C c * P n :=
      ⟨_, hc, (sub_add_cancel _ _).symm⟩
    have hvn := integral_mul_eq_zero hP hv
    have h2 (j : ℕ) : integral (X ^ m * (1 - X) ^ b * (v + C c * P n) * P j) =
        integral (X ^ m * (1 - X) ^ b * v * P j) +
          c * integral (X ^ m * (1 - X) ^ b * P n * P j) := by
      rw [show X ^ m * (1 - X) ^ b * (v + C c * P n) * P j = X ^ m * (1 - X) ^ b * v * P j +
          C c * (X ^ m * (1 - X) ^ b * P n * P j) by ring, integral_add, integral_C_mul]
    have h1 : X ^ m * (1 - X) ^ b * (v + C c * P n) ^ 2 = X ^ m * (1 - X) ^ b * v ^ 2 +
        C (2 * c) * (X ^ m * (1 - X) ^ b * v * P n) +
        C (c ^ 2) * (X ^ m * (1 - X) ^ b * P n * P n) := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [h1, integral_add, integral_add, integral_C_mul, integral_C_mul, hvn, hPP, ih hv,
      sum_range_succ, h2 n, hvn, hPP, zero_add, mul_zero, add_zero]
    congr 1
    · refine sum_congr rfl fun j hj ↦ ?_
      rw [h2, show X ^ m * (1 - X) ^ b * P n * P j = X ^ m * (1 - X) ^ b * P j * P n by ring,
        integral_mul_eq_zero hP fun i hi ↦ hPn j i (by simp at hj; omega), mul_zero, add_zero]
    · rw [Algebra.smul_def, mul_pow, ← map_pow, mul_left_comm, ← map_mul, sq (eta m b n),
        ← mul_assoc, inv_mul_cancel₀ (eta_pos m b n).ne', one_mul]

/-- **The beta-moment factorization**: for a polynomial `u = ∑_{h ≤ N} u_h tʰ`,
`𝒥(tᵐ (1 - t)ᵇ u²) = ∑_{j ≤ N} η_{m,b,j}⁻¹ (∑_{j ≤ h ≤ N} μ_{m,b}(h, j) u_h)²`. -/
theorem integral_mul_sq_eq (m b N : ℕ) {u : R[X]} (hu : u.natDegree ≤ N) :
    integral (X ^ m * (1 - X) ^ b * u ^ 2) =
      ∑ j ∈ range (N + 1), (eta m b j)⁻¹ • (∑ h ∈ Ico j (N + 1), mu m b h j • u.coeff h) ^ 2 := by
  choose P hdeg hcoeff hP using exists_jacobi (R := R) m b
  have hu' (i : ℕ) (hi : N + 1 ≤ i) : u.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [integral_mul_sq_eq_sum hdeg hcoeff hP (N + 1) hu']
  refine sum_congr rfl fun j hj ↦ ?_
  rw [integral_mul_eq_sum hP j hu', range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le j) (mem_range.1 hj).le, ← range_eq_Ico, sum_mul_mu_eq_zero,
    zero_add]
  congr 1
  have hs : ∑ h ∈ Ico j (N + 1), u.coeff h * algebraMap ℝ R ((-1) ^ j * mu m b h j) =
      ((-1 : ℝ) ^ j) • ∑ h ∈ Ico j (N + 1), mu m b h j • u.coeff h := by
    rw [smul_sum]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [smul_smul, Algebra.smul_def, mul_comm]
  rw [hs, smul_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, one_smul]

/-- `𝒥(tᵐ (1 - t)ᵇ u²)` is a sum of squares. -/
theorem isSumSq_integral (m b : ℕ) (u : R[X]) :
    IsSumSq (integral (X ^ m * (1 - X) ^ b * u ^ 2)) := by
  rw [integral_mul_sq_eq m b u.natDegree le_rfl]
  refine IsSumSq.sum fun j _ ↦ ?_
  rw [← Real.sq_sqrt (inv_nonneg.2 (eta_pos m b j).le), ← smul_pow]
  exact IsSumSq.sq _

/-- `𝒥(tᵐ (1 - t)ᵇ Q)` is a sum of squares for a sum of squares `Q`. -/
theorem isSumSq_integral_mul (m b : ℕ) {Q : R[X]} (hQ : IsSumSq Q) :
    IsSumSq (integral (X ^ m * (1 - X) ^ b * Q)) := by
  induction hQ with
  | zero => simp
  | sq_add u _ ih =>
    rw [mul_add, integral_add, ← sq]
    exact (isSumSq_integral m b u).add ih

end Beta

end SoS
