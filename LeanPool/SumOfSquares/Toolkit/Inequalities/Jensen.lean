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

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Beta

/-!
# Jensen's inequality for SoS-convex polynomials

A polynomial `f ∈ ℝ[y]`, `y = (y_a)_{a ∈ ι}`, is *SoS-convex* (`SoS.IsSoSConvex`) if its Hessian
form `H_f(y, z) = ∑ₐ ∑_b z_a z_b ∂_a ∂_b f(y)` (`SoS.hessianForm`) is a sum of squares in `(y, z)`,
that is, if `∇²f` is an SoS matrix.

* **The first-order condition**: for an SoS-convex `f`, `f(y) ≥ f(x) + ⟨∇f(x), y - x⟩` from no
  hypotheses, in degree `deg f` and size the `‖·‖₁` of the difference
  (`SoS.Derives.first_order_of_isSoSConvex`): the difference is a sum of squares jointly in
  `(x, y)` (`SoS.isSumSq_first_order_of_isSoSConvex`).
* **Jensen's inequality**: for an SoS-convex `f`, weights `wⱼ ≥ 0` with `∑ⱼ wⱼ = 1`, and points
  `yⱼ`, `f(∑ⱼ wⱼ yⱼ) ≤ ∑ⱼ wⱼ f(yⱼ)` from no hypotheses, in degree `deg f` and size the `‖·‖₁` of
  the difference (`SoS.Derives.jensen_of_isSoSConvex`, `SoS.isSumSq_jensen_of_isSoSConvex`).
* **The vector power mean**: `‖y‖^{2t} = (∑ₐ y_a²)^t` is SoS-convex
  (`SoS.isSoSConvex_sum_X_sq_pow`), and for weights `wⱼ ≥ 0`, `W = ∑ⱼ wⱼ`, `t ≥ 1`, and points
  `vⱼ ∈ ℝ^ι`, `‖∑ⱼ wⱼ vⱼ‖^{2t} ≤ W^{2t-1} ∑ⱼ wⱼ ‖vⱼ‖^{2t}` from no hypotheses, in degree `2t` and
  size `2 n^t W^{2t}`, `n = |ι|` (`SoS.Derives.pow_mean_sum_sq`,
  `SoS.isSumSq_pow_mean_sum_sq`).

The weighted power mean `(∑ᵢ wᵢ yᵢ)^{2t} ≤ W^{2t-1} ∑ᵢ wᵢ yᵢ^{2t}` (`SoS.Derives.pow_mean`) is the
case `f(y) = y^{2t}` of one variable, and the vector power mean the case `f(y) = ‖y‖^{2t}`.

The facts are stated over indeterminates, from the empty system, and used by substitution
(`SoS.Derives.subst`).

**Proof.** For the first-order condition, let `h = y - x` and `q(t) = f(x + t h)`, a polynomial in
`t` with coefficients polynomials in `(x, y)`. Taylor's formula
`q(1) - q(0) - q'(0) = 𝒥((1 - t) q''(t))`, for the formal integral `𝒥(p) = ∫₀¹ p(t) dt`
(`SoS.Beta.integral`), is algebraic: one integration by parts. By the chain rule,
`q''(t) = H_f(x + t h, h)`, a sum of squares in `(x, y, t)`, and `𝒥((1 - t) s(t)²)` is a sum of
squares in `(x, y)` for every `s`: in the coefficients `s_j` it is the quadratic form of the
positive semidefinite moment matrix `(1/((j + l + 1)(j + l + 2)))_{j,l}` of `(1 - t) dt` on
`[0, 1]`, factored by the Jacobi polynomials of that weight (`SoS.Beta.isSumSq_integral_mul`).
For Jensen's inequality at `x = ∑ⱼ wⱼ yⱼ`, `∑ⱼ wⱼ f(yⱼ) - f(x) = ∑ⱼ wⱼ g(x, yⱼ)` for the
first-order difference `g(x, y) = f(y) - f(x) - ⟨∇f(x), y - x⟩`, since the linear terms cancel:
`∑ⱼ wⱼ (yⱼ - x) = 0`. The Hessian form of `‖y‖^{2t}` is
`4t(t - 1) ‖y‖^{2t-4} ⟨y, z⟩² + 2t ‖y‖^{2t-2} ‖z‖²`, and the vector power mean is `W^{2t}` times
Jensen's inequality for the weights `wⱼ / W`, by homogeneity; for `W = 0` both sides vanish.

## References

* [A. A. Ahmadi and P. A. Parrilo, *A complete characterization of the gap between convexity and
  SOS-convexity*][AP13]
* [J. W. Helton and J. Nie, *Semidefinite representation of convex sets*][HN10]
* [J. B. Lasserre, *Convexity in semialgebraic geometry and polynomial optimization*][Las09]
* [S. B. Hopkins and J. Li, *Mixture models, robustness, and sum of squares proofs*][HL18]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι]

/-- The Hessian form `H_f(y, z) = ∑ₐ ∑_b z_a z_b ∂_a ∂_b f(y)` of `f`, with `y_a = X (inl a)` and
`z_a = X (inr a)`. -/
noncomputable def hessianForm (f : MvPolynomial ι ℝ) : MvPolynomial (ι ⊕ ι) ℝ :=
  ∑ a, ∑ b, X (Sum.inr a) * X (Sum.inr b) * rename Sum.inl (pderiv a (pderiv b f))

/-- `f` is *SoS-convex* if its Hessian form `∑ₐ ∑_b z_a z_b ∂_a ∂_b f(y)` is a sum of squares in
`(y, z)`. -/
def IsSoSConvex (f : MvPolynomial ι ℝ) : Prop := IsSumSq (hessianForm f)

/-! ### The first-order condition and Jensen's inequality -/

namespace Jensen

section Line

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **The chain rule** for a real polynomial evaluated at polynomials in one variable. -/
private theorem derivative_aeval (g : ι → Polynomial R) (p : MvPolynomial ι ℝ) :
    Polynomial.derivative (aeval g p) =
      ∑ a, aeval g (pderiv a p) * Polynomial.derivative (g a) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p b h =>
    have e : ∀ a, aeval g (pderiv a (p * X b)) * Polynomial.derivative (g a) =
        aeval g (pderiv a p) * Polynomial.derivative (g a) * g b +
          if b = a then aeval g p * Polynomial.derivative (g a) else 0 := fun a ↦ by
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp only [smul_eq_mul, map_add, map_mul, aeval_X, mul_one, mul_zero,
        zero_add, add_zero] <;> ring
    rw [map_mul, aeval_X, Polynomial.derivative_mul, h, sum_mul]
    simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

omit [Fintype ι] in
/-- Evaluating a polynomial in `t` with coefficients `aeval g p` at `t = z`. -/
private theorem eval_aeval (g : ι → Polynomial R) (p : MvPolynomial ι ℝ) (z : R) :
    (aeval g p).eval z = aeval (fun a ↦ (g a).eval z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p b h => simp [h]

/-- Taylor's formula `q(1) - q(0) - q'(0) = 𝒥((1 - t) q''(t))`. -/
private theorem taylor_one (q : Polynomial R) :
    q.eval 1 - q.eval 0 - (Polynomial.derivative q).eval 0 =
      Beta.integral ((1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative q)) := by
  have h : Polynomial.derivative (1 - Polynomial.X : Polynomial R) * Polynomial.derivative q =
      Polynomial.C (-1) * Polynomial.derivative q := by simp
  rw [Beta.integral_mul_derivative, h, Beta.integral_C_mul, Beta.integral_derivative]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_mul,
    sub_zero, one_mul]
  ring

end Line

/-- The segment `t ↦ x + t (y - x)` in coordinate `a`, as a polynomial in `t`, with `x = X ∘ inl`
and `y = X ∘ inr`. -/
private noncomputable def line (a : ι) : Polynomial (MvPolynomial (ι ⊕ ι) ℝ) :=
  Polynomial.C (X (Sum.inl a)) + Polynomial.X * Polynomial.C (X (Sum.inr a) - X (Sum.inl a))

omit [Fintype ι] in
private theorem derivative_line (a : ι) :
    Polynomial.derivative (line a) = Polynomial.C (X (Sum.inr a) - X (Sum.inl a)) := by
  simp [line]

/-- Along the segment, `q''(t) = H_f(x + t (y - x), y - x)` for `q(t) = f(x + t (y - x))`. -/
private theorem derivative_derivative_aeval_line (f : MvPolynomial ι ℝ) :
    Polynomial.derivative (Polynomial.derivative (aeval line f)) =
      aeval (Sum.elim line fun a ↦ Polynomial.C (X (Sum.inr a) - X (Sum.inl a)))
        (hessianForm f) := by
  simp only [derivative_aeval, derivative_line,
    Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, sum_mul,
    hessianForm, map_sum, map_mul, aeval_X, Sum.elim_inr, aeval_rename, Sum.elim_comp_inl]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

end Jensen

open Jensen in
/-- **The first-order condition for SoS-convex polynomials**: if `f` is SoS-convex, then
`f(y) - f(x) - ∑ₐ ∂ₐ f(x) (y_a - x_a)` is a sum of squares in `(x, y)`, with `x_a = X (inl a)` and
`y_a = X (inr a)`. -/
theorem isSumSq_first_order_of_isSoSConvex {f : MvPolynomial ι ℝ} (hf : IsSoSConvex f) :
    IsSumSq (rename Sum.inr f - rename Sum.inl f -
      ∑ a, rename Sum.inl (pderiv a f) * (X (Sum.inr a) - X (Sum.inl a))) := by
  have e := taylor_one (aeval line f)
  rw [derivative_derivative_aeval_line, Jensen.derivative_aeval] at e
  have h₁ : (fun a : ι ↦ (line a).eval 1) = fun a ↦ X (Sum.inr a) :=
    funext fun a ↦ by simp [line]
  have h₀ : (fun a : ι ↦ (line a).eval 0) = fun a ↦ X (Sum.inl a) :=
    funext fun a ↦ by simp [line]
  simp only [derivative_line, eval_aeval, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, h₁, h₀] at e
  simp only [rename_eq_aeval, Function.comp_def]
  rw [e, ← pow_one (1 - Polynomial.X), ← one_mul ((1 - Polynomial.X) ^ 1), ← pow_zero Polynomial.X]
  exact Beta.isSumSq_integral_mul 0 1 (hf.map _)

/-- **Jensen's inequality for SoS-convex polynomials**: if `f` is SoS-convex, then
`∑ⱼ wⱼ f(yⱼ) - f(∑ⱼ wⱼ yⱼ)` is a sum of squares, for weights `wⱼ ≥ 0` with `∑ⱼ wⱼ = 1` and the
points `yⱼ = (X (j, a))ₐ`. -/
theorem isSumSq_jensen_of_isSoSConvex {J : Type*} [Fintype J] {f : MvPolynomial ι ℝ}
    (hf : IsSoSConvex f) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    IsSumSq (∑ j, C (w j) * aeval (fun a ↦ X (j, a)) f -
      aeval (fun a ↦ ∑ j, C (w j) * X (j, a)) f) := by
  set x : ι → MvPolynomial (J × ι) ℝ := fun a ↦ ∑ j, C (w j) * X (j, a) with hx
  set P : ι → MvPolynomial (J × ι) ℝ := fun a ↦ aeval x (pderiv a f)
  have hC : ∑ j, C (w j) = (1 : MvPolynomial (J × ι) ℝ) := by rw [← map_sum, hw1, C_1]
  -- The linear terms cancel: `∑ⱼ wⱼ (yⱼ - x) = 0`.
  have hlin : ∑ j, C (w j) * ∑ a, P a * (X (j, a) - x a) = 0 := by
    have h₀ : ∀ a, ∑ j, C (w j) * (X (j, a) - x a) = 0 := fun a ↦ by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hC, one_mul, hx, sub_self]
    calc ∑ j, C (w j) * ∑ a, P a * (X (j, a) - x a)
        = ∑ a, P a * ∑ j, C (w j) * (X (j, a) - x a) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ ↦ sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp only [h₀, mul_zero, sum_const_zero]
  have key : ∑ j, C (w j) * aeval (fun a ↦ X (j, a)) f - aeval x f =
      ∑ j, C (w j) * aeval (Sum.elim x fun a ↦ X (j, a)) (rename Sum.inr f - rename Sum.inl f -
        ∑ a, rename Sum.inl (pderiv a f) * (X (Sum.inr a) - X (Sum.inl a))) := by
    simp only [map_sub, map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
      aeval_X, Sum.elim_inl, Sum.elim_inr]
    have e : ∀ j, C (w j) * (aeval (fun a ↦ X (j, a)) f - aeval x f -
        ∑ a, P a * (X (j, a) - x a)) = (C (w j) * aeval (fun a ↦ X (j, a)) f -
          C (w j) * aeval x f) - C (w j) * ∑ a, P a * (X (j, a) - x a) := fun j ↦ by ring
    rw [sum_congr rfl fun j _ ↦ e j, sum_sub_distrib, hlin, sub_zero, sum_sub_distrib, ← sum_mul,
      hC, one_mul]
  rw [key]
  exact IsSumSq.sum fun j _ ↦
    (isSumSq_C (hw j)).mul ((isSumSq_first_order_of_isSoSConvex hf).map _)

/-! ### The vector power mean -/

namespace Jensen

/-- `∂_b ∑_c x_c² = 2 x_b`. -/
private theorem pderiv_sum_X_sq (b : ι) :
    pderiv b (∑ c, X c ^ 2 : MvPolynomial ι ℝ) = C 2 * X b := by
  classical
  simp only [map_sum, pderiv_pow, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq', Nat.cast_ofNat, pow_one, map_ofNat]

/-- The second partial derivatives of `‖x‖^{2t}`:
`∂_a ∂_b ‖x‖^{2t} = 4 t (t - 1) ‖x‖^{2t-4} x_a x_b + [a = b] 2 t ‖x‖^{2t-2}`. -/
private theorem pderiv_pderiv_sum_X_sq_pow [DecidableEq ι] (t : ℕ) (a b : ι) :
    pderiv a (pderiv b ((∑ c, X c ^ 2 : MvPolynomial ι ℝ) ^ t)) =
      C (4 * (t : ℝ) * (t - 1 : ℕ)) * (∑ c, X c ^ 2 : MvPolynomial ι ℝ) ^ (t - 1 - 1) * X a * X b +
        if b = a then C (2 * (t : ℝ)) * (∑ c, X c ^ 2 : MvPolynomial ι ℝ) ^ (t - 1) else 0 := by
  simp only [Derivation.leibniz, pderiv_pow, pderiv_sum_X_sq, pderiv_C, pderiv_X,
    Pi.single_apply, Derivation.map_natCast, smul_eq_mul]
  split_ifs <;> simp only [map_mul, map_natCast, map_ofNat] <;> ring

/-- The Hessian form of `‖y‖^{2t}`:
`4 t (t - 1) ‖y‖^{2t-4} ⟨y, z⟩² + 2 t ‖y‖^{2t-2} ‖z‖²`. -/
private theorem hessianForm_sum_X_sq_pow (t : ℕ) :
    hessianForm ((∑ c, X c ^ 2 : MvPolynomial ι ℝ) ^ t) =
      C (4 * (t : ℝ) * (t - 1 : ℕ)) * (∑ c, X (Sum.inl c) ^ 2) ^ (t - 1 - 1) *
          (∑ a, X (Sum.inl a) * X (Sum.inr a)) ^ 2 +
        C (2 * (t : ℝ)) * (∑ c, X (Sum.inl c) ^ 2) ^ (t - 1) * ∑ a, X (Sum.inr a) ^ 2 := by
  classical
  set c₁ : MvPolynomial (ι ⊕ ι) ℝ :=
    C (4 * (t : ℝ) * (t - 1 : ℕ)) * (∑ c, X (Sum.inl c) ^ 2) ^ (t - 1 - 1)
  set c₂ : MvPolynomial (ι ⊕ ι) ℝ := C (2 * (t : ℝ)) * (∑ c, X (Sum.inl c) ^ 2) ^ (t - 1)
  have e : ∀ a b, X (Sum.inr a) * X (Sum.inr b) * rename Sum.inl
      (pderiv a (pderiv b ((∑ c, X c ^ 2 : MvPolynomial ι ℝ) ^ t))) =
      c₁ * ((X (Sum.inl a) * X (Sum.inr a)) * (X (Sum.inl b) * X (Sum.inr b))) +
        if b = a then c₂ * X (Sum.inr a) ^ 2 else 0 := fun a b ↦ by
    rw [pderiv_pderiv_sum_X_sq_pow]
    split_ifs with h
    · subst h
      simp only [c₁, c₂, map_add, map_mul, map_pow, map_sum, rename_C, rename_X]
      ring
    · simp only [c₁, map_add, map_mul, map_pow, map_sum, rename_C, rename_X, map_zero]
      ring
  rw [hessianForm]
  simp only [e, sum_add_distrib, Fintype.sum_ite_eq', ← mul_sum]
  rw [sq, sum_mul_sum]
  simp only [mul_sum]

end Jensen

open Jensen in
/-- `‖y‖^{2t} = (∑ₐ y_a²)^t` is SoS-convex: its Hessian form is
`4 t (t - 1) ‖y‖^{2t-4} ⟨y, z⟩² + 2 t ‖y‖^{2t-2} ‖z‖²`. -/
theorem isSoSConvex_sum_X_sq_pow (t : ℕ) :
    IsSoSConvex ((∑ a, X a ^ 2 : MvPolynomial ι ℝ) ^ t) := by
  rw [IsSoSConvex, hessianForm_sum_X_sq_pow]
  have hN := IsSumSq.sum_sq univ fun c : ι ↦ (X (Sum.inl c) : MvPolynomial (ι ⊕ ι) ℝ)
  exact (((isSumSq_C (by positivity)).mul (hN.pow _)).mul (IsSumSq.sq _)).add
    (((isSumSq_C (by positivity)).mul (hN.pow _)).mul (IsSumSq.sum_sq _ _))

/-- **The vector power mean** `‖∑ⱼ wⱼ vⱼ‖^{2t} ≤ W^{2t-1} ∑ⱼ wⱼ ‖vⱼ‖^{2t}` is a sum of squares, for
weights `wⱼ ≥ 0`, `W = ∑ⱼ wⱼ`, `t ≥ 1`, and the points `vⱼ = (X (j, a))ₐ`. -/
theorem isSumSq_pow_mean_sum_sq {J : Type*} [Fintype J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {t : ℕ}
    (ht : 1 ≤ t) :
    IsSumSq (C ((∑ j, w j) ^ (2 * t - 1)) * ∑ j, C (w j) * (∑ a, X (j, a) ^ 2) ^ t -
      (∑ a, (∑ j, C (w j) * X (j, a)) ^ 2) ^ t : MvPolynomial (J × ι) ℝ) := by
  obtain h0 | hpos := (sum_nonneg fun j _ ↦ hw j : (0 : ℝ) ≤ ∑ j, w j).eq_or_lt
  · have hw0 : ∀ j, w j = 0 := fun j ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).1 h0.symm j (mem_univ j)
    simp [hw0, zero_pow (by omega : t ≠ 0)]
  set W := ∑ j, w j with hW
  -- Jensen for the weights `wⱼ / W`, times `W^{2t}`.
  set u : J → ℝ := fun j ↦ w j / W
  have hu1 : ∑ j, u j = 1 := by rw [← sum_div, ← hW, div_self hpos.ne']
  have h := isSumSq_jensen_of_isSoSConvex (isSoSConvex_sum_X_sq_pow (ι := ι) t) (w := u)
    (fun j ↦ div_nonneg (hw j) hpos.le) hu1
  simp only [map_pow, map_sum, aeval_X] at h
  have hs : ∀ a, ∑ j, C (w j) * X (j, a) =
      C W * ∑ j, C (u j) * (X (j, a) : MvPolynomial (J × ι) ℝ) := fun a ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hpos.ne']
  have hc : ∀ j, W ^ (2 * t) * u j = W ^ (2 * t - 1) * w j := fun j ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      pow_succ]
    simp only [u]
    field_simp [hpos.ne']
  have e : C (W ^ (2 * t)) *
      (∑ j, C (u j) * (∑ a : ι, (X (j, a) : MvPolynomial (J × ι) ℝ) ^ 2) ^ t -
      (∑ a, (∑ j, C (u j) * X (j, a)) ^ 2) ^ t) =
      C (W ^ (2 * t - 1)) * ∑ j, C (w j) * (∑ a, X (j, a) ^ 2) ^ t -
        (∑ a, (∑ j, C (w j) * X (j, a)) ^ 2) ^ t := by
    simp only [hs, mul_pow, ← mul_sum, mul_sub]
    rw [← C_pow, ← C_pow, ← pow_mul, mul_sum, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, hc]
  rw [← e]
  exact (isSumSq_C (pow_nonneg hpos.le _)).mul h

/-! ### The toolkit facts -/

namespace Derives

/-- **The first-order condition for SoS-convex polynomials** `f(y) ≥ f(x) + ⟨∇f(x), y - x⟩`, for
an SoS-convex `f` and indeterminates `x_a = X (inl a)`, `y_a = X (inr a)`: from no hypotheses, in
degree `deg f` and size the `‖·‖₁` of the difference.

Known; for the first-order condition, SoS proof in [AP13, Theorem 3.1], and for constant `x` in
[HN10, Lemma 8]. -/
theorem first_order_of_isSoSConvex {f : MvPolynomial ι ℝ} (hf : IsSoSConvex f) :
    Derives (∅ : System (ι ⊕ ι)) f.totalDegree 0
      (coeffNorm1 (rename Sum.inr f - rename Sum.inl f -
        ∑ a, rename Sum.inl (pderiv a f) * (X (Sum.inr a) - X (Sum.inl a))))
      (rename Sum.inr f - rename Sum.inl f -
        ∑ a, rename Sum.inl (pderiv a f) * (X (Sum.inr a) - X (Sum.inl a))) := by
  have hL : ∀ a ∈ univ, (rename Sum.inl (pderiv a f) * (X (Sum.inr a) - X (Sum.inl a)) :
      MvPolynomial (ι ⊕ ι) ℝ).totalDegree ≤ f.totalDegree := fun a _ ↦ by
    by_cases h : pderiv a f = 0
    · simp [h]
    · have := totalDegree_pderiv_add_one_le h
      refine (totalDegree_mul_le_of_le (totalDegree_rename_le _ _) (totalDegree_sub_le_of_le
        (totalDegree_X _).le (totalDegree_X _).le)).trans ?_
      omega
  refine of_isSumSq ∅ (isSumSq_first_order_of_isSoSConvex hf) ?_ le_rfl
  exact (totalDegree_sub_le_of_le (totalDegree_sub_le_of_le (totalDegree_rename_le _ _)
    (totalDegree_rename_le _ _)) (totalDegree_finsetSum_le hL)).trans (by simp)

/-- **Jensen's inequality for SoS-convex polynomials** `f(∑ⱼ wⱼ yⱼ) ≤ ∑ⱼ wⱼ f(yⱼ)`, for an
SoS-convex `f`, weights `wⱼ ≥ 0` with `∑ⱼ wⱼ = 1`, and the points `yⱼ = (X (j, a))ₐ`: from no
hypotheses, in degree `deg f` and size the `‖·‖₁` of the difference.

Extends [AP13, Theorem 3.1] (two points, with weights `1/2` and, by its footnote 1, any two
weights): every finite convex combination.
[Las09, Theorem 2.6] proves Jensen's inequality for pseudo-expectations. -/
theorem jensen_of_isSoSConvex {J : Type*} [Fintype J] {f : MvPolynomial ι ℝ}
    (hf : IsSoSConvex f) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    Derives (∅ : System (J × ι)) f.totalDegree 0
      (coeffNorm1 (∑ j, C (w j) * aeval (fun a ↦ X (j, a)) f -
        aeval (fun a ↦ ∑ j, C (w j) * X (j, a)) f))
      (∑ j, C (w j) * aeval (fun a ↦ X (j, a)) f -
        aeval (fun a ↦ ∑ j, C (w j) * X (j, a)) f) := by
  refine of_isSumSq ∅ (isSumSq_jensen_of_isSoSConvex hf hw hw1) ?_ le_rfl
  have hy : ∀ j, (aeval (fun a ↦ (X (j, a) : MvPolynomial (J × ι) ℝ)) f).totalDegree ≤
      f.totalDegree := fun j ↦
    (totalDegree_aeval_le f fun a _ ↦ (totalDegree_X _).le).trans_eq (mul_one _)
  have hx : (aeval (fun a ↦ ∑ j, C (w j) * (X (j, a) : MvPolynomial (J × ι) ℝ)) f).totalDegree ≤
      f.totalDegree :=
    (totalDegree_aeval_le f fun a _ ↦ totalDegree_finsetSum_le fun j _ ↦
      (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le).trans_eq (mul_one _)
  exact (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun j _ ↦
    (totalDegree_C_mul_le _ _).trans (hy j)) hx).trans (by simp)

/-- **The vector power mean inequality** `‖∑ⱼ wⱼ vⱼ‖^{2t} ≤ W^{2t-1} ∑ⱼ wⱼ ‖vⱼ‖^{2t}`, for weights
`wⱼ ≥ 0`, `W = ∑ⱼ wⱼ`, `t ≥ 1`, and the points `vⱼ = (X (j, a))ₐ`: from no hypotheses, in degree
`2t` and size `2 n^t W^{2t}`, `n = |ι|`.

Extends, for the example, [HL18, Fact A.2] (two vectors, exponent `2`, equal weights) and [HL18,
Lemma 5.6] (two vectors, exponents a power of `2`): any number of vectors, weights `wⱼ ≥ 0`, every
exponent `2t`. -/
theorem pow_mean_sum_sq {J : Type*} [Fintype J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {t : ℕ}
    (ht : 1 ≤ t) :
    Derives (∅ : System (J × ι)) (2 * t) 0 (2 * (Fintype.card ι : ℝ) ^ t * (∑ j, w j) ^ (2 * t))
      (C ((∑ j, w j) ^ (2 * t - 1)) * ∑ j, C (w j) * (∑ a, X (j, a) ^ 2) ^ t -
        (∑ a, (∑ j, C (w j) * X (j, a)) ^ 2) ^ t) := by
  set W := ∑ j, w j
  have hW : 0 ≤ W := sum_nonneg fun j _ ↦ hw j
  have hN : ∀ j, (∑ a, X (j, a) ^ 2 : MvPolynomial (J × ι) ℝ).totalDegree ≤ 2 := fun j ↦
    totalDegree_finsetSum_le fun a _ ↦ (totalDegree_X_pow _ 2).le
  have hs : ∀ a, (∑ j, C (w j) * X (j, a) : MvPolynomial (J × ι) ℝ).totalDegree ≤ 1 := fun a ↦
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
  have hN₁ : ∀ j, coeffNorm1 (∑ a, X (j, a) ^ 2 : MvPolynomial (J × ι) ℝ) ≤ Fintype.card ι :=
    fun j ↦ by
      simpa using coeffNorm1_sum_le_card_mul univ
        (fun a ↦ (X (j, a) ^ 2 : MvPolynomial (J × ι) ℝ)) fun a _ ↦ (coeffNorm1_X_pow _ 2).le
  have hs₁ : ∀ a, coeffNorm1 (∑ j, C (w j) * X (j, a) : MvPolynomial (J × ι) ℝ) ≤ W := fun a ↦ by
    refine (coeffNorm1_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_))
    rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (hw j)]
  refine of_isSumSq ∅ (isSumSq_pow_mean_sum_sq hw ht) ?_ ?_
  · refine (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le fun j _ ↦ (totalDegree_C_mul_le _ _).trans
        (totalDegree_pow_le_of_le t (hN j)))) (totalDegree_pow_le_of_le t
          (totalDegree_finsetSum_le fun a _ ↦ totalDegree_pow_le_of_le 2 (hs a)))).trans ?_
    omega
  · have hP : coeffNorm1 (∑ j, C (w j) * (∑ a, X (j, a) ^ 2 : MvPolynomial (J × ι) ℝ) ^ t) ≤
        W * (Fintype.card ι : ℝ) ^ t := by
      refine (coeffNorm1_sum_le _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ ↦ ?_
      rw [coeffNorm1_C_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le (hN₁ j) t) (hw j)
    have h₁ : coeffNorm1 (C (W ^ (2 * t - 1)) *
        ∑ j, C (w j) * (∑ a, X (j, a) ^ 2 : MvPolynomial (J × ι) ℝ) ^ t) ≤
        (Fintype.card ι : ℝ) ^ t * W ^ (2 * t) := by
      rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hW _)]
      calc _ ≤ W ^ (2 * t - 1) * (W * (Fintype.card ι : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left hP (pow_nonneg hW _)
        _ = (Fintype.card ι : ℝ) ^ t * W ^ (2 * t) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), mul_comm]
    have hS : coeffNorm1 (∑ a, (∑ j, C (w j) * X (j, a)) ^ 2 : MvPolynomial (J × ι) ℝ) ≤
        Fintype.card ι * W ^ 2 := by
      simpa using coeffNorm1_sum_le_card_mul univ _ fun a _ ↦ coeffNorm1_pow_le_of_le (hs₁ a) 2
    have h₂ : coeffNorm1 ((∑ a, (∑ j, C (w j) * X (j, a)) ^ 2 : MvPolynomial (J × ι) ℝ) ^ t) ≤
        (Fintype.card ι : ℝ) ^ t * W ^ (2 * t) := by
      refine (coeffNorm1_pow_le_of_le hS t).trans_eq ?_
      rw [mul_pow, ← pow_mul]
    exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (by ring)

end Derives

end SoS
