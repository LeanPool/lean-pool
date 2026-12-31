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

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Beta
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Reverse hypercontractivity on Gaussian space

Functions on Gaussian space `ℝ^ι`, `n = |ι|`, are written in the normalized Hermite basis,
`f = ∑_{α ∈ A} a_α H_α` and `h = ∑_{α ∈ A} b_α H_α` (`SoS.Gaussian.hermiteMv`), with indeterminate
coefficients `a_α = X (0, α)`, `b_α = X (1, α)`, so that `E[f] = a_0`. For `ρ² ≤ 1`, `E_ρ` is the
expectation over a `ρ`-correlated pair `(x, y)` of standard Gaussian vectors
(`SoS.Gaussian.corrExpect`): `y = ρ x + √(1 - ρ²) z` with `z` independent of `x`.

* **Borell's reverse hypercontractivity** (`SoS.Derives.gaussian_reverse_hypercontractive`): for
  `k, l ≥ 1`, `4 k l ρ² ≤ (2k - 1)(2l - 1)` (either sign of `ρ`), and multi-indices of degree at
  most `D`, `E_ρ[f(x)^{2k} h(y)^{2l}] ≥ E[f]^{2k} E[h]^{2l}`: from no hypotheses (`q = 0`), in
  degree `2k + 2l` and size `1 + |A|^{2k+2l} (2^D D!)^{k+l} ((2(k + l)D - 1)!!)^{2n}`. For
  `F = f^{2k}`, `G = h^{2l}` it is Borell's `E_ρ[F(x) G(y)] ≥ ‖F‖_p ‖G‖_q` for `F, G ≥ 0` at the
  exponents `p = 1/(2k)`, `q = 1/(2l)`, where the condition is `(1 - p)(1 - q) ≥ ρ²`, with
  `‖F‖_p = E[|f|]^{2k} ≥ E[f]^{2k}`. The condition is sharp: for `4 k l ρ² > (2k - 1)(2l - 1)`,
  `f = 1 + ε x_1`, `h = 1 - c ε y_1` with `c = 2kρ/(2l - 1)` and small `ε > 0` violate it.
* The sum of squares holds with coefficients in any `ℝ`-algebra
  (`SoS.Gaussian.isSumSq_reverse_hypercontractive`), and `E_ρ` satisfies correlated integration
  by parts, `E_ρ[x_i F] = E_ρ[∂_{x_i} F] + ρ E_ρ[∂_{y_i} F]` and
  `E_ρ[y_i F] = ρ E_ρ[∂_{x_i} F] + E_ρ[∂_{y_i} F]` (`SoS.Gaussian.corrExpect_X_inl_mul`,
  `SoS.Gaussian.corrExpect_X_inr_mul`).

**Proof.** Interpolate with `f_t = ∑_α a_α t^{|α|} H_α` and `h_t` likewise, over `R[t]`, so that
`f_1 = f` and `f_0 = E[f]`, and let `J(t) = E_ρ[f_t(x)^{2k} h_t(y)^{2l}]`. With
`u_i = ∑_α √(α_i) a_α t^{|α| - 1} H_{α - e_i}`, `∂_{x_i} f_t = t u_i` (by
`∂_i H_α = √(α_i) H_{α - e_i}`) and `∂_t f_t = ∑_i (x_i u_i - ∂_{x_i} u_i)` (by the creation
identity `x_i H_{α - e_i} - ∂_i H_{α - e_i} = √(α_i) H_α`,
`SoS.Gaussian.X_mul_sub_pderiv_hermiteMv_tsub`); likewise `v_i` for `h_t`. Writing `f, h` for
`f_t, h_t`, correlated integration by parts turns `J'` into
`t ∑_i E_ρ[2K f^{2k-2} h^{2l} u_i² + 8klρ f^{2k-1} h^{2l-1} u_i v_i + 2L f^{2k} h^{2l-2} v_i²]`
with `K = k(2k - 1)`, `L = l(2l - 1)`, and for `c = 2klρ/K` this is
`2t ∑_i E_ρ[K (f^{k-1} h^{l-1} (h u_i + c f v_i))² + (L - Kc²) (f^k h^{l-1} v_i)²]`, where
`L - Kc² ≥ 0` is the condition on `ρ`. Expectations of squares are sums of squares in the
coefficients (`SoS.Gaussian.isSumSq_expect_sq`, over `R[t]`), so `J' = t Q(t)` with `Q` a sum of
squares, and `J(1) - J(0) = 𝒥(t Q(t))` is a sum of squares by the beta-moment factorization
(`SoS.Beta.isSumSq_integral_mul`). For the size, each coefficient of `E_ρ[f^{2k} h^{2l}]` is a
correlated expectation of a product of `2k + 2l` Hermite polynomials, bounded through the Wick
moments, `‖H_α‖₁ ≤ √(α!)` (`SoS.Gaussian.coeffNorm1_hermiteMv_le`) and
`‖ρ x_i + √(1 - ρ²) z_i‖₁ ≤ √2`.

## References

* [M. Kauers, R. O'Donnell, L.-Y. Tan, and Y. Zhou, *Hypercontractive inequalities via SOS, and the
  Frankl–Rödl graph*][KOTZ16]
* [C. Borell, *Positivity improving operators and hypercontractivity*][Bor82]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

namespace Gaussian

variable {ι R : Type*} [CommRing R] [Algebra ℝ R]

/-! ### The correlated expectation -/

/-- The expectation `E_ρ[F(x, y)]` over a `ρ`-correlated pair `(x, y)` of standard Gaussian
vectors in `ℝ^ι`, of a polynomial `F` in `x_i = X (inl i)` and `y_i = X (inr i)` with
coefficients in an `ℝ`-algebra: with `y = ρ x + √(1 - ρ²) z` for a standard Gaussian vector `z`
independent of `x`, it is the Gaussian expectation (`SoS.Gaussian.expect`) of `F(x, y)` over the
independent coordinates `x_i = X (inl i)`, `z_i = X (inr i)`. -/
noncomputable def corrExpect (ρ : ℝ) (F : MvPolynomial (ι ⊕ ι) R) : R :=
  expect (aeval (Sum.elim (fun i ↦ (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R))
    fun i ↦ ρ • X (Sum.inl i) + √(1 - ρ ^ 2) • X (Sum.inr i)) F)

/-- The coordinates `x_i ↦ x_i`, `y_i ↦ ρ x_i + √(1 - ρ²) z_i` of a correlated pair. -/
private noncomputable def corrVar (ρ : ℝ) : ι ⊕ ι → MvPolynomial (ι ⊕ ι) R :=
  Sum.elim (fun i ↦ X (Sum.inl i)) fun i ↦ ρ • X (Sum.inl i) + √(1 - ρ ^ 2) • X (Sum.inr i)

/-- The substitution `F(x, y) ↦ F(x, ρ x + √(1 - ρ²) z)` of the correlated coordinates. -/
private noncomputable abbrev corrSubst (ρ : ℝ) :
    MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial (ι ⊕ ι) R :=
  aeval (corrVar ρ)

private theorem corrExpect_eq (ρ : ℝ) (F : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ F = expect (corrSubst ρ F) := rfl

variable {ρ : ℝ}

theorem corrExpect_add (F G : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (F + G) = corrExpect ρ F + corrExpect ρ G := by
  rw [corrExpect_eq, corrExpect_eq, corrExpect_eq, map_add, expect_add]

theorem corrExpect_sub (F G : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (F - G) = corrExpect ρ F - corrExpect ρ G := by
  rw [corrExpect_eq, corrExpect_eq, corrExpect_eq, map_sub, expect_sub]

theorem corrExpect_sum {κ : Type*} (t : Finset κ) (F : κ → MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (∑ j ∈ t, F j) = ∑ j ∈ t, corrExpect ρ (F j) := by
  rw [corrExpect_eq, map_sum, expect_sum]
  rfl

theorem corrExpect_C_mul (r : R) (F : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (C r * F) = r * corrExpect ρ F := by
  rw [corrExpect_eq, corrExpect_eq, map_mul, aeval_C, algebraMap_eq, expect_C_mul]

theorem corrExpect_smul (c : ℝ) (F : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (c • F) = c • corrExpect ρ F := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, corrExpect_C_mul, Algebra.smul_def]

theorem corrExpect_C (r : R) : corrExpect ρ (C r : MvPolynomial (ι ⊕ ι) R) = r := by
  rw [corrExpect_eq, aeval_C, algebraMap_eq, expect_C]

/-- Correlated expectations commute with `ℝ`-algebra maps of the coefficients. -/
theorem corrExpect_map_algHom {R' : Type*} [CommRing R'] [Algebra ℝ R'] (f : R →ₐ[ℝ] R')
    (F : MvPolynomial (ι ⊕ ι) R) : corrExpect ρ (F.map (f : R →+* R')) = f (corrExpect ρ F) := by
  have hv : ∀ j, (corrVar ρ j : MvPolynomial (ι ⊕ ι) R).map (f : R →+* R') = corrVar ρ j := by
    rintro (i | i)
    · simp [corrVar]
    · simp only [corrVar, Sum.elim_inr, map_add, Algebra.smul_def, map_mul, map_X,
        MvPolynomial.algebraMap_apply, map_C, RingHom.coe_coe, AlgHom.commutes]
  rw [corrExpect_eq, corrExpect_eq, ← expect_map_algHom]
  simp only [map_aeval_eq_aeval_map_map, hv]

theorem corrExpect_map (F : MvPolynomial (ι ⊕ ι) ℝ) :
    corrExpect ρ (F.map (algebraMap ℝ R)) = algebraMap ℝ R (corrExpect ρ F) :=
  corrExpect_map_algHom (Algebra.ofId ℝ R) F

private theorem pderiv_inl_corrVar (i : ι) (j : ι ⊕ ι) :
    pderiv (Sum.inl i) (corrVar ρ j : MvPolynomial (ι ⊕ ι) R) =
      corrSubst ρ (pderiv (Sum.inl i) (X j)) +
        ρ • corrSubst ρ (pderiv (Sum.inr i) (X j)) := by
  rcases j with j | j <;> by_cases hji : j = i
  · subst hji
    simp [corrVar]
  · simp [corrVar, pderiv_X_of_ne, hji]
  · subst hji
    simp [corrVar]
  · simp [corrVar, pderiv_X_of_ne, hji]

private theorem pderiv_inr_corrVar (i : ι) (j : ι ⊕ ι) :
    pderiv (Sum.inr i) (corrVar ρ j : MvPolynomial (ι ⊕ ι) R) =
      √(1 - ρ ^ 2) • corrSubst ρ (pderiv (Sum.inr i) (X j)) := by
  rcases j with j | j
  · simp [corrVar, pderiv_X_of_ne]
  by_cases hji : j = i
  · subst hji
    simp [corrVar]
  · simp [corrVar, pderiv_X_of_ne, hji]

/-- The chain rule for the correlated coordinates in `x`:
`∂_{x_i} F(x, ρ x + √(1 - ρ²) z) = (∂_{x_i} F + ρ ∂_{y_i} F)(x, ρ x + √(1 - ρ²) z)`. -/
private theorem pderiv_inl_corrSubst (i : ι) (F : MvPolynomial (ι ⊕ ι) R) :
    pderiv (Sum.inl i) (corrSubst ρ F) = corrSubst ρ (pderiv (Sum.inl i) F) +
      ρ • corrSubst ρ (pderiv (Sum.inr i) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]; abel
  | mul_X p j h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, h, pderiv_inl_corrVar,
      map_add]
    simp only [Algebra.smul_def]
    ring

/-- The chain rule for the correlated coordinates in `z`:
`∂_{z_i} F(x, ρ x + √(1 - ρ²) z) = √(1 - ρ²) (∂_{y_i} F)(x, ρ x + √(1 - ρ²) z)`. -/
private theorem pderiv_inr_corrSubst (i : ι) (F : MvPolynomial (ι ⊕ ι) R) :
    pderiv (Sum.inr i) (corrSubst ρ F) =
      √(1 - ρ ^ 2) • corrSubst ρ (pderiv (Sum.inr i) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | mul_X p j h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, h, pderiv_inr_corrVar,
      map_add]
    simp only [Algebra.smul_def]
    ring

/-- **Correlated integration by parts** in `x`: `E_ρ[x_i F] = E_ρ[∂_{x_i} F] + ρ E_ρ[∂_{y_i} F]`. -/
theorem corrExpect_X_inl_mul (i : ι) (F : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (X (Sum.inl i) * F) =
      corrExpect ρ (pderiv (Sum.inl i) F) + ρ • corrExpect ρ (pderiv (Sum.inr i) F) := by
  rw [corrExpect_eq, map_mul, aeval_X, show corrVar ρ (Sum.inl i) =
    (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) from rfl, expect_X_mul, pderiv_inl_corrSubst,
    expect_add, expect_smul]
  rfl

/-- **Correlated integration by parts** in `y`, for `ρ² ≤ 1`:
`E_ρ[y_i F] = ρ E_ρ[∂_{x_i} F] + E_ρ[∂_{y_i} F]`. -/
theorem corrExpect_X_inr_mul (hρ : ρ ^ 2 ≤ 1) (i : ι) (F : MvPolynomial (ι ⊕ ι) R) :
    corrExpect ρ (X (Sum.inr i) * F) =
      ρ • corrExpect ρ (pderiv (Sum.inl i) F) + corrExpect ρ (pderiv (Sum.inr i) F) := by
  have hδ : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt (by linarith)
  rw [corrExpect_eq, map_mul, aeval_X, show corrVar ρ (Sum.inr i) =
    ρ • (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) + √(1 - ρ ^ 2) • X (Sum.inr i) from rfl,
    add_mul, smul_mul_assoc, smul_mul_assoc, expect_add, expect_smul, expect_smul, expect_X_mul,
    expect_X_mul, pderiv_inl_corrSubst, pderiv_inr_corrSubst, expect_add, expect_smul, expect_smul,
    ← corrExpect_eq, ← corrExpect_eq, smul_add, smul_smul, smul_smul, hδ, add_assoc, ← add_smul]
  congr 1
  rw [show ρ * ρ + (1 - ρ ^ 2) = 1 by ring, one_smul]

/-- The correlated expectation of a square is a sum of squares in the coefficients. -/
theorem isSumSq_corrExpect_sq [Finite ι] (F : MvPolynomial (ι ⊕ ι) R) :
    IsSumSq (corrExpect ρ (F ^ 2)) := by
  rw [corrExpect_eq, map_pow]
  exact isSumSq_expect_sq _

/-! ### The coefficientwise derivative -/

section Deriv

variable {τ : Type*}

/-- The derivative `∂_t` of the coefficients of a polynomial over `R[t]`. -/
private noncomputable def dt (G : MvPolynomial τ (Polynomial R)) : MvPolynomial τ (Polynomial R) :=
  G.coeff.sum fun β s ↦ monomial β (Polynomial.derivative s)

omit [Algebra ℝ R] in
private theorem dt_monomial (β : τ →₀ ℕ) (s : Polynomial R) :
    dt (monomial β s) = monomial β (Polynomial.derivative s) :=
  sum_monomial_eq (by simp)

omit [Algebra ℝ R] in
private theorem dt_add (F G : MvPolynomial τ (Polynomial R)) : dt (F + G) = dt F + dt G := by
  rw [dt, dt, dt, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp

omit [Algebra ℝ R] in
private theorem dt_sum {κ : Type*} (t : Finset κ) (F : κ → MvPolynomial τ (Polynomial R)) :
    dt (∑ j ∈ t, F j) = ∑ j ∈ t, dt (F j) :=
  map_sum (AddMonoidHom.mk' dt dt_add) F t

omit [Algebra ℝ R] in
private theorem dt_mul (F G : MvPolynomial τ (Polynomial R)) :
    dt (F * G) = dt F * G + F * dt G := by
  induction F using MvPolynomial.induction_on' with
  | monomial β s =>
    induction G using MvPolynomial.induction_on' with
    | monomial γ u =>
      rw [monomial_mul_monomial, dt_monomial, dt_monomial, dt_monomial, monomial_mul_monomial,
        monomial_mul_monomial, Polynomial.derivative_mul, ← map_add]
    | add G G' hG hG' => rw [mul_add, dt_add, hG, hG', dt_add, mul_add, mul_add]; ring
  | add F F' hF hF' => rw [add_mul, dt_add, hF, hF', dt_add]; ring

omit [Algebra ℝ R] in
private theorem dt_pow (F : MvPolynomial τ (Polynomial R)) (n : ℕ) :
    dt (F ^ (n + 1)) = (n + 1 : MvPolynomial τ (Polynomial R)) * F ^ n * dt F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, dt_mul, ih]
    push_cast
    ring

omit [Algebra ℝ R] in
private theorem dt_C (s : Polynomial R) :
    dt (C s : MvPolynomial τ (Polynomial R)) = C (Polynomial.derivative s) := by
  rw [← monomial_zero', dt_monomial, monomial_zero']

private theorem derivative_algebraMap (c : ℝ) :
    Polynomial.derivative (algebraMap ℝ (Polynomial R) c) = 0 := by
  rw [Polynomial.algebraMap_apply, Polynomial.derivative_C]

private theorem dt_map (F : MvPolynomial τ ℝ) : dt (F.map (algebraMap ℝ (Polynomial R))) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial β r => rw [map_monomial, dt_monomial, derivative_algebraMap, monomial_zero]
  | add F G hF hG => rw [map_add, dt_add, hF, hG, add_zero]

private theorem dt_C_mul_map (s : Polynomial R) (F : MvPolynomial τ ℝ) :
    dt (C s * F.map (algebraMap ℝ (Polynomial R))) =
      C (Polynomial.derivative s) * F.map (algebraMap ℝ (Polynomial R)) := by
  rw [dt_mul, dt_C, dt_map, mul_zero, add_zero]

private theorem dt_smul (c : ℝ) (F : MvPolynomial τ (Polynomial R)) : dt (c • F) = c • dt F := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, dt_mul, dt_C, derivative_algebraMap,
    C_0, zero_mul, zero_add, ← MvPolynomial.algebraMap_apply, ← Algebra.smul_def]

omit [Algebra ℝ R] in
private theorem dt_X (j : τ) : dt (X j : MvPolynomial τ (Polynomial R)) = 0 := by
  rw [X, dt_monomial, Polynomial.derivative_one, monomial_zero]

omit [Algebra ℝ R] in
private theorem dt_rename {τ' : Type*} (e : τ → τ') (F : MvPolynomial τ (Polynomial R)) :
    dt (rename e F) = rename e (dt F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial β s => rw [rename_monomial, dt_monomial, dt_monomial, rename_monomial]
  | add F G hF hG => rw [map_add, dt_add, hF, hG, dt_add, map_add]

/-- `∂_t E[G] = E[∂_t G]`. -/
private theorem expect_dt (G : MvPolynomial τ (Polynomial R)) :
    expect (dt G) = Polynomial.derivative (expect G) := by
  induction G using MvPolynomial.induction_on' with
  | monomial β s => rw [dt_monomial, expect_monomial, expect_monomial, Polynomial.derivative_smul]
  | add F G hF hG => rw [dt_add, expect_add, expect_add, hF, hG, Polynomial.derivative_add]

private theorem dt_corrVar (j : ι ⊕ ι) :
    dt (corrVar ρ j : MvPolynomial (ι ⊕ ι) (Polynomial R)) = 0 := by
  rcases j with j | j
  · exact dt_X _
  · rw [corrVar, Sum.elim_inr, dt_add, dt_smul, dt_smul, dt_X, dt_X, smul_zero, smul_zero, add_zero]

private theorem dt_corrSubst (G : MvPolynomial (ι ⊕ ι) (Polynomial R)) :
    dt (corrSubst ρ G) = corrSubst ρ (dt G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, dt_C, aeval_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, dt_add, hp, hq, dt_add, map_add]
  | mul_X p j h =>
    rw [map_mul, dt_mul, h, aeval_X, dt_corrVar, dt_mul, dt_X, map_add, map_mul, map_mul,
      aeval_X, mul_zero, map_zero, mul_zero, add_zero]

/-- `∂_t E_ρ[G] = E_ρ[∂_t G]`. -/
private theorem derivative_corrExpect (G : MvPolynomial (ι ⊕ ι) (Polynomial R)) :
    Polynomial.derivative (corrExpect ρ G) = corrExpect ρ (dt G) := by
  rw [corrExpect_eq, corrExpect_eq, ← dt_corrSubst, expect_dt]

end Deriv

/-! ### The deformation -/

section Deformation

/-- The deformation `f_t = ∑_{α ∈ A} a_α t^{|α|} H_α` of `f = ∑_{α ∈ A} a_α H_α`, over `R[t]`. -/
private noncomputable def deform (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    MvPolynomial ι (Polynomial R) :=
  ∑ α ∈ A, C (Polynomial.C (a α) * Polynomial.X ^ α.degree) *
    (hermiteMv α).map (algebraMap ℝ (Polynomial R))

/-- `u_{c,t} = ∑_{α ∈ A} √(α_c) a_α t^{|α| - 1} H_{α - e_c}`, so that `∂_c f_t = t u_{c,t}`. -/
private noncomputable def deformDeriv (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) (c : ι) :
    MvPolynomial ι (Polynomial R) :=
  ∑ α ∈ A, C (Polynomial.C (√(α c : ℝ) • a α) * Polynomial.X ^ (α.degree - 1)) *
    (hermiteMv (α - Finsupp.single c 1)).map (algebraMap ℝ (Polynomial R))

/-- `∂_c f_t = t u_{c,t}`. -/
private theorem pderiv_deform (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) (c : ι) :
    pderiv c (deform A a) = C Polynomial.X * deformDeriv A a c := by
  rw [deform, deformDeriv, map_sum, mul_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  have h : (C √(α c : ℝ) * hermiteMv (α - Finsupp.single c 1)).map (algebraMap ℝ (Polynomial R)) =
      C (algebraMap ℝ (Polynomial R) √(α c : ℝ)) *
        (hermiteMv (α - Finsupp.single c 1)).map (algebraMap ℝ (Polynomial R)) := by
    rw [map_mul, map_C]
  rw [pderiv_C_mul, pderiv_map, pderiv_hermiteMv, h, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  by_cases hc : α c = 0
  · simp [hc]
  · obtain ⟨d, hd⟩ : ∃ d, α.degree = d + 1 :=
      ⟨α.degree - 1, (Nat.sub_add_cancel ((Nat.one_le_iff_ne_zero.2 hc).trans
        (Finsupp.le_degree c α))).symm⟩
    rw [hd, Nat.add_sub_cancel, pow_succ, Polynomial.algebraMap_apply, Algebra.smul_def,
      Polynomial.C_mul]
    ring

/-- One term of `x_c u_{c,t} - ∂_c u_{c,t}`:
`√(α_c) r tⁿ (x_c H_{α - e_c} - ∂_c H_{α - e_c}) = α_c r tⁿ H_α`. -/
private theorem X_mul_sub_pderiv_term (α : ι →₀ ℕ) (r : R) (n : ℕ) (c : ι) :
    X c * (C (Polynomial.C (√(α c : ℝ) • r) * Polynomial.X ^ n) *
        (hermiteMv (α - Finsupp.single c 1)).map (algebraMap ℝ (Polynomial R))) -
      pderiv c (C (Polynomial.C (√(α c : ℝ) • r) * Polynomial.X ^ n) *
        (hermiteMv (α - Finsupp.single c 1)).map (algebraMap ℝ (Polynomial R))) =
      C (Polynomial.C ((α c : ℝ) • r) * Polynomial.X ^ n) *
        (hermiteMv α).map (algebraMap ℝ (Polynomial R)) := by
  by_cases hc : α c = 0
  · simp [hc]
  · have h := congrArg (map (algebraMap ℝ (Polynomial R))) (X_mul_sub_pderiv_hermiteMv_tsub hc)
    rw [map_sub, map_mul, map_X, ← pderiv_map, map_mul, map_C] at h
    rw [pderiv_C_mul, mul_left_comm, ← mul_sub, h, ← mul_assoc, ← C_mul]
    congr 2
    rw [Polynomial.algebraMap_apply, mul_right_comm, ← Polynomial.C_mul, Algebra.smul_def,
      Algebra.smul_def, mul_right_comm, ← map_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- `∂_t f_t = ∑_c (x_c u_{c,t} - ∂_c u_{c,t})`. -/
private theorem dt_deform [Fintype ι] (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    dt (deform A a) = ∑ c, (X c * deformDeriv A a c - pderiv c (deformDeriv A a c)) := by
  simp only [deformDeriv, mul_sum, map_sum, ← sum_sub_distrib, X_mul_sub_pderiv_term]
  rw [sum_comm, deform, dt_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [dt_C_mul_map, ← sum_mul, ← map_sum, ← sum_mul, ← map_sum, ← sum_smul, ← Nat.cast_sum,
    ← Finsupp.degree_eq_sum, Polynomial.derivative_C_mul_X_pow, Algebra.smul_def,
    map_natCast, mul_comm (a α), mul_comm]

/-- Evaluation at `t = x`, as an `ℝ`-algebra map `R[t] → R`. -/
private noncomputable def evAt (x : R) : Polynomial R →ₐ[ℝ] R :=
  (Polynomial.aeval x).restrictScalars ℝ

private theorem evAt_apply (x : R) (p : Polynomial R) : evAt x p = p.eval x := by
  rw [evAt, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]

/-- `f_1 = f`. -/
private theorem map_deform_one (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    (deform A a).map (evAt (1 : R) : Polynomial R →+* R) =
      ∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R) := by
  rw [deform, map_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, map_C, MvPolynomial.map_map, AlgHom.comp_algebraMap, RingHom.coe_coe, evAt_apply]
  simp

/-- `f_0 = E[f]`. -/
private theorem map_deform_zero (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    (deform A a).map (evAt (0 : R) : Polynomial R →+* R) =
      C (expect (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R))) := by
  classical
  rw [expect_sum_C_mul_hermiteMv, deform, map_sum, apply_ite C, C_0,
    ← sum_ite_eq' A 0 fun α ↦ C (a α)]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, map_C, MvPolynomial.map_map, AlgHom.comp_algebraMap, RingHom.coe_coe, evAt_apply]
  by_cases h : α = 0
  · subst h
    simp [hermiteMv_zero]
  · have hd : α.degree ≠ 0 := fun h' ↦ h ((Finsupp.degree_eq_zero_iff α).1 h')
    simp [h, hd]

end Deformation

/-! ### The derivative of `E_ρ[f_t(x)^{2k} h_t(y)^{2l}]` -/

section Derivative

variable {F H U V : MvPolynomial (ι ⊕ ι) (Polynomial R)} {i : ι}

/-- The `x`-part of `∂_t E_ρ[F^{m+1} H^{n+1}]`, by correlated integration by parts in `x`, for
`∂_{x_i} F = t U`, `∂_{y_i} F = ∂_{x_i} H = ∂_{y_i} U = 0`, and `∂_{y_i} H = t V`. -/
private theorem corrExpect_x_step (hFx : pderiv (Sum.inl i) F = C Polynomial.X * U)
    (hFy : pderiv (Sum.inr i) F = 0) (hHx : pderiv (Sum.inl i) H = 0)
    (hHy : pderiv (Sum.inr i) H = C Polynomial.X * V) (hUy : pderiv (Sum.inr i) U = 0)
    (m n : ℕ) :
    corrExpect ρ (F ^ (m + 1) * H ^ (n + 1) * (X (Sum.inl i) * U - pderiv (Sum.inl i) U)) =
      corrExpect ρ (C Polynomial.X * ((m + 1 : ℝ) • (F ^ m * H ^ (n + 1) * U ^ 2) +
        (ρ * (n + 1)) • (F ^ (m + 1) * H ^ n * U * V))) := by
  have e : F ^ (m + 1) * H ^ (n + 1) * (X (Sum.inl i) * U - pderiv (Sum.inl i) U) =
      X (Sum.inl i) * (F ^ (m + 1) * H ^ (n + 1) * U) -
        F ^ (m + 1) * H ^ (n + 1) * pderiv (Sum.inl i) U := by ring
  rw [e, corrExpect_sub, corrExpect_X_inl_mul, ← corrExpect_smul, ← corrExpect_add,
    ← corrExpect_sub]
  congr 1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hFx, hFy, hHx, hHy, hUy, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel]
  simp only [Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
  push_cast
  ring

/-- The `y`-part of `∂_t E_ρ[F^{m+1} H^{n+1}]`, by correlated integration by parts in `y`. -/
private theorem corrExpect_y_step (hρ : ρ ^ 2 ≤ 1) (hFx : pderiv (Sum.inl i) F = C Polynomial.X * U)
    (hFy : pderiv (Sum.inr i) F = 0) (hHx : pderiv (Sum.inl i) H = 0)
    (hHy : pderiv (Sum.inr i) H = C Polynomial.X * V) (hVx : pderiv (Sum.inl i) V = 0)
    (m n : ℕ) :
    corrExpect ρ (F ^ (m + 1) * H ^ (n + 1) * (X (Sum.inr i) * V - pderiv (Sum.inr i) V)) =
      corrExpect ρ (C Polynomial.X * ((ρ * (m + 1)) • (F ^ m * H ^ (n + 1) * U * V) +
        (n + 1 : ℝ) • (F ^ (m + 1) * H ^ n * V ^ 2))) := by
  have e : F ^ (m + 1) * H ^ (n + 1) * (X (Sum.inr i) * V - pderiv (Sum.inr i) V) =
      X (Sum.inr i) * (F ^ (m + 1) * H ^ (n + 1) * V) -
        F ^ (m + 1) * H ^ (n + 1) * pderiv (Sum.inr i) V := by ring
  rw [e, corrExpect_sub, corrExpect_X_inr_mul hρ, ← corrExpect_smul, ← corrExpect_add,
    ← corrExpect_sub]
  congr 1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hFx, hFy, hHx, hHy, hVx, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel]
  simp only [Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
  push_cast
  ring

/-- The bracket of `derivative_corrExpect_pow` as a combination of two squares, for
`K = (k + 1)(2k + 1)`, `L = (l + 1)(2l + 1)`, and `K c = 2 (k + 1)(l + 1) ρ`:
`2K (F^k H^l (H U + c F V))² + 2(L - K c²) (F^{k+1} H^l V)²`. -/
private theorem bracket_eq (k l : ℕ) {c : ℝ}
    (hc : ((k : ℝ) + 1) * (2 * k + 1) * c = 2 * (k + 1) * (l + 1) * ρ)
    (F H U V : MvPolynomial (ι ⊕ ι) (Polynomial R)) :
    ((2 * k + 2) * (2 * k + 1) : ℝ) • (F ^ (2 * k) * H ^ (2 * l + 2) * U ^ 2) +
        (2 * (2 * k + 2) * (2 * l + 2) * ρ) • (F ^ (2 * k + 1) * H ^ (2 * l + 1) * U * V) +
        ((2 * l + 2) * (2 * l + 1) : ℝ) • (F ^ (2 * k + 2) * H ^ (2 * l) * V ^ 2) =
      (2 * ((k + 1) * (2 * k + 1)) : ℝ) • (F ^ k * H ^ l * (H * U + c • (F * V))) ^ 2 +
        (2 * ((l + 1) * (2 * l + 1) - (k + 1) * (2 * k + 1) * c ^ 2) : ℝ) •
          (F ^ (k + 1) * H ^ l * V) ^ 2 := by
  have h := congrArg (algebraMap ℝ (MvPolynomial (ι ⊕ ι) (Polynomial R))) hc
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one] at h
  simp only [Algebra.smul_def, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    map_one]
  linear_combination (-4 * F ^ (2 * k + 1) * H ^ (2 * l + 1) * U * V) * h

variable [Fintype ι] {U V : ι → MvPolynomial (ι ⊕ ι) (Polynomial R)}

/-- `∂_t E_ρ[F^{2k+2} H^{2l+2}] = t ∑_i E_ρ[(2k+2)(2k+1) F^{2k} H^{2l+2} U_i² +
2 (2k+2)(2l+2) ρ F^{2k+1} H^{2l+1} U_i V_i + (2l+2)(2l+1) F^{2k+2} H^{2l} V_i²]`, for
`∂_t F = ∑_i (x_i U_i - ∂_{x_i} U_i)`, `∂_t H = ∑_i (y_i V_i - ∂_{y_i} V_i)`, `∂_{x_i} F = t U_i`,
`∂_{y_i} H = t V_i`, and `∂_{y_i} F = ∂_{x_i} H = ∂_{y_i} U_i = ∂_{x_i} V_i = 0`. -/
private theorem derivative_corrExpect_pow (hρ : ρ ^ 2 ≤ 1)
    (hdF : dt F = ∑ i, (X (Sum.inl i) * U i - pderiv (Sum.inl i) (U i)))
    (hdH : dt H = ∑ i, (X (Sum.inr i) * V i - pderiv (Sum.inr i) (V i)))
    (hFx : ∀ i, pderiv (Sum.inl i) F = C Polynomial.X * U i)
    (hFy : ∀ i, pderiv (Sum.inr i) F = 0) (hHx : ∀ i, pderiv (Sum.inl i) H = 0)
    (hHy : ∀ i, pderiv (Sum.inr i) H = C Polynomial.X * V i)
    (hUy : ∀ i, pderiv (Sum.inr i) (U i) = 0) (hVx : ∀ i, pderiv (Sum.inl i) (V i) = 0)
    (k l : ℕ) :
    Polynomial.derivative (corrExpect ρ (F ^ (2 * k + 2) * H ^ (2 * l + 2))) =
      Polynomial.X * ∑ i, corrExpect ρ
        (((2 * k + 2) * (2 * k + 1) : ℝ) • (F ^ (2 * k) * H ^ (2 * l + 2) * U i ^ 2) +
          (2 * (2 * k + 2) * (2 * l + 2) * ρ) • (F ^ (2 * k + 1) * H ^ (2 * l + 1) * U i * V i) +
          ((2 * l + 2) * (2 * l + 1) : ℝ) • (F ^ (2 * k + 2) * H ^ (2 * l) * V i ^ 2)) := by
  have hsum : dt (F ^ (2 * k + 2) * H ^ (2 * l + 2)) = ∑ i,
      ((2 * k + 2 : ℝ) • (F ^ (2 * k + 1) * H ^ (2 * l + 1 + 1) *
          (X (Sum.inl i) * U i - pderiv (Sum.inl i) (U i))) +
        (2 * l + 2 : ℝ) • (F ^ (2 * k + 1 + 1) * H ^ (2 * l + 1) *
          (X (Sum.inr i) * V i - pderiv (Sum.inr i) (V i)))) := by
    rw [dt_mul, dt_pow, dt_pow, hdF, hdH]
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.smul_def, map_add, map_mul, map_natCast, map_ofNat]
    push_cast
    ring
  rw [derivative_corrExpect, hsum, corrExpect_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [corrExpect_add, corrExpect_smul, corrExpect_smul,
    corrExpect_x_step (hFx i) (hFy i) (hHx i) (hHy i) (hUy i) (2 * k) (2 * l + 1),
    corrExpect_y_step hρ (hFx i) (hFy i) (hHx i) (hHy i) (hVx i) (2 * k + 1) (2 * l),
    ← corrExpect_smul, ← corrExpect_smul, ← corrExpect_add, ← corrExpect_C_mul]
  congr 1
  simp only [Algebra.smul_def, map_add, map_mul, map_natCast, map_ofNat, map_one]
  push_cast
  ring

end Derivative

/-! ### The sum of squares -/

section SumOfSquares

/-- `ρ² ≤ 1` when `4 k l ρ² ≤ (2k - 1)(2l - 1)` with `k, l ≥ 1`. -/
private theorem sq_le_one_of_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ρ : ℝ}
    (hρ : 4 * k * l * ρ ^ 2 ≤ (2 * k - 1 : ℝ) * (2 * l - 1)) : ρ ^ 2 ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hl' : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
  by_contra h
  nlinarith [mul_le_mul hk' hl' zero_le_one (by linarith : (0 : ℝ) ≤ k)]

/-- **Borell's reverse hypercontractivity is a sum of squares**: for `k, l ≥ 1`,
`4 k l ρ² ≤ (2k - 1)(2l - 1)`, `f = ∑_{α ∈ A} a_α H_α`, and `h = ∑_{α ∈ A} b_α H_α` on `ℝ^ι` with
Hermite coefficients in an `ℝ`-algebra, `E_ρ[f(x)^{2k} h(y)^{2l}] - E[f]^{2k} E[h]^{2l}` is a sum
of squares. -/
theorem isSumSq_reverse_hypercontractive [Finite ι] {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ρ : ℝ}
    (hρ : 4 * k * l * ρ ^ 2 ≤ (2 * k - 1 : ℝ) * (2 * l - 1)) (A : Finset (ι →₀ ℕ))
    (a b : (ι →₀ ℕ) → R) :
    IsSumSq (corrExpect ρ
        (rename Sum.inl (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * k) *
          rename Sum.inr (∑ α ∈ A, C (b α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * l)) -
      expect (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * k) *
        expect (∑ α ∈ A, C (b α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * l)) := by
  have := Fintype.ofFinite ι
  have hρ1 := sq_le_one_of_le hk hl hρ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  push_cast at hρ
  -- The constants: `K = (k + 1)(2k + 1)`, `K c = 2 (k + 1)(l + 1) ρ`, and `L - K c² ≥ 0`.
  have hK : (0 : ℝ) < (k + 1) * (2 * k + 1) := by positivity
  set c : ℝ := 2 * (k + 1) * (l + 1) * ρ / ((k + 1) * (2 * k + 1))
  have hc : ((k : ℝ) + 1) * (2 * k + 1) * c = 2 * (k + 1) * (l + 1) * ρ := by
    simp only [c]
    field_simp
  have hΔ : 0 ≤ ((l : ℝ) + 1) * (2 * l + 1) - (k + 1) * (2 * k + 1) * c ^ 2 := by
    have e : ((k : ℝ) + 1) * (2 * k + 1) * (((l : ℝ) + 1) * (2 * l + 1) -
        (k + 1) * (2 * k + 1) * c ^ 2) =
        (k + 1) * (l + 1) * ((2 * k + 1) * (2 * l + 1) - 4 * (k + 1) * (l + 1) * ρ ^ 2) := by
      linear_combination (-(((k : ℝ) + 1) * (2 * k + 1) * c) - 2 * (k + 1) * (l + 1) * ρ) * hc
    have h0 : 0 ≤ ((k : ℝ) + 1) * (2 * k + 1) * (((l : ℝ) + 1) * (2 * l + 1) -
        (k + 1) * (2 * k + 1) * c ^ 2) := by
      rw [e]
      exact mul_nonneg (by positivity) (by linarith)
    exact (mul_nonneg_iff_of_pos_left hK).1 h0
  -- The deformations `F = f_t(x)`, `H = h_t(y)`, and their derivatives.
  set F := rename Sum.inl (deform A a)
  set H := rename Sum.inr (deform A b)
  have hD := derivative_corrExpect_pow (U := fun i ↦ rename Sum.inl (deformDeriv A a i))
    (V := fun i ↦ rename Sum.inr (deformDeriv A b i)) (F := F) (H := H) hρ1
    (by rw [dt_rename, dt_deform, map_sum]
        simp only [map_sub, map_mul, rename_X, pderiv_rename Sum.inl_injective])
    (by rw [dt_rename, dt_deform, map_sum]
        simp only [map_sub, map_mul, rename_X, pderiv_rename Sum.inr_injective])
    (fun i ↦ by rw [pderiv_rename Sum.inl_injective, pderiv_deform, map_mul, rename_C])
    (fun _ ↦ pderiv_rename_of_notMem_range (by simp) _)
    (fun _ ↦ pderiv_rename_of_notMem_range (by simp) _)
    (fun i ↦ by rw [pderiv_rename Sum.inr_injective, pderiv_deform, map_mul, rename_C])
    (fun _ ↦ pderiv_rename_of_notMem_range (by simp) _)
    (fun _ ↦ pderiv_rename_of_notMem_range (by simp) _) k l
  simp only [bracket_eq k l hc, corrExpect_add, corrExpect_smul] at hD
  -- The endpoints `t = 1` and `t = 0`.
  have h1 : (corrExpect ρ (F ^ (2 * k + 2) * H ^ (2 * l + 2))).eval 1 = corrExpect ρ
      (rename Sum.inl (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * k + 2) *
        rename Sum.inr (∑ α ∈ A, C (b α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * l + 2)) := by
    rw [← evAt_apply, ← corrExpect_map_algHom, map_mul, map_pow, map_pow, map_rename, map_rename,
      map_deform_one, map_deform_one]
  have h0 : (corrExpect ρ (F ^ (2 * k + 2) * H ^ (2 * l + 2))).eval 0 =
      expect (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * k + 2) *
        expect (∑ α ∈ A, C (b α) * (hermiteMv α).map (algebraMap ℝ R)) ^ (2 * l + 2) := by
    rw [← evAt_apply, ← corrExpect_map_algHom, map_mul, map_pow, map_pow, map_rename, map_rename,
      map_deform_zero, map_deform_zero, rename_C, rename_C, ← C_pow, ← C_pow, ← C_mul, corrExpect_C]
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * (l + 1) = 2 * l + 2 by ring, ← h1, ← h0,
    ← Beta.integral_derivative, hD]
  have key {Q : Polynomial R} (hQ : IsSumSq Q) : IsSumSq (Beta.integral (Polynomial.X * Q)) := by
    simpa using Beta.isSumSq_integral_mul 1 0 hQ
  exact key (IsSumSq.sum fun i _ ↦
    ((Real.isSquare_iff.2 (by positivity)).isSumSq.smul (isSumSq_corrExpect_sq _)).add
      ((Real.isSquare_iff.2 (by linarith)).isSumSq.smul (isSumSq_corrExpect_sq _)))

end SumOfSquares

/-! ### Degree and size -/

section Size

/-- `(∑_{α ∈ A} a_α H_α)^r = ∑_{p ∈ A^r} (∏_i a_{p_i}) ∏_i H_{p_i}`, in renamed variables. -/
private theorem rename_sum_pow {τ : Type*} (e : ι → τ) (A : Finset (ι →₀ ℕ))
    (a : (ι →₀ ℕ) → R) (r : ℕ) :
    rename e (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ r =
      ∑ p ∈ Fintype.piFinset fun _ : Fin r ↦ A,
        C (∏ i, a (p i)) * (∏ i, rename e (hermiteMv (p i))).map (algebraMap ℝ R) := by
  rw [map_sum, ← Fin.prod_const, prod_univ_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [map_mul, rename_C, ← map_rename]
  rw [prod_mul_distrib, ← map_prod, ← map_prod]

/-- The expansion of `E_ρ[f(x)^r h(y)^s]` over the choices of Hermite indices. -/
private theorem corrExpect_expand (A : Finset (ι →₀ ℕ)) (a b : (ι →₀ ℕ) → R) (r s : ℕ) :
    corrExpect ρ
        (rename Sum.inl (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ r *
          rename Sum.inr (∑ α ∈ A, C (b α) * (hermiteMv α).map (algebraMap ℝ R)) ^ s) =
      ∑ p ∈ Fintype.piFinset fun _ : Fin r ↦ A, ∑ q ∈ Fintype.piFinset fun _ : Fin s ↦ A,
        algebraMap ℝ R (corrExpect ρ ((∏ i, rename Sum.inl (hermiteMv (p i))) *
          ∏ j, rename Sum.inr (hermiteMv (q j)))) * ((∏ i, a (p i)) * ∏ j, b (q j)) := by
  rw [rename_sum_pow, rename_sum_pow, sum_mul_sum, corrExpect_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [corrExpect_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mul_mul_mul_comm, ← C_mul, ← map_mul, corrExpect_C_mul, corrExpect_map, mul_comm]

/-- `‖ρ x_i + √(1 - ρ²) z_i‖₁ ≤ √2` for `ρ² ≤ 1`. -/
private theorem coeffNorm1_corrVar_le (hρ : ρ ^ 2 ≤ 1) (j : ι ⊕ ι) :
    coeffNorm1 (corrVar ρ j : MvPolynomial (ι ⊕ ι) ℝ) ≤ √2 := by
  rcases j with j | j
  · rw [corrVar, Sum.elim_inl, coeffNorm1_X]
    exact Real.one_le_sqrt.2 one_le_two
  · have hδ := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ ^ 2)
    have hδ0 := Real.sqrt_nonneg (1 - ρ ^ 2)
    refine (coeffNorm1_add_le _ _).trans ?_
    rw [coeffNorm1_smul, coeffNorm1_smul, coeffNorm1_X, coeffNorm1_X, mul_one, mul_one,
      abs_of_nonneg hδ0]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_abs ρ, sq_nonneg (|ρ| - √(1 - ρ ^ 2))]

/-- `|E_ρ[G]| ≤ ((2t - 1)!!)^{2n} 2^t ‖G‖₁` for a real polynomial `G` of degree at most `2t`. -/
private theorem abs_corrExpect_le [Fintype ι] (hρ : ρ ^ 2 ≤ 1) {G : MvPolynomial (ι ⊕ ι) ℝ}
    {t : ℕ} (hG : G.totalDegree ≤ 2 * t) :
    |corrExpect ρ G| ≤ ((2 * t - 1)‼ : ℝ) ^ (2 * Fintype.card ι) * (2 ^ t * coeffNorm1 G) := by
  set P := corrSubst ρ G
  have hP : P.totalDegree ≤ 2 * t := (totalDegree_aeval_le (D := 1) G (fun j _ ↦ by
    rcases j with j | j
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le ((totalDegree_smul_le _ _).trans
        (totalDegree_X _).le) ((totalDegree_smul_le _ _).trans (totalDegree_X _).le)))).trans
    (by rw [mul_one]; exact hG)
  have hN : coeffNorm1 P ≤ 2 ^ t * coeffNorm1 G := by
    refine (coeffNorm1_aeval_le _ (Real.one_le_sqrt.2 one_le_two) (coeffNorm1_corrVar_le hρ)
      G).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (Real.one_le_sqrt.2 one_le_two)
      (hG.trans le_rfl)).trans_eq ?_) (coeffNorm1_nonneg _)
    rw [pow_mul, Real.sq_sqrt zero_le_two]
  have hM : ∀ β ∈ P.support, |moment β| ≤ ((2 * t - 1)‼ : ℝ) ^ (2 * Fintype.card ι) :=
    fun β hβ ↦ (abs_moment_le fun c ↦ ((Finsupp.le_degree c β).trans
      (le_totalDegree hβ)).trans hP).trans_eq (by rw [Fintype.card_sum, ← two_mul])
  rw [corrExpect_eq, expect]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun β hβ ↦ ?_).trans
    ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hN (by positivity))))
  rw [smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM β hβ) (abs_nonneg _)

/-- `|E_ρ[∏_i H_{p_i}(x) ∏_j H_{q_j}(y)]| ≤ (2^D D!)^{k+l} ((2(k + l)D - 1)!!)^{2n}` for indices
in `A`, of degree at most `D`. -/
private theorem abs_corrExpect_prod_le [Fintype ι] (hρ : ρ ^ 2 ≤ 1) {A : Finset (ι →₀ ℕ)}
    {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D) {k l : ℕ} {p : Fin (2 * k) → ι →₀ ℕ}
    {q : Fin (2 * l) → ι →₀ ℕ} (hp : ∀ i, p i ∈ A) (hq : ∀ j, q j ∈ A) :
    |corrExpect ρ ((∏ i, rename Sum.inl (hermiteMv (p i))) *
        ∏ j, rename Sum.inr (hermiteMv (q j)))| ≤
      (2 ^ D * D ! : ℝ) ^ (k + l) * ((2 * ((k + l) * D) - 1)‼ : ℝ) ^ (2 * Fintype.card ι) := by
  have hH : ∀ α ∈ A, ∀ e : ι → ι ⊕ ι, (rename e (hermiteMv α)).totalDegree ≤ D ∧
      coeffNorm1 (rename e (hermiteMv α)) ≤ √(D ! : ℝ) := fun α hα e ↦
    ⟨(totalDegree_rename_le _ _).trans ((totalDegree_hermiteMv_le α).trans (hA α hα)),
      (coeffNorm1_rename_le _ _).trans ((coeffNorm1_hermiteMv_le α).trans (Real.sqrt_le_sqrt
        ((fact_le_factorial_degree α).trans (Nat.cast_le.2 (Nat.factorial_le (hA α hα))))))⟩
  have hprod : ∀ (m : ℕ) (e : ι → ι ⊕ ι) (u : Fin m → ι →₀ ℕ), (∀ i, u i ∈ A) →
      (∏ i, rename e (hermiteMv (u i))).totalDegree ≤ m * D ∧
        coeffNorm1 (∏ i, rename e (hermiteMv (u i))) ≤ √(D ! : ℝ) ^ m := fun m e u hu ↦
    ⟨(totalDegree_prod_le_of_le _ fun i _ ↦ (hH _ (hu i) e).1).trans_eq
        (by rw [card_univ, Fintype.card_fin]),
      (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _)
        fun i _ ↦ (hH _ (hu i) e).2).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin]))⟩
  obtain ⟨hp1, hp2⟩ := hprod _ Sum.inl p hp
  obtain ⟨hq1, hq2⟩ := hprod _ Sum.inr q hq
  have hdeg := totalDegree_mul_le_of_le hp1 hq1
  rw [show 2 * k * D + 2 * l * D = 2 * ((k + l) * D) by ring] at hdeg
  have hnorm := coeffNorm1_mul_le_of_le hp2 hq2
  rw [← pow_add, show 2 * k + 2 * l = 2 * (k + l) by ring, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)] at hnorm
  refine (abs_corrExpect_le hρ hdeg).trans ?_
  rw [mul_comm, mul_pow, ← pow_mul, mul_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by positivity))
    (by positivity)

end Size

end Gaussian

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Borell's reverse hypercontractivity on Gaussian space**: for `k, l ≥ 1` and
`4 k l ρ² ≤ (2k - 1)(2l - 1)`, a finite set `A` of multi-indices of degree at most `D`, and
`f = ∑_{α ∈ A} a_α H_α`, `h = ∑_{α ∈ A} b_α H_α` on `ℝ^ι` with indeterminate Hermite coefficients
`a_α = X (0, α)`, `b_α = X (1, α)`, `E_ρ[f(x)^{2k} h(y)^{2l}] ≥ E[f]^{2k} E[h]^{2l}` over a
`ρ`-correlated pair `(x, y)` (`SoS.Gaussian.corrExpect`): from no hypotheses, in degree `2k + 2l`
and size `1 + |A|^{2k+2l} (2^D D!)^{k+l} ((2(k + l)D - 1)!!)^{2n}`, `n = |ι|`.

Extends [KOTZ16, Theorem 4.1] (on the cube, equal exponents, and `ρ ≥ 0`): on Gaussian space, in
Hermite coefficients, also for unequal exponents and negative `ρ`. The classical inequality is
[Bor82, Corollary 4.1]. -/
theorem gaussian_reverse_hypercontractive {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ρ : ℝ}
    (hρ : 4 * k * l * ρ ^ 2 ≤ (2 * k - 1 : ℝ) * (2 * l - 1)) {A : Finset (ι →₀ ℕ)} {D : ℕ}
    (hA : ∀ α ∈ A, α.degree ≤ D) :
    Derives (∅ : System (Fin 2 × (ι →₀ ℕ))) (2 * k + 2 * l) 0
      (1 + (A.card : ℝ) ^ (2 * k + 2 * l) * (2 ^ D * D ! : ℝ) ^ (k + l) *
        ((2 * ((k + l) * D) - 1)‼ : ℝ) ^ (2 * Fintype.card ι))
      (Gaussian.corrExpect ρ
          (rename Sum.inl (∑ α ∈ A, MvPolynomial.C (X (0, α)) * (Gaussian.hermiteMv α).map
              (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ))) ^ (2 * k) *
            rename Sum.inr (∑ α ∈ A, MvPolynomial.C (X (1, α)) * (Gaussian.hermiteMv α).map
              (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ))) ^ (2 * l)) -
        Gaussian.expect (∑ α ∈ A, MvPolynomial.C (X (0, α)) * (Gaussian.hermiteMv α).map
            (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ))) ^ (2 * k) *
          Gaussian.expect (∑ α ∈ A, MvPolynomial.C (X (1, α)) * (Gaussian.hermiteMv α).map
            (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ))) ^ (2 * l)) := by
  classical
  have hρ1 := Gaussian.sq_le_one_of_le hk hl hρ
  have hE : ∀ i : Fin 2, (Gaussian.expect (∑ α ∈ A, MvPolynomial.C (X (i, α)) *
      (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ)))).totalDegree ≤
        1 ∧ coeffNorm1 (Gaussian.expect (∑ α ∈ A, MvPolynomial.C (X (i, α)) *
          (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ)))) ≤ 1 :=
    fun i ↦ by
      rw [Gaussian.expect_sum_C_mul_hermiteMv]
      split_ifs <;> simp [totalDegree_X]
  refine of_isSumSq ∅ (Gaussian.isSumSq_reverse_hypercontractive hk hl hρ A _ _) ?_ ?_ <;>
    rw [Gaussian.corrExpect_expand]
  · refine (totalDegree_sub_le_of_le (m := 2 * k + 2 * l) ?_ ((totalDegree_mul_le_of_le
      (totalDegree_pow_le_of_le _ (hE 0).1) (totalDegree_pow_le_of_le _ (hE 1).1)).trans_eq
        (by ring))).trans (max_self _).le
    refine totalDegree_finsetSum_le fun p _ ↦ totalDegree_finsetSum_le fun q _ ↦ ?_
    rw [algebraMap_eq]
    exact (totalDegree_C_mul_le _ _).trans (totalDegree_mul_le_of_le
      ((totalDegree_prod_le_of_le _ fun i _ ↦ (totalDegree_X _).le).trans_eq
        (by rw [card_univ, Fintype.card_fin, mul_one]))
      ((totalDegree_prod_le_of_le _ fun i _ ↦ (totalDegree_X _).le).trans_eq
        (by rw [card_univ, Fintype.card_fin, mul_one])))
  · set M : ℝ := (2 ^ D * D ! : ℝ) ^ (k + l) * ((2 * ((k + l) * D) - 1)‼ : ℝ) ^
      (2 * Fintype.card ι) with hM
    have hT : ∀ p ∈ Fintype.piFinset fun _ : Fin (2 * k) ↦ A,
        ∀ q ∈ Fintype.piFinset fun _ : Fin (2 * l) ↦ A,
        coeffNorm1 (algebraMap ℝ (MvPolynomial (Fin 2 × (ι →₀ ℕ)) ℝ)
          (Gaussian.corrExpect ρ ((∏ i, rename Sum.inl (Gaussian.hermiteMv (p i))) *
            ∏ j, rename Sum.inr (Gaussian.hermiteMv (q j)))) *
          ((∏ i, X (0, p i)) * ∏ j, X (1, q j))) ≤ M := fun p hp q hq ↦ by
      rw [algebraMap_eq, coeffNorm1_C_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ((coeffNorm1_mul_le_of_le
        (coeffNorm1_prod_X _ fun i ↦ ((0 : Fin 2), p i)).le
        (coeffNorm1_prod_X _ fun j ↦ ((1 : Fin 2), q j)).le).trans_eq (one_mul 1))).trans ?_
      exact Gaussian.abs_corrExpect_prod_le hρ1 hA (Fintype.mem_piFinset.1 hp)
        (Fintype.mem_piFinset.1 hq)
    have hS := coeffNorm1_sum_le_card_mul _ _ fun p hp ↦
      coeffNorm1_sum_le_card_mul _ _ (hT p hp)
    rw [Fintype.card_piFinset, Fintype.card_piFinset, prod_const, prod_const, card_univ,
      card_univ, Fintype.card_fin, Fintype.card_fin] at hS
    refine (coeffNorm1_sub_le_of_le (a := (A.card : ℝ) ^ (2 * k + 2 * l) * M) (b := 1)
      (hS.trans_eq (by push_cast; ring)) ((coeffNorm1_mul_le_of_le
        (coeffNorm1_pow_le_of_le (hE 0).2 _) (coeffNorm1_pow_le_of_le (hE 1).2 _)).trans_eq
          (by simp))).trans_eq ?_
    rw [hM]
    ring

end Derives

end SoS
