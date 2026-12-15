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
public import LeanPool.SumOfSquares.Moments
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Exponential
public import TauCeti.RingTheory.Polynomial.Hermite.Derivative
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Gaussian space and Hermite polynomials

An algebraic model of a standard Gaussian vector `g = (g_c)_{c ∈ ι}`, without measure theory.

* `moment1 k` is `E[gᵏ] = (k - 1)!!` for even `k` and `0` for odd `k`; the Wick moment
  `moment β = ∏_c moment1 β_c` is `E[g^β]` for independent coordinates.
* `expect F` is the Gaussian expectation of a polynomial with coefficients in an `ℝ`-algebra: each
  monomial `g^β` is replaced by `moment β` (the expectation from moments `momentExpect moment`).
* `hermite k = He_k / √(k!)` is the normalized probabilists' Hermite polynomial
  (`He_{k+1} = x He_k - He_k'`), and `hermiteMv α = ∏_c h_{α_c}(x_c)`.

## Main results

* `expect_X_mul`: Gaussian integration by parts, `E[g_c F] = E[∂_c F]`, and `expect_X_pow_mul`:
  independence, `E[g_c^l F] = E[g^l] E[F]` for `F` not depending on `g_c`. Moment bounds:
  `|E[g^β]| ≤ ((2t - 1)!!)^n` when every `β_c ≤ 2t` (`abs_moment_le`).
* `expect_prod_hermiteMv`: the Hermite product formula `E[∏_j H_{α_j}] = √(∏_j α_j!) [w^α] exp(e)`
  for the pair sum `e(w) = ∑_c ∑_{j < j'} w_{j,c} w_{j',c}`, with `exp` truncated at any order `M`
  such that `∑_j |α_j| ≤ 2M`.
* `expect_hermiteMv_mul`: orthonormality, `E[H_α H_β] = [α = β]`.
* Derivatives: `h_k' = √k h_{k-1}` (`derivative_hermite`) and `∂_c H_α = √(α_c) H_{α - e_c}`
  (`pderiv_hermiteMv`); the creation identity `x_c H_β - ∂_c H_β = √(β_c + 1) H_{β + e_c}`
  (`X_mul_sub_pderiv_hermiteMv`, `X_mul_sub_pderiv_hermiteMv_tsub`; in one variable
  `X_mul_sub_derivative_hermite`).
* Size: `deg H_α ≤ |α|` (`totalDegree_hermiteMv_le`) and `‖H_α‖₁ ≤ √(α!)`
  (`coeffNorm1_hermiteMv_le`).
* The Hermite basis: every polynomial is a combination `∑_α w_α H_α` (`exists_eq_sum_hermiteMv`);
  for `f = ∑_{α ∈ A} a_α H_α`, `E[f] = a_0` (`expect_sum_C_mul_hermiteMv`), Parseval
  `E[f²] = ∑_α a_α²` (`expect_sum_C_mul_hermiteMv_sq`), and `E[f²] - E[f]² = ∑_{α ≠ 0} a_α²`
  (`expect_sum_C_mul_hermiteMv_sq_sub_sq`). So `E[W²]` is a sum of squares for every polynomial
  `W` (`isSumSq_expect_sq`).

## Proof sketch

Integration by parts holds on monomials, by `moment1 (k + 2) = (k + 1) moment1 k`. Together with
`He_{k+1} = x He_k - k He_{k-1}` and `He_k' = k He_{k-1}` it gives a recursion for the expectations
of the unnormalized products `He_ν = ∏_{j,c} He_{ν_{j,c}}(g_c)`:
`E[He_{ν + e_{j,c}}] = ∑_{j' ≠ j} ν_{j',c} E[He_{ν - e_{j',c}}]`. The numbers `ν! [w^ν] exp(e)`
satisfy the same recursion, by `∂_{w_{j,c}} exp(e) = (∑_{j' ≠ j} w_{j',c}) exp(e)`, where
truncating `exp` at order `M + 1` leaves order `M` on the right; induction on `M` gives the
product formula. Orthonormality follows from the same recursion in the form
`E[He_{μ + e_c} He_β] = β_c E[He_μ He_{β - e_c}]`. By the three-term recurrence, `x h_k` is a
combination of `h_{k+1}` and `h_{k-1}`, so every power `x_c^k`, and so every monomial, is a
combination of Hermite polynomials.
-/

@[expose] public section

namespace SoS

namespace Gaussian

open MvPolynomial Finset
open scoped Nat

/-- The moment `E[gᵏ]` of a standard Gaussian `g`: `(k - 1)!!` for even `k`, `0` for odd `k`. -/
noncomputable def moment1 (k : ℕ) : ℝ := if Even k then ((k - 1)‼ : ℝ) else 0

variable {ι : Type*}

/-- The moment `E[g^β] = ∏_c E[g_c^{β_c}]` of a standard Gaussian vector `g`. -/
noncomputable def moment (β : ι →₀ ℕ) : ℝ := β.prod fun _ k ↦ moment1 k

/-- The factorial `α! = ∏_c α_c!` of a multi-index. -/
noncomputable def fact (α : ι →₀ ℕ) : ℝ := α.prod fun _ k ↦ (k ! : ℝ)

/-! ### Products over multi-indices -/

section Prod

variable {σ M : Type*} [CommMonoid M] {g : σ → ℕ → M}

private theorem erase_add_single_one (u : σ →₀ ℕ) (c : σ) :
    (u + Finsupp.single c 1).erase c = u.erase c := by
  ext i
  rcases eq_or_ne i c with rfl | hi
  · simp
  · simp [Finsupp.erase_ne hi]

private theorem erase_tsub_single_one (u : σ →₀ ℕ) (c : σ) :
    (u - Finsupp.single c 1).erase c = u.erase c := by
  ext i
  rcases eq_or_ne i c with rfl | hi
  · simp
  · simp [Finsupp.erase_ne hi, Finsupp.single_eq_of_ne hi]

private theorem prod_add_single_one (hg : ∀ c, g c 0 = 1) (u : σ →₀ ℕ) (c : σ) :
    (u + Finsupp.single c 1).prod g = g c (u c + 1) * (u.erase c).prod g := by
  rw [← Finsupp.mul_prod_erase' _ c g hg, erase_add_single_one]
  simp

private theorem prod_tsub_single_one (hg : ∀ c, g c 0 = 1) (u : σ →₀ ℕ) (c : σ) :
    (u - Finsupp.single c 1).prod g = g c (u c - 1) * (u.erase c).prod g := by
  rw [← Finsupp.mul_prod_erase' _ c g hg, erase_tsub_single_one]
  simp

private theorem exists_eq_add_single_one {u : σ →₀ ℕ} {c : σ} (hc : u c ≠ 0) :
    ∃ v, u = v + Finsupp.single c 1 :=
  ⟨u - Finsupp.single c 1,
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hc))).symm⟩

end Prod

/-! ### Moments -/

/-- `E[g⁰] = 1`. -/
theorem moment1_zero : moment1 0 = 1 := by simp [moment1]

/-- The moment recursion `E[g^{k+2}] = (k + 1) E[gᵏ]`. -/
theorem moment1_add_two (k : ℕ) : moment1 (k + 2) = (k + 1) * moment1 k := by
  unfold moment1
  by_cases hk : Even k
  · rw [ite_eq_left (hk.add even_two), ite_eq_left hk]
    rcases k with _ | k
    · simp
    · rw [show k + 1 + 2 - 1 = k + 2 by lia, Nat.doubleFactorial_add_two, add_tsub_cancel_right,
        Nat.cast_mul]
      push_cast
      ring
  · rw [ite_eq_right (by simpa [Nat.even_add] using hk), ite_eq_right hk, mul_zero]

private theorem moment1_succ (k : ℕ) : moment1 (k + 1) = k * moment1 (k - 1) := by
  rcases k with _ | k
  · simp [moment1]
  · rw [moment1_add_two, add_tsub_cancel_right, Nat.cast_succ]

theorem moment1_nonneg (k : ℕ) : 0 ≤ moment1 k := by
  unfold moment1
  split_ifs <;> positivity

private theorem doubleFactorial_mono {a b : ℕ} (h : a ≤ b) : (2 * a - 1)‼ ≤ (2 * b - 1)‼ := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    rcases b with _ | b
    · simp
    · rw [show 2 * (b + 1 + 1) - 1 = 2 * (b + 1) - 1 + 2 by lia, Nat.doubleFactorial_add_two]
      exact Nat.le_mul_of_pos_left _ (by lia)

/-- `E[gᵏ] ≤ (2t - 1)!!` for `k ≤ 2t`. -/
theorem moment1_le {k t : ℕ} (hk : k ≤ 2 * t) : moment1 k ≤ (2 * t - 1)‼ := by
  unfold moment1
  split_ifs with h
  · obtain ⟨a, rfl⟩ := h
    rw [← two_mul]
    exact_mod_cast doubleFactorial_mono (by lia)
  · positivity

theorem moment_zero : moment (0 : ι →₀ ℕ) = 1 := Finsupp.prod_zero_index

/-- `E[g_c g^β] = β_c E[g^{β - e_c}]`. -/
theorem moment_add_single_one (β : ι →₀ ℕ) (c : ι) :
    moment (β + Finsupp.single c 1) = β c * moment (β - Finsupp.single c 1) := by
  simp only [moment]
  rw [prod_add_single_one (fun _ ↦ moment1_zero), prod_tsub_single_one (fun _ ↦ moment1_zero),
    moment1_succ, mul_assoc]

/-- `|E[g^β]| ≤ ((2t - 1)!!)^n` when every `β_c ≤ 2t`, `n = |ι|`. -/
theorem abs_moment_le [Fintype ι] {t : ℕ} {β : ι →₀ ℕ} (hβ : ∀ c, β c ≤ 2 * t) :
    |moment β| ≤ ((2 * t - 1)‼ : ℝ) ^ Fintype.card ι := by
  rw [moment, Finsupp.prod_fintype _ _ fun _ ↦ moment1_zero, abs_prod]
  calc ∏ c, |moment1 (β c)| ≤ ∏ _c : ι, ((2 * t - 1)‼ : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ by
          rw [abs_of_nonneg (moment1_nonneg _)]
          exact moment1_le (hβ c)
    _ = _ := by rw [prod_const, card_univ]

/-- `(α + e_c)! = (α_c + 1) α!`. -/
theorem fact_add_single_one (α : ι →₀ ℕ) (c : ι) :
    fact (α + Finsupp.single c 1) = (α c + 1) * fact α := by
  simp only [fact]
  rw [prod_add_single_one (fun _ ↦ by simp), ← Finsupp.mul_prod_erase' α c _ (fun _ ↦ by simp),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]

private theorem fact_eq_mul_fact_tsub (α : ι →₀ ℕ) {c : ι} (hc : α c ≠ 0) :
    fact α = α c * fact (α - Finsupp.single c 1) := by
  simp only [fact]
  rw [prod_tsub_single_one (fun _ ↦ by simp), ← Finsupp.mul_prod_erase' α c _ (fun _ ↦ by simp),
    ← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred hc]

/-- `α! = ∏_c α_c!` over a finite index type. -/
theorem fact_eq_prod [Fintype ι] (α : ι →₀ ℕ) : fact α = ∏ c, ((α c)! : ℝ) :=
  Finsupp.prod_fintype _ _ fun _ ↦ by simp

theorem fact_pos (α : ι →₀ ℕ) : 0 < fact α :=
  Finset.prod_pos fun _ _ ↦ by positivity

/-! ### The Gaussian expectation -/

section Expect

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The **Gaussian expectation** `E_g[F(g)]` of a polynomial in the coordinates of a standard
Gaussian vector `g = (g_c)_{c ∈ ι}`, with coefficients in an `ℝ`-algebra `R`: the expectation from
the moments `E[g^β] = moment β` (`SoS.momentExpect`), which replaces each monomial `g^β` by its
moment. -/
noncomputable def expect (F : MvPolynomial ι R) : R := momentExpect moment F

/-! The linearity of `expect` is that of `SoS.momentExpect`. -/

theorem expect_add (F G : MvPolynomial ι R) : expect (F + G) = expect F + expect G :=
  momentExpect_add moment F G

theorem expect_sum {κ : Type*} (t : Finset κ) (F : κ → MvPolynomial ι R) :
    expect (∑ k ∈ t, F k) = ∑ k ∈ t, expect (F k) :=
  momentExpect_sum moment t F

theorem expect_C_mul (r : R) (F : MvPolynomial ι R) : expect (C r * F) = r * expect F :=
  momentExpect_C_mul moment r F

/-- `E[r g^β] = E[g^β] r`. -/
theorem expect_monomial (β : ι →₀ ℕ) (r : R) : expect (monomial β r) = moment β • r :=
  momentExpect_monomial moment β r

theorem expect_map (F : MvPolynomial ι ℝ) :
    expect (F.map (algebraMap ℝ R)) = algebraMap ℝ R (expect F) :=
  momentExpect_map moment F

theorem expect_zero : expect (0 : MvPolynomial ι R) = 0 :=
  momentExpect_zero moment

theorem expect_sub (F G : MvPolynomial ι R) : expect (F - G) = expect F - expect G :=
  momentExpect_sub moment F G

theorem expect_smul (r : ℝ) (F : MvPolynomial ι R) : expect (r • F) = r • expect F :=
  momentExpect_smul moment r F

/-- `E[r] = r` for a constant `r`. -/
theorem expect_C (r : R) : expect (C r : MvPolynomial ι R) = r := by
  rw [expect, momentExpect_C, moment_zero, one_smul]

theorem expect_one : expect (1 : MvPolynomial ι R) = 1 := by
  rw [← C_1, expect_C]

/-- **Gaussian integration by parts**: `E[g_c F(g)] = E[∂_c F(g)]`. -/
theorem expect_X_mul (c : ι) (F : MvPolynomial ι R) :
    expect (X c * F) = expect (pderiv c F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [X, monomial_mul_monomial, one_mul, pderiv_monomial, expect_monomial, expect_monomial,
      add_comm, moment_add_single_one, mul_comm r, mul_comm ((β c : ℕ) : ℝ), mul_smul,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  | add F G hF hG => rw [mul_add, expect_add, hF, hG, map_add, expect_add]

/-- **Independence**: `E[g_c^l F(g)] = E[g^l] E[F(g)]` for `F` not depending on `g_c`. -/
theorem expect_X_pow_mul {c : ι} {F : MvPolynomial ι R} (hF : pderiv c F = 0) (l : ℕ) :
    expect (X c ^ l * F) = moment1 l • expect F := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => rw [pow_zero, one_mul, moment1_zero, one_smul]
    | 1 =>
      rw [pow_one, expect_X_mul, hF, expect_zero, show moment1 1 = 0 by simp [moment1], zero_smul]
    | l + 2 =>
      have h : pderiv c (X c ^ (l + 1) * F) = ((l + 1 : ℕ) : ℝ) • (X c ^ l * F) := by
        rw [pderiv_mul, hF, mul_zero, add_zero, pderiv_pow, pderiv_X_self, mul_one,
          add_tsub_cancel_right, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_assoc]
      rw [pow_succ', mul_assoc, expect_X_mul, h, expect_smul, ih l (by lia), smul_smul,
        moment1_add_two, Nat.cast_succ]

/-- Expectations commute with `ℝ`-algebra maps of the coefficients. -/
theorem expect_map_algHom {R' : Type*} [CommRing R'] [Algebra ℝ R'] (f : R →ₐ[ℝ] R')
    (F : MvPolynomial ι R) : expect (F.map (f : R →+* R')) = f (expect F) :=
  momentExpect_map_algHom moment f F

/-- `E[g_c^k] = E[g^k]`, the moment of one coordinate. -/
theorem expect_X_pow (c : ι) (k : ℕ) : expect (X c ^ k : MvPolynomial ι ℝ) = moment1 k := by
  have h := expect_X_pow_mul (c := c) (F := (1 : MvPolynomial ι ℝ)) (by simp) k
  rwa [mul_one, expect_one, smul_eq_mul, mul_one] at h

end Expect

/-- The normalized probabilists' **Hermite polynomial** `h_k = He_k / √(k!)`. -/
noncomputable def hermite (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (√(k ! : ℝ))⁻¹ * (Polynomial.hermite k).map (Int.castRingHom ℝ)

/-- The multivariate Hermite polynomial `H_α(x) = ∏_c h_{α_c}(x_c)`. -/
noncomputable def hermiteMv (α : ι →₀ ℕ) : MvPolynomial ι ℝ :=
  α.prod fun c k ↦ Polynomial.aeval (X c) (hermite k)

/-! ### Hermite polynomials -/

theorem hermite_zero : hermite 0 = 1 := by simp [hermite]

theorem hermiteMv_zero : hermiteMv (0 : ι →₀ ℕ) = 1 := Finsupp.prod_zero_index

/-- `H_{k e_c}(x) = h_k(x_c)`. -/
theorem hermiteMv_single (c : ι) (k : ℕ) :
    hermiteMv (Finsupp.single c k) = Polynomial.aeval (X c) (hermite k) := by
  rw [hermiteMv, Finsupp.prod_single_index]
  rw [hermite_zero, map_one]

private theorem aeval_hermite_zero (x : MvPolynomial ι ℝ) : Polynomial.aeval x (hermite 0) = 1 := by
  rw [hermite_zero, map_one]

/-- `H_α(x) = ∏_c h_{α_c}(x_c)` over a finite index type. -/
theorem hermiteMv_eq_prod [Fintype ι] (α : ι →₀ ℕ) :
    hermiteMv α = ∏ c, Polynomial.aeval (X c : MvPolynomial ι ℝ) (hermite (α c)) :=
  Finsupp.prod_fintype _ _ fun _ ↦ aeval_hermite_zero _

/-- `1 / √(n!) = √(n + 1) / √((n + 1)!)`. -/
private theorem inv_sqrt_factorial_eq (n : ℕ) :
    (√(n ! : ℝ))⁻¹ = √((n : ℝ) + 1) * (√((n + 1)! : ℝ))⁻¹ := by
  have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_succ,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul]

/-- `h_k' = √k h_{k-1}` for the normalized Hermite polynomials. -/
theorem derivative_hermite (k : ℕ) :
    Polynomial.derivative (hermite k) = Polynomial.C √(k : ℝ) * hermite (k - 1) := by
  rcases k with _ | n
  · simp [hermite]
  · have h : (√((n + 1)! : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) = √((n + 1 : ℕ) : ℝ) * (√(n ! : ℝ))⁻¹ := by
      rw [inv_sqrt_factorial_eq n, Nat.cast_succ, ← mul_assoc,
        Real.mul_self_sqrt (by positivity), mul_comm]
    rw [hermite, hermite, Polynomial.derivative_C_mul, Polynomial.derivative_map,
      Polynomial.derivative_hermite_succ, add_tsub_cancel_right, ← Polynomial.coe_mapRingHom,
      map_nsmul, Polynomial.coe_mapRingHom, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← Polynomial.C_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, h]

/-- The factors of `H_α` other than `h_{α_c}(x_c)` do not depend on `x_c`. -/
private theorem pderiv_prod_erase (α : ι →₀ ℕ) (c : ι) :
    pderiv c ((α.erase c).prod fun i k ↦
      Polynomial.aeval (X i : MvPolynomial ι ℝ) (hermite k)) = 0 := by
  classical
  rw [Finsupp.prod, pderiv_prod]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [Finsupp.support_erase] at hi
  rw [Derivation.map_aeval, pderiv_X_of_ne (ne_of_mem_erase hi), smul_zero, mul_zero]

/-- `∂_c H_α = √(α_c) H_{α - e_c}`. -/
theorem pderiv_hermiteMv (α : ι →₀ ℕ) (c : ι) :
    pderiv c (hermiteMv α) = C √(α c : ℝ) * hermiteMv (α - Finsupp.single c 1) := by
  rw [hermiteMv, hermiteMv, ← Finsupp.mul_prod_erase' α c _ fun _ ↦ aeval_hermite_zero _,
    ← Finsupp.mul_prod_erase' (α - Finsupp.single c 1) c _ fun _ ↦ aeval_hermite_zero _,
    erase_tsub_single_one, pderiv_mul, pderiv_prod_erase, mul_zero, add_zero,
    Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one, derivative_hermite, map_mul,
    Polynomial.aeval_C, algebraMap_eq, Finsupp.tsub_apply, Finsupp.single_eq_same, mul_assoc]

/-- The probabilists' Hermite polynomial `He_k` with real coefficients. -/
noncomputable def he (k : ℕ) : Polynomial ℝ :=
  (Polynomial.hermite k).map (Int.castRingHom ℝ)

/-- `h_k = He_k / √(k!)`. -/
theorem hermite_eq_C_mul_he (k : ℕ) : hermite k = Polynomial.C (√(k ! : ℝ))⁻¹ * he k :=
  rfl

private theorem he_zero : he 0 = 1 := by simp [he]

private theorem derivative_he (k : ℕ) : Polynomial.derivative (he k) = k • he (k - 1) := by
  rcases k with _ | k
  · simp [he]
  · rw [he, Polynomial.derivative_map, Polynomial.derivative_hermite_succ,
      ← Polynomial.coe_mapRingHom, map_nsmul, add_tsub_cancel_right, Polynomial.coe_mapRingHom, he]

/-- The three-term recurrence `He_{k+1} = X He_k - k He_{k-1}`. -/
theorem he_succ (k : ℕ) : he (k + 1) = Polynomial.X * he k - k • he (k - 1) := by
  rw [← derivative_he, he, he, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.derivative_map]

/-- The creation identity `x h_m - h_m' = √(m + 1) h_{m+1}`. -/
theorem X_mul_sub_derivative_hermite (m : ℕ) :
    Polynomial.X * hermite m - Polynomial.derivative (hermite m) =
      Polynomial.C √((m : ℝ) + 1) * hermite (m + 1) := by
  rw [hermite_eq_C_mul_he, hermite_eq_C_mul_he, Polynomial.derivative_C_mul,
    mul_left_comm Polynomial.X, ← mul_sub, derivative_he, ← he_succ, ← mul_assoc,
    ← Polynomial.C_mul, ← inv_sqrt_factorial_eq]

/-- The creation identity `x_c H_β - ∂_c H_β = √(β_c + 1) H_{β + e_c}`. -/
theorem X_mul_sub_pderiv_hermiteMv (β : ι →₀ ℕ) (c : ι) :
    X c * hermiteMv β - pderiv c (hermiteMv β) =
      C √((β c : ℝ) + 1) * hermiteMv (β + Finsupp.single c 1) := by
  have key := congrArg (Polynomial.aeval (X c : MvPolynomial ι ℝ))
    (X_mul_sub_derivative_hermite (β c))
  rw [map_sub, map_mul, Polynomial.aeval_X, map_mul, Polynomial.aeval_C, algebraMap_eq] at key
  rw [hermiteMv, hermiteMv, ← Finsupp.mul_prod_erase' β c _ fun _ ↦ aeval_hermite_zero _,
    prod_add_single_one fun _ ↦ aeval_hermite_zero _, pderiv_mul, pderiv_prod_erase, mul_zero,
    add_zero, Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one, ← mul_assoc, ← sub_mul,
    key, mul_assoc]

/-- The creation identity `x_c H_{α - e_c} - ∂_c H_{α - e_c} = √(α_c) H_α` for `α_c ≠ 0`. -/
theorem X_mul_sub_pderiv_hermiteMv_tsub {α : ι →₀ ℕ} {c : ι} (hc : α c ≠ 0) :
    X c * hermiteMv (α - Finsupp.single c 1) - pderiv c (hermiteMv (α - Finsupp.single c 1)) =
      C √(α c : ℝ) * hermiteMv α := by
  obtain ⟨β, rfl⟩ := exists_eq_add_single_one hc
  rw [add_tsub_cancel_right, X_mul_sub_pderiv_hermiteMv, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.cast_succ]

/-- The product `∏_i He_{ν_i}(X_{π i})` of unnormalized Hermite polynomials. -/
private noncomputable def heProd {σ : Type*} (π : σ → ι) (ν : σ →₀ ℕ) : MvPolynomial ι ℝ :=
  ν.prod fun i k ↦ Polynomial.aeval (X (π i)) (he k)

private theorem heProd_zero {σ : Type*} (π : σ → ι) : heProd π 0 = 1 := Finsupp.prod_zero_index

private theorem aeval_he_zero (x : MvPolynomial ι ℝ) : Polynomial.aeval x (he 0) = 1 := by
  simp [he_zero]

private theorem heProd_eq_prod {σ : Type*} [Fintype σ] (π : σ → ι) (ν : σ →₀ ℕ) :
    heProd π ν = ∏ i, Polynomial.aeval (X (π i)) (he (ν i)) :=
  Finsupp.prod_fintype _ _ fun _ ↦ aeval_he_zero _

private theorem hermiteMv_eq (α : ι →₀ ℕ) :
    hermiteMv α = C (√(fact α))⁻¹ * heProd id α := by
  have h : ∀ c k, Polynomial.aeval (X c : MvPolynomial ι ℝ) (hermite k) =
      C (√(k ! : ℝ))⁻¹ * Polynomial.aeval (X c) (he k) := fun c k ↦ by
    rw [hermite, map_mul, Polynomial.aeval_C, algebraMap_eq, he]
  simp only [hermiteMv, heProd, h, id, fact, Finsupp.prod]
  rw [prod_mul_distrib, ← map_prod, Real.sqrt_prod _ fun _ _ ↦ by positivity, prod_inv_distrib]

/-! ### Degree and norm -/

private theorem totalDegree_aeval_he_le (c : ι) (m : ℕ) :
    (Polynomial.aeval (X c : MvPolynomial ι ℝ) (he m)).totalDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [aeval_he_zero, totalDegree_one]
    · have h1 := ih m (by omega)
      have h2 := ih (m - 1) (by omega)
      rw [he_succ, map_sub, map_mul, Polynomial.aeval_X, map_nsmul]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
      · exact (totalDegree_smul_le _ _).trans (h2.trans (by omega))

private theorem coeffNorm1_aeval_he_le (c : ι) (m : ℕ) :
    coeffNorm1 (Polynomial.aeval (X c : MvPolynomial ι ℝ) (he m)) ≤ m ! := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [aeval_he_zero, coeffNorm1_one, Nat.factorial_zero, Nat.cast_one]
    · have h1 : coeffNorm1 (X c * Polynomial.aeval (X c : MvPolynomial ι ℝ) (he m)) ≤ m ! :=
        (coeffNorm1_mul_le _ _).trans (by rw [coeffNorm1_X, one_mul]; exact ih m (by omega))
      have h2 := mul_le_mul_of_nonneg_left (ih (m - 1) (by omega)) (Nat.cast_nonneg (α := ℝ) m)
      have h3 : m ! + m * (m - 1)! ≤ (m + 1)! := by
        rw [Nat.factorial_succ, add_mul, one_mul, add_comm (m !)]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.sub_le m 1))) _
      have h3' : (m ! : ℝ) + m * (m - 1)! ≤ (m + 1)! := by exact_mod_cast h3
      rw [he_succ, map_sub, map_mul, Polynomial.aeval_X, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
      refine (coeffNorm1_sub_le _ _).trans ?_
      rw [coeffNorm1_smul, abs_of_nonneg (Nat.cast_nonneg _)]
      linarith

/-- `deg H_α ≤ |α|`. -/
theorem totalDegree_hermiteMv_le (α : ι →₀ ℕ) : (hermiteMv α).totalDegree ≤ α.degree := by
  rw [hermiteMv_eq, heProd, Finsupp.prod, Finsupp.degree_apply]
  exact (totalDegree_C_mul_le _ _).trans ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun c _ ↦ totalDegree_aeval_he_le c _))

/-- `‖H_α‖₁ ≤ √(α!)`. -/
theorem coeffNorm1_hermiteMv_le (α : ι →₀ ℕ) : coeffNorm1 (hermiteMv α) ≤ √(fact α) := by
  have hs : 0 < √(fact α) := Real.sqrt_pos.2 (fact_pos α)
  rw [hermiteMv_eq, coeffNorm1_C_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs,
    Real.mul_self_sqrt (fact_pos α).le, heProd, fact, Finsupp.prod, Finsupp.prod]
  exact (coeffNorm1_prod_le _ _).trans
    (prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _) fun c _ ↦ coeffNorm1_aeval_he_le c _)

private theorem prod_erase_eq {σ M : Type*} [CommMonoid M] [DecidableEq σ] (g : σ → ℕ → M)
    (ν : σ →₀ ℕ) (i : σ) : (ν.erase i).prod g = ∏ i' ∈ ν.support.erase i, g i' (ν i') := by
  rw [Finsupp.prod, Finsupp.support_erase]
  exact prod_congr rfl fun i' hi' ↦ by rw [Finsupp.erase_ne (ne_of_mem_erase hi')]

/-- `He_{ν_i + 1}(x) = x He_{ν_i}(x) - ν_i He_{ν_i - 1}(x)` inside a Hermite product. -/
private theorem heProd_add_single_one {σ : Type*} (π : σ → ι) (ν : σ →₀ ℕ) (i : σ) :
    heProd π (ν + Finsupp.single i 1) =
      X (π i) * heProd π ν - (ν i : ℝ) • heProd π (ν - Finsupp.single i 1) := by
  simp only [heProd]
  rw [prod_add_single_one (fun _ ↦ aeval_he_zero _), prod_tsub_single_one
    (fun _ ↦ aeval_he_zero _), ← Finsupp.mul_prod_erase' ν i _ (fun _ ↦ aeval_he_zero _),
    he_succ, map_sub, map_mul, Polynomial.aeval_X, map_nsmul, sub_mul, mul_assoc,
    Nat.cast_smul_eq_nsmul, smul_mul_assoc]

private theorem pderiv_heProd [DecidableEq ι] {σ : Type*} (π : σ → ι) (ν : σ →₀ ℕ) (c : ι) :
    pderiv c (heProd π ν) =
      ∑ i ∈ ν.support, if π i = c then (ν i : ℝ) • heProd π (ν - Finsupp.single i 1) else 0 := by
  classical
  rw [heProd, Finsupp.prod, pderiv_prod]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.map_aeval]
  rcases eq_or_ne (π i) c with h | h
  · rw [ite_eq_left h, ← h, pderiv_X_self, smul_eq_mul, mul_one, derivative_he, map_nsmul,
      mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, heProd,
      prod_tsub_single_one (fun _ ↦ aeval_he_zero _), prod_erase_eq, mul_comm]
  · rw [ite_eq_right h, pderiv_X_of_ne h, smul_zero, mul_zero]

/-- The pair sum `e(w) = ∑_c ∑_{j < j'} w_{j,c} w_{j',c} = ½ ∑_c ((∑_j w_{j,c})² - ∑_j w_{j,c}²)`
of vectors `w_j = (w_{j,c})_{c ∈ ι}`, `j ∈ κ`. -/
noncomputable def pairSum (κ ι : Type*) [Fintype κ] [Fintype ι] : MvPolynomial (κ × ι) ℝ :=
  C (1 / 2) * ∑ c : ι, ((∑ j : κ, X (j, c)) ^ 2 - ∑ j : κ, X (j, c) ^ 2)

/-! ### The Hermite product formula -/

private theorem pderiv_truncExp_succ {τ : Type*} (e : MvPolynomial τ ℝ) (M : ℕ) (i : τ) :
    pderiv i (truncExp (M + 1) e) = pderiv i e * truncExp M e := by
  rw [truncExp, map_sum, sum_range_succ', truncExp, mul_sum]
  simp only [Derivation.map_smul, Derivation.leibniz_pow, zero_smul, smul_zero, add_zero,
    add_tsub_cancel_right, smul_eq_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  have h : ((p + 1)! : ℝ)⁻¹ * ((p + 1 : ℕ) : ℝ) = (p ! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, h, mul_smul_comm, mul_comm (pderiv i e)]

private theorem coeff_zero_truncExp {τ : Type*} {e : MvPolynomial τ ℝ}
    (he : constantCoeff e = 0) (M : ℕ) : (truncExp M e).coeff 0 = 1 := by
  rw [← constantCoeff_eq, truncExp, map_sum, sum_range_succ']
  simp [constantCoeff_smul, he]

private theorem pderiv_pairSum [Fintype ι] {κ : Type*} [Fintype κ] (j₀ : κ) (c₀ : ι) :
    pderiv (j₀, c₀) (pairSum κ ι) = ∑ j, X (j, c₀) - X (j₀, c₀) := by
  classical
  simp only [pairSum, pderiv_C_mul, map_sum, map_sub, pderiv_pow, pderiv_X, Pi.single_apply,
    Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _), show 2 - 1 = 1 from rfl, pow_one, pow_one, ← mul_sub, ← mul_assoc,
    Nat.cast_ofNat, ← map_ofNat C 2, ← C_mul, one_div, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]

private theorem fact_mul_coeff_X_mul {τ : Type*} (m : τ →₀ ℕ) (i : τ) (F : MvPolynomial τ ℝ) :
    fact m * (X i * F).coeff m =
      m i * (fact (m - Finsupp.single i 1) * F.coeff (m - Finsupp.single i 1)) := by
  classical
  rw [coeff_X_mul']
  by_cases hi : m i = 0
  · rw [ite_eq_right (by simpa using hi), hi, Nat.cast_zero, mul_zero, zero_mul]
  · rw [ite_eq_left (by simpa using hi), fact_eq_mul_fact_tsub m hi, mul_assoc]

section Product

variable {κ : Type*} [Fintype κ]

/-- The recursion for `α! [w^α] exp(e(w))`, from `∂_{w_{j₀,c₀}} e = ∑_{j ≠ j₀} w_{j,c₀}`. -/
private theorem fact_mul_coeff_truncExp_succ [Fintype ι] (m : κ × ι →₀ ℕ) (j₀ : κ) (c₀ : ι)
    (M : ℕ) :
    fact (m + Finsupp.single (j₀, c₀) 1) *
        (truncExp (M + 1) (pairSum κ ι)).coeff (m + Finsupp.single (j₀, c₀) 1) =
      ∑ j, m (j, c₀) * (fact (m - Finsupp.single (j, c₀) 1) *
        (truncExp M (pairSum κ ι)).coeff (m - Finsupp.single (j, c₀) 1)) -
      m (j₀, c₀) * (fact (m - Finsupp.single (j₀, c₀) 1) *
        (truncExp M (pairSum κ ι)).coeff (m - Finsupp.single (j₀, c₀) 1)) := by
  classical
  calc _ = fact m * (pderiv (j₀, c₀) (truncExp (M + 1) (pairSum κ ι))).coeff m := by
        rw [coeff_pderiv, fact_add_single_one]
        ring
    _ = _ := by
        rw [pderiv_truncExp_succ, pderiv_pairSum, sub_mul, sum_mul,
          MvPolynomial.coeff_sub, coeff_sum, mul_sub, mul_sum]
        simp only [fact_mul_coeff_X_mul]

/-- The recursion for `E[∏_{j,c} He_{ν_{j,c}}(g_c)]`, from Gaussian integration by parts. -/
private theorem expect_heProd_snd_add_single_one [Finite ι] (m : κ × ι →₀ ℕ) (j₀ : κ) (c₀ : ι) :
    expect (heProd Prod.snd (m + Finsupp.single (j₀, c₀) 1)) =
      ∑ j, m (j, c₀) * expect (heProd Prod.snd (m - Finsupp.single (j, c₀) 1)) -
      m (j₀, c₀) * expect (heProd Prod.snd (m - Finsupp.single (j₀, c₀) 1)) := by
  classical
  have := Fintype.ofFinite ι
  rw [heProd_add_single_one, expect_sub, expect_X_mul, pderiv_heProd, expect_sum, expect_smul,
    smul_eq_mul]
  congr 1
  rw [sum_subset (subset_univ _) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi, expect_zero],
    Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [apply_ite expect, expect_smul, expect_zero, smul_eq_mul]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

private theorem expect_heProd_snd_zero [Fintype ι] (M : ℕ) :
    expect (heProd (Prod.snd : κ × ι → ι) 0) =
      fact (0 : κ × ι →₀ ℕ) * (truncExp M (pairSum κ ι)).coeff 0 := by
  rw [heProd_zero, expect_one, coeff_zero_truncExp (by simp [pairSum]), fact,
    Finsupp.prod_zero_index, one_mul]

/-- `E[∏_{j,c} He_{ν_{j,c}}(g_c)] = ν! [w^ν] ∑_{p ≤ M} e(w)ᵖ / p!` for `|ν| ≤ 2M`. -/
private theorem expect_heProd_snd [Fintype ι] (M : ℕ) : ∀ ν : κ × ι →₀ ℕ, ν.degree ≤ 2 * M →
    expect (heProd Prod.snd ν) = fact ν * (truncExp M (pairSum κ ι)).coeff ν := by
  induction M with
  | zero =>
    intro ν hν
    rw [(Finsupp.degree_eq_zero_iff ν).mp (by lia), expect_heProd_snd_zero]
  | succ M ih =>
    intro ν hν
    by_cases hν0 : ν = 0
    · rw [hν0, expect_heProd_snd_zero]
    obtain ⟨⟨j₀, c₀⟩, hc⟩ := Finsupp.ne_iff.mp hν0
    obtain ⟨m, rfl⟩ := exists_eq_add_single_one hc
    rw [expect_heProd_snd_add_single_one, fact_mul_coeff_truncExp_succ]
    have key : ∀ i, (m i : ℝ) * expect (heProd Prod.snd (m - Finsupp.single i 1)) =
        m i * (fact (m - Finsupp.single i 1) *
          (truncExp M (pairSum κ ι)).coeff (m - Finsupp.single i 1)) := by
      intro i
      by_cases hi : m i = 0
      · rw [hi, Nat.cast_zero, zero_mul, zero_mul]
      obtain ⟨m', rfl⟩ := exists_eq_add_single_one hi
      rw [add_tsub_cancel_right, ih m' (by simp only [map_add, Finsupp.degree_single] at hν; lia)]
    simp only [key]

end Product

/-- **The Hermite product formula**: `E[∏_j H_{α_j}(g)] = √(∏_j α_j!) [w^α] exp(e(w))`, the
coefficient of `∏_{j,c} w_{j,c}^{α_{j,c}}` in the exponential of the pair sum, which is truncated
at any order `M` with `∑_j |α_j| ≤ 2M`. -/
theorem expect_prod_hermiteMv [Fintype ι] {κ : Type*} [Fintype κ]
    (α : κ → ι →₀ ℕ) {M : ℕ} (hM : ∑ j, (α j).degree ≤ 2 * M) :
    expect (∏ j, hermiteMv (α j)) =
      (∏ j, √(fact (α j))) *
        (truncExp M (pairSum κ ι)).coeff
          (Finsupp.equivFunOnFinite.symm fun jc : κ × ι ↦ α jc.1 jc.2) := by
  set ν := Finsupp.equivFunOnFinite.symm fun jc : κ × ι ↦ α jc.1 jc.2
  have hν : ∀ jc, ν jc = α jc.1 jc.2 := fun _ ↦ rfl
  have hprod : ∏ j, heProd id (α j) = heProd Prod.snd ν := by
    simp only [heProd_eq_prod, hν, id, Fintype.prod_prod_type]
  have hfact : fact ν = ∏ j, fact (α j) := by
    simp only [fact_eq_prod, hν, Fintype.prod_prod_type]
  have hdeg : ν.degree = ∑ j, (α j).degree := by
    simp only [Finsupp.degree_eq_sum, hν, Fintype.sum_prod_type]
  simp only [hermiteMv_eq]
  rw [prod_mul_distrib, ← map_prod, hprod, expect_C_mul, expect_heProd_snd M ν (hdeg ▸ hM),
    ← mul_assoc, hfact, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (fact_pos _)).ne',
    Real.mul_self_sqrt (fact_pos _).le]

/-! ### Orthonormality -/

private theorem pderiv_heProd_id (ν : ι →₀ ℕ) (c : ι) :
    pderiv c (heProd id ν) = (ν c : ℝ) • heProd id (ν - Finsupp.single c 1) := by
  classical
  rw [pderiv_heProd]
  simp only [id, sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_smul]
  · rfl

/-- `E[He_{μ + e_c} He_β] = β_c E[He_μ He_{β - e_c}]`. -/
private theorem expect_heProd_add_single_one_mul (μ β : ι →₀ ℕ) (c : ι) :
    expect (heProd id (μ + Finsupp.single c 1) * heProd id β) =
      (β c : ℝ) * expect (heProd id μ * heProd id (β - Finsupp.single c 1)) := by
  rw [heProd_add_single_one, sub_mul, expect_sub, mul_assoc, id, expect_X_mul, pderiv_mul,
    pderiv_heProd_id, pderiv_heProd_id, smul_mul_assoc, mul_smul_comm, expect_add, expect_smul,
    expect_smul]
  simp only [smul_eq_mul]
  ring

/-- `E[He_α He_β] = [α = β] α!` for the unnormalized Hermite polynomials. -/
private theorem expect_heProd_mul [DecidableEq ι] (n : ℕ) :
    ∀ α β : ι →₀ ℕ, α.degree = n →
      expect (heProd id α * heProd id β) = if α = β then fact α else 0 := by
  induction n with
  | zero =>
    intro α β hα
    rw [(Finsupp.degree_eq_zero_iff α).mp hα, heProd_zero, one_mul]
    by_cases hβ : β = 0
    · rw [hβ, heProd_zero, expect_one, ite_eq_left rfl, fact, Finsupp.prod_zero_index]
    obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hβ
    obtain ⟨μ, rfl⟩ := exists_eq_add_single_one hc
    rw [← mul_one (heProd id _), ← heProd_zero id, expect_heProd_add_single_one_mul,
      ite_eq_right (Ne.symm hβ), Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro α β hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp at hα
    obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hα0
    obtain ⟨μ, rfl⟩ := exists_eq_add_single_one hc
    have hμ : μ.degree = n := by
      rw [map_add, Finsupp.degree_single] at hα
      lia
    rw [expect_heProd_add_single_one_mul, ih μ _ hμ]
    by_cases hβc : β c = 0
    · rw [hβc, Nat.cast_zero, zero_mul, ite_eq_right]
      rintro rfl
      simp at hβc
    obtain ⟨β, rfl⟩ := exists_eq_add_single_one hβc
    simp only [add_tsub_cancel_right, add_left_inj, Finsupp.add_apply, Finsupp.single_eq_same]
    split_ifs with h
    · rw [h, fact_add_single_one, Nat.cast_succ]
    · rw [mul_zero]

/-- **Orthonormality** of the Hermite polynomials: `E[H_α H_β] = [α = β]`. -/
theorem expect_hermiteMv_mul [DecidableEq ι] (α β : ι →₀ ℕ) :
    expect (hermiteMv α * hermiteMv β) = if α = β then 1 else 0 := by
  rw [hermiteMv_eq, hermiteMv_eq, mul_mul_mul_comm, ← map_mul, expect_C_mul,
    expect_heProd_mul _ α β rfl]
  split_ifs with h
  · rw [h, ← mul_inv, Real.mul_self_sqrt (fact_pos β).le, inv_mul_cancel₀ (fact_pos β).ne']
  · rw [mul_zero]

/-! ### Expectations in the Hermite basis -/

/-- `E[H_α] = [α = 0]`. -/
theorem expect_hermiteMv [DecidableEq ι] (α : ι →₀ ℕ) :
    expect (hermiteMv α) = if α = 0 then 1 else 0 := by
  rw [← mul_one (hermiteMv α), ← hermiteMv_zero, expect_hermiteMv_mul]

section Basis

variable {R : Type*} [CommRing R] [Algebra ℝ R]

private theorem expect_C_mul_hermiteMv_mul [DecidableEq ι] (u v : R) (α β : ι →₀ ℕ) :
    expect (C u * (hermiteMv α).map (algebraMap ℝ R) *
        (C v * (hermiteMv β).map (algebraMap ℝ R))) = if α = β then u * v else 0 := by
  rw [mul_mul_mul_comm, ← C_mul, ← map_mul, expect_C_mul, expect_map, expect_hermiteMv_mul]
  split_ifs <;> simp

/-- `E[(∑_j u_j H_{m_j}) (∑_{j'} v_{j'} H_{m'_{j'}})] = ∑_{j, j'} [m_j = m'_{j'}] u_j v_{j'}`. -/
theorem expect_sum_C_mul_hermiteMv_mul_sum [DecidableEq ι] {κ κ' : Type*} (s : Finset κ)
    (t : Finset κ') (u : κ → R) (v : κ' → R) (m : κ → ι →₀ ℕ) (m' : κ' → ι →₀ ℕ) :
    expect ((∑ j ∈ s, C (u j) * (hermiteMv (m j)).map (algebraMap ℝ R)) *
        ∑ j' ∈ t, C (v j') * (hermiteMv (m' j')).map (algebraMap ℝ R)) =
      ∑ j ∈ s, ∑ j' ∈ t, if m j = m' j' then u j * v j' else 0 := by
  rw [sum_mul_sum, expect_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [expect_sum]
  exact sum_congr rfl fun j' _ ↦ expect_C_mul_hermiteMv_mul _ _ _ _

/-- The mean in the Hermite basis: `E[f(g)] = a_0` for `f = ∑_{α ∈ A} a_α H_α`, where `a_0 = 0`
if `0 ∉ A`. -/
theorem expect_sum_C_mul_hermiteMv [DecidableEq ι] (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    expect (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) =
      if 0 ∈ A then a 0 else 0 := by
  rw [expect_sum]
  simp only [expect_C_mul, expect_map, expect_hermiteMv, apply_ite (algebraMap ℝ R), map_one,
    map_zero, mul_ite, mul_one, mul_zero]
  exact sum_ite_eq' A 0 a

/-- **Parseval's identity** in the Hermite basis: `E[f(g)²] = ∑_α a_α²` for
`f = ∑_{α ∈ A} a_α H_α`. -/
theorem expect_sum_C_mul_hermiteMv_sq (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    expect ((∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ 2) =
      ∑ α ∈ A, a α ^ 2 := by
  classical
  rw [sq, expect_sum_C_mul_hermiteMv_mul_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [sum_ite_eq A α, ite_eq_left hα, sq]

/-- The variance in the Hermite basis: `E[f(g)²] - E[f(g)]² = ∑_{α ≠ 0} a_α²` for
`f = ∑_{α ∈ A} a_α H_α`. -/
theorem expect_sum_C_mul_hermiteMv_sq_sub_sq [DecidableEq ι] (A : Finset (ι →₀ ℕ))
    (a : (ι →₀ ℕ) → R) :
    expect ((∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ 2) -
        expect (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ 2 =
      ∑ α ∈ A with α ≠ 0, a α ^ 2 := by
  rw [expect_sum_C_mul_hermiteMv_sq, expect_sum_C_mul_hermiteMv, filter_ne' A 0]
  split_ifs with h
  · rw [sum_erase_eq_sub h]
  · rw [erase_eq_of_notMem h, zero_pow two_ne_zero, sub_zero]

end Basis

/-! ### Every polynomial in the Hermite basis -/

private theorem he_mem_span (k : ℕ) : he k ∈ Submodule.span ℝ (Set.range hermite) := by
  have h : he k = √(k ! : ℝ) • hermite k := by
    rw [hermite_eq_C_mul_he, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ (by positivity), Polynomial.C_1, one_mul]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- `x h_k = (He_{k+1} + k He_{k-1}) / √(k!)` is a combination of Hermite polynomials. -/
private theorem X_mul_mem_span {p : Polynomial ℝ} (hp : p ∈ Submodule.span ℝ (Set.range hermite)) :
    Polynomial.X * p ∈ Submodule.span ℝ (Set.range hermite) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h : Polynomial.X * hermite k =
        (√(k ! : ℝ))⁻¹ • (he (k + 1) + (k : ℝ) • he (k - 1)) := by
      rw [he_succ, Nat.cast_smul_eq_nsmul, sub_add_cancel, Polynomial.smul_eq_C_mul,
        hermite_eq_C_mul_he, mul_left_comm]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (he_mem_span _)
      (Submodule.smul_mem _ _ (he_mem_span _)))
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

private theorem X_pow_mem_span (k : ℕ) :
    (Polynomial.X ^ k : Polynomial ℝ) ∈ Submodule.span ℝ (Set.range hermite) := by
  induction k with
  | zero =>
    rw [pow_zero, ← hermite_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  | succ k ih =>
    rw [pow_succ']
    exact X_mul_mem_span ih

private theorem X_pow_mem_span_aeval (c : ι) (k : ℕ) :
    (X c : MvPolynomial ι ℝ) ^ k ∈ Submodule.span ℝ
      (Set.range fun j ↦ Polynomial.aeval (X c : MvPolynomial ι ℝ) (hermite j)) := by
  have h := Submodule.mem_map_of_mem
    (f := (Polynomial.aeval (X c : MvPolynomial ι ℝ)).toLinearMap) (X_pow_mem_span k)
  rw [Submodule.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

private theorem monomial_mem_span [Finite ι] (β : ι →₀ ℕ) :
    monomial β (1 : ℝ) ∈ Submodule.span ℝ (Set.range (hermiteMv (ι := ι))) := by
  classical
  have := Fintype.ofFinite ι
  choose T hT using fun c ↦
    Finsupp.mem_span_range_iff_exists_finsupp.1 (X_pow_mem_span_aeval c (β c))
  have h : monomial β (1 : ℝ) =
      ∏ c, ∑ j ∈ (T c).support, T c j • Polynomial.aeval (X c : MvPolynomial ι ℝ) (hermite j) := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    exact prod_congr rfl fun c _ ↦ (hT c).symm
  rw [h, prod_univ_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [prod_congr rfl fun c _ ↦ smul_eq_C_mul _ _, prod_mul_distrib, ← map_prod, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨Finsupp.equivFunOnFinite.symm p, hermiteMv_eq_prod _⟩)

/-- **The Hermite expansion**: every polynomial `W(g)` on Gaussian space, with coefficients in an
`ℝ`-algebra, is a finite combination `∑_α w_α H_α(g)` of Hermite polynomials. -/
theorem exists_eq_sum_hermiteMv [Finite ι] {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : MvPolynomial ι R) :
    ∃ w : (ι →₀ ℕ) →₀ R, W = w.sum fun α r ↦ C r * (hermiteMv α).map (algebraMap ℝ R) := by
  set S := Set.range fun α ↦ (hermiteMv α).map (algebraMap ℝ R)
  have hmap : ∀ F : MvPolynomial ι ℝ, F ∈ Submodule.span ℝ (Set.range (hermiteMv (ι := ι))) →
      F.map (algebraMap ℝ R) ∈ Submodule.span R S := fun F hF ↦ by
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      exact Submodule.subset_span ⟨α, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hx
  have hW : W ∈ Submodule.span R S := by
    induction W using MvPolynomial.induction_on' with
    | monomial β r =>
      have h := hmap _ (monomial_mem_span β)
      rw [map_monomial, map_one] at h
      have e : monomial β r = r • monomial β (1 : R) := by rw [smul_monomial, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ h
    | add F G hF hG => exact Submodule.add_mem _ hF hG
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hW
  exact ⟨w, by simp only [← hw, smul_eq_C_mul]⟩

/-- The Gaussian expectation of a square is a sum of squares: `E[W(g)²] = ∑_α w_α²` for the
Hermite coefficients `w_α` of `W`. -/
theorem isSumSq_expect_sq [Finite ι] {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : MvPolynomial ι R) : IsSumSq (expect (W ^ 2)) := by
  obtain ⟨w, rfl⟩ := exists_eq_sum_hermiteMv W
  rw [Finsupp.sum, expect_sum_C_mul_hermiteMv_sq]
  exact IsSumSq.sum_sq _ _

end Gaussian

end SoS
