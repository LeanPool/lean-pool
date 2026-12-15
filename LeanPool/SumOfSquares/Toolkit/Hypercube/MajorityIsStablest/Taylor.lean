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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Bernstein
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor expansion of tensor Bernstein polynomials along segments

For the one-bit inequality, the tensor Bernstein polynomial `P` is expanded along the segments
`z ↦ (A + z d, B + z e)`, `z ∈ [0, 1]`, as polynomials in `z` (`SoS.MIS.line`), with the Taylor
remainder of order four written with the formal integral `𝒥(p) = ∫₀¹ p(z) dz`
(`SoS.Beta.integral`).

* Taylor's formula with integral remainder for polynomials over an `ℝ`-algebra
  (`SoS.MIS.taylor_three`): `g(1) = g(0) + g'(0) + g''(0)/2 + g'''(0)/6 + 𝒥((1 - z)³ g''''(z))/6`,
  by integration by parts.
* The derivatives along a segment (`SoS.MIS.iterate_derivative_tensor_line`):
  `(d/dz)ⁱ P(A + z d, B + z e) = ∑ⱼ C(i, j) dʲ eⁱ⁻ʲ L⁻ⁱ (∂ʲ_t ∂ⁱ⁻ʲ_u P)(A + z d, B + z e)`.
* `𝒥(w) ≥ 0` for a real polynomial `w ≥ 0` on `[0, 1]` (`SoS.MIS.integral_nonneg`).
* On the segment between endpoints `x₊, x₋` of the box, `A ± z u` is the convex combination
  `((1 ± z)/2) x₊ + ((1 ∓ z)/2) x₋`; expanding the Bernstein basis polynomials there into
  products of the endpoint constraints with coefficients `𝒥(w · (1 ± z)ⁱ (1 ∓ z)ʲ ⋯) ≥ 0` proves
  `𝒥(w B_{m,k}(A + z εu) B_{m',l}(B + z ε'v)) ≥ 0` from the eight endpoint constraints, given in
  degree `1` with size `s`, in degree `m + m'`, with at most eight hypotheses in each term of the
  proof, and size `C(m, k) C(m', l) 𝒥(w) (s/L)^{m+m'}` (`SoS.Derives.integral_bern_mul_bern`).
-/

@[expose] public section

namespace SoS

namespace MIS

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The segment `z ↦ p + z d` as a polynomial in `z`. -/
noncomputable def line (p d : R) : Polynomial R := Polynomial.C p + Polynomial.X * Polynomial.C d

omit [Algebra ℝ R] in
theorem eval_line (p d z : R) : (line p d).eval z = p + z * d := by
  simp only [line, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

section

open Polynomial

/-- One integration by parts: `𝒥((1 - z)ⁿ⁺¹ f') = -f(0) + (n + 1) 𝒥((1 - z)ⁿ f)`. -/
private theorem integral_one_sub_X_pow_mul_derivative (n : ℕ) (f : R[X]) :
    Beta.integral ((1 - X) ^ (n + 1) * derivative f) =
      -f.eval 0 + ((n : R) + 1) * Beta.integral ((1 - X) ^ n * f) := by
  have h : derivative ((1 - X : R[X]) ^ (n + 1)) * f =
      C (-((n : R) + 1)) * ((1 - X) ^ n * f) := by
    rw [derivative_pow]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, add_tsub_cancel_right,
      derivative_sub, derivative_one, derivative_X, zero_sub, map_neg]
    ring
  rw [Beta.integral_mul_derivative, h, Beta.integral_C_mul]
  simp only [eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (Nat.succ_ne_zero n),
    zero_mul, sub_zero, one_pow, one_mul]
  ring

/-- The chain rule for a real polynomial evaluated at a polynomial. -/
private theorem derivative_aeval (f : ℝ[X]) (q : R[X]) :
    derivative (aeval q f) = aeval q (derivative f) * derivative q := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, derivative_add, hp, hr, derivative_add, map_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, derivative_mul, derivative_pow]
    simp only [Polynomial.algebraMap_apply, derivative_C, zero_mul, map_natCast, zero_add,
      map_mul]
    ring

private theorem derivative_aff_line (a L : ℝ) (p d : R) :
    derivative (aff a L (line p d)) = C (algebraMap ℝ R L⁻¹ * d) := by
  simp [aff, line, Polynomial.algebraMap_apply]

private theorem iterate_derivative_bernD_line (i j N k : ℕ) (a L : ℝ) (p d : R) :
    derivative^[i] (bernD j N k a L (line p d)) =
      C ((algebraMap ℝ R L⁻¹ * d) ^ i) * bernD (j + i) N k a L (line p d) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, bernD, derivative_aeval,
      derivative_aff_line, ← Function.iterate_succ_apply' derivative, ← bernD, ← Nat.add_succ]
    simp only [map_mul, map_pow]
    ring

/-- `𝒥(w) = ∫₀¹ w(z) dz` for a real polynomial `w`. -/
private theorem integral_eq_intervalIntegral (w : ℝ[X]) :
    Beta.integral w = ∫ z in (0 : ℝ)..1, w.eval z := by
  conv_lhs => rw [w.as_sum_range_C_mul_X_pow]
  simp_rw [eval_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum (f := fun i z ↦ w.coeff i * z ^ i) fun i _ ↦
    (continuous_const.mul (continuous_pow i)).intervalIntegrable 0 1, Beta.integral_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Beta.integral_C_mul, Beta.integral_X_pow, intervalIntegral.integral_const_mul, integral_pow]
  simp

end

/-- **Taylor's formula** with integral remainder of order four, for polynomials over an
`ℝ`-algebra. -/
theorem taylor_three (g : Polynomial R) :
    g.eval 1 = g.eval 0 + (Polynomial.derivative g).eval 0 +
      (2 : ℝ)⁻¹ • (Polynomial.derivative^[2] g).eval 0 +
      (6 : ℝ)⁻¹ • (Polynomial.derivative^[3] g).eval 0 +
      (6 : ℝ)⁻¹ • Beta.integral ((1 - Polynomial.X) ^ 3 * Polynomial.derivative^[4] g) := by
  open Polynomial in
  have h3 : Beta.integral ((1 - X) ^ 3 * derivative^[4] g) = -(derivative^[3] g).eval 0 +
      (((2 : ℕ) : R) + 1) * Beta.integral ((1 - X) ^ 2 * derivative^[3] g) :=
    integral_one_sub_X_pow_mul_derivative 2 _
  open Polynomial in
  have h2 : Beta.integral ((1 - X) ^ 2 * derivative^[3] g) = -(derivative^[2] g).eval 0 +
      (((1 : ℕ) : R) + 1) * Beta.integral ((1 - X) ^ 1 * derivative^[2] g) :=
    integral_one_sub_X_pow_mul_derivative 1 _
  open Polynomial in
  have h1 : Beta.integral ((1 - X) ^ 1 * derivative^[2] g) = -(derivative g).eval 0 +
      (((0 : ℕ) : R) + 1) * Beta.integral ((1 - X) ^ 0 * derivative g) :=
    integral_one_sub_X_pow_mul_derivative 0 _
  have h6 : algebraMap ℝ R 6⁻¹ * 6 = 1 := by
    rw [← map_ofNat (algebraMap ℝ R) 6, ← map_mul]
    norm_num
  have h2' : algebraMap ℝ R 2⁻¹ = 3 * algebraMap ℝ R 6⁻¹ := by
    rw [← map_ofNat (algebraMap ℝ R) 3, ← map_mul]
    norm_num
  rw [h3, h2, h1, pow_zero, one_mul, Beta.integral_derivative, Algebra.smul_def,
    Algebra.smul_def, Algebra.smul_def]
  linear_combination (-(g.eval 1 - g.eval 0 - (Polynomial.derivative g).eval 0)) * h6 -
    (Polynomial.derivative^[2] g).eval 0 * h2'

/-- The `i`-th derivative of a tensor Bernstein polynomial along a segment. -/
theorem iterate_derivative_tensor_line (i N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (p d p' d' : R) :
    Polynomial.derivative^[i] (tensor N N c a L (line p d) (line p' d')) =
      ∑ j ∈ range (i + 1), Polynomial.C ((i.choose j : R) * algebraMap ℝ R (L⁻¹ ^ i) *
        d ^ j * d' ^ (i - j)) * tensorD j (i - j) N c a L (line p d) (line p' d') := by
  simp_rw [tensor, tensorD, mul_sum, Polynomial.iterate_derivative_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.algebraMap_apply, Polynomial.iterate_derivative_C_mul,
    mul_comm (bern N k a L _), Polynomial.iterate_derivative_mul, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : algebraMap ℝ R (L⁻¹ ^ i) =
      algebraMap ℝ R L⁻¹ ^ j * algebraMap ℝ R L⁻¹ ^ (i - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hji, map_pow]
  rw [show bern N k a L (line p d) = bernD 0 N k a L (line p d) from rfl,
    show bern N l a L (line p' d') = bernD 0 N l a L (line p' d') from rfl,
    iterate_derivative_bernD_line, iterate_derivative_bernD_line, zero_add, zero_add, e,
    nsmul_eq_mul]
  simp only [map_mul, map_pow, map_natCast]
  ring

theorem eval_tensorD_line (i j N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (p d p' d' z : R) :
    (tensorD i j N c a L (line p d) (line p' d')).eval z =
      tensorD i j N c a L (p + z * d) (p' + z * d') := by
  simpa [eval_line] using
    map_tensorD ((Polynomial.aeval z).restrictScalars ℝ) i j N c a L (line p d) (line p' d')

theorem eval_tensor_line (N M : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (p d p' d' z : R) :
    (tensor N M c a L (line p d) (line p' d')).eval z =
      tensor N M c a L (p + z * d) (p' + z * d') := by
  simpa [eval_line] using
    map_tensor ((Polynomial.aeval z).restrictScalars ℝ) N M c a L (line p d) (line p' d')

theorem integral_nonneg {w : Polynomial ℝ} (hw : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w.eval z) :
    0 ≤ Beta.integral w := by
  rw [integral_eq_intervalIntegral]
  exact intervalIntegral.integral_nonneg zero_le_one hw

theorem integral_map (w : Polynomial ℝ) :
    Beta.integral (w.map (algebraMap ℝ R)) = algebraMap ℝ R (Beta.integral w) := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, Beta.integral_add, Beta.integral_add, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Beta.integral_monomial, Beta.integral_monomial, smul_eq_mul,
      map_mul, Algebra.smul_def]

end MIS

/-! ### Decompositions into products of endpoint constraints -/

namespace MIS

open Finset

variable {σ : Type*} {A : System σ}

/-- A decomposition `F = ∑ₜ gₜ(z) Tₜ` of a polynomial in `z` over `ℝ[σ]`, with real polynomials
`gₜ ≥ 0` on `[0, 1]` summing to `f` and proofs of the `Tₜ` of degree `k`, with `q` hypotheses in
each term of the proof, and size `Z`. -/
private def Decomp (A : System σ) (k q : ℕ) (Z : ℝ) (f : Polynomial ℝ)
    (F : Polynomial (MvPolynomial σ ℝ)) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (g : ι → Polynomial ℝ) (T : ι → MvPolynomial σ ℝ),
    (∀ t ∈ s, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (g t).eval z) ∧ (∀ t ∈ s, Derives A k q Z (T t)) ∧
      ∑ t ∈ s, g t = f ∧
        ∑ t ∈ s, (g t).map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C (T t) = F

private theorem Decomp.mono {k k' q q' : ℕ} {Z Z' : ℝ} {f f' : Polynomial ℝ}
    {F F' : Polynomial (MvPolynomial σ ℝ)} (h : Decomp A k q Z f F) (hk : k ≤ k') (hq : q ≤ q')
    (hZ : Z ≤ Z') (hf : f = f') (hF : F = F') : Decomp A k' q' Z' f' F' := by
  obtain ⟨ι, s, g, T, hg, hT, rfl, rfl⟩ := h
  subst hf hF
  exact ⟨ι, s, g, T, hg, fun t ht ↦ ((hT t ht).mono hk hZ).mono_width hq, rfl, rfl⟩

private theorem Decomp.mul {k₁ k₂ q₁ q₂ : ℕ} {Z₁ Z₂ : ℝ} {f₁ f₂ : Polynomial ℝ}
    {F₁ F₂ : Polynomial (MvPolynomial σ ℝ)} (h₁ : Decomp A k₁ q₁ Z₁ f₁ F₁)
    (h₂ : Decomp A k₂ q₂ Z₂ f₂ F₂) :
    Decomp A (k₁ + k₂) (q₁ + q₂) (Z₁ * Z₂) (f₁ * f₂) (F₁ * F₂) := by
  obtain ⟨ι, s, g, T, hg, hT, rfl, rfl⟩ := h₁
  obtain ⟨ι', s', g', T', hg', hT', rfl, rfl⟩ := h₂
  refine ⟨ι × ι', s ×ˢ s', fun t ↦ g t.1 * g' t.2, fun t ↦ T t.1 * T' t.2,
    fun t ht z hz ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [mem_product] at ht
    rw [Polynomial.eval_mul]
    exact mul_nonneg (hg _ ht.1 z hz) (hg' _ ht.2 z hz)
  · rw [mem_product] at ht
    exact (hT _ ht.1).mul (hT' _ ht.2)
  · rw [sum_mul_sum, sum_product]
  · rw [sum_mul_sum, sum_product]
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun t' _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.C_mul]
    ring

private theorem decomp_const {c : ℝ} (hc : 0 ≤ c) :
    Decomp A 0 0 1 (Polynomial.C c) (Polynomial.C (MvPolynomial.C c)) := by
  refine ⟨Unit, {()}, fun _ ↦ Polynomial.C c, fun _ ↦ 1, fun _ _ z _ ↦ ?_,
    fun _ _ ↦ Derives.one A, sum_singleton _ _, ?_⟩
  · simpa using hc
  · simp [MvPolynomial.algebraMap_eq]

/-- The binomial expansion of `(λ u + λ' v)ⁿ`. -/
private theorem decomp_pow {lam lam' : Polynomial ℝ} (hlam : ∀ z ∈ Set.Icc
    (0 : ℝ) 1, 0 ≤ lam.eval z)
    (hlam' : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam'.eval z) {u v : MvPolynomial σ ℝ} {Z : ℝ}
    (hu : Derives A 1 1 Z u) (hv : Derives A 1 1 Z v) (n : ℕ) :
    Decomp A n 2 (Z ^ n) ((lam + lam') ^ n)
      ((lam.map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C u +
        lam'.map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C v) ^ n) := by
  refine ⟨ℕ, range (n + 1), fun i ↦ lam ^ i * lam' ^ (n - i) * (n.choose i : Polynomial ℝ),
    fun i ↦ u ^ i * v ^ (n - i), fun i _ z hz ↦ ?_, fun i hi ↦ ?_, (add_pow _ _ _).symm, ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hlam z hz) _) (pow_nonneg (hlam' z hz) _))
      (Nat.cast_nonneg _)
  · have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (((hu.pow i).mul (hv.pow (n - i))).mono (by omega) (le_of_eq ?_)).mono_width
      (by omega)
    rw [← pow_add, Nat.add_sub_cancel' hin]
  · rw [add_pow]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.C_mul,
      Polynomial.C_pow, mul_pow]
    ring

/-- Integrating a decomposition against `w ≥ 0`. -/
private theorem derives_integral {k q : ℕ} {Z : ℝ} {f : Polynomial ℝ}
    {F : Polynomial (MvPolynomial σ ℝ)} (h : Decomp A k q Z f F) {w : Polynomial ℝ}
    (hw : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w.eval z) :
    Derives A k q (Beta.integral (w * f) * Z)
      (Beta.integral (w.map (algebraMap ℝ (MvPolynomial σ ℝ)) * F)) := by
  obtain ⟨ι, s, g, T, hg, hT, rfl, rfl⟩ := h
  have e : Beta.integral (w.map (algebraMap ℝ (MvPolynomial σ ℝ)) *
      ∑ t ∈ s, (g t).map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C (T t)) =
      ∑ t ∈ s, MvPolynomial.C (Beta.integral (w * g t)) * T t := by
    rw [mul_sum, Beta.integral_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [show w.map (algebraMap ℝ (MvPolynomial σ ℝ)) *
        ((g t).map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C (T t)) =
        Polynomial.C (T t) * (w * g t).map (algebraMap ℝ (MvPolynomial σ ℝ)) by
      rw [Polynomial.map_mul]; ring, Beta.integral_C_mul, integral_map,
      MvPolynomial.algebraMap_eq, mul_comm]
  rw [e, mul_sum, Beta.integral_sum, sum_mul]
  exact Derives.sum s fun t ht ↦ (hT t ht).C_mul (integral_nonneg fun z hz ↦ by
    rw [Polynomial.eval_mul]; exact mul_nonneg (hw z hz) (hg t ht z hz))

/-- The weight `(1 + ε z)/2` of the endpoint `x₊` on the segment `A + z εu`. -/
private noncomputable def weight (ε : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 2) + Polynomial.C (ε / 2) * Polynomial.X

private theorem weight_add (ε : ℝ) : weight ε + weight (-ε) = 1 := by
  rw [weight, weight, neg_div, map_neg, show (1 : Polynomial ℝ) =
    Polynomial.C (1 / 2) + Polynomial.C (1 / 2) by rw [← Polynomial.C_add]; norm_num]
  ring

private theorem weight_nonneg {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (weight ε).eval z := by
  intro z hz
  simp only [weight, one_div, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X]
  rcases hε with rfl | rfl <;> linarith [hz.1, hz.2]

private theorem aff_add {S : Type*} [CommRing S] [Algebra ℝ S] (a L : ℝ) {lam lam' : S}
    (h : lam + lam' = 1) (u v : S) :
    aff a L (lam * u + lam' * v) = lam * aff a L u + lam' * aff a L v := by
  unfold aff
  linear_combination (algebraMap ℝ S L⁻¹ * algebraMap ℝ S a) * h

private theorem aff_C (a L : ℝ) (x : MvPolynomial σ ℝ) :
    aff a L (Polynomial.C x) = Polynomial.C (aff a L x) := by
  simp [aff, Polynomial.algebraMap_apply]

private theorem line_eq (xp xm : MvPolynomial σ ℝ) (ε : ℝ) :
    line (MvPolynomial.C (1 / 2) * (xp + xm)) (MvPolynomial.C (ε / 2) * (xp - xm)) =
      (weight ε).map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C xp +
        (weight (-ε)).map (algebraMap ℝ (MvPolynomial σ ℝ)) * Polynomial.C xm := by
  simp only [line, weight, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, MvPolynomial.algebraMap_eq, neg_div, map_neg, Polynomial.map_neg, map_mul,
    map_add, map_sub]
  ring

private theorem derives_aff {x : MvPolynomial σ ℝ} {a L s : ℝ} (hL : 0 < L)
    (hx : Derives A 1 1 s (x - MvPolynomial.C a)) : Derives A 1 1 (s / L) (aff a L x) := by
  have h := hx.C_mul (inv_nonneg.2 hL.le)
  rw [inv_mul_eq_div] at h
  simpa [aff, MvPolynomial.algebraMap_eq] using h

private theorem derives_one_sub_aff {x : MvPolynomial σ ℝ} {a L s : ℝ} (hL : 0 < L)
    (hx : Derives A 1 1 s (MvPolynomial.C (a + L) - x)) :
    Derives A 1 1 (s / L) (1 - aff a L x) := by
  have h := hx.C_mul (inv_nonneg.2 hL.le)
  rw [inv_mul_eq_div] at h
  refine h.congr ?_
  have hCL : MvPolynomial.C L⁻¹ * MvPolynomial.C L = (1 : MvPolynomial σ ℝ) := by
    rw [← map_mul, inv_mul_cancel₀ hL.ne', map_one]
  simp only [aff, MvPolynomial.algebraMap_eq, map_add]
  linear_combination hCL

/-- A Bernstein basis polynomial on the segment between two endpoints of the box. -/
private theorem decomp_bern {xp xm : MvPolynomial σ ℝ} {a L s : ℝ} (hL : 0 < L)
    (hxp : Derives A 1 1 s (xp - MvPolynomial.C a))
    (hxp' : Derives A 1 1 s (MvPolynomial.C (a + L) - xp))
    (hxm : Derives A 1 1 s (xm - MvPolynomial.C a))
    (hxm' : Derives A 1 1 s (MvPolynomial.C (a + L) - xm)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {m k : ℕ} (hk : k ≤ m) :
    Decomp A m 4 ((s / L) ^ m) (Polynomial.C (m.choose k : ℝ))
      (bern m k a L (line (MvPolynomial.C (1 / 2) * (xp + xm))
        (MvPolynomial.C (ε / 2) * (xp - xm)))) := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  have h₁ := decomp_pow (A := A) (weight_nonneg hε) (weight_nonneg hε') (derives_aff hL hxp)
    (derives_aff hL hxm) k
  have h₂ := decomp_pow (A := A) (weight_nonneg hε) (weight_nonneg hε')
    (derives_one_sub_aff hL hxp') (derives_one_sub_aff hL hxm') (m - k)
  have hsum : (weight ε).map (algebraMap ℝ (MvPolynomial σ ℝ)) +
      (weight (-ε)).map (algebraMap ℝ (MvPolynomial σ ℝ)) = 1 := by
    rw [← Polynomial.map_add, weight_add, Polynomial.map_one]
  refine ((decomp_const (A := A) (Nat.cast_nonneg (m.choose k))).mul h₁ |>.mul h₂).mono
    (by omega) le_rfl (le_of_eq ?_) ?_ ?_
  · rw [one_mul, ← pow_add, Nat.add_sub_cancel' hk]
  · simp only [weight_add, one_pow, mul_one]
  · rw [bern_eq, line_eq, aff_add a L hsum, aff_C, aff_C]
    congr 2
    rw [map_sub, map_sub, map_one]
    linear_combination hsum

end MIS

namespace Derives

open MvPolynomial MIS

variable {σ : Type*} {A : System σ}

/-- On segments between endpoints of the box, `𝒥(w B_{m,k}(A + z εu) B_{m',l}(B + z ε'v)) ≥ 0`,
for a real polynomial `w ≥ 0` on `[0, 1]`, signs `ε, ε' = ±1`, `A = (x₊ + x₋)/2`,
`u = (x₊ - x₋)/2`, `B = (y₊ + y₋)/2`, and `v = (y₊ - y₋)/2`, from proofs of the eight endpoint
constraints of degree `1` with at most one hypothesis in each term of the proof and size `s`. -/
theorem integral_bern_mul_bern {xp xm yp ym : MvPolynomial σ ℝ} {a L s : ℝ} (hL : 0 < L)
    (hxp : Derives A 1 1 s (xp - C a)) (hxp' : Derives A 1 1 s (C (a + L) - xp))
    (hxm : Derives A 1 1 s (xm - C a)) (hxm' : Derives A 1 1 s (C (a + L) - xm))
    (hyp : Derives A 1 1 s (yp - C a)) (hyp' : Derives A 1 1 s (C (a + L) - yp))
    (hym : Derives A 1 1 s (ym - C a)) (hym' : Derives A 1 1 s (C (a + L) - ym))
    {w : Polynomial ℝ} (hw : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w.eval z) {ε ε' : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) {m k m' l : ℕ} (hk : k ≤ m) (hl : l ≤ m') :
    Derives A (m + m') 8 (m.choose k * m'.choose l * Beta.integral w * (s / L) ^ (m + m'))
      (Beta.integral (w.map (algebraMap ℝ (MvPolynomial σ ℝ)) *
        (MIS.bern m k a L (line (C (1 / 2) * (xp + xm)) (C (ε / 2) * (xp - xm))) *
          MIS.bern m' l a L (line (C (1 / 2) * (yp + ym)) (C (ε' / 2) * (yp - ym)))))) := by
  have h := derives_integral ((decomp_bern hL hxp hxp' hxm hxm' hε hk).mul
    (decomp_bern hL hyp hyp' hym hym' hε' hl)) hw
  refine (h.mono le_rfl (le_of_eq ?_)).mono_width (by norm_num)
  rw [← Polynomial.C_mul, mul_comm w, Beta.integral_C_mul, pow_add]

end Derives

end SoS
