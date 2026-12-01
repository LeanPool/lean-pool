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
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Certificate.Endpoints

/-!
# The certificate for Gaussian hypercontractivity

For `s` functions `f_i = ∑_{α ∈ A} a_{i,α} H_α` on Gaussian space with indeterminate Hermite
coefficients and `(2s - 1) ρ² ≤ 1`, `∏_i ∑_α a_{i,α}² - E[∏_i (U_ρ f_i)²]` is a sum of squares in
the coefficients (`SoS.Gaussian.isSumSq_hypercontractive`).

The proof uses polynomials in `2s` vectors of auxiliary variables `x_i, y_i` indexed by `ι` and
the contraction `T(F) = ∑_{k, l ∈ A^s} √(k! l!) a_k a_l [x^k y^l] F` (`Certificate/Contraction`).
* *Endpoints* (`Certificate/Endpoints`): the difference is `T(exp(A₀) - exp(B))` for
  `A₀ = ∑_{i,c} x_{i,c} y_{i,c}` and `B = ρ² e`, with `e` the pair sum of all `2s` vectors, by the
  Hermite product formula.
* *Interpolation*: `exp(a) - exp(b) = 𝒥((a - b) exp((1 - t) a + t b))`, for the functional
  `𝒥(p) = ∫₀¹ p(t) dt`.
* *Symmetry*: each swap `x_i ↔ y_i` fixes `A₀`, `B`, and `T`, so `A₀ - B` may be replaced by
  `C = δ A₀ + ρ² ∑_c ∑_{i,l} (x_{i,c} - x_{l,c}) (y_{i,c} - y_{l,c})`, `δ = 1 - (2s - 1) ρ²`.
* *Expansion* (`SoS.Gaussian.isHigh_truncExp_bilin`): up to degrees that `T` does not read,
  `exp((1 - t) A₀ + t B) = ∑_β c_β(t) U_β(x) U_β(y)` with `c_β = r tᵐ (1 - t)ⁿ`, `r ≥ 0`. As `T`
  factorizes on `F(x) G(y)`, `T(C E)` is a combination `∑ b_j c_β(t) Φ(v_j U_β)²` with `b_j ≥ 0`,
  and each `𝒥(tᵐ (1 - t)ⁿ Φ²)` is a sum of squares (`SoS.Beta.isSumSq_integral`).

The exponentials are truncated at order `sD`, where `|α| ≤ D` on `A`.
-/

@[expose] public section

namespace SoS

namespace Gaussian

open MvPolynomial Finset

variable {ι : Type*}

/-- The noisy function `U_ρ f_i(g) = ∑_{α ∈ A} ρ^{|α|} a_{i,α} H_α(g)`, with indeterminate
Hermite coefficients `a_{i,α} = X (i, α)`, as a polynomial in `g` over the polynomials in `a`. -/
noncomputable def noisy (s : ℕ) (A : Finset (ι →₀ ℕ)) (ρ : ℝ) (i : Fin s) :
    MvPolynomial ι (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) :=
  ∑ α ∈ A, MvPolynomial.C (MvPolynomial.C (ρ ^ α.degree) * X (i, α)) *
    (hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ))

namespace Certificate

open scoped Nat

variable {s : ℕ}

/-- The polynomials `R[t]` in an interpolation variable `t` over the polynomials `R` in the
Hermite coefficients. -/
private abbrev Kt (s : ℕ) (ι : Type*) : Type _ := Polynomial (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ)

/-- The weights `√(α!) a_{i,α}` as constants in `R[t]`. -/
private noncomputable def gK (s : ℕ) (ι : Type*) (i : Fin s) (α : ι →₀ ℕ) : Kt s ι :=
  Polynomial.C (hweight s ι i α)

/-- The interpolation variable `t`. -/
private noncomputable def tK : MvPolynomial ((Bool × Fin s) × ι) (Kt s ι) := C Polynomial.X

/-- Real polynomials in the variables `x, y`, as polynomials over `R[t]`. -/
private noncomputable abbrev jK : MvPolynomial ((Bool × Fin s) × ι) ℝ →+*
    MvPolynomial ((Bool × Fin s) × ι) (Kt s ι) :=
  map (algebraMap ℝ (Kt s ι))

private theorem integral_real_smul (r : ℝ) (q : Kt s ι) :
    Beta.integral (r • q) = r • Beta.integral q := by
  rw [← algebraMap_smul (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) r q, Beta.integral_smul,
    Algebra.smul_def]

variable [Fintype ι]

/-- The contraction of real polynomials. -/
private noncomputable def contrR (A : Finset (ι →₀ ℕ)) :
    MvPolynomial ((Bool × Fin s) × ι) ℝ →ₗ[ℝ] MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ :=
  (contr A (hweight s ι)).restrictScalars ℝ ∘ₗ (mapAlgHom (Algebra.ofId ℝ _)).toLinearMap

private theorem contrR_apply (A : Finset (ι →₀ ℕ)) (F : MvPolynomial ((Bool × Fin s) × ι) ℝ) :
    contrR A F = contr A (hweight s ι) (map (algebraMap ℝ _) F) := rfl

private theorem contr_jK (A : Finset (ι →₀ ℕ)) (F : MvPolynomial ((Bool × Fin s) × ι) ℝ) :
    contr A (gK s ι) (jK F) = Polynomial.C (contrR A F) := by
  have h : algebraMap ℝ (Kt s ι) = Polynomial.C.comp (algebraMap ℝ _) :=
    RingHom.ext fun r ↦ Polynomial.algebraMap_apply r
  rw [contrR_apply, ← contr_map, MvPolynomial.map_map, ← h]
  rfl

/-! ### Interpolation -/

private theorem choose_mul_beta {p m : ℕ} (hm : m ≤ p) :
    (p.choose m : ℝ) * (((p - m)! * m ! : ℝ) / (p - m + m + 1)!) = ((p : ℝ) + 1)⁻¹ := by
  have h := Nat.choose_mul_factorial_mul_factorial hm
  rw [Nat.sub_add_cancel hm, Nat.factorial_succ]
  have hp : (0 : ℝ) < p ! := by positivity
  rw [← Nat.cast_inj (R := ℝ)] at h
  push_cast at h ⊢
  field_simp
  linear_combination h

private theorem integral_contr_term (A : Finset (ι →₀ ℕ))
    (a b : MvPolynomial ((Bool × Fin s) × ι) ℝ) {p m : ℕ} (hm : m ≤ p) :
    Beta.integral (contr A (gK s ι) ((jK a - jK b) * (((1 - tK) * jK a) ^ m *
      (tK * jK b) ^ (p - m) * (p.choose m : MvPolynomial ((Bool × Fin s) × ι) (Kt s ι))))) =
      ((p : ℝ) + 1)⁻¹ • contrR A ((a - b) * (a ^ m * b ^ (p - m))) := by
  have h : (jK a - jK b) * (((1 - tK) * jK a) ^ m * (tK * jK b) ^ (p - m) *
      (p.choose m : MvPolynomial ((Bool × Fin s) × ι) (Kt s ι))) =
      C (Polynomial.C (p.choose m : MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) *
        (Polynomial.X ^ (p - m) * (1 - Polynomial.X) ^ m)) *
        jK ((a - b) * (a ^ m * b ^ (p - m))) := by
    simp only [mul_pow, tK, map_mul, map_sub, map_pow, map_natCast, map_one]
    ring
  rw [h, C_mul', map_smul, contr_jK, smul_eq_mul, mul_comm, Beta.integral_C_mul,
    Beta.integral_C_mul, Beta.integral_X_pow_mul_one_sub_X_pow, ← map_natCast
      (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ)), ← map_mul, choose_mul_beta hm,
    Algebra.smul_def, mul_comm]

/-- **Interpolation**: `exp(a) - exp(b) = 𝒥((a - b) exp((1 - t) a + t b))` for truncated
exponentials, after the contraction. -/
private theorem integral_contr_interp (A : Finset (ι →₀ ℕ))
    (a b : MvPolynomial ((Bool × Fin s) × ι) ℝ) (N : ℕ) :
    Beta.integral (contr A (gK s ι) ((jK a - jK b) * truncExp N ((1 - tK) * jK a + tK * jK b))) =
      contrR A (truncExp (N + 1) a - truncExp (N + 1) b) := by
  have hp : ∀ p : ℕ, Beta.integral (contr A (gK s ι)
      ((jK a - jK b) * ((1 - tK) * jK a + tK * jK b) ^ p)) =
        ((p : ℝ) + 1)⁻¹ • contrR A (a ^ (p + 1) - b ^ (p + 1)) := by
    intro p
    have hg : (a - b) * ∑ m ∈ range (p + 1), a ^ m * b ^ (p - m) = a ^ (p + 1) - b ^ (p + 1) := by
      rw [mul_comm, ← geom_sum₂_mul]
      simp only [Nat.add_sub_cancel]
    rw [add_pow, mul_sum, map_sum, Beta.integral_sum,
      sum_congr rfl fun m hm ↦ integral_contr_term A a b (Nat.lt_succ_iff.1 (mem_range.1 hm)),
      ← smul_sum, ← map_sum, ← mul_sum, hg]
  simp only [truncExp]
  rw [mul_sum, map_sum, Beta.integral_sum, ← sum_sub_distrib, sum_range_succ' _ (N + 1)]
  simp only [mul_smul_comm, LinearMap.map_smul_of_tower, integral_real_smul, hp, pow_zero,
    sub_self, add_zero, ← smul_sub, map_sum, map_smul, smul_smul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
  push_cast
  rfl

/-! ### Swap symmetry -/

/-- The difference `d_{i,c} = x_{i,c} - y_{i,c}`. -/
private noncomputable def dxy (i : Fin s) (c : ι) : MvPolynomial ((Bool × Fin s) × ι) ℝ :=
  X (ex (i, c)) - X (ey (i, c))

private theorem rename_swapVar_dotXY (i : Fin s) :
    rename (swapVar i) (dotXY s ι) = dotXY s ι := by
  simp only [dotXY, map_sum, map_mul, rename_X, swapVar_ex, swapVar_ey]
  refine sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · exact mul_comm _ _
  · rfl

private theorem rename_swapVar_pairSum (i : Fin s) :
    rename (swapVar i) (pairSum (Bool × Fin s) ι) = pairSum (Bool × Fin s) ι := by
  simp only [pairSum, map_mul, rename_C, map_sum, map_sub, map_pow, rename_X]
  congr 1
  refine sum_congr rfl fun c _ ↦ ?_
  have h (f : Bool × Fin s → MvPolynomial ((Bool × Fin s) × ι) ℝ) :
      ∑ j, f (Equiv.swap (false, i) (true, i) j) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.swap (false, i) (true, i)) f
  simp only [swapVar, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [h fun j ↦ X (j, c), h fun j ↦ X (j, c) ^ 2]

omit [Fintype ι] in
private theorem rename_swapVar_dxy (i l : Fin s) (c : ι) :
    rename (swapVar i) (dxy l c) = if l = i then -dxy l c else dxy l c := by
  simp only [dxy, map_sub, rename_X, swapVar_ex, swapVar_ey]
  split_ifs <;> ring

private theorem contr_eq_zero_of_rename_swapVar (A : Finset (ι →₀ ℕ)) (i : Fin s)
    {F : MvPolynomial ((Bool × Fin s) × ι) (Kt s ι)} (hF : rename (swapVar i) F = -F) :
    contr A (gK s ι) F = 0 := by
  have h := contr_rename_swapVar A (gK s ι) i F
  rw [hF, map_neg] at h
  exact neg_eq_self.mp h

/-- The exponential `E = exp((1 - t) A₀ + t ρ² e)` on the segment between the two endpoints. -/
private noncomputable def expSeg (s : ℕ) (ι : Type*) [Fintype ι] (ρ : ℝ) (N : ℕ) :
    MvPolynomial ((Bool × Fin s) × ι) (Kt s ι) :=
  truncExp N ((1 - tK) * jK (dotXY s ι) + tK * jK (C (ρ ^ 2) * pairSum (Bool × Fin s) ι))

private theorem rename_swapVar_expSeg (i : Fin s) (ρ : ℝ) (N : ℕ) :
    rename (swapVar i) (expSeg s ι ρ N) = expSeg s ι ρ N := by
  rw [expSeg, rename_truncExp]
  simp only [tK, jK, map_add, map_mul, map_sub, map_one, rename_C, ← map_rename,
    rename_swapVar_dotXY, rename_swapVar_pairSum]

private theorem contr_dxy_mul_expSeg (A : Finset (ι →₀ ℕ)) {i l : Fin s} (hil : l ≠ i) (c : ι)
    (ρ : ℝ) (N : ℕ) :
    contr A (gK s ι) (jK (dxy i c * dxy l c) * expSeg s ι ρ N) = 0 := by
  refine contr_eq_zero_of_rename_swapVar A i ?_
  rw [map_mul, rename_swapVar_expSeg, jK, ← map_rename, map_mul, rename_swapVar_dxy,
    rename_swapVar_dxy, ite_eq_left rfl, ite_eq_right hil]
  simp only [map_mul, map_neg, neg_mul]

/-! ### The certificate polynomial -/

omit [Fintype ι] in
private theorem coord_identity {L : Type*} [CommRing L] [Algebra ℝ L] (x y : Fin s → L)
    (lam : ℝ) :
    (1 - (2 * s - 1) * lam) • ∑ i, x i * y i + lam • ∑ i, ∑ l, (x i - x l) * (y i - y l) -
      (∑ i, x i * y i - lam • ((1 / 2 : ℝ) •
        ((∑ i, y i + ∑ i, x i) ^ 2 - (∑ i, y i ^ 2 + ∑ i, x i ^ 2)))) =
      ∑ i, ∑ l ∈ univ.erase i, (lam / 2) • ((x i - y i) * (x l - y l)) := by
  have e1 (i : Fin s) : ∑ l, (x i - x l) * (y i - y l) =
      s * (x i * y i) - x i * ∑ l, y l - (∑ l, x l) * y i + ∑ l, x l * y l := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  have h1 : ∑ i, ∑ l, (x i - x l) * (y i - y l) =
      2 * (s * ∑ i, x i * y i) - 2 * ((∑ i, x i) * ∑ i, y i) := by
    rw [sum_congr rfl fun i _ ↦ e1 i]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ∑ i, ∑ l ∈ univ.erase i, (x i - y i) * (x l - y l) =
      (∑ i, x i - ∑ i, y i) ^ 2 - (∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2) := by
    have h3 : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [← h3, ← sum_sub_distrib, sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_sum_erase _ _ (mem_univ i), sq]
    ring
  have hh : algebraMap ℝ L (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℝ L) 2, ← map_mul]
    norm_num
  have hl : algebraMap ℝ L (lam / 2) = algebraMap ℝ L lam * algebraMap ℝ L (1 / 2) := by
    rw [← map_mul]
    ring_nf
  simp_rw [← smul_sum]
  rw [h2, h1]
  simp only [Algebra.smul_def, hl, map_sub, map_mul, map_one, map_natCast, map_ofNat]
  linear_combination (-(algebraMap ℝ L lam) * (∑ i, x i * y i - 2 * ((∑ i, x i) * ∑ i, y i))) * hh

/-- The polynomial `C = δ A₀ + ρ² ∑_c ∑_{i,l} (x_{i,c} - x_{l,c}) (y_{i,c} - y_{l,c})`, with
`δ = 1 - (2s - 1) ρ²`. -/
private noncomputable def cert (s : ℕ) (ι : Type*) [Fintype ι] (ρ : ℝ) :
    MvPolynomial ((Bool × Fin s) × ι) ℝ :=
  (1 - (2 * s - 1) * ρ ^ 2) • dotXY s ι + ρ ^ 2 • ∑ c : ι, ∑ i : Fin s, ∑ l : Fin s,
    (X (ex (i, c)) - X (ex (l, c))) * (X (ey (i, c)) - X (ey (l, c)))

private theorem dotXY_eq : dotXY s ι = ∑ c, ∑ i, X (ex (i, c)) * X (ey (i, c)) := by
  rw [dotXY, Fintype.sum_prod_type, sum_comm]

private theorem pairSum_eq : pairSum (Bool × Fin s) ι = ∑ c, (1 / 2 : ℝ) •
    ((∑ i, X (ey (i, c)) + ∑ i, X (ex (i, c))) ^ 2 -
      (∑ i, X (ey (i, c)) ^ 2 + ∑ i, X (ex (i, c)) ^ 2)) := by
  rw [pairSum, C_mul', smul_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- `C - (A₀ - ρ² e) = (ρ²/2) ∑_c ∑_{i ≠ l} d_{i,c} d_{l,c}`. -/
private theorem cert_sub (ρ : ℝ) :
    cert s ι ρ - (dotXY s ι - C (ρ ^ 2) * pairSum (Bool × Fin s) ι) =
      ∑ c, ∑ i, ∑ l ∈ univ.erase i, (ρ ^ 2 / 2) • (dxy i c * dxy l c) := by
  simp only [dxy]
  rw [← sum_congr rfl fun c _ ↦ coord_identity (fun i ↦ X (ex (i, c))) (fun i ↦ X (ey (i, c)))
    (ρ ^ 2), cert, dotXY_eq, pairSum_eq, C_mul']
  simp only [sum_sub_distrib, sum_add_distrib, ← smul_sum]

/-- **Symmetrization**: `T((A₀ - ρ² e) E) = T(C E)`. -/
private theorem contr_sub_mul_expSeg (A : Finset (ι →₀ ℕ)) (ρ : ℝ) (N : ℕ) :
    contr A (gK s ι) ((jK (dotXY s ι) - jK (C (ρ ^ 2) * pairSum (Bool × Fin s) ι)) *
      expSeg s ι ρ N) = contr A (gK s ι) (jK (cert s ι ρ) * expSeg s ι ρ N) := by
  have h : (jK (dotXY s ι) - jK (C (ρ ^ 2) * pairSum (Bool × Fin s) ι)) * expSeg s ι ρ N =
      jK (cert s ι ρ) * expSeg s ι ρ N - jK (cert s ι ρ - (dotXY s ι -
        C (ρ ^ 2) * pairSum (Bool × Fin s) ι)) * expSeg s ι ρ N := by
    simp only [map_sub]
    ring
  rw [h, map_sub, cert_sub, sub_eq_self]
  simp only [map_sum, sum_mul, smul_eq_C_mul, map_mul, map_C, mul_assoc]
  refine sum_eq_zero fun c _ ↦ sum_eq_zero fun i _ ↦ sum_eq_zero fun l hl ↦ ?_
  rw [C_mul', map_smul, ← mul_assoc, ← map_mul, contr_dxy_mul_expSeg A (ne_of_mem_erase hl),
    smul_zero]

/-! ### Expansion -/

omit [Fintype ι] in
private theorem pair_split {L : Type*} [CommRing L] [Algebra ℝ L] (x y : Fin s → L) :
    (1 / 2 : ℝ) • ((∑ i, y i + ∑ i, x i) ^ 2 - (∑ i, y i ^ 2 + ∑ i, x i ^ 2)) =
      (1 / 2 : ℝ) • ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) +
        (1 / 2 : ℝ) • ((∑ i, y i) ^ 2 - ∑ i, y i ^ 2) + (∑ i, x i) * ∑ i, y i := by
  have hh : algebraMap ℝ L (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℝ L) 2, ← map_mul]
    norm_num
  simp only [Algebra.smul_def]
  linear_combination ((∑ i, x i) * ∑ i, y i) * hh

/-- The pair sum of all `2s` vectors is `e(x) + e(y) + ∑_c X_c Y_c`, with `X_c = ∑_i x_{i,c}`. -/
private theorem pairSum_split : pairSum (Bool × Fin s) ι =
    rename ex (pairSum (Fin s) ι) + rename ey (pairSum (Fin s) ι) +
      ∑ c, rename ex (∑ i, X (i, c)) * rename ey (∑ i, X (i, c)) := by
  rw [pairSum_eq]
  simp only [pairSum, C_mul', map_smul, map_sum, map_sub, map_pow, rename_X, smul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun c _ ↦ pair_split _ _

/-- Real polynomials in the variables `x`, as polynomials over `R[t]`. -/
private noncomputable abbrev jW :
    MvPolynomial (Fin s × ι) ℝ →+* MvPolynomial (Fin s × ι) (Kt s ι) :=
  map (algebraMap ℝ (Kt s ι))

/-- The quadratic part `Q = t ρ² e(x)` of the exponent within the vector family `x`. -/
private noncomputable def quadX (s : ℕ) (ι : Type*) [Fintype ι] (ρ : ℝ) :
    MvPolynomial (Fin s × ι) (Kt s ι) :=
  C (ρ ^ 2 • Polynomial.X) * jW (pairSum (Fin s) ι)

/-- The coefficients `1 - t` of `x_{i,c} y_{i,c}` and `t ρ²` of `X_c Y_c` in the exponent. -/
private noncomputable def coefE (ρ : ℝ) : (Fin s × ι) ⊕ ι → Kt s ι :=
  Sum.elim (fun _ ↦ 1 - Polynomial.X) fun _ ↦ ρ ^ 2 • Polynomial.X

/-- The linear forms `x_{i,c}` and `X_c = ∑_i x_{i,c}`. -/
private noncomputable def formE : (Fin s × ι) ⊕ ι → MvPolynomial (Fin s × ι) (Kt s ι) :=
  Sum.elim (fun w ↦ X w) fun c ↦ ∑ i, X (i, c)

/-- The exponent `(1 - t) A₀ + t ρ² e = Q(x) + Q(y) + ∑_j a_j u_j(x) u_j(y)`. -/
private theorem exponent_eq (ρ : ℝ) :
    (1 - tK) * jK (dotXY s ι) + tK * jK (C (ρ ^ 2) * pairSum (Bool × Fin s) ι) =
      rename ex (quadX s ι ρ) + rename ey (quadX s ι ρ) + bilin ex ey univ (coefE ρ) formE := by
  have hA : (1 - tK) * jK (dotXY s ι) = ∑ w : Fin s × ι, C (coefE ρ (Sum.inl w)) *
      (rename ex (formE (Sum.inl w)) * rename ey (formE (Sum.inl w))) := by
    simp only [dotXY, tK, coefE, formE, Sum.elim_inl, map_sum, map_mul, map_X, rename_X, mul_sum,
      map_sub, map_one]
  have hc : tK * C (algebraMap ℝ (Kt s ι) (ρ ^ 2)) = C (ρ ^ 2 • Polynomial.X) := by
    rw [tK, ← map_mul, Algebra.smul_def, mul_comm]
  have hB : tK * jK (C (ρ ^ 2) * pairSum (Bool × Fin s) ι) = rename ex (quadX s ι ρ) +
      rename ey (quadX s ι ρ) + ∑ c : ι, C (coefE ρ (Sum.inr c)) *
        (rename ex (formE (Sum.inr c)) * rename ey (formE (Sum.inr c))) := by
    rw [pairSum_split, map_mul, map_C, ← mul_assoc, hc, map_add, map_add, mul_add, mul_add,
      map_sum, mul_sum]
    simp only [quadX, coefE, formE, Sum.elim_inr, jK, jW, map_mul, rename_C, map_rename, map_sum,
      map_X]
  rw [hA, hB, bilin, Fintype.sum_sum_type]
  ring

/-- The coefficients `δ` of `x_{i,c} y_{i,c}` and `ρ²` of `(x_{i,c} - x_{l,c}) (y_{i,c} - y_{l,c})`
in the certificate polynomial. -/
private noncomputable def coefC (s : ℕ) (ι : Type*) (ρ : ℝ) :
    (Fin s × ι) ⊕ (ι × Fin s × Fin s) → Kt s ι :=
  Sum.elim (fun _ ↦ algebraMap ℝ _ (1 - (2 * s - 1) * ρ ^ 2)) fun _ ↦ algebraMap ℝ _ (ρ ^ 2)

/-- The linear forms `x_{i,c}` and `x_{i,c} - x_{l,c}`. -/
private noncomputable def formC :
    (Fin s × ι) ⊕ (ι × Fin s × Fin s) → MvPolynomial (Fin s × ι) (Kt s ι) :=
  Sum.elim (fun w ↦ X w) fun cil ↦ X (cil.2.1, cil.1) - X (cil.2.2, cil.1)

private theorem jK_cert (ρ : ℝ) : jK (cert s ι ρ) = bilin ex ey univ (coefC s ι ρ) formC := by
  simp only [cert, dotXY, bilin, coefC, formC, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, smul_eq_C_mul, jK, map_add, map_mul, map_sum, map_sub, map_X, map_C,
    rename_X, mul_sum]

/-- **Expansion**: `T(C E) = ∑_{j, β} b_j c_β(t) Φ(v_j U_β)²` with `C = ∑_j b_j v_j(x) v_j(y)`,
`c_β = ∏_j a_j^{β_j} / β_j!`, and `U_β = exp(Q) ∏_j u_j^{β_j}`. -/
private theorem contr_cert_mul_expSeg [DecidableEq ι] {A : Finset (ι →₀ ℕ)} {D : ℕ}
    (hA : ∀ α ∈ A, α.degree ≤ D) (ρ : ℝ) :
    contr A (gK s ι) (jK (cert s ι ρ) * expSeg s ι ρ (s * D)) =
      ∑ x ∈ univ ×ˢ Fintype.piFinset (fun _ : (Fin s × ι) ⊕ ι ↦ range (s * D + 1)),
        coefC s ι ρ x.1 * (∏ j, ((x.2 j)! : ℝ)⁻¹ • coefE ρ j ^ x.2 j) *
          contrX A (gK s ι)
            (formC x.1 * (truncExp (s * D) (quadX s ι ρ) * ∏ j, formE j ^ x.2 j)) ^ 2 := by
  have hQ : IsHigh 2 (quadX s ι ρ) :=
    (isHigh_of_isHomogeneous ((isHomogeneous_pairSum (ι := ι) (Fin s)).map _)).mul_left _
  have hu : ∀ j, IsHigh 1 (formE (s := s) (ι := ι) j) := by
    rintro (w | c)
    · exact isHigh_X w
    · simp only [formE, Sum.elim_inr]
      exact IsHigh.sum fun i _ ↦ isHigh_X (i, c)
  have h := isHigh_truncExp_bilin ex ey (s * D) hQ (coefE ρ) hu
  rw [← exponent_eq] at h
  have key : contr A (gK s ι) (jK (cert s ι ρ) * expSeg s ι ρ (s * D)) =
      contr A (gK s ι) (jK (cert s ι ρ) *
        bilin ex ey (Fintype.piFinset fun _ : (Fin s × ι) ⊕ ι ↦ range (s * D + 1))
          (fun β ↦ ∏ j, ((β j)! : ℝ)⁻¹ • coefE ρ j ^ β j)
          (fun β ↦ truncExp (s * D) (quadX s ι ρ) * ∏ j, formE j ^ β j)) := by
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    exact contr_eq_zero_of_isHigh A _ hA ((h.mul_left _).mono (by omega))
  rw [key, jK_cert, bilin_mul_bilin, contr_bilin]

/-! ### Beta weights -/

/-- `q = r tᵐ (1 - t)ⁿ` for some `r ≥ 0`. -/
private def IsBetaWt (q : Kt s ι) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∃ m n : ℕ, q = r • (Polynomial.X ^ m * (1 - Polynomial.X) ^ n)

omit [Fintype ι] in
private theorem isBetaWt_smul {r : ℝ} (hr : 0 ≤ r) (m n : ℕ) :
    IsBetaWt (r • (Polynomial.X ^ m * (1 - Polynomial.X) ^ n) : Kt s ι) :=
  ⟨r, hr, m, n, rfl⟩

omit [Fintype ι] in
private theorem IsBetaWt.mul {p q : Kt s ι} (hp : IsBetaWt p) (hq : IsBetaWt q) :
    IsBetaWt (p * q) := by
  obtain ⟨r, hr, m, n, rfl⟩ := hp
  obtain ⟨r', hr', m', n', rfl⟩ := hq
  refine ⟨r * r', mul_nonneg hr hr', m + m', n + n', ?_⟩
  rw [smul_mul_smul_comm, pow_add, pow_add]
  ring_nf

omit [Fintype ι] in
private theorem IsBetaWt.prod {J : Type*} (t : Finset J) {q : J → Kt s ι}
    (hq : ∀ j ∈ t, IsBetaWt (q j)) : IsBetaWt (∏ j ∈ t, q j) :=
  prod_induction _ _ (fun _ _ ↦ IsBetaWt.mul) ⟨1, zero_le_one, 0, 0, by simp⟩ hq

omit [Fintype ι] in
private theorem IsBetaWt.real_smul {r : ℝ} (hr : 0 ≤ r) {q : Kt s ι} (hq : IsBetaWt q) :
    IsBetaWt (r • q) := by
  obtain ⟨r', hr', m, n, rfl⟩ := hq
  exact ⟨r * r', mul_nonneg hr hr', m, n, by rw [smul_smul]⟩

omit [Fintype ι] in
private theorem IsBetaWt.pow {q : Kt s ι} (hq : IsBetaWt q) (n : ℕ) : IsBetaWt (q ^ n) := by
  simpa using IsBetaWt.prod (range n) fun _ _ ↦ hq

omit [Fintype ι] in
private theorem IsBetaWt.isSumSq_integral {q : Kt s ι} (hq : IsBetaWt q) (u : Kt s ι) :
    IsSumSq (Beta.integral (q * u ^ 2)) := by
  obtain ⟨r, hr, m, n, rfl⟩ := hq
  rw [smul_mul_assoc, integral_real_smul]
  exact (Real.isSquare_iff.2 hr).isSumSq.smul (Beta.isSumSq_integral m n u)

omit [Fintype ι] in
private theorem isBetaWt_coefE {ρ : ℝ} (j : (Fin s × ι) ⊕ ι) : IsBetaWt (coefE ρ j) := by
  rcases j with w | c
  · simp only [coefE, Sum.elim_inl]
    simpa using isBetaWt_smul (s := s) (ι := ι) zero_le_one 0 1
  · simp only [coefE, Sum.elim_inr]
    simpa using isBetaWt_smul (s := s) (ι := ι) (sq_nonneg ρ) 1 0

omit [Fintype ι] in
private theorem isBetaWt_coefC {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (j : (Fin s × ι) ⊕ (ι × Fin s × Fin s)) : IsBetaWt (coefC s ι ρ j) := by
  rcases j with w | c
  · simp only [coefC, Sum.elim_inl]
    simpa [Algebra.algebraMap_eq_smul_one] using
      isBetaWt_smul (s := s) (ι := ι) (r := 1 - (2 * s - 1) * ρ ^ 2) (by linarith) 0 0
  · simp only [coefC, Sum.elim_inr]
    simpa [Algebra.algebraMap_eq_smul_one] using
      isBetaWt_smul (s := s) (ι := ι) (sq_nonneg ρ) 0 0

/-! ### Conclusion -/

/-- `T(exp(A₀) - exp(ρ² e))` is a sum of squares. -/
private theorem isSumSq_contrR {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    {A : Finset (ι →₀ ℕ)} {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D) :
    IsSumSq (contrR A (truncExp (s * D + 1) (dotXY s ι) -
      truncExp (s * D + 1) (C (ρ ^ 2) * pairSum (Bool × Fin s) ι))) := by
  classical
  rw [← integral_contr_interp]
  change IsSumSq (Beta.integral (contr A (gK s ι) ((jK (dotXY s ι) -
    jK (C (ρ ^ 2) * pairSum (Bool × Fin s) ι)) * expSeg s ι ρ _)))
  rw [contr_sub_mul_expSeg, contr_cert_mul_expSeg hA, Beta.integral_sum]
  exact IsSumSq.sum fun x _ ↦ ((isBetaWt_coefC hρ x.1).mul (IsBetaWt.prod _ fun j _ ↦
    ((isBetaWt_coefE j).pow _).real_smul (by positivity))).isSumSq_integral _

end Certificate

/-- **Gaussian hypercontractivity as a sum of squares**: for `(2s - 1) ρ² ≤ 1`, a finite set `A`
of multi-indices, and `s` functions `f_i = ∑_{α ∈ A} a_{i,α} H_α` with indeterminate coefficients,
`∏_i ∑_α a_{i,α}² - E_g[∏_i (U_ρ f_i)(g)²]` is a sum of squares. -/
theorem isSumSq_hypercontractive [Finite ι] (s : ℕ) {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (A : Finset (ι →₀ ℕ)) :
    IsSumSq (∏ i : Fin s, ∑ α ∈ A, X (i, α) ^ 2 - expect (∏ i, noisy s A ρ i ^ 2)) := by
  classical
  have := Fintype.ofFinite ι
  have hA : ∀ α ∈ A, α.degree ≤ A.sup Finsupp.degree := fun α hα ↦ le_sup hα
  rw [← Certificate.contr_truncExp_dotXY hA (Nat.le_succ _),
    show expect (∏ i, noisy s A ρ i ^ 2) = _ from
      Certificate.expect_prod_sq_eq_contr hA (Nat.le_succ _) ρ, ← map_sub, ← map_sub]
  exact Certificate.isSumSq_contrR hρ hA

end Gaussian

end SoS
