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

public import LeanPool.SumOfSquares.MeasurePi
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Diagonal Stein pairs of product laws

Let `νᵢ` (`i ∈ ι`, finite) be centered, variance-one probability measures on `ℝ` with
`∫ x^{2m} dνᵢ < ∞`, and `τᵢ : ℝ → ℝ` square integrable against `νᵢ` with the Stein identity
`∫ x g dνᵢ = ∫ τᵢ g' dνᵢ` for polynomials `g` of degree at most `m - 1`.

* **The product Stein pair** (`SoS.AntiConcentration.steinPair_pi`): `H(ω) = diag(τᵢ(ωᵢ))` and
  `r = 0` are a Stein pair of order `m` for `Y = id` under `∏ᵢ νᵢ`
  (`SoS.AntiConcentration.SteinPair`).
* **Its bounds** (`SoS.AntiConcentration.steinBounds_pi`): if `τᵢ` is square integrable against
  probability measures `νᵢ` with `∫ τᵢ dνᵢ = 1` and `∫ τᵢ² dνᵢ ≤ K`, then `K_s = K_h = √K`,
  `η = 0`, `J = K - 1`, and `α = 1` (`SoS.AntiConcentration.SteinBounds`), for nonempty `ι`.

Instance: the polynomial Galerkin kernels of Poincaré products
(`SoS.AntiConcentration.exists_steinPair_pi`).

On the way (`SoS.AntiConcentration.ProductStein`): polynomials of degree at most `2t` are integrable
and polynomials of degree at most `t` square integrable against `νᵢ` and `∏ᵢ νᵢ` when
`∫ x^{2t} dνᵢ < ∞` (`SoS.AntiConcentration.ProductStein.integrable_eval_of_natDegree_le`,
`SoS.AntiConcentration.ProductStein.memLp_eval_of_natDegree_le`,
`SoS.AntiConcentration.ProductStein.integrable_eval_pi`,
`SoS.AntiConcentration.ProductStein.memLp_eval_pi`; on `∏ᵢ νᵢ` by
`MvPolynomial.integrable_eval_of_memLp`), and the slice `x ↦ f(y₋ⱼ, x)` of a polynomial along a
coordinate is a polynomial in one variable whose derivative is the slice of `∂ⱼ f`
(`SoS.AntiConcentration.ProductStein.slice`).

**Proof sketch.** *Stein identity*: integrate the coordinate `i` first
(`MeasureTheory.integral_pi_eq_integral_update`). For fixed other coordinates, the slice of a test
polynomial `f` is a polynomial `g` in one variable of degree at most `m - 1` whose derivative is
the slice of `∂ᵢ f`, and `∫ (x g - τᵢ g') dνᵢ = 0`. Here `x g` is
a polynomial of degree at most `m`, and `τᵢ g'` a product of two square integrable functions.
*Isotropy*: centering, unit variance, and independence of the coordinates. *Bounds*: `H` is
diagonal, so `E ‖H c‖² = ∑ᵢ cᵢ² E τᵢ² ≤ K ‖c‖²`, and by independence
`Var Tr (B H) = ∑ᵢ Bᵢᵢ² Var τᵢ ≤ (K - 1) ∑ᵢ Bᵢᵢ² ≤ (K - 1) ζ Tr B ≤ (K - 1) ζ` for `B ≥ 0`,
`Tr B ≤ 1`, and `B ≤ ζ I`, as `Var τᵢ = E τᵢ² - 1`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset MeasureTheory ProbabilityTheory

namespace AntiConcentration.ProductStein

/-! ### Polynomials on the line -/

section Line

variable {μ : Measure ℝ} {t : ℕ}

/-- A finite measure with `∫ x^{2t} dμ < ∞` integrates `x^k` for `k ≤ 2t`. -/
theorem integrable_pow_of_le [IsFiniteMeasure μ] (hmom : Integrable (fun x ↦ x ^ (2 * t)) μ)
    {k : ℕ} (hk : k ≤ 2 * t) : Integrable (fun x : ℝ ↦ x ^ k) μ := by
  refine (integrable_norm_iff (continuous_pow k).aestronglyMeasurable).1 ?_
  simp_rw [norm_pow]
  exact integrable_norm_pow_of_le aestronglyMeasurable_id hk
    (by simpa only [id_eq, Real.norm_eq_abs, (even_two_mul t).pow_abs] using hmom)

/-- A finite measure with `∫ x^{2t} dμ < ∞` integrates the polynomials of degree at most `2t`. -/
theorem integrable_eval_of_natDegree_le [IsFiniteMeasure μ]
    (hmom : Integrable (fun x ↦ x ^ (2 * t)) μ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 2 * t) :
    Integrable (fun x ↦ p.eval x) μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun k hk ↦
    (integrable_pow_of_le hmom (by rw [Finset.mem_range] at hk; omega)).const_mul _

/-- A finite measure with `∫ x^{2t} dμ < ∞` has the polynomials of degree at most `t` in `L²`. -/
theorem memLp_eval_of_natDegree_le [IsFiniteMeasure μ]
    (hmom : Integrable (fun x ↦ x ^ (2 * t)) μ) {p : Polynomial ℝ} (hp : p.natDegree ≤ t) :
    MemLp (fun x ↦ p.eval x) 2 μ := by
  refine (memLp_two_iff_integrable_sq (Polynomial.continuous p).aestronglyMeasurable).2 ?_
  simpa using integrable_eval_of_natDegree_le hmom (p := p ^ 2)
    (Polynomial.natDegree_pow_le.trans (by omega))

end Line

/-! ### Polynomials on a product -/

section Product

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {t : ℕ}

/-- The polynomials of degree at most `2t` are integrable against `∏ᵢ νᵢ` when
`∫ x^{2t} dνᵢ < ∞`. -/
theorem integrable_eval_pi (hmom : ∀ i, Integrable (fun x ↦ x ^ (2 * t)) (ν i))
    {h : MvPolynomial ι ℝ} (hh : h.totalDegree ≤ 2 * t) :
    Integrable (fun ω ↦ eval ω h) (Measure.pi ν) := by
  refine integrable_eval_of_memLp (fun i ↦ ?_) hh
  refine (memLp_of_integrable_norm_pow aestronglyMeasurable_id ?_).comp_measurePreserving
    (measurePreserving_eval ν i)
  simpa only [id_eq, Real.norm_eq_abs, (even_two_mul t).pow_abs] using hmom i

/-- The polynomials of degree at most `t` are square integrable against `∏ᵢ νᵢ` when
`∫ x^{2t} dνᵢ < ∞`. -/
theorem memLp_eval_pi (hmom : ∀ i, Integrable (fun x ↦ x ^ (2 * t)) (ν i))
    {h : MvPolynomial ι ℝ} (hh : h.totalDegree ≤ t) :
    MemLp (fun ω ↦ eval ω h) 2 (Measure.pi ν) := by
  refine (memLp_two_iff_integrable_sq
    (integrable_eval_pi hmom (hh.trans (by omega))).aestronglyMeasurable).2 ?_
  simpa using integrable_eval_pi hmom (h := h ^ 2) (totalDegree_pow_le_of_le 2 hh)

end Product

/-! ### The slice of a polynomial along a coordinate -/

section Slice

variable {ι : Type*} [DecidableEq ι]

/-- The **slice** `x ↦ f(y₋ⱼ, x)` of `f` through `y` along the coordinate `j`, a polynomial in one
variable. -/
noncomputable def slice (y : ι → ℝ) (j : ι) : MvPolynomial ι ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval (Function.update (fun i ↦ Polynomial.C (y i)) j Polynomial.X)

/-- The slice evaluates as `f(y₋ⱼ, x)`. -/
theorem eval_slice (y : ι → ℝ) (j : ι) (f : MvPolynomial ι ℝ) (x : ℝ) :
    (slice y j f).eval x = eval (Function.update y j x) f := by
  have e : (fun i ↦ Polynomial.aeval x
      (Function.update (fun i ↦ Polynomial.C (y i)) j Polynomial.X i)) = Function.update y j x := by
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  rw [slice, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, e]
  rfl

/-- The derivative of the slice is the slice of `∂ⱼ f`. -/
theorem derivative_slice (y : ι → ℝ) (j : ι) (f : MvPolynomial ι ℝ) :
    Polynomial.derivative (slice y j f) = slice y j (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [slice]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    rw [map_mul, Polynomial.derivative_mul, h, Derivation.leibniz, pderiv_X]
    rcases eq_or_ne n j with rfl | hn
    · simp [slice]
      ring
    · simp [slice, hn, mul_comm]

private theorem natDegree_update_le (y : ι → ℝ) (j i : ι) :
    (Function.update (fun i ↦ Polynomial.C (y i)) j Polynomial.X i).natDegree ≤ 1 := by
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Function.update_of_ne h]

/-- The slice has degree at most the total degree. -/
theorem natDegree_slice_le (y : ι → ℝ) (j : ι) (f : MvPolynomial ι ℝ) :
    (slice y j f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun β hβ ↦ ?_
  rw [slice, aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    Polynomial.natDegree_pow_le.trans ?_).trans (le_totalDegree hβ))
  simpa using Nat.mul_le_mul_left (β i) (natDegree_update_le y j i)

end Slice

end AntiConcentration.ProductStein

open AntiConcentration.ProductStein

namespace AntiConcentration

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
  {τ : ι → ℝ → ℝ}

/-! ### The Stein pair -/

/-- **Isotropy**: `∫ ωᵢ ωⱼ d∏ νₖ = δᵢⱼ` for centered variance-one `νₖ`. -/
private theorem integral_mul_coord [DecidableEq ι] (hmean : ∀ i, ∫ x, x ∂ν i = 0)
    (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = 1) (i j : ι) :
    ∫ ω, ω i * ω j ∂Measure.pi ν = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [integral_comp_eval (f := fun x ↦ x * x)
      (continuous_id.mul continuous_id).aestronglyMeasurable]
    simpa [sq] using hvar i
  · rw [IndepFun.integral_fun_mul_eq_mul_integral
      ((iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).indepFun h)
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      integral_eval, hmean i, zero_mul]

/-- **The Stein identity of the diagonal kernel**: `∫ ωᵢ f(ω) = ∫ τᵢ(ωᵢ) ∂ᵢ f(ω)` against
`∏ νₖ` for `f` of degree at most `m - 1`, by integrating the coordinate `i` first. -/
private theorem integral_mul_eval_eq {m : ℕ}
    (hmom : ∀ i, Integrable (fun x ↦ x ^ (2 * m)) (ν i)) (hτ : ∀ i, MemLp (τ i) 2 (ν i))
    (hstein : ∀ i, ∀ g : Polynomial ℝ, g.natDegree + 1 ≤ m →
      ∫ x, x * g.eval x ∂ν i = ∫ x, τ i x * (Polynomial.derivative g).eval x ∂ν i)
    {f : MvPolynomial ι ℝ} (hf : f.totalDegree + 1 ≤ m) (i : ι) :
    ∫ ω, ω i * eval ω f ∂Measure.pi ν =
      ∫ ω, τ i (ω i) * eval ω (pderiv i f) ∂Measure.pi ν := by
  classical
  have hmom' : ∀ k, Integrable (fun x ↦ x ^ (2 * (m - 1))) (ν k) := fun k ↦
    integrable_pow_of_le (hmom k) (by omega)
  have i₁ : Integrable (fun ω ↦ ω i * eval ω f) (Measure.pi ν) := by
    simpa using integrable_eval_pi hmom (h := X i * f)
      ((totalDegree_mul_le_of_le (totalDegree_X i).le le_rfl).trans (by omega))
  have i₂ : Integrable (fun ω ↦ τ i (ω i) * eval ω (pderiv i f)) (Measure.pi ν) :=
    ((hτ i).comp_measurePreserving (measurePreserving_eval ν i)).integrable_mul
      (memLp_eval_pi hmom' ((totalDegree_pderiv_le i f).trans (by omega)))
  rw [← sub_eq_zero, ← integral_sub i₁ i₂, integral_pi_eq_integral_update
    (F := fun ω ↦ ω i * eval ω f - τ i (ω i) * eval ω (pderiv i f)) (i₁.sub i₂) i]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  have hs := natDegree_slice_le ω i f
  have j₁ : Integrable (fun x ↦ x * (slice ω i f).eval x) (ν i) := by
    simpa using integrable_eval_of_natDegree_le (hmom i) (p := Polynomial.X * slice ω i f)
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega))
  have j₂ : Integrable (fun x ↦ τ i x * (Polynomial.derivative (slice ω i f)).eval x) (ν i) :=
    (hτ i).integrable_mul (memLp_eval_of_natDegree_le (hmom' i)
      ((Polynomial.natDegree_derivative_le _).trans (by omega)))
  simp only [Function.update_self, ← eval_slice, ← derivative_slice, Pi.zero_apply]
  rw [integral_sub j₁ j₂, hstein i _ (by omega), sub_self]

/-- **The product Stein pair**: for centered, variance-one probability measures `νᵢ` on `ℝ` with
`∫ x^{2m} dνᵢ < ∞` and square-integrable `τᵢ` with `∫ x g dνᵢ = ∫ τᵢ g' dνᵢ` for polynomials `g`
of degree at most `m - 1`, the diagonal kernel `H(ω) = diag(τᵢ(ωᵢ))` with residual `r = 0` is a
Stein pair of order `m` for `Y = id` under `∏ᵢ νᵢ`. -/
theorem steinPair_pi [DecidableEq ι] {m : ℕ} (hmom : ∀ i, Integrable (fun x ↦ x ^ (2 * m)) (ν i))
    (hmean : ∀ i, ∫ x, x ∂ν i = 0) (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = 1)
    (hτ : ∀ i, MemLp (τ i) 2 (ν i))
    (hstein : ∀ i, ∀ g : Polynomial ℝ, g.natDegree + 1 ≤ m →
      ∫ x, x * g.eval x ∂ν i = ∫ x, τ i x * (Polynomial.derivative g).eval x ∂ν i) :
    SteinPair (Measure.pi ν) id (fun ω ↦ Matrix.diagonal fun i ↦ τ i (ω i)) 0 m where
  aemeasurable := aemeasurable_id
  integrable_pow := by
    simpa using integrable_eval_pi hmom (h := (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ m)
      ((totalDegree_pow_le_of_le m (totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_X_pow i 2).le)).trans (by rw [mul_comm]))
  memLp_H i j := by
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      exact (hτ i).comp_measurePreserving (measurePreserving_eval ν i)
    · simp [Matrix.diagonal_apply_ne _ h]
  memLp_r i := by simp
  isotropic := integral_mul_coord hmean hvar
  stein f hf i := by
    simp only [id, Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
      Pi.zero_apply, integral_zero, add_zero]
    exact integral_mul_eval_eq hmom hτ hstein hf i

/-! ### The bounds -/

omit [Fintype ι] in
/-- `symmPart (diag d) = diag d`. -/
private theorem symmPart_diagonal [DecidableEq ι] (d : ι → ℝ) :
    Conditioning.symmPart (Matrix.diagonal d) = Matrix.diagonal d := by
  rw [Conditioning.symmPart, Matrix.diagonal_transpose, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `E ‖H c‖² = ∑ᵢ cᵢ² E τᵢ² ≤ K ‖c‖²` for the diagonal kernel. -/
private theorem sqMeanLE_diagonal [DecidableEq ι] {K : ℝ} (hK : 0 ≤ K)
    (hτ : ∀ i, MemLp (τ i) 2 (ν i)) (hτK : ∀ i, ∫ x, τ i x ^ 2 ∂ν i ≤ K) :
    Conditioning.SqMeanLE (fun ω : ι → ℝ ↦ Matrix.diagonal fun i ↦ τ i (ω i))
      (Measure.pi ν) √K := by
  intro c
  have hi : ∀ a, Integrable (fun x ↦ (τ a x * c a) ^ 2) (ν a) := fun a ↦ by
    simpa [mul_pow] using (hτ a).integrable_sq.mul_const (c a ^ 2)
  simp only [Matrix.mulVec_diagonal]
  rw [integral_finsetSum _ fun a _ ↦ integrable_comp_eval (μ := ν) (i := a)
      (f := fun x ↦ (τ a x * c a) ^ 2) (hi a), Real.sq_sqrt hK, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [integral_comp_eval (μ := ν) (i := a) (f := fun x ↦ (τ a x * c a) ^ 2)
    (hi a).aestronglyMeasurable]
  simp_rw [mul_pow]
  rw [integral_mul_const]
  nlinarith [hτK a, sq_nonneg (c a)]

/-- `Var Tr (B H) = ∑ᵢ Bᵢᵢ² Var τᵢ ≤ (K - 1) ∑ᵢ Bᵢᵢ² ≤ (K - 1) ζ` for `B ≥ 0`, `Tr B ≤ 1`, and
`B ≤ ζ I`, by independence of the coordinates. -/
private theorem variance_trace_diagonal_le [DecidableEq ι] {K : ℝ} (hK : 1 ≤ K)
    (hτ : ∀ i, MemLp (τ i) 2 (ν i)) (hτ1 : ∀ i, ∫ x, τ i x ∂ν i = 1)
    (hτK : ∀ i, ∫ x, τ i x ^ 2 ∂ν i ≤ K) {B : Matrix ι ι ℝ} {ζ : ℝ} (hB : B.PosSemidef)
    (hB1 : B.trace ≤ 1) (hζ : 0 ≤ ζ) (hζB : (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef) :
    variance (fun ω ↦ (B * Matrix.diagonal fun i ↦ τ i (ω i)).trace) (Measure.pi ν) ≤
      (K - 1) * ζ ^ (1 : ℝ) := by
  have htr : (fun ω : ι → ℝ ↦ (B * Matrix.diagonal fun i ↦ τ i (ω i)).trace) =
      ∑ i, fun ω ↦ (fun x ↦ B i i * τ i x) (ω i) := by
    funext ω
    simp [Matrix.trace, Matrix.mul_diagonal, Finset.sum_apply]
  have hd : ∀ i, 0 ≤ B i i ∧ B i i ≤ ζ := fun i ↦ by
    have h := hζB.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h
    exact ⟨hB.diag_nonneg, by linarith⟩
  rw [htr, variance_sum_pi fun i ↦ (hτ i).const_mul (B i i), Real.rpow_one]
  calc ∑ i, variance (fun x ↦ B i i * τ i x) (ν i)
      ≤ ∑ i, (K - 1) * ζ * B i i := sum_le_sum fun i _ ↦ by
        rw [variance_const_mul, variance_eq_sub (hτ i)]
        simp only [Pi.pow_apply, hτ1 i]
        have h1 := mul_le_mul_of_nonneg_left (hτK i) (sq_nonneg (B i i))
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd i).2 (hd i).1) (sub_nonneg.2 hK)
        nlinarith
    _ = (K - 1) * ζ * B.trace := by rw [Matrix.trace, mul_sum]; rfl
    _ ≤ (K - 1) * ζ := mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 hK) hζ) hB1

/-- **The bounds of the product Stein pair**: for probability measures `νᵢ` on `ℝ` and
square-integrable `τᵢ` with `∫ τᵢ dνᵢ = 1` and `∫ τᵢ² dνᵢ ≤ K`, the diagonal kernel
`H(ω) = diag(τᵢ(ωᵢ))` with `r = 0` has the bounds `K_s = K_h = √K`, `η = 0`, `J = K - 1`, and
`α = 1` under `∏ᵢ νᵢ`. -/
theorem steinBounds_pi [DecidableEq ι] [Nonempty ι] {K : ℝ} (hτ : ∀ i, MemLp (τ i) 2 (ν i))
    (hτ1 : ∀ i, ∫ x, τ i x ∂ν i = 1) (hτK : ∀ i, ∫ x, τ i x ^ 2 ∂ν i ≤ K) :
    SteinBounds (Measure.pi ν) (fun ω ↦ Matrix.diagonal fun i ↦ τ i (ω i)) 0 √K √K 0
      (K - 1) 1 := by
  have hK : 1 ≤ K := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := variance_nonneg (τ i) (ν i)
    rw [variance_eq_sub (hτ i)] at h
    simp only [Pi.pow_apply, hτ1 i] at h
    linarith [hτK i]
  exact
    { Ks_nonneg := Real.sqrt_nonneg K
      Kh_nonneg := Real.sqrt_nonneg K
      η_nonneg := le_rfl
      α_pos := one_pos
      α_le_one := le_rfl
      sqMeanLE_symmPart := by
        simp only [symmPart_diagonal]
        exact sqMeanLE_diagonal (by linarith) hτ hτK
      sqMeanLE := sqMeanLE_diagonal (by linarith) hτ hτK
      residual_le := fun c ↦ by simp
      variance_trace_le := fun _ _ hB hB1 hζ hζB ↦
        variance_trace_diagonal_le hK hτ hτ1 hτK hB hB1 hζ hζB }

end AntiConcentration

end SoS
