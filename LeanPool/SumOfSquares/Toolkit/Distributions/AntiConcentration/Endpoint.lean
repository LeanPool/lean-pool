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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Envelope
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation
public import LeanPool.SumOfSquares.SubgaussianMGF
public import LeanPool.SumOfSquares.DensityOfSums
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The endpoint bound for the rescaled box majorant

The box majorant `q_δ` of `SumOfSquares.Toolkit.Distributions.AntiConcentration`, rescaled to a
variable of scale `u > 0`, is `q(t) = q_{δ/u}(t/u)` (`SoS.AntiConcentration.scaledBoxMajorant`).
Let `n = ⌊u²/(8δ²)⌋ = boxIndex (δ/u)` (`SoS.AntiConcentration.boxIndex_div`).

* `q` is a sum of squares of degree at most `4n ≤ u²/(2δ²)`, and its odd coefficients vanish
  (`SoS.AntiConcentration.isSumSq_scaledBoxMajorant`,
  `SoS.AntiConcentration.totalDegree_scaledBoxMajorant_le`,
  `SoS.AntiConcentration.four_mul_boxIndex_div_le`,
  `SoS.AntiConcentration.coeff_scaledBoxMajorant_of_odd`).
* **The interval bound** (`SoS.Derives.one_le_scaledBoxMajorant`): `{δ² - x² ≥ 0} ⊢ q ≥ 1`, in
  degree `4n`, with at most one hypothesis in each term of the proof, and size
  `max(1, 1/u)^{4n} 16 u² e^{u/δ}/δ²`, for `0 < δ ≤ u`.
* **The envelope** (`SoS.AntiConcentration.abs_eval_iterate_pderiv_scaledBoxMajorant_le`):
  `|q^{(r)}(t)| ≤ (27/4) δ^{-r} e^{t²/(2u²)}` for `r ≤ 2`, and
  `∫ q(t) e^{-t²/(2u²)} dt ≤ 7 √(2π) δ`
  (`SoS.AntiConcentration.integral_scaledBoxMajorant_mul_exp_le`).
* **The endpoint bound** (`SoS.AntiConcentration.endpointBound_scaledBoxMajorant`): if for every
  `‖μ‖ ≤ 1` the law `ν_μ` of `Z_μ = ⟨μ, Y⟩ + √(1 - ‖μ‖²) G` (`SoS.AntiConcentration.endpointLaw`)
  has density at most `B` and is sub-Gaussian with variance proxy `c > 0`, then for `0 < δ ≤ 1`
  and `u = √(2^27 c log (112/δ))`, `E q(Z_μ) ≤ (18 B + 1) δ` for every `‖μ‖ ≤ 1`; the degree is
  `4n ≤ 2^26 c log (112/δ)/δ²` (`SoS.AntiConcentration.four_mul_boxIndex_div_sqrt_le`). For one
  law: `SoS.AntiConcentration.integral_eval_scaledBoxMajorant_le`.

The endpoint bound uses two general bounds: `∫ f dν ≤ B ∫ f dμ` for `ν ≤ B μ` and `f ≥ 0`
(`MeasureTheory.integral_le_mul_integral_of_le_smul`, in `SumOfSquares.DensityOfSums`), and
`E e^{βX²} ≤ (1 - 2cβ)^{-1/2}` for `X` sub-Gaussian with variance proxy `c`, `β ≥ 0`, and
`2cβ < 1` (`ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le`, from Tau Ceti).

**Proof sketch.** Substituting `x ↦ x/u` into the interval certificate for `q_{δ/u}` gives the
interval bound, and `q^{(r)}(t) = u^{-r} q_{δ/u}^{(r)}(t/u)` the envelope; the change of variables
`t = u x` gives `∫ q(t) e^{-t²/(2u²)} dt = u √(2π) E q_{δ/u}(g) ≤ 7 √(2π) δ`. For the endpoint
bound let `ℓ = log (112/δ)`, `K = e^{2^{-26}}`, and `w = z²/(4c)`, so that
`z²/(2u²) = w/(2^26 ℓ)`. Pointwise,
`q(z) ≤ K q(z) e^{-z²/(2u²)} + (27/4) K (δ/112) e^{z²/(4c)}`: for `w ≤ ℓ` the first term is at
least `q(z)`, and for `w ≥ ℓ` the second is at least `(27/4) e^{z²/(2u²)} ≥ q(z)`, since
`2^{-26} - ℓ + w - w/(2^26 ℓ) = (w - ℓ)(1 - 1/(2^26 ℓ)) ≥ 0`. Against `ν_μ`, the density bound
makes the first term at most `7 √(2π) K B δ ≤ 18 B δ`, and `E e^{Z²/(4c)} ≤ √2` the second at most
`(27/4) √2 K δ/112 ≤ δ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SoS

open MvPolynomial

namespace AntiConcentration

/-! ### The rescaled box majorant -/

/-- The box majorant at scale `δ` for a variable of scale `u`: `q(t) = q_{δ/u}(t/u)`. -/
noncomputable def scaledBoxMajorant (u δ : ℝ) : MvPolynomial (Fin 1) ℝ :=
  aeval (fun _ ↦ C u⁻¹ * X 0) (boxMajorant (δ / u))

/-- The rescaled box majorant is a sum of squares. -/
theorem isSumSq_scaledBoxMajorant (u δ : ℝ) : IsSumSq (scaledBoxMajorant u δ) :=
  (isSumSq_boxMajorant _).map (aeval _)

/-- The rescaled box majorant has degree at most `4 ⌊u²/(8δ²)⌋`. -/
theorem totalDegree_scaledBoxMajorant_le (u δ : ℝ) :
    (scaledBoxMajorant u δ).totalDegree ≤ 4 * boxIndex (δ / u) := by
  refine (totalDegree_aeval_le (D := 1) _ fun _ _ ↦ (totalDegree_C_mul_le _ _).trans
    (totalDegree_X _).le).trans ?_
  rw [mul_one]
  exact totalDegree_boxMajorant_le _

/-- `⌊1/(8 (δ/u)²)⌋ = ⌊u²/(8δ²)⌋`. -/
theorem boxIndex_div (δ u : ℝ) : boxIndex (δ / u) = ⌊u ^ 2 / (8 * δ ^ 2)⌋₊ := by
  rw [boxIndex, div_pow, ← mul_div_assoc, one_div_div]

/-- `4 ⌊u²/(8δ²)⌋ ≤ u²/(2δ²)`. -/
theorem four_mul_boxIndex_div_le (δ u : ℝ) : (4 * boxIndex (δ / u) : ℝ) ≤ u ^ 2 / (2 * δ ^ 2) := by
  rw [boxIndex_div]
  have h := Nat.floor_le (div_nonneg (sq_nonneg u) (mul_nonneg (by norm_num) (sq_nonneg δ)) :
    (0 : ℝ) ≤ u ^ 2 / (8 * δ ^ 2))
  have e : u ^ 2 / (2 * δ ^ 2) = 4 * (u ^ 2 / (8 * δ ^ 2)) := by ring
  rw [e]
  linarith

private theorem coeff_aeval_C_mul_X (a : ℝ) (p : MvPolynomial (Fin 1) ℝ) (n : ℕ) :
    (aeval (fun _ ↦ C a * X 0 : Fin 1 → MvPolynomial (Fin 1) ℝ) p).coeff (Finsupp.single 0 n) =
      a ^ n * p.coeff (Finsupp.single 0 n) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [Finsupp.unique_single β, Fin.default_eq_zero, aeval_monomial,
      Finsupp.prod_single_index (by simp), algebraMap_eq, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    generalize β 0 = m
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true]
      ring
    · have h : Finsupp.single (0 : Fin 1) m ≠ Finsupp.single 0 n := fun h ↦
        hmn (Finsupp.single_injective 0 h)
      simp only [h, ↓reduceIte, mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

private theorem aeval_neg_boxPoly (n : ℕ) :
    aeval (fun _ ↦ C (-1) * X 0 : Fin 1 → MvPolynomial (Fin 1) ℝ) (boxPoly n) = boxPoly n := by
  rw [boxPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, algebraMap_eq, map_pow, aeval_X, mul_pow, ← map_pow,
    (even_two_mul j).neg_one_pow, map_one, one_mul]

/-- The box majorant is even: its odd coefficients vanish. -/
theorem coeff_boxMajorant_of_odd (δ : ℝ) {n : ℕ} (hn : Odd n) :
    (boxMajorant δ).coeff (Finsupp.single 0 n) = 0 := by
  have h := coeff_aeval_C_mul_X (-1) (boxMajorant δ) n
  rw [boxMajorant, map_mul, map_pow, aeval_neg_boxPoly, aeval_C, algebraMap_eq, hn.neg_one_pow,
    ← boxMajorant] at h
  linarith

/-- The rescaled box majorant is even: its odd coefficients vanish. -/
theorem coeff_scaledBoxMajorant_of_odd (u δ : ℝ) :
    ∀ n, Odd n → (scaledBoxMajorant u δ).coeff (Finsupp.single 0 n) = 0 := fun n hn ↦ by
  rw [scaledBoxMajorant, coeff_aeval_C_mul_X, coeff_boxMajorant_of_odd _ hn, mul_zero]

private theorem pderiv_aeval_C_mul_X (a : ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    pderiv 0 (aeval (fun _ ↦ C a * X 0 : Fin 1 → MvPolynomial (Fin 1) ℝ) p) =
      C a * aeval (fun _ ↦ C a * X 0) (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    rw [Fin.fin_one_eq_zero i]
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X_self,
      pderiv_C, mul_one, mul_zero, add_zero]
    ring

private theorem iterate_pderiv_aeval_C_mul_X (a : ℝ) (p : MvPolynomial (Fin 1) ℝ) (r : ℕ) :
    (pderiv 0)^[r] (aeval (fun _ ↦ C a * X 0 : Fin 1 → MvPolynomial (Fin 1) ℝ) p) =
      C (a ^ r) * aeval (fun _ ↦ C a * X 0) ((pderiv 0)^[r] p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_C_mul, pderiv_aeval_C_mul_X,
      Function.iterate_succ_apply', ← mul_assoc, ← map_mul, pow_succ]

private theorem eval_aeval_C_mul_X (a t : ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    eval (fun _ ↦ t) (aeval (fun _ ↦ C a * X 0 : Fin 1 → MvPolynomial (Fin 1) ℝ) p) =
      eval (fun _ ↦ a * t) p := by
  have h := comp_aeval_apply (aeval fun _ : Fin 1 ↦ t) (f := fun _ ↦ C a * X 0) p
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h

/-- **The envelope of the rescaled box majorant**:
`|q^{(r)}(t)| ≤ (27/4) δ^{-r} e^{t²/(2u²)}` for `r ≤ 2`, `δ > 0`, and `u > 0`. -/
theorem abs_eval_iterate_pderiv_scaledBoxMajorant_le {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) {r : ℕ}
    (hr : r ≤ 2) (t : ℝ) :
    |eval (fun _ ↦ t) ((pderiv 0)^[r] (scaledBoxMajorant u δ))| ≤
      27 / 4 / δ ^ r * Real.exp (t ^ 2 / (2 * u ^ 2)) := by
  rw [scaledBoxMajorant, iterate_pderiv_aeval_C_mul_X, map_mul, eval_C, eval_aeval_C_mul_X,
    abs_mul, abs_of_pos (pow_pos (inv_pos.2 hu) r)]
  have h := abs_eval_iterate_pderiv_boxMajorant_le (div_pos hδ hu) hr (u⁻¹ * t)
  have e : (u⁻¹ * t) ^ 2 / 2 = t ^ 2 / (2 * u ^ 2) := by field_simp
  rw [e] at h
  calc u⁻¹ ^ r * |eval (fun _ ↦ u⁻¹ * t) ((pderiv 0)^[r] (boxMajorant (δ / u)))|
      ≤ u⁻¹ ^ r * (27 / 4 / (δ / u) ^ r * Real.exp (t ^ 2 / (2 * u ^ 2))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (u⁻¹ * u) ^ r * (27 / 4 / δ ^ r * Real.exp (t ^ 2 / (2 * u ^ 2))) := by
        rw [div_pow, div_div_eq_mul_div]
        ring
    _ = 27 / 4 / δ ^ r * Real.exp (t ^ 2 / (2 * u ^ 2)) := by
        rw [inv_mul_cancel₀ hu.ne', one_pow, one_mul]

private theorem integral_eval_gaussianReal (p : MvPolynomial (Fin 1) ℝ) :
    ∫ y, eval (fun _ ↦ y) p ∂gaussianReal 0 1 = Gaussian.expect p := by
  rw [Gaussian.expect_eq_integral]
  exact (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm.integral_comp'
    (fun x ↦ eval x p)

private theorem integrable_eval_gaussianReal (p : MvPolynomial (Fin 1) ℝ) :
    Integrable (fun y ↦ eval (fun _ ↦ y) p) (gaussianReal 0 1) :=
  (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm.integrable_comp_of_integrable
    (Gaussian.integrable_eval_pi_gaussianReal p)

private theorem gaussianPDFReal_smul (P y : ℝ) :
    gaussianPDFReal 0 1 y • P = (√(2 * Real.pi))⁻¹ * (P * Real.exp (-y ^ 2 / 2)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  ring

private theorem eval_scaledBoxMajorant_mul_exp {u : ℝ} (hu : u ≠ 0) (δ t : ℝ) :
    eval (fun _ ↦ t) (scaledBoxMajorant u δ) * Real.exp (-t ^ 2 / (2 * u ^ 2)) =
      eval (fun _ ↦ u⁻¹ * t) (boxMajorant (δ / u)) * Real.exp (-(u⁻¹ * t) ^ 2 / 2) := by
  rw [scaledBoxMajorant, eval_aeval_C_mul_X]
  congr 2
  field_simp

private theorem integrable_eval_mul_exp (p : MvPolynomial (Fin 1) ℝ) :
    Integrable fun y ↦ eval (fun _ ↦ y) p * Real.exp (-y ^ 2 / 2) := by
  have h := integrable_eval_gaussianReal p
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  simp_rw [toReal_gaussianPDF, gaussianPDFReal_smul] at h
  have h' := h.const_mul √(2 * Real.pi)
  have hπ : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp_rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul] at h'
  exact h'

/-- The rescaled box majorant is integrable against `e^{-t²/(2u²)}`. -/
theorem integrable_scaledBoxMajorant_mul_exp {u : ℝ} (hu : u ≠ 0) (δ : ℝ) :
    Integrable fun t ↦ eval (fun _ ↦ t) (scaledBoxMajorant u δ) *
      Real.exp (-t ^ 2 / (2 * u ^ 2)) := by
  simp_rw [eval_scaledBoxMajorant_mul_exp hu]
  exact (integrable_eval_mul_exp (boxMajorant (δ / u))).comp_mul_left' (inv_ne_zero hu)

/-- `∫ q(t) e^{-t²/(2u²)} dt ≤ 7 √(2π) δ` for the rescaled box majorant, `δ > 0`, and `u > 0`. -/
theorem integral_scaledBoxMajorant_mul_exp_le {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    ∫ t, eval (fun _ ↦ t) (scaledBoxMajorant u δ) * Real.exp (-t ^ 2 / (2 * u ^ 2)) ≤
      7 * √(2 * Real.pi) * δ := by
  simp_rw [eval_scaledBoxMajorant_mul_exp hu.ne']
  rw [Measure.integral_comp_inv_mul_left (fun y ↦ eval (fun _ ↦ y) (boxMajorant (δ / u)) *
    Real.exp (-y ^ 2 / 2)), abs_of_pos hu, smul_eq_mul]
  have hπ : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hE : ∫ y, eval (fun _ ↦ y) (boxMajorant (δ / u)) * Real.exp (-y ^ 2 / 2) =
      √(2 * Real.pi) * Gaussian.expect (boxMajorant (δ / u)) := by
    rw [← integral_eval_gaussianReal, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [gaussianPDFReal_smul]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
  rw [hE]
  have h7 := expect_boxMajorant_le (div_pos hδ hu)
  calc u * (√(2 * Real.pi) * Gaussian.expect (boxMajorant (δ / u)))
      ≤ u * (√(2 * Real.pi) * (7 * (δ / u))) := by gcongr
    _ = 7 * √(2 * Real.pi) * δ := by field_simp

/-! ### The endpoint bound -/

/-- `ℓ = log (112/δ)` has `2^26 ℓ ≥ 1` for `0 < δ ≤ 1`. -/
private theorem one_le_mul_log {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ 2 ^ 26 * Real.log (112 / δ) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 112) hδ)
  rw [inv_div] at h
  have : δ / 112 ≤ 1 / 112 := by linarith
  linarith

/-- The pointwise bound behind the endpoint bound, in the variable `w = z²/(4c)`:
`Q ≤ K Q e^{-w/(2^26 ℓ)} + (27/4) K e^{-ℓ} e^w` for `K = e^{2^{-26}}`, when
`0 ≤ Q ≤ (27/4) e^{w/(2^26 ℓ)}`. -/
private theorem le_add_of_le_envelope {Q w ℓ : ℝ} (hℓ : 1 ≤ 2 ^ 26 * ℓ) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 27 / 4 * Real.exp (w / (2 ^ 26 * ℓ))) :
    Q ≤ Real.exp (1 / 2 ^ 26) * (Q * Real.exp (-(w / (2 ^ 26 * ℓ)))) +
      27 / 4 * Real.exp (1 / 2 ^ 26) * Real.exp (-ℓ) * Real.exp w := by
  have hℓ0 : 0 < ℓ := by linarith
  set k := 1 / (2 ^ 26 * ℓ) with hk
  have hk0 : 0 < k := by positivity
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; exact hℓ
  have hℓk : ℓ * k = 1 / 2 ^ 26 := by rw [hk]; field_simp
  have hwk : w / (2 ^ 26 * ℓ) = w * k := by rw [hk]; ring
  rw [hwk] at hQ ⊢
  rcases le_total w ℓ with h | h
  · have h1 : 1 ≤ Real.exp (1 / 2 ^ 26) * Real.exp (-(w * k)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_right h hk0.le]
    have h2 : 0 ≤ 27 / 4 * Real.exp (1 / 2 ^ 26) * Real.exp (-ℓ) * Real.exp w := by positivity
    nlinarith
  · have h1 : Real.exp (w * k) ≤ Real.exp (1 / 2 ^ 26) * Real.exp (-ℓ) * Real.exp w := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hk1)]
    have h2 : 0 ≤ Real.exp (1 / 2 ^ 26) * (Q * Real.exp (-(w * k))) := by positivity
    nlinarith

/-- The pointwise bound `q(z) ≤ K q(z) e^{-z²/(2u²)} + (27/4) K (δ/112) e^{z²/(4c)}`,
`K = e^{2^{-26}}`, for `u² = 2^27 c log (112/δ)`. -/
private theorem eval_scaledBoxMajorant_le_add {δ c u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c)
    (hu : 0 < u) (hu2 : u ^ 2 = 2 ^ 27 * c * Real.log (112 / δ)) (z : ℝ) :
    eval (fun _ ↦ z) (scaledBoxMajorant u δ) ≤
      Real.exp (1 / 2 ^ 26) * (eval (fun _ ↦ z) (scaledBoxMajorant u δ) *
        Real.exp (-z ^ 2 / (2 * u ^ 2))) +
      27 / 4 * Real.exp (1 / 2 ^ 26) * (δ / 112) * Real.exp (1 / (4 * c) * z ^ 2) := by
  have hℓ := one_le_mul_log hδ hδ1
  have hℓ0 : 0 < Real.log (112 / δ) := by linarith
  have hq0 : 0 ≤ eval (fun _ ↦ z) (scaledBoxMajorant u δ) :=
    ((isSumSq_scaledBoxMajorant u δ).map (eval fun _ ↦ z)).nonneg
  have henv := abs_eval_iterate_pderiv_scaledBoxMajorant_le hu hδ (r := 0) (by norm_num) z
  simp only [Function.iterate_zero_apply, pow_zero, div_one] at henv
  have hw : z ^ 2 / (2 * u ^ 2) = z ^ 2 / (4 * c) / (2 ^ 26 * Real.log (112 / δ)) := by
    rw [hu2]
    field_simp
    ring
  rw [hw] at henv
  have h := le_add_of_le_envelope hℓ hq0 ((le_abs_self _).trans henv)
  have hℓe : Real.exp (-Real.log (112 / δ)) = δ / 112 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [hℓe] at h
  rw [neg_div, hw, show 1 / (4 * c) * z ^ 2 = z ^ 2 / (4 * c) by ring]
  exact h

private theorem endpoint_arith {K s B δ I S : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 101 / 100)
    (hs0 : 0 ≤ s) (hs : s ≤ 251 / 100) (hB : 0 ≤ B) (hδ : 0 < δ) (hI : I ≤ B * (7 * s * δ))
    (hS : S ≤ 2) : K * I + 27 / 4 * K * (δ / 112) * S ≤ (18 * B + 1) * δ := by
  have hKs : K * s ≤ 101 / 100 * (251 / 100) := mul_le_mul hK hs hs0 (by norm_num)
  have hBδ : 0 ≤ B * δ := mul_nonneg hB hδ.le
  have h1 : K * I ≤ 7 * (K * s) * (B * δ) := by
    have := mul_le_mul_of_nonneg_left hI hK0
    linarith
  have h2 : 7 * (K * s) * (B * δ) ≤ 18 * (B * δ) := by nlinarith
  have h3 : 27 / 4 * K * (δ / 112) * S ≤ 27 / 4 * K * (δ / 112) * 2 :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h4 : K * δ ≤ 101 / 100 * δ := mul_le_mul_of_nonneg_right hK hδ.le
  nlinarith

/-- `e^{2^{-26}} ≤ 101/100` and `√(2π) ≤ 251/100`. -/
private theorem exp_le_and_sqrt_le : Real.exp (1 / 2 ^ 26) ≤ 101 / 100 ∧
    √(2 * Real.pi) ≤ 251 / 100 := by
  refine ⟨(Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le.trans
    (by norm_num), ?_⟩
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [Real.pi_lt_d2]

variable {ν : Measure ℝ} {δ B : ℝ} {c : ℝ≥0}

/-- A law `ν` with density at most `B` that is sub-Gaussian with variance proxy `c > 0`
integrates the rescaled box majorant at scale `u = √(2^27 c log (112/δ))`, `0 < δ ≤ 1`. -/
theorem integrable_eval_scaledBoxMajorant (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c)
    (hν : ν ≤ ENNReal.ofReal B • volume) (hσ : HasSubgaussianMGF id c ν) :
    Integrable (fun z ↦ eval (fun _ ↦ z)
      (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ)) ν := by
  have hℓ0 : 0 < Real.log (112 / δ) := by linarith [one_le_mul_log hδ hδ1]
  have hc0 : (0 : ℝ) < c := hc
  set u := √(2 ^ 27 * c * Real.log (112 / δ))
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = 2 ^ 27 * c * Real.log (112 / δ) := Real.sq_sqrt (by positivity)
  have hg1 := ((integrable_scaledBoxMajorant_mul_exp hu.ne' δ).smul_measure
    ENNReal.ofReal_ne_top).mono_measure hν
  have hg2 : Integrable (fun z ↦ Real.exp (1 / (4 * c) * z ^ 2)) ν :=
    hσ.integrable_exp_mul_sq (by field_simp; norm_num)
  refine ((hg1.const_mul (Real.exp (1 / 2 ^ 26))).add
    (hg2.const_mul (27 / 4 * Real.exp (1 / 2 ^ 26) * (δ / 112)))).mono'
    ((continuous_eval _).comp (continuous_pi fun _ ↦ continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    ((isSumSq_scaledBoxMajorant u δ).map (eval fun _ ↦ z)).nonneg]
  exact eval_scaledBoxMajorant_le_add hδ hδ1 hc0 hu hu2 z

/-- **The endpoint bound for one law**: a law `ν` with density at most `B` that is sub-Gaussian
with variance proxy `c > 0` has `∫ q dν ≤ (18 B + 1) δ` for the rescaled box majorant `q` at scale
`u = √(2^27 c log (112/δ))`, `0 < δ ≤ 1`. -/
theorem integral_eval_scaledBoxMajorant_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hν : ν ≤ ENNReal.ofReal B • volume) (hσ : HasSubgaussianMGF id c ν) :
    ∫ z, eval (fun _ ↦ z) (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ) ∂ν ≤
      (18 * B + 1) * δ := by
  have hint := integrable_eval_scaledBoxMajorant hδ hδ1 hc hν hσ
  have hℓ0 : 0 < Real.log (112 / δ) := by linarith [one_le_mul_log hδ hδ1]
  have hc0 : (0 : ℝ) < c := hc
  set u := √(2 ^ 27 * c * Real.log (112 / δ))
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = 2 ^ 27 * c * Real.log (112 / δ) := Real.sq_sqrt (by positivity)
  set q := scaledBoxMajorant u δ
  have hq0 : ∀ z : ℝ, 0 ≤ eval (fun _ ↦ z) q := fun z ↦
    ((isSumSq_scaledBoxMajorant u δ).map (eval fun _ ↦ z)).nonneg
  have hvol := integrable_scaledBoxMajorant_mul_exp hu.ne' δ
  have hg1 := (hvol.smul_measure ENNReal.ofReal_ne_top).mono_measure hν
  have hβ : 2 * (c : ℝ) * (1 / (4 * c)) < 1 := by field_simp; norm_num
  have hg2 : Integrable (fun z ↦ Real.exp (1 / (4 * c) * z ^ 2)) ν :=
    hσ.integrable_exp_mul_sq hβ
  set K := Real.exp (1 / 2 ^ 26)
  have hI : ∫ z, eval (fun _ ↦ z) q * Real.exp (-z ^ 2 / (2 * u ^ 2)) ∂ν ≤
      B * (7 * √(2 * Real.pi) * δ) :=
    (integral_le_mul_integral_of_le_smul hB hν (fun z ↦ mul_nonneg (hq0 z) (Real.exp_pos _).le)
      hvol).trans (mul_le_mul_of_nonneg_left (integral_scaledBoxMajorant_mul_exp_le hu hδ) hB)
  have hS : ∫ z, Real.exp (1 / (4 * c) * z ^ 2) ∂ν ≤ 2 := by
    refine (hσ.integral_exp_mul_sq_le (by positivity) hβ).trans ?_
    rw [show 1 - 2 * (c : ℝ) * (1 / (4 * c)) = 1 / 2 by field_simp; norm_num, neg_div,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num),
      Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  calc ∫ z, eval (fun _ ↦ z) q ∂ν
      ≤ ∫ z, (K * (eval (fun _ ↦ z) q * Real.exp (-z ^ 2 / (2 * u ^ 2))) +
          27 / 4 * K * (δ / 112) * Real.exp (1 / (4 * c) * z ^ 2)) ∂ν :=
        integral_mono hint ((hg1.const_mul K).add (hg2.const_mul _))
          fun z ↦ eval_scaledBoxMajorant_le_add hδ hδ1 hc0 hu hu2 z
    _ = K * ∫ z, eval (fun _ ↦ z) q * Real.exp (-z ^ 2 / (2 * u ^ 2)) ∂ν +
          27 / 4 * K * (δ / 112) * ∫ z, Real.exp (1 / (4 * c) * z ^ 2) ∂ν := by
        rw [integral_add (hg1.const_mul K) (hg2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ (18 * B + 1) * δ :=
        endpoint_arith (Real.exp_pos _).le exp_le_and_sqrt_le.1 (Real.sqrt_nonneg _)
          exp_le_and_sqrt_le.2 hB hδ hI hS

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- The law of `Z_μ = ⟨μ, Y⟩ + √(1 - ‖μ‖²) G` under `P ⊗ N(0, 1)`: `G` is a standard Gaussian
independent of `Y`. -/
noncomputable def endpointLaw (P : Measure Ω) (Y : Ω → ι → ℝ) (μ : ι → ℝ) : Measure ℝ :=
  (P.prod (gaussianReal 0 1)).map fun p ↦ ∑ i, μ i * Y p.1 i + √(1 - ∑ i, μ i ^ 2) * p.2

/-- The iterated integral `E f(Z_μ)` of the endpoint bound is the integral against the law of
`Z_μ`, for `f` continuous and integrable against it. -/
theorem integral_integral_eq_integral_endpointLaw {P : Measure Ω} [SFinite P]
    {Y : Ω → ι → ℝ} (hY : AEMeasurable Y P) (μ : ι → ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hfi : Integrable f (endpointLaw P Y μ)) :
    ∫ ω, ∫ g, f (∑ i, μ i * Y ω i + √(1 - ∑ i, μ i ^ 2) * g) ∂gaussianReal 0 1 ∂P =
      ∫ z, f z ∂endpointLaw P Y μ := by
  have h1 : AEMeasurable (fun p : Ω × ℝ ↦ Y p.1) (P.prod (gaussianReal 0 1)) := hY.comp_fst
  have hZ : AEMeasurable (fun p : Ω × ℝ ↦ ∑ i, μ i * Y p.1 i + √(1 - ∑ i, μ i ^ 2) * p.2)
      (P.prod (gaussianReal 0 1)) := by
    fun_prop
  rw [endpointLaw] at hfi ⊢
  rw [integral_map hZ hf.aestronglyMeasurable]
  exact (integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable hZ).1 hfi)).symm

/-- **The endpoint bound for the rescaled box majorant**: if for every `‖μ‖ ≤ 1` the law of
`Z_μ = ⟨μ, Y⟩ + √(1 - ‖μ‖²) G` has density at most `B` and is sub-Gaussian with variance proxy
`c > 0`, then `E q(Z_μ) ≤ (18 B + 1) δ` for every `‖μ‖ ≤ 1`, for the box majorant `q` rescaled to
`u = √(2^27 c log (112/δ))`, `0 < δ ≤ 1`. -/
theorem endpointBound_scaledBoxMajorant {P : Measure Ω} [SFinite P] {Y : Ω → ι → ℝ}
    (hY : AEMeasurable Y P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hν : ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → endpointLaw P Y μ ≤ ENNReal.ofReal B • volume)
    (hσ : ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → HasSubgaussianMGF id c (endpointLaw P Y μ)) :
    EndpointBound P Y (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ)
      ((18 * B + 1) * δ) := fun μ hμ ↦
  (integral_integral_eq_integral_endpointLaw hY μ
    ((continuous_eval _).comp (continuous_pi fun _ ↦ continuous_id))
    (integrable_eval_scaledBoxMajorant hδ hδ1 hc (hν μ hμ) (hσ μ hμ))).trans_le
    (integral_eval_scaledBoxMajorant_le hδ hδ1 hc hB (hν μ hμ) (hσ μ hμ))

/-- The degree `4 ⌊2^24 c log (112/δ)/δ²⌋` of the box majorant rescaled to
`u = √(2^27 c log (112/δ))` is at most `2^26 c log (112/δ)/δ²`, for `0 < δ ≤ 1`. -/
theorem four_mul_boxIndex_div_sqrt_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (4 * boxIndex (δ / √(2 ^ 27 * c * Real.log (112 / δ))) : ℝ) ≤
      2 ^ 26 * c * Real.log (112 / δ) / δ ^ 2 := by
  have hℓ0 : 0 < Real.log (112 / δ) := by linarith [one_le_mul_log hδ hδ1]
  have h := four_mul_boxIndex_div_le δ (√(2 ^ 27 * c * Real.log (112 / δ)))
  rw [Real.sq_sqrt (by positivity)] at h
  calc _ ≤ 2 ^ 27 * c * Real.log (112 / δ) / (2 * δ ^ 2) := h
    _ = 2 ^ 26 * c * Real.log (112 / δ) / δ ^ 2 := by ring

end AntiConcentration

namespace Derives

open AntiConcentration

/-- **The rescaled box majorant is at least `1` on `[-δ, δ]`**: `{δ² - x² ≥ 0} ⊢ q ≥ 1` for
`q(t) = q_{δ/u}(t/u)`, in degree `4n`, `n = ⌊u²/(8δ²)⌋`, with at most one hypothesis in each
term of the proof, and size `max(1, 1/u)^{4n} 16 u² e^{u/δ}/δ²`, for `0 < δ ≤ u`. -/
theorem one_le_scaledBoxMajorant {u δ : ℝ} (hδ : 0 < δ) (hδu : δ ≤ u) :
    Derives (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1)) (4 * boxIndex (δ / u)) 1
      (max 1 u⁻¹ ^ (4 * boxIndex (δ / u)) * (16 * u ^ 2 * Real.exp (u / δ) / δ ^ 2))
      (scaledBoxMajorant u δ - 1) := by
  have hu : 0 < u := hδ.trans_le hδu
  set A : System (Fin 1) := System.ineqs {C (δ ^ 2) - X 0 ^ 2}
  set φ : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ C u⁻¹ * X 0
  have hB : ∀ b ∈ (System.ineqs {C ((δ / u) ^ 2) - X 0 ^ 2} : System (Fin 1)).ineq,
      Derives A ((aeval φ b).totalDegree + 0) 1 (1 * coeffNorm1 (aeval φ b)) (aeval φ b) := by
    intro b hb
    simp only [System.ineq_ineqs, Set.mem_singleton_iff] at hb
    subst hb
    set p : MvPolynomial (Fin 1) ℝ := C (δ ^ 2) - X 0 ^ 2 with hp
    have e : aeval φ (C ((δ / u) ^ 2) - X 0 ^ 2) = C (u⁻¹ ^ 2) * p := by
      simp only [hp, φ, map_sub, aeval_C, algebraMap_eq, map_pow, aeval_X, map_mul,
        div_eq_mul_inv]
      ring
    have hd : p.totalDegree ≤ (C (u⁻¹ ^ 2) * p).totalDegree := by
      have h := totalDegree_C_mul_le (u ^ 2) (C (u⁻¹ ^ 2) * p)
      rwa [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hu.ne', one_pow, map_one,
        one_mul] at h
    rw [e, one_mul, coeffNorm1_C_mul, abs_of_nonneg (by positivity), add_zero]
    exact (Derives.of_mem (A := A) (Set.mem_singleton _) hd le_rfl).C_mul (by positivity)
  have h := (one_le_boxMajorant (div_pos hδ hu) ((div_le_one hu).2 hδu)).apply (A := A) φ
    (e := 1) (L := max 1 u⁻¹) (c := 1) (d := 0) (q' := 1)
    (fun _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le) (le_max_left _ _)
    (fun _ ↦ by
      rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_pos (inv_pos.2 hu)]
      exact le_max_right _ _)
    le_rfl hB (fun b hb ↦ by simp [System.ineqs] at hb)
  refine ((h.mono_width (le_of_eq (mul_one 1))).mono (by simp) (le_of_eq ?_)).congr ?_
  · rw [one_pow, one_mul, one_div_div]
    congr 1
    field_simp
  · rw [map_sub, map_one]
    rfl

end Derives

end SoS
