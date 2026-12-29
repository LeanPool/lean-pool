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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation
public import LeanPool.SumOfSquares.Toolkit.Distributions.Positive
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Univariate
public import LeanPool.SumOfSquares.Chebyshev

/-!
# Derivative bounds from envelopes and certified moments

Let `Y` be a random vector in `ℝ^ι` on a probability space `(Ω, P)` with `E ‖Y‖^{2N} < ∞`, and
`G` a standard Gaussian independent of `Y`. The law of `(Y, G)` on `ℝ^{Option ι}`, with `G` in
the coordinate `none`, is `SoS.AntiConcentration.jointLaw`, the image of `P ⊗ N(0, 1)` under
`(ω, g) ↦ (Y(ω), g)` (`SoS.AntiConcentration.jointVec`, `SoS.AntiConcentration.jointLaw_eq_map`);
it has `E ‖(Y, G)‖^{2N} < ∞` when `E ‖Y‖^{2N} < ∞`
(`SoS.AntiConcentration.integrable_jointLaw_sum_sq_pow`). With
`W_{ρ,μ}(v) = ⟨ρ v + (1 - ρ) μ, Y⟩ + √(1 - ρ²) √(1 - ‖μ‖²) G`
(`SoS.AntiConcentration.interpPoly`), the derivative bound `E L' p(W_{ρ,μ}(v))² ≤ B²` for
`‖μ‖ ≤ 1`, `ρ ∈ [0, 1]`, and sphere pseudo-expectations `L'` of degree `2m`
(`SoS.AntiConcentration.DerivBound`) follows from:

* **An envelope** (`SoS.AntiConcentration.derivBound_of_envelope`): if
  `p(t)² ≤ ∑_{j ≤ N} c_j t^{2j}` for all real `t`, with `c_j ≥ 0` and `N ≤ m`, and
  `E L' W_{ρ,μ}(v)^{2j} ≤ U_j` for `j ≤ N`, then `DerivBound P Y p m B` when
  `∑_{j ≤ N} c_j U_j ≤ B²`.
* **Certified moments of `(Y, G)`** (`SoS.AntiConcentration.integral_apply_interpPoly_pow_le`):
  if `D_j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}` is a sum of squares in the indeterminates `a`, with
  `D_j ≥ 0`, for `j ≤ N ≤ m`, then `E L' W_{ρ,μ}(v)^{2j} ≤ D_j 2^j`.
* **A Gaussian envelope** (`SoS.AntiConcentration.derivBound_of_abs_le_exp_sq`): for `deg p ≤ m`,
  `b ≥ 0`, and the certified moments for `j ≤ m`, if `|p(t)| ≤ c e^{b t²}`, then
  `DerivBound P Y p m B` when `2c² ∑_{j ≤ m} (144 b)^j D_j 2^j / j! ≤ B²`.

**Proof sketch.** *Envelope*: `∑_j c_j t^{2j} - p(t)² ≥ 0` on the real line is a sum of two
squares `A² + B²` (`SoS.exists_sq_add_sq_of_nonneg`); as leading terms of squares do not cancel,
`deg p, deg A, deg B ≤ N`. Substituting `t = W` and applying `L'` gives
`L' p(W)² ≤ ∑_j c_j L' W^{2j}` pointwise in `(ω, g)`; integrate. *Certified moments*:
`W = ⟨w(v), (Y, G)⟩` for the affine `w(v) = (ρ v + (1 - ρ) μ, √(1 - ρ²) √(1 - ‖μ‖²))`, so
expanding in monomials `E L' W^{2j} = L' E ⟨w(v), (Y, G)⟩^{2j} ≤ D_j L' ‖w(v)‖^{2j}`, by
substituting `a = w(v)` in the sum of squares. Modulo `‖v‖² - 1`,
`2 - ‖w(v)‖² = c₀ + ρ (1 - ρ) ‖v - μ‖²` with `c₀ = 2 - ρ - (1 - ρ) ‖μ‖² - (1 - ρ²)(1 - ‖μ‖²) ≥ 0`,
and `2^j - s^j = (2 - s) ∑_{i < j} 2^i s^{j - 1 - i}` gives `L' ‖w(v)‖^{2j} ≤ 2^j`.
*Gaussian envelope*: `p(t)² ≤ 2c² ∑_{j ≤ m} (144 b)^j t^{2j}/j!`
(`Polynomial.sq_eval_le_of_abs_eval_le_exp_sq`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset MeasureTheory ProbabilityTheory
open scoped Nat

namespace AntiConcentration

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- The law of `(Y, G)` on `Option ι → ℝ`, with a standard Gaussian `G` independent of `Y` in the
coordinate `none`. -/
noncomputable def jointLaw (P : Measure Ω) (Y : Ω → ι → ℝ) : Measure (Option ι → ℝ) :=
  (P.prod (gaussianReal 0 1)).map fun z o ↦ o.elim z.2 (Y z.1)

/-- The joint law of `(Y, G)` is a probability measure. -/
instance isProbabilityMeasure_jointLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ι → ℝ} : IsProbabilityMeasure (jointLaw P Y) := by
  unfold jointLaw
  infer_instance

/-! ### Integrals against the joint law -/

/-- `∫ Λ(F(x)) dν = Λ(E_ν F)` for a linear functional `Λ` of the coefficients of `F`, when the
monomials of `F` are integrable. -/
private theorem integral_apply_eval {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℝ R]
    {ν : Measure (σ → ℝ)} (Λ : R →ₗ[ℝ] ℝ) (F : MvPolynomial σ R)
    (hF : ∀ β ∈ F.support, Integrable (fun x ↦ ∏ i, x i ^ β i) ν) :
    Integrable (fun x ↦ Λ (eval (fun i ↦ algebraMap ℝ R (x i)) F)) ν ∧
      ∫ x, Λ (eval (fun i ↦ algebraMap ℝ R (x i)) F) ∂ν =
        Λ (momentExpect (measureMoment ν) F) := by
  have h : ∀ x : σ → ℝ, Λ (eval (fun i ↦ algebraMap ℝ R (x i)) F) =
      ∑ β ∈ F.support, (∏ i, x i ^ β i) * Λ (F.coeff β) := fun x ↦ by
    rw [eval_eq', map_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    simp_rw [← map_pow, ← map_prod, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
      smul_eq_mul]
  simp_rw [h]
  refine ⟨integrable_finsetSum _ fun β hβ ↦ (hF β hβ).mul_const _, ?_⟩
  rw [integral_finsetSum _ fun β hβ ↦ (hF β hβ).mul_const _, momentExpect, map_sum]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [integral_mul_const, map_smul, smul_eq_mul, measureMoment]

variable {P : Measure Ω} {Y : Ω → ι → ℝ}

/-- The vector `(Y(ω), g)` on `Option ι`, with `g` in the coordinate `none`. -/
def jointVec (Y : Ω → ι → ℝ) (z : Ω × ℝ) (o : Option ι) : ℝ := o.elim z.2 (Y z.1)

omit [Fintype ι] in
/-- The joint law of `(Y, G)` is the law of `(Y(ω), g)` under `P ⊗ N(0, 1)`. -/
theorem jointLaw_eq_map : jointLaw P Y = (P.prod (gaussianReal 0 1)).map (jointVec Y) := rfl

omit [Fintype ι] in
/-- `(ω, g) ↦ (Y(ω), g)` is almost everywhere measurable when `Y` is. -/
theorem aemeasurable_jointVec [Countable ι] (hY : AEMeasurable Y P) :
    AEMeasurable (jointVec Y) (P.prod (gaussianReal 0 1)) := by
  refine AEMeasurable.of_eval fun o ↦ ?_
  cases o with
  | none => exact measurable_snd.aemeasurable
  | some i => exact ((measurable_pi_apply i).comp_aemeasurable hY).comp_fst

/-- `E ‖(Y, G)‖^{2N} < ∞` when `E ‖Y‖^{2N} < ∞`. -/
theorem integrable_jointLaw_sum_sq_pow [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    {N : ℕ} (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ N) P) :
    Integrable (fun x : Option ι → ℝ ↦ (∑ o, x o ^ 2) ^ N) (jointLaw P Y) := by
  rw [jointLaw_eq_map, integrable_map_measure (by fun_prop : Continuous fun x : Option ι → ℝ ↦
    (∑ o, x o ^ 2) ^ N).aestronglyMeasurable (aemeasurable_jointVec hY)]
  have h : ((fun x : Option ι → ℝ ↦ (∑ o, x o ^ 2) ^ N) ∘ jointVec Y) = fun z ↦
      ∑ k ∈ range (N + 1), ((∑ i, Y z.1 i ^ 2) ^ (N - k) * (N.choose k : ℝ)) * z.2 ^ (2 * k) := by
    funext z
    simp only [Function.comp_apply, jointVec, Fintype.sum_option, Option.elim]
    rw [add_pow]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h]
  exact integrable_finsetSum _ fun k _ ↦
    ((integrable_sum_sq_pow_of_le hY hint (Nat.sub_le N k)).mul_const _).mul_prod
      (Gaussian.integrable_pow_gaussianReal _)

/-- For `F` of degree at most `2N` in `x`, `(ω, g) ↦ Λ(F(Y(ω), g))` is integrable, with
`E Λ(F(Y, G)) = Λ(E F)`. -/
private theorem integral_apply_eval_jointVec [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    {N : ℕ} (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ N) P) {R : Type*} [CommRing R]
    [Algebra ℝ R] (Λ : R →ₗ[ℝ] ℝ) {F : MvPolynomial (Option ι) R} (hF : F.totalDegree ≤ 2 * N) :
    Integrable (fun z ↦ Λ (eval (fun o ↦ algebraMap ℝ R (jointVec Y z o)) F))
        (P.prod (gaussianReal 0 1)) ∧
      ∫ ω, ∫ g, Λ (eval (fun o ↦ algebraMap ℝ R (jointVec Y (ω, g) o)) F) ∂gaussianReal 0 1 ∂P =
        Λ (momentExpect (measureMoment (jointLaw P Y)) F) := by
  obtain ⟨hi, he⟩ := integral_apply_eval Λ F fun β hβ ↦
    integrable_monomial_of_integrable (integrable_jointLaw_sum_sq_pow hY hint)
      ((le_totalDegree hβ).trans hF)
  rw [jointLaw_eq_map] at hi
  have hi' : Integrable (fun z ↦ Λ (eval (fun o ↦ algebraMap ℝ R (jointVec Y z o)) F))
      (P.prod (gaussianReal 0 1)) :=
    (integrable_map_measure hi.1 (aemeasurable_jointVec hY)).1 hi
  refine ⟨hi', ?_⟩
  rw [← he, jointLaw_eq_map, integral_map (aemeasurable_jointVec hY) hi.1, integral_prod _ hi']

/-! ### The interpolation as a pairing -/

/-- The weights `w(v) = (ρ v + (1 - ρ) μ, √(1 - ρ²) √(1 - ‖μ‖²))`, affine in `v`. -/
private noncomputable def wvec (ρ : ℝ) (μ : ι → ℝ) (o : Option ι) : MvPolynomial ι ℝ :=
  o.elim (C (√(1 - ρ ^ 2) * √(1 - ∑ i, μ i ^ 2))) fun i ↦ C ρ * X i + C ((1 - ρ) * μ i)

private theorem totalDegree_wvec_le (ρ : ℝ) (μ : ι → ℝ) (o : Option ι) :
    (wvec ρ μ o).totalDegree ≤ 1 := by
  cases o with
  | none => exact (totalDegree_C _).le.trans zero_le_one
  | some i =>
    exact (totalDegree_add_le_of_le ((totalDegree_C_mul_le _ _).trans (totalDegree_X _).le)
      (totalDegree_C _).le).trans (by simp)

omit [MeasurableSpace Ω] in
/-- `W_{ρ,μ}(v) = ⟨w(v), (x, g)⟩`, inside any polynomial `f`. -/
private theorem aeval_wvec_eval_pairing (ρ : ℝ) (μ : ι → ℝ) (z : Ω × ℝ)
    (f : MvPolynomial (Fin 1) ℝ) :
    aeval (wvec ρ μ) (eval (fun o ↦ algebraMap ℝ (MvPolynomial (Option ι) ℝ) (jointVec Y z o))
      (aeval (fun _ ↦ (pairing : MvPolynomial (Option ι) (MvPolynomial (Option ι) ℝ))) f)) =
      aeval (fun _ ↦ interpPoly ρ μ (Y z.1) z.2) f := by
  let e : Option ι → MvPolynomial (Option ι) ℝ := fun o ↦ C (jointVec Y z o)
  have h1 : eval e (aeval (fun _ ↦ pairing) f) = aeval (fun _ ↦ eval e pairing) f :=
    comp_aeval_apply (fun _ ↦ pairing) ((aeval e).restrictScalars ℝ) f
  have h2 : aeval (wvec ρ μ) (eval e pairing) =
      interpPoly ρ μ (Y z.1) z.2 := by
    simp only [pairing, map_sum, map_mul, eval_C, eval_X, aeval_X]
    rw [Fintype.sum_option, interpPoly, add_comm]
    simp only [e, wvec, jointVec, Option.elim, aeval_C, MvPolynomial.algebraMap_eq, ← C_mul]
    exact congrArg₂ _ (sum_congr rfl fun i _ ↦ mul_comm _ _) rfl
  simp only [MvPolynomial.algebraMap_eq]
  rw [h1, comp_aeval_apply, h2]

/-- For `f` of degree at most `2N`, `(ω, g) ↦ L f(W_{ρ,μ}(v))` is integrable, with
`E L f(W_{ρ,μ}(v)) = L E f(⟨w(v), (Y, G)⟩)`. -/
private theorem integral_apply_aeval_interpPoly [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    {N : ℕ} (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ N) P) {ℓ : ℕ}
    (L : PseudoExpectation ι ℓ) (ρ : ℝ) (μ : ι → ℝ) {f : MvPolynomial (Fin 1) ℝ}
    (hf : f.totalDegree ≤ 2 * N) :
    Integrable (fun z : Ω × ℝ ↦ L (aeval (fun _ ↦ interpPoly ρ μ (Y z.1) z.2) f))
        (P.prod (gaussianReal 0 1)) ∧
      ∫ ω, ∫ g, L (aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) f) ∂gaussianReal 0 1 ∂P =
        L (aeval (wvec ρ μ) (momentExpect (measureMoment (jointLaw P Y))
          (aeval (fun _ ↦ pairing) f))) := by
  have hF : (aeval (fun _ : Fin 1 ↦
      (pairing : MvPolynomial (Option ι) (MvPolynomial (Option ι) ℝ))) f).totalDegree ≤ 2 * N :=
    (totalDegree_aeval_pairing_le f).trans hf
  have h := integral_apply_eval_jointVec hY hint
    (L.toLinearMap ∘ₗ (aeval (wvec ρ μ)).toLinearMap) hF
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, PseudoExpectation.coe_toLinearMap,
    aeval_wvec_eval_pairing] at h
  exact h

/-! ### The norm of the weights on the sphere -/

/-- `‖w(v)‖² = (1 - ρ²)(1 - ‖μ‖²) + ρ ‖v‖² + (1 - ρ) ‖μ‖² - ρ (1 - ρ) ‖v - μ‖²`. -/
private theorem sum_wvec_sq {μ : ι → ℝ} (hμ : ∑ i, μ i ^ 2 ≤ 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ∑ o, wvec ρ μ o ^ 2 = C ((1 - ρ ^ 2) * (1 - ∑ i, μ i ^ 2)) + C ρ * ∑ i, X i ^ 2 +
      C ((1 - ρ) * ∑ i, μ i ^ 2) - C (ρ * (1 - ρ)) * ∑ i, (X i - C (μ i)) ^ 2 := by
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hi : ∀ i, (C ρ * X i + C ((1 - ρ) * μ i)) ^ 2 = C ρ * X i ^ 2 +
      C ((1 - ρ) * μ i ^ 2) - C (ρ * (1 - ρ)) * (X i - C (μ i)) ^ 2 := fun i ↦ by
    simp only [map_mul, map_sub, map_one, map_pow]
    ring
  rw [Fintype.sum_option]
  simp only [wvec, Option.elim]
  rw [sum_congr rfl fun i _ ↦ hi i, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← map_sum, ← mul_sum, ← map_pow, mul_pow, Real.sq_sqrt hρ2, Real.sq_sqrt (by linarith)]
  ring

/-- **The weights on the sphere**: `L ‖w(v)‖^{2j} ≤ 2^j` for a sphere pseudo-expectation `L` of
degree `2m`, `j ≤ m`, `‖μ‖ ≤ 1`, and `ρ ∈ [0, 1]`. -/
private theorem apply_sum_wvec_sq_pow_le {m : ℕ} (L : PseudoExpectation ι (2 * m))
    (hL : L.Satisfies (sphereSystem ι)) {μ : ι → ℝ} (hμ : ∑ i, μ i ^ 2 ≤ 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {j : ℕ} (hj : j ≤ m) :
    L ((∑ o, wvec ρ μ o ^ 2) ^ j) ≤ 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hw := sum_wvec_sq hμ hρ0 hρ1
  set s := ∑ o, wvec ρ μ o ^ 2
  set M := ∑ i, μ i ^ 2
  have hM : 0 ≤ M := sum_nonneg fun i _ ↦ sq_nonneg _
  set h : MvPolynomial ι ℝ := ∑ i, X i ^ 2 - 1
  set c₀ := 2 - ρ - (1 - ρ) * M - (1 - ρ ^ 2) * (1 - M)
  have hc₀ : 0 ≤ c₀ := by nlinarith [mul_nonneg (mul_nonneg hρ0 hM) (sub_nonneg.2 hρ1)]
  set σ₀ : MvPolynomial ι ℝ := C c₀ + C (ρ * (1 - ρ)) * ∑ i, (X i - C (μ i)) ^ 2
  have hs : C 2 - s = σ₀ - C ρ * h := by
    rw [hw]
    simp only [σ₀, h, c₀, map_sub, map_mul, map_pow, map_one]
    ring
  set T := ∑ i ∈ range j, C 2 ^ i * s ^ (j - 1 - i)
  have hgeom : C 2 ^ j - s ^ j = T * σ₀ - (C ρ * T) * h := by
    rw [← geom_sum₂_mul, hs]
    ring
  have hs2 : s.totalDegree ≤ 2 := totalDegree_finsetSum_le fun o _ ↦
    (totalDegree_pow_le_of_le 2 (totalDegree_wvec_le ρ μ o)).trans_eq (mul_one 2)
  have hT : T.totalDegree ≤ 2 * (j - 1) := totalDegree_finsetSum_le fun i hi ↦ by
    have h1 := totalDegree_pow_le_of_le i (totalDegree_C (σ := ι) (2 : ℝ)).le
    have h2 := totalDegree_pow_le_of_le (j - 1 - i) hs2
    exact (totalDegree_mul_le_of_le h1 h2).trans (by simp only [mem_range] at hi; omega)
  have hX : ∀ i, (X i - C (μ i) : MvPolynomial ι ℝ).totalDegree ≤ 1 := fun i ↦
    (totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_C _).le).trans (by simp)
  have hσ₀ : σ₀.totalDegree ≤ 2 := (totalDegree_add_le_of_le (totalDegree_C c₀).le
    ((totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun i _ ↦
      totalDegree_pow_le_of_le 2 (hX i)))).trans (by simp)
  have hh : h.totalDegree ≤ 2 := (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_X_pow i 2).le) totalDegree_one.le).trans (by simp)
  have hTs : IsSumSq T := IsSumSq.sum fun i _ ↦
    ((isSumSq_C (by norm_num)).pow i).mul ((IsSumSq.sum_sq _ _).pow _)
  have hσs : IsSumSq σ₀ := (isSumSq_C hc₀).add
    (isSumSq_C_mul (mul_nonneg hρ0 (sub_nonneg.2 hρ1)) (IsSumSq.sum_sq _ _))
  have h₁ : 0 ≤ L (T * σ₀) := L.nonneg_of_isSumSq (hTs.mul hσs)
    ((totalDegree_mul_le_of_le hT hσ₀).trans (by omega))
  have h₂ : L ((C ρ * T) * h) = 0 := hL.2 h (Set.mem_singleton _) _
    (by have := (totalDegree_C_mul_le ρ T).trans hT; omega)
  have h₃ := congrArg L hgeom
  rw [map_sub, map_sub, h₂, ← map_pow, PseudoExpectation.map_C] at h₃
  linarith

/-! ### Envelopes -/

/-- An envelope `p(t)² ≤ ∑_{j ≤ N} c_j t^{2j}` makes `∑_j c_j t^{2j} = p² + A² + B²` with
`deg p, deg A, deg B ≤ N`. -/
private theorem exists_eq_sq_add_sq_add_sq {N : ℕ} {p : MvPolynomial (Fin 1) ℝ} {c : ℕ → ℝ}
    (hp : ∀ t, eval (fun _ ↦ t) p ^ 2 ≤ ∑ j ∈ range (N + 1), c j * t ^ (2 * j)) :
    ∃ A B : MvPolynomial (Fin 1) ℝ,
      ∑ j ∈ range (N + 1), C (c j) * X 0 ^ (2 * j) = p ^ 2 + A ^ 2 + B ^ 2 ∧
        p.totalDegree ≤ N ∧ A.totalDegree ≤ N ∧ B.totalDegree ≤ N := by
  set Q : MvPolynomial (Fin 1) ℝ := ∑ j ∈ range (N + 1), C (c j) * X 0 ^ (2 * j)
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_of_nonneg
    (p := uniqueAlgEquiv ℝ (Fin 1) (Q - p ^ 2)) fun t ↦ by
      refine (?_ : 0 ≤ eval (fun _ ↦ t) (Q - p ^ 2)).trans_eq eval₂_const_uniqueAlgEquiv.symm
      have := hp t
      simp only [Q, map_sub, map_pow, map_sum, map_mul, eval_C, eval_X]
      linarith
  refine ⟨(uniqueAlgEquiv ℝ (Fin 1)).symm a, (uniqueAlgEquiv ℝ (Fin 1)).symm b, ?_⟩
  have hQ : Q = p ^ 2 + (uniqueAlgEquiv ℝ (Fin 1)).symm a ^ 2 +
      (uniqueAlgEquiv ℝ (Fin 1)).symm b ^ 2 := by
    have h := congrArg (uniqueAlgEquiv ℝ (Fin 1)).symm hab
    rw [AlgEquiv.symm_apply_apply, map_add, map_pow, map_pow] at h
    rw [add_assoc, ← h]
    ring
  have hdQ : Q.totalDegree ≤ 2 * N := totalDegree_finsetSum_le fun j hj ↦
    (totalDegree_C_mul_le _ _).trans ((totalDegree_X_pow _ _).trans_le
      (by simp only [mem_range] at hj; omega))
  have hdeg := two_mul_totalDegree_le
    (L := [p, (uniqueAlgEquiv ℝ (Fin 1)).symm a, (uniqueAlgEquiv ℝ (Fin 1)).symm b])
  have hsum : (([p, (uniqueAlgEquiv ℝ (Fin 1)).symm a, (uniqueAlgEquiv ℝ (Fin 1)).symm b].map
      fun q ↦ q * q).sum) = Q := by
    rw [hQ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [hsum] at hdeg
  have h₁ := hdeg p (by simp)
  have h₂ := hdeg ((uniqueAlgEquiv ℝ (Fin 1)).symm a) (by simp)
  have h₃ := hdeg ((uniqueAlgEquiv ℝ (Fin 1)).symm b) (by simp)
  exact ⟨hQ, by omega, by omega, by omega⟩

omit [Fintype ι] in
/-- `L p(W)² ≤ ∑_j c_j L W^{2j}` for `W` of degree at most one and an envelope
`∑_{j ≤ N} c_j t^{2j} = p² + A² + B²` with `deg A, deg B ≤ N ≤ m`. -/
private theorem apply_aeval_sq_le {m N : ℕ} (L : PseudoExpectation ι (2 * m)) (hN : N ≤ m)
    {p A B : MvPolynomial (Fin 1) ℝ} {c : ℕ → ℝ}
    (hQ : ∑ j ∈ range (N + 1), C (c j) * X 0 ^ (2 * j) = p ^ 2 + A ^ 2 + B ^ 2)
    (hA : A.totalDegree ≤ N) (hB : B.totalDegree ≤ N) {W : MvPolynomial ι ℝ}
    (hW : W.totalDegree ≤ 1) :
    L (aeval (fun _ ↦ W) p ^ 2) ≤ ∑ j ∈ range (N + 1), c j * L (W ^ (2 * j)) := by
  have hpos : ∀ q : MvPolynomial (Fin 1) ℝ, q.totalDegree ≤ N →
      0 ≤ L (aeval (fun _ ↦ W) q ^ 2) := fun q hq ↦ by
    rw [sq]
    refine L.map_mul_self_nonneg ?_
    have := totalDegree_aeval_le (f := fun _ : Fin 1 ↦ W) q fun _ _ ↦ hW
    omega
  have h := congrArg (fun q ↦ L (aeval (fun _ ↦ W) q)) hQ
  simp only [map_sum, map_mul, map_pow, map_add, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
    PseudoExpectation.map_C_mul] at h
  linarith [hpos A hA, hpos B hB]

/-! ### Derivative bounds -/

/-- **Derivative bounds from an envelope**: if `p(t)² ≤ ∑_{j ≤ N} c_j t^{2j}` for all real `t`,
with `c_j ≥ 0` and `N ≤ m`, and `E L' W_{ρ,μ}(v)^{2j} ≤ U_j` for every `‖μ‖ ≤ 1`, `ρ ∈ [0, 1]`,
sphere pseudo-expectation `L'` of degree `2m`, and `j ≤ N`, then `DerivBound P Y p m B` whenever
`∑_{j ≤ N} c_j U_j ≤ B²`. -/
theorem derivBound_of_envelope [IsProbabilityMeasure P] (hY : AEMeasurable Y P) {N m : ℕ}
    (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ N) P) {p : MvPolynomial (Fin 1) ℝ}
    {c U : ℕ → ℝ} {B : ℝ} (hc : ∀ j ≤ N, 0 ≤ c j) (hN : N ≤ m)
    (hp : ∀ t, eval (fun _ ↦ t) p ^ 2 ≤ ∑ j ∈ range (N + 1), c j * t ^ (2 * j))
    (hU : ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ∀ L' : PseudoExpectation ι (2 * m), L'.Satisfies (sphereSystem ι) → ∀ j ≤ N,
        ∫ ω, ∫ g, L' (interpPoly ρ μ (Y ω) g ^ (2 * j)) ∂gaussianReal 0 1 ∂P ≤ U j)
    (hB : ∑ j ∈ range (N + 1), c j * U j ≤ B ^ 2) :
    DerivBound P Y p m B := by
  intro μ hμ ρ hρ0 hρ1 L' hL'
  obtain ⟨A, A', hQ, hdp, hA, hA'⟩ := exists_eq_sq_add_sq_add_sq hp
  have hi : ∀ f : MvPolynomial (Fin 1) ℝ, f.totalDegree ≤ 2 * N → Integrable
      (fun z : Ω × ℝ ↦ L' (aeval (fun _ ↦ interpPoly ρ μ (Y z.1) z.2) f))
        (P.prod (gaussianReal 0 1)) :=
    fun f hf ↦ (integral_apply_aeval_interpPoly hY hint L' ρ μ hf).1
  have hip := hi (p ^ 2) ((totalDegree_pow_le_of_le 2 hdp).trans (by omega))
  have hij : ∀ j ∈ range (N + 1), Integrable
      (fun z : Ω × ℝ ↦ L' (interpPoly ρ μ (Y z.1) z.2 ^ (2 * j))) (P.prod (gaussianReal 0 1)) :=
    fun j hj ↦ by
      have := hi (X 0 ^ (2 * j)) ((totalDegree_X_pow _ _).trans_le
        (by simp only [mem_range] at hj; omega))
      simpa only [map_pow, aeval_X] using this
  simp only [map_pow] at hip
  calc ∫ ω, ∫ g, L' (aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p ^ 2) ∂gaussianReal 0 1 ∂P
      = ∫ z, L' (aeval (fun _ ↦ interpPoly ρ μ (Y z.1) z.2) p ^ 2)
          ∂P.prod (gaussianReal 0 1) := (integral_prod _ hip).symm
    _ ≤ ∫ z, ∑ j ∈ range (N + 1), c j * L' (interpPoly ρ μ (Y z.1) z.2 ^ (2 * j))
          ∂P.prod (gaussianReal 0 1) :=
        integral_mono hip (integrable_finsetSum _ fun j hj ↦ (hij j hj).const_mul _) fun z ↦
          apply_aeval_sq_le L' hN hQ hA hA' (Interp.totalDegree_interpPoly_le ρ μ (Y z.1) z.2)
    _ = ∑ j ∈ range (N + 1), c j *
          ∫ ω, ∫ g, L' (interpPoly ρ μ (Y ω) g ^ (2 * j)) ∂gaussianReal 0 1 ∂P := by
        rw [integral_finsetSum _ fun j hj ↦ (hij j hj).const_mul _]
        exact sum_congr rfl fun j hj ↦ by rw [integral_const_mul, integral_prod _ (hij j hj)]
    _ ≤ ∑ j ∈ range (N + 1), c j * U j := sum_le_sum fun j hj ↦ by
        have hj' : j ≤ N := by simp only [mem_range] at hj; omega
        exact mul_le_mul_of_nonneg_left (hU μ hμ ρ hρ0 hρ1 L' hL' j hj') (hc j hj')
    _ ≤ B ^ 2 := hB

/-- **Moments from certified moments of `(Y, G)`**: if
`D_j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}` is a sum of squares in the indeterminates `a` (on
`Option ι`), with `D_j ≥ 0`, for every `j ≤ N ≤ m`, then `E L' W_{ρ,μ}(v)^{2j} ≤ D_j 2^j` for every
`‖μ‖ ≤ 1`, `ρ ∈ [0, 1]`, sphere pseudo-expectation `L'` of degree `2m`, and `j ≤ N`. -/
theorem integral_apply_interpPoly_pow_le [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    {N m : ℕ} (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ N) P) (hN : N ≤ m) {D : ℕ → ℝ}
    (hD : ∀ j ≤ N, 0 ≤ D j)
    (hsos : ∀ j ≤ N, IsSumSq (C (D j) * (∑ o, X o ^ 2) ^ j -
      momentExpect (measureMoment (jointLaw P Y)) (pairing ^ (2 * j)))) :
    ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ∀ L' : PseudoExpectation ι (2 * m), L'.Satisfies (sphereSystem ι) → ∀ j ≤ N,
        ∫ ω, ∫ g, L' (interpPoly ρ μ (Y ω) g ^ (2 * j)) ∂gaussianReal 0 1 ∂P ≤ D j * 2 ^ j := by
  intro μ hμ ρ hρ0 hρ1 L' hL' j hj
  have h := (integral_apply_aeval_interpPoly hY hint L' ρ μ (f := X 0 ^ (2 * j))
    ((totalDegree_X_pow _ _).trans_le (by omega))).2
  simp only [map_pow, aeval_X] at h
  rw [h]
  have hsj := hsos j hj
  set E := momentExpect (measureMoment (jointLaw P Y))
    (pairing ^ (2 * j) : MvPolynomial (Option ι) (MvPolynomial (Option ι) ℝ))
  have hdH : (C (D j) * (∑ o, X o ^ 2) ^ j - E).totalDegree ≤ 2 * j :=
    (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le j
      (totalDegree_finsetSum_le fun o _ ↦ (totalDegree_X_pow o 2).le)))
      (totalDegree_momentExpect_pairing_pow_le _ _)).trans (by rw [mul_comm]; simp)
  have hH := L'.nonneg_of_isSumSq (hsj.map (aeval (wvec ρ μ)))
    ((totalDegree_aeval_le _ fun o _ ↦ totalDegree_wvec_le ρ μ o).trans (by omega))
  have hs := apply_sum_wvec_sq_pow_le L' hL' hμ hρ0 hρ1 (j := j) (by omega)
  simp only [map_sub, map_mul, map_pow, map_sum, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
    PseudoExpectation.map_C_mul] at hH
  nlinarith [hD j hj]

/-! ### A Gaussian envelope -/

/-- **Derivative bounds from a Gaussian envelope**: if `deg p ≤ m`, `b ≥ 0`,
`|p(t)| ≤ c e^{b t²}` for all real `t`, and `D_j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}` is a sum of
squares in `a` with `D_j ≥ 0` for every `j ≤ m`, then `DerivBound P Y p m B` whenever
`2 c² ∑_{j ≤ m} (144 b)^j D_j 2^j / j! ≤ B²`. -/
theorem derivBound_of_abs_le_exp_sq [IsProbabilityMeasure P] (hY : AEMeasurable Y P) {m : ℕ}
    (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ m) P) {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ m) {b c : ℝ} (hb : 0 ≤ b)
    (hpc : ∀ t, |eval (fun _ ↦ t) p| ≤ c * Real.exp (b * t ^ 2)) {D : ℕ → ℝ}
    (hD : ∀ j ≤ m, 0 ≤ D j)
    (hsos : ∀ j ≤ m, IsSumSq (C (D j) * (∑ o, X o ^ 2) ^ j -
      momentExpect (measureMoment (jointLaw P Y)) (pairing ^ (2 * j)))) {B : ℝ}
    (hB : 2 * c ^ 2 * ∑ j ∈ range (m + 1), (144 * b) ^ j * (D j * 2 ^ j) / j ! ≤ B ^ 2) :
    DerivBound P Y p m B := by
  refine derivBound_of_envelope hY hint (c := fun j ↦ 2 * c ^ 2 * (144 * b) ^ j / j !)
    (fun j _ ↦ div_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) j))
      (by positivity)) le_rfl (fun t ↦ ?_) (integral_apply_interpPoly_pow_le hY hint le_rfl hD hsos)
    ((sum_congr rfl fun j _ ↦ by ring).trans_le ((mul_sum ..).symm.trans_le hB))
  have h := Polynomial.sq_eval_le_of_abs_eval_le_exp_sq
    ((natDegree_uniqueAlgEquiv_le p).trans hp) hb
    (fun t ↦ (eval_const_uniqueAlgEquiv p t).symm ▸ hpc t) t
  rw [eval_const_uniqueAlgEquiv, mul_sum] at h
  exact h.trans_eq (sum_congr rfl fun j _ ↦ by ring)

end AntiConcentration

end SoS
