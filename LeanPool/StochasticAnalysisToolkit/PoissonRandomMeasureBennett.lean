/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.StochasticAnalysisToolkit.PoissonBennett
public import LeanPool.StochasticAnalysisToolkit.PoissonLaw
public import LeanPool.StochasticAnalysisToolkit.PoissonTransport

/-!
# Bennett concentration for functionals of a Poisson random measure

The result extends the unit-increment concentration setting to finite intensities on arbitrary
measurable spaces. Wu assumes a countably generated σ-algebra in §1.1. His Proposition 3.1,
equation (3.5), treats bounded functionals, and Proposition 3.2, equation (3.7), gives a
centered exponential bound for unbounded functionals with a different signed increment envelope.

Let `N` be a Poisson random measure with finite intensity `Λ` (Tau Ceti's
`IsPoissonRandomMeasure`), and `F` a measurable functional of a measure such that adding one point
changes it by at most one: `|F (ξ + δₓ) - F ξ| ≤ 1` for every measure `ξ` and every `x`. Then
`F(N)` has finite exponential moments of every order and, for `t ≥ 0`,

`log E exp (t (F(N) - E F(N))) ≤ Λ(X) (eᵗ - t - 1)`

(`IsPoissonRandomMeasure.cgf_sub_integral_le`). No boundedness or integrability of `F` is assumed,
and the state space is an arbitrary measurable space. With `R = Λ(X) > 0` and `x ≥ 0`,
Bennett's tail bound gives `P(F(N) - E F(N) ≥ x) ≤ exp (-((R + x) log (1 + x / R) - x))`
(`IsPoissonRandomMeasure.measureReal_le_sub_integral_le`). The single-observable analogue of
Ma, Shen, Wang, and Wu's Proposition 2.8, equation (2.4), uses a probability measure `ν` with
finite `KL(ν ‖ π_Λ)` and `R > 0` to give
`R m(|∫ F dν - ∫ F dπ_Λ| / R) ≤ KL(ν ‖ π_Λ)`, where `m(u) = (1 + u) log (1 + u) - u`
(`mul_klFun_le_toReal_klDiv_poissonLaw_of_abs_sub_le_one`). For possibly infinite intensity,
the MGF bound for `F(N|_S)` has constant `Λ(S)` when `S` is measurable and has finite intensity
(`IsPoissonRandomMeasure.mgf_sub_integral_restrict_le`).

The proof uses neither conditional expectations nor martingales. Write `π_μ` for the law of a
Poisson random measure with intensity `μ` (Tau Ceti's `Measure.poissonLaw`).

* One small piece. Under `π_μ` the configuration is almost surely a sum of `K = ξ(X)` Dirac masses
  (Tau Ceti's sampling representation `finitePoissonLaw_apply`), so `|F ξ - F 0| ≤ K` almost
  surely, with `K ~ Po(r)`, `r = μ(X)` (`ae_abs_sub_le_totalCount`, `hasLaw_totalCount`). With
  `D = F - F 0`, the inequalities `1 + y ≤ eʸ` and `eˢ - s - 1 ≤ eᵘ - u - 1` for `|s| ≤ u` give
  `E e^{tD} ≤ exp (t E D + E (e^{tK} - tK - 1)) = exp (t E D + e^{r(eᵗ - 1)} - 1 - rt)`
  (`integral_exp_mul_poissonLaw_le_aux`).
* Superposition. `π_{μ + ν}` is the law of `ζ + ρ` with `ζ ~ π_μ`, `ρ ~ π_ν` independent
  (`isPoissonRandomMeasure_prod_add`, from the Laplace functional). For fixed `ρ` the functional
  `ζ ↦ F (ρ + ζ)` satisfies the same hypothesis, and so does the partial mean
  `G ρ = ∫ F (ρ + ζ) dπ_μ(ζ)`. Bounds with constants `b` for `π_μ` and `b'` for `π_ν` therefore
  give the bound with `b + b'` for `π_{μ + ν}` (`bennett_add`), as in the tensorisation of
  Bennett's inequality for product measures.
* Splitting. For `M ≥ max(1, R(eᵗ - 1))`, split `Λ = M • (Λ / M)`. The constant satisfies
  `M (e^{R(eᵗ - 1)/M} - 1 - Rt/M) ≤ R (eᵗ - t - 1) + R² (eᵗ - 1)² / M`, which tends to
  `R (eᵗ - t - 1)` as `M → ∞` (`integral_exp_mul_poissonLaw_le`).

## Main results

* `integral_exp_mul_poissonLaw_le`: `E e^{tF} ≤ exp (t E F + Λ(X) (eᵗ - t - 1))` under `π_Λ`.
* `IsPoissonRandomMeasure.mgf_sub_integral_le`, `IsPoissonRandomMeasure.cgf_sub_integral_le`:
  the same for `F(N)`, `N` any Poisson random measure with finite intensity `Λ`.
* `IsPoissonRandomMeasure.integrable_comp`, `IsPoissonRandomMeasure.integrable_exp_mul_comp`:
  `F(N)` and all `exp (s F(N))` are integrable.
* `IsPoissonRandomMeasure.measureReal_le_sub_integral_le`: Bennett's concentration inequality.
* `mul_klFun_le_toReal_klDiv_poissonLaw_of_abs_sub_le_one`: the single-observable transport bound.
* `IsPoissonRandomMeasure.mgf_sub_integral_restrict_le`: the bound with `Λ(S)` for `F(N|_S)`.

## References

* L. Wu, *A new modified logarithmic Sobolev inequality for Poisson point processes and several
  applications*, Probab. Theory Related Fields 118 (2000), 427–438, doi:10.1007/PL00008749.
* Y. Ma, S. Shen, X. Wang, and L. Wu, *Transportation inequalities: From Poisson to Gibbs
  measures*, Bernoulli 17 (2011), 155–169, doi:10.3150/00-BEJ268, Proposition 2.8, equation (2.4).
* S. G. Bobkov and M. Ledoux, *On modified logarithmic Sobolev inequalities for Bernoulli and
  Poisson measures*, J. Funct. Anal. 156 (1998), 347–365, doi:10.1006/jfan.1997.3187.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Superposition**: under `π_μ ⊗ π_ν`, the sum `ζ + ρ` is a Poisson random measure with
intensity `μ + ν`. -/
private theorem isPoissonRandomMeasure_prod_add (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    IsPoissonRandomMeasure (μ.poissonLaw.prod ν.poissonLaw) (fun p ↦ p.1 + p.2) (μ + ν) := by
  refine isPoissonRandomMeasure_of_laplaceFunctional measurable_add fun f hf ↦ ?_
  have hind := indepFun_prod (μ := μ.poissonLaw) (ν := ν.poissonLaw)
    (measurable_id (α := Measure X)) (measurable_id (α := Measure X))
  have hadd := hind.laplaceFunctional_add measurable_fst measurable_snd hf
  simp only [id] at hadd
  rw [hadd]
  have hm : Measurable fun ξ : Measure X ↦ (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id hf
  have h1 : (μ.poissonLaw.prod ν.poissonLaw).laplaceFunctional (fun p ↦ p.1) f =
      μ.poissonLaw.laplaceFunctional id f := by
    simp only [Measure.laplaceFunctional_def]
    exact (measurePreserving_fst (μ := μ.poissonLaw) (ν := ν.poissonLaw)).lintegral_comp hm
  have h2 : (μ.poissonLaw.prod ν.poissonLaw).laplaceFunctional (fun p ↦ p.2) f =
      ν.poissonLaw.laplaceFunctional id f := by
    simp only [Measure.laplaceFunctional_def]
    exact (measurePreserving_snd (μ := μ.poissonLaw) (ν := ν.poissonLaw)).lintegral_comp hm
  rw [h1, h2, Measure.laplaceFunctional_poissonLaw μ hf, Measure.laplaceFunctional_poissonLaw ν hf,
    ← ENNReal.coe_mul, ← ENNReal.expNeg_add, lintegral_add_measure]

/-- Adding `n` points one at a time moves `F` by at most `n`. -/
theorem abs_sub_le_of_sum_dirac {F : Measure X → ℝ}
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) (x : ℕ → X) (n : ℕ) :
    |F (∑ i ∈ Finset.range n, Measure.dirac (x i)) - F 0| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc _ ≤ |F (∑ i ∈ Finset.range n, Measure.dirac (x i) + Measure.dirac (x n)) -
          F (∑ i ∈ Finset.range n, Measure.dirac (x i))| +
          |F (∑ i ∈ Finset.range n, Measure.dirac (x i)) - F 0| := abs_sub_le _ _ _
      _ ≤ 1 + n := add_le_add (hF _ _) ih
      _ = _ := by push_cast; ring

/-- The total count `⌊ξ(X)⌋` of a measure, as a natural number. -/
noncomputable def totalCount (ξ : Measure X) : ℕ := ⌊(ξ univ).toNNReal⌋₊

/-- The total count is measurable. -/
theorem measurable_totalCount : Measurable (totalCount (X := X)) :=
  (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (Measure.measurable_coe MeasurableSet.univ)

/-- Under `π_μ`, `μ` finite, `|F ξ - F 0| ≤ ⌊ξ(X)⌋` almost surely: the configuration is
almost surely a sum of `⌊ξ(X)⌋` Dirac masses. -/
theorem ae_abs_sub_le_totalCount (μ : Measure X) [IsFiniteMeasure μ] {F : Measure X → ℝ}
    (hFm : Measurable F) (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) :
    ∀ᵐ ξ ∂μ.poissonLaw, |F ξ - F 0| ≤ totalCount ξ := by
  have hs : MeasurableSet {ξ : Measure X | |F ξ - F 0| ≤ totalCount ξ} :=
    measurableSet_le ((hFm.sub measurable_const).abs)
      (measurable_from_nat.comp measurable_totalCount)
  by_cases hμ : μ = 0
  · subst hμ
    rw [Measure.poissonLaw_zero, ae_dirac_iff hs]
    simp
  rw [Measure.poissonLaw_eq_finitePoissonLawOf, Measure.finitePoissonLawOf_def, ae_iff]
  have hQ : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := by
    constructor
    simp [ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top μ _)]
  have hcount (n : ℕ) (x : ℕ → X) :
      totalCount (∑ i ∈ Finset.range n, Measure.dirac (x i)) = n := by
    simp [totalCount]
  have hempty (n : ℕ) : {x : ℕ → X | ∑ i ∈ Finset.range n, Measure.dirac (x i) ∈
      {ξ : Measure X | ¬|F ξ - F 0| ≤ totalCount ξ}} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not, hcount]
    exact abs_sub_le_of_sum_dirac hF x n
  have hs' : MeasurableSet {ξ : Measure X | ¬|F ξ - F 0| ≤ totalCount ξ} := hs.compl
  rw [finitePoissonLaw_apply _ _ hs']
  simp only [hempty, measure_empty, lintegral_zero]

/-- Under `π_μ`, `μ` finite, the total count has law `Po(μ(X))`. -/
theorem hasLaw_totalCount (μ : Measure X) [IsFiniteMeasure μ] :
    HasLaw (fun ξ : Measure X ↦ (totalCount ξ : ℝ)) Po(ℝ, (μ univ).toNNReal) μ.poissonLaw := by
  have h := (Measure.isPoissonRandomMeasure_poissonLaw μ).hasLaw_natFloor MeasurableSet.univ
    (measure_lt_top μ _)
  exact (hasLaw_map (P := Po((μ univ).toNNReal)) (X := (Nat.cast : ℕ → ℝ))
    measurable_from_nat.aemeasurable).comp h

variable {F : Measure X → ℝ}

/-- Under `π_μ`, `μ` finite, every exponential moment of `F` is finite. -/
theorem integrable_exp_mul_poissonLaw (μ : Measure X) [IsFiniteMeasure μ] (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) (s : ℝ) :
    Integrable (fun ξ ↦ exp (s * F ξ)) μ.poissonLaw := by
  have hK := hasLaw_totalCount μ
  have hi : Integrable (fun ξ : Measure X ↦ exp (|s| * |F 0|) * exp (|s| * totalCount ξ))
      μ.poissonLaw :=
    (hK.integrable_comp (f := fun x : ℝ ↦ exp (|s| * x))
      (integrable_exp_mul_id_map_cast_poissonMeasure _ _)).const_mul _
  refine hi.mono' (by fun_prop) ?_
  filter_upwards [ae_abs_sub_le_totalCount μ hFm hF] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
  calc s * F ξ ≤ |s| * |F ξ| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |s| * (|F 0| + totalCount ξ) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
        have := abs_sub_abs_le_abs_sub (F ξ) (F 0)
        linarith
    _ = _ := by ring

/-- Under `π_μ`, `μ` finite, `F` is integrable. -/
theorem integrable_poissonLaw (μ : Measure X) [IsFiniteMeasure μ] (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) : Integrable F μ.poissonLaw :=
  integrable_of_integrable_exp hFm.aestronglyMeasurable
    (by simpa using integrable_exp_mul_poissonLaw μ hFm hF 1)
    (by simpa using integrable_exp_mul_poissonLaw μ hFm hF (-1))

/-- **One piece**: under `π_μ` with `r = μ(X)`, for `t ≥ 0`,
`E e^{tF} ≤ exp (t E F + e^{r(eᵗ - 1)} - 1 - rt)`. The constant is `r (eᵗ - t - 1) + O(r²)`. -/
theorem integral_exp_mul_poissonLaw_le_aux (μ : Measure X) [IsFiniteMeasure μ]
    (hFm : Measurable F) (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ξ, exp (t * F ξ) ∂μ.poissonLaw ≤ exp (t * ∫ ξ, F ξ ∂μ.poissonLaw +
      (exp ((μ univ).toReal * (exp t - 1)) - 1 - (μ univ).toReal * t)) := by
  set L := μ.poissonLaw
  set r := (μ univ).toReal
  set a := F 0
  have hK := hasLaw_totalCount μ
  have hr : (((μ univ).toNNReal : ℝ≥0) : ℝ) = r := ENNReal.coe_toNNReal_eq_toReal _
  have hEK : ∫ ξ, (totalCount ξ : ℝ) ∂L = r := by
    rw [hK.integral_eq, integral_id_map_cast_poissonMeasure, hr]
  have hEexpK : ∫ ξ, exp (t * totalCount ξ) ∂L = exp (r * (exp t - 1)) := by
    have := hK.integral_comp (f := fun x : ℝ ↦ exp (t * x)) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, ← hr]
    exact congrFun (mgf_id_map_cast_poissonMeasure _) t
  have hIK : Integrable (fun ξ : Measure X ↦ (totalCount ξ : ℝ)) L :=
    hK.integrable (memLp_one_iff_integrable.1 (by
      simpa using memLp_id_map_cast_poissonMeasure (μ univ).toNNReal 1))
  have hIexpK : Integrable (fun ξ : Measure X ↦ exp (t * totalCount ξ)) L :=
    hK.integrable_comp (f := fun x : ℝ ↦ exp (t * x))
      (integrable_exp_mul_id_map_cast_poissonMeasure _ _)
  have hIF := integrable_poissonLaw μ hFm hF
  have hpt : ∀ᵐ ξ ∂L, exp (t * F ξ) ≤
      exp (t * a) * (t * F ξ + exp (t * totalCount ξ) - t * totalCount ξ - t * a) := by
    filter_upwards [ae_abs_sub_le_totalCount μ hFm hF] with ξ hξ
    have hs : |t * (F ξ - a)| ≤ t * totalCount ξ := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hξ ht
    have h1 := Real.exp_sub_sub_one_le_of_abs_le hs
    have h2 : exp (t * F ξ) = exp (t * a) * exp (t * (F ξ - a)) := by
      rw [← exp_add]; ring_nf
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    linarith
  have hint : ∫ ξ, exp (t * a) * (t * F ξ + exp (t * totalCount ξ) - t * totalCount ξ - t * a)
      ∂L = exp (t * a) * (t * ∫ ξ, F ξ ∂L + exp (r * (exp t - 1)) - t * r - t * a) := by
    rw [integral_const_mul, integral_sub, integral_sub, integral_add, integral_const_mul,
      integral_const_mul, hEK, hEexpK, integral_const]
    · simp
    · exact hIF.const_mul _
    · exact hIexpK
    · exact (hIF.const_mul _).add hIexpK
    · exact hIK.const_mul _
    · exact ((hIF.const_mul _).add hIexpK).sub (hIK.const_mul _)
    · exact integrable_const _
  calc ∫ ξ, exp (t * F ξ) ∂L
      ≤ ∫ ξ, exp (t * a) * (t * F ξ + exp (t * totalCount ξ) - t * totalCount ξ - t * a) ∂L :=
        integral_mono_ae (integrable_exp_mul_poissonLaw μ hFm hF t)
          (((((hIF.const_mul _).add hIexpK).sub (hIK.const_mul _)).sub
            (integrable_const _)).const_mul _) hpt
    _ = exp (t * a) * (t * ∫ ξ, F ξ ∂L + exp (r * (exp t - 1)) - t * r - t * a) := hint
    _ ≤ exp (t * a) * exp (t * ∫ ξ, F ξ ∂L - t * a + (exp (r * (exp t - 1)) - 1 - r * t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have := add_one_le_exp (t * ∫ ξ, F ξ ∂L - t * a + (exp (r * (exp t - 1)) - 1 - r * t))
        linarith
    _ = _ := by rw [← exp_add]; ring_nf

/-- **Tensorisation along superposition**: Bennett-type bounds with constants `b` under `π_μ`
and `b'` under `π_ν`, for all functionals with `|F (ξ + δₓ) - F ξ| ≤ 1`, give the bound with
`b + b'` under `π_{μ + ν}`. -/
theorem bennett_add (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t b b' : ℝ}
    (hμ : ∀ F : Measure X → ℝ, Measurable F → (∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) →
      ∫ ξ, exp (t * F ξ) ∂μ.poissonLaw ≤ exp (t * ∫ ξ, F ξ ∂μ.poissonLaw + b))
    (hν : ∀ F : Measure X → ℝ, Measurable F → (∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) →
      ∫ ξ, exp (t * F ξ) ∂ν.poissonLaw ≤ exp (t * ∫ ξ, F ξ ∂ν.poissonLaw + b'))
    (F : Measure X → ℝ) (hFm : Measurable F) (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) :
    ∫ ξ, exp (t * F ξ) ∂(μ + ν).poissonLaw ≤
      exp (t * ∫ ξ, F ξ ∂(μ + ν).poissonLaw + (b + b')) := by
  set P2 := ν.poissonLaw.prod μ.poissonLaw
  have hlaw : HasLaw (fun z : Measure X × Measure X ↦ z.1 + z.2) (μ + ν).poissonLaw P2 := by
    have h := (isPoissonRandomMeasure_prod_add ν μ).hasLaw_poissonLaw
    rwa [Measure.poissonLaw_congr (add_comm ν μ)] at h
  have hshm (ρ : Measure X) : Measurable fun ζ ↦ F (ρ + ζ) :=
    hFm.comp (measurable_add.comp (measurable_const.prodMk measurable_id))
  have hshF (ρ : Measure X) : ∀ ζ x, |F (ρ + (ζ + Measure.dirac x)) - F (ρ + ζ)| ≤ 1 :=
    fun ζ x ↦ by rw [← add_assoc]; exact hF _ _
  set G : Measure X → ℝ := fun ρ ↦ ∫ ζ, F (ρ + ζ) ∂μ.poissonLaw
  have hGm : Measurable G :=
    (StronglyMeasurable.integral_prod_right (ν := μ.poissonLaw) (f := fun ρ ζ ↦ F (ρ + ζ))
      (hFm.comp measurable_add).stronglyMeasurable).measurable
  have hGF : ∀ ρ x, |G (ρ + Measure.dirac x) - G ρ| ≤ 1 := by
    intro ρ x
    have I1 := integrable_poissonLaw μ (hshm (ρ + Measure.dirac x)) (hshF _)
    have I2 := integrable_poissonLaw μ (hshm ρ) (hshF _)
    simp only [G]
    rw [← integral_sub I1 I2]
    calc _ ≤ ∫ ζ, |F (ρ + Measure.dirac x + ζ) - F (ρ + ζ)| ∂μ.poissonLaw :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ζ, (1 : ℝ) ∂μ.poissonLaw :=
          integral_mono (I1.sub I2).abs (integrable_const _) fun ζ ↦ by
            simp only; rw [add_right_comm]; exact hF _ _
      _ = 1 := by simp
  have hIexp := hlaw.integrable_comp (integrable_exp_mul_poissonLaw (μ + ν) hFm hF t)
  have hIF := hlaw.integrable_comp (integrable_poissonLaw (μ + ν) hFm hF)
  simp only [Function.comp_def] at hIexp hIF
  have hEF : ∫ ξ, F ξ ∂(μ + ν).poissonLaw = ∫ ρ, G ρ ∂ν.poissonLaw := by
    rw [← hlaw.integral_comp hFm.aestronglyMeasurable]
    exact integral_prod _ hIF
  have hEexp : ∫ ξ, exp (t * F ξ) ∂(μ + ν).poissonLaw =
      ∫ ρ, ∫ ζ, exp (t * F (ρ + ζ)) ∂μ.poissonLaw ∂ν.poissonLaw := by
    rw [← hlaw.integral_comp (f := fun ξ ↦ exp (t * F ξ)) (by fun_prop)]
    exact integral_prod _ hIexp
  rw [hEexp, hEF]
  calc ∫ ρ, ∫ ζ, exp (t * F (ρ + ζ)) ∂μ.poissonLaw ∂ν.poissonLaw
      ≤ ∫ ρ, exp b * exp (t * G ρ) ∂ν.poissonLaw :=
        integral_mono hIexp.integral_prod_left
          ((integrable_exp_mul_poissonLaw ν hGm hGF t).const_mul _) fun ρ ↦ by
            simp only
            rw [← exp_add, add_comm b]
            exact hμ _ (hshm ρ) (hshF ρ)
    _ = exp b * ∫ ρ, exp (t * G ρ) ∂ν.poissonLaw := integral_const_mul _ _
    _ ≤ exp b * exp (t * ∫ ρ, G ρ ∂ν.poissonLaw + b') :=
        mul_le_mul_of_nonneg_left (hν G hGm hGF) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

/-- Iterated superposition: the bound under `π_{n • μ}` with `n` times the one-piece constant. -/
theorem bennett_nsmul (μ : Measure X) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∀ F : Measure X → ℝ, Measurable F → (∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) →
      ∫ ξ, exp (t * F ξ) ∂(n • μ).poissonLaw ≤ exp (t * ∫ ξ, F ξ ∂(n • μ).poissonLaw +
        n * (exp ((μ univ).toReal * (exp t - 1)) - 1 - (μ univ).toReal * t)) := by
  induction n with
  | zero =>
    intro F hFm _
    rw [Measure.poissonLaw_congr (zero_nsmul μ), Measure.poissonLaw_zero,
      integral_dirac' _ _ (by fun_prop), integral_dirac' _ _ hFm.stronglyMeasurable]
    simp
  | succ n ih =>
    intro F hFm hF
    have h := bennett_add (n • μ) μ ih
      (fun F hFm hF ↦ integral_exp_mul_poissonLaw_le_aux μ hFm hF ht)
      F hFm hF
    rw [Measure.poissonLaw_congr (succ_nsmul μ n)]
    convert h using 3
    push_cast; ring

/-- For `x ∈ [0, 1]`, `eˣ - 1 ≤ x + x²`. -/
private theorem exp_sub_one_le_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x - 1 ≤ x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have := le_abs_self (exp x - 1 - x)
  linarith

/-- **Bennett's inequality under the Poisson law**: for a finite intensity `Λ`, a measurable
`F` with `|F (ξ + δₓ) - F ξ| ≤ 1` and `t ≥ 0`,
`E e^{tF} ≤ exp (t E F + Λ(X) (eᵗ - t - 1))` under `π_Λ`. -/
theorem integral_exp_mul_poissonLaw_le (Λ : Measure X) [IsFiniteMeasure Λ] {F : Measure X → ℝ}
    (hFm : Measurable F) (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ξ, exp (t * F ξ) ∂Λ.poissonLaw ≤
      exp (t * ∫ ξ, F ξ ∂Λ.poissonLaw + (Λ univ).toReal * (exp t - t - 1)) := by
  set R := (Λ univ).toReal
  set E := ∫ ξ, F ξ ∂Λ.poissonLaw
  set c := R * (exp t - 1)
  have hc : 0 ≤ c := mul_nonneg ENNReal.toReal_nonneg (by linarith [add_one_le_exp t])
  have key : ∀ M : ℕ, 0 < M → c ≤ M →
      ∫ ξ, exp (t * F ξ) ∂Λ.poissonLaw ≤ exp (t * E + R * (exp t - t - 1) + c ^ 2 / M) := by
    intro M hM hcM
    have hM' : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM.ne'
    have hΛ : M • ((M : ℝ≥0)⁻¹ • Λ) = Λ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, mul_inv_cancel₀ hM', one_smul]
    have hr : (((M : ℝ≥0)⁻¹ • Λ) univ).toReal = R / M := by
      simp [R, div_eq_inv_mul]
    have h := bennett_nsmul ((M : ℝ≥0)⁻¹ • Λ) ht M F hFm hF
    rw [Measure.poissonLaw_congr hΛ, hr] at h
    refine h.trans (exp_le_exp.2 ?_)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hx0 : 0 ≤ c / M := div_nonneg hc hMpos.le
    have hx1 : c / M ≤ 1 := (div_le_one hMpos).2 hcM
    have h1 := exp_sub_one_le_add_sq hx0 hx1
    have h2 : R / M * (exp t - 1) = c / M := by simp only [c]; ring
    rw [h2]
    have h3 : (M : ℝ) * (exp (c / M) - 1 - R / M * t) ≤
        (M : ℝ) * (c / M + (c / M) ^ 2 - R / M * t) := by
      apply mul_le_mul_of_nonneg_left _ hMpos.le; linarith
    have h4 : (M : ℝ) * (c / M + (c / M) ^ 2 - R / M * t) = R * (exp t - t - 1) + c ^ 2 / M := by
      simp only [c]; field_simp; ring
    linarith
  have hlim : Filter.Tendsto (fun M : ℕ ↦ exp (t * E + R * (exp t - t - 1) + c ^ 2 / M))
      Filter.atTop (nhds (exp (t * E + R * (exp t - t - 1) + 0))) :=
    (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_div_atTop_nhds_zero_nat (c ^ 2)).const_add _)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop ⌈c⌉₊] with M hM1 hM2
  exact key M hM1 (Nat.ceil_le.1 hM2)

section RandomMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- For a Poisson random measure `N` of finite intensity, every `exp (s F(N))` is integrable. -/
theorem IsPoissonRandomMeasure.integrable_exp_mul_comp [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) (s : ℝ) :
    Integrable (fun ω ↦ exp (s * F (N ω))) P :=
  h.hasLaw_poissonLaw.integrable_comp (f := fun ξ ↦ exp (s * F ξ))
    (integrable_exp_mul_poissonLaw Λ hFm hF s)

private theorem integrable_exp_mul_centered [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * (F (N ω) - ∫ ω', F (N ω') ∂P))) P := by
  have hI := (IsPoissonRandomMeasure.integrable_exp_mul_comp h hFm hF t).mul_const
    (exp (-(t * ∫ ω', F (N ω') ∂P)))
  refine hI.congr (.of_forall fun ω ↦ ?_)
  simp only [← exp_add]
  ring_nf

/-- For a Poisson random measure `N` of finite intensity, `F(N)` is integrable. -/
theorem IsPoissonRandomMeasure.integrable_comp [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) :
    Integrable (fun ω ↦ F (N ω)) P :=
  h.hasLaw_poissonLaw.integrable_comp (integrable_poissonLaw Λ hFm hF)

/-- **Bennett's inequality**, moment-generating-function form: for a Poisson random measure `N`
with finite intensity `Λ`, a measurable `F` with `|F (ξ + δₓ) - F ξ| ≤ 1` and `t ≥ 0`,
`E exp (t (F(N) - E F(N))) ≤ exp (Λ(X) (eᵗ - t - 1))`. -/
theorem IsPoissonRandomMeasure.mgf_sub_integral_le [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ F (N ω) - ∫ ω', F (N ω') ∂P) P t ≤ exp ((Λ univ).toReal * (exp t - t - 1)) := by
  have hlaw := h.hasLaw_poissonLaw
  have hm : ∫ ω, F (N ω) ∂P = ∫ ξ, F ξ ∂Λ.poissonLaw :=
    hlaw.integral_comp (f := F) hFm.aestronglyMeasurable
  have he : mgf (fun ω ↦ F (N ω)) P t = ∫ ξ, exp (t * F ξ) ∂Λ.poissonLaw :=
    hlaw.integral_comp (f := fun ξ ↦ exp (t * F ξ)) (by fun_prop)
  conv_lhs => simp only [sub_eq_add_neg, mgf_add_const, he, hm, mul_neg]
  calc _ ≤ exp (t * ∫ ξ, F ξ ∂Λ.poissonLaw + (Λ univ).toReal * (exp t - t - 1)) *
        exp (-(t * ∫ ξ, F ξ ∂Λ.poissonLaw)) :=
      mul_le_mul_of_nonneg_right (integral_exp_mul_poissonLaw_le Λ hFm hF ht) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

/-- **Bennett's inequality**: `log E exp (t (F(N) - E F(N))) ≤ Λ(X) (eᵗ - t - 1)` for `t ≥ 0`. -/
theorem IsPoissonRandomMeasure.cgf_sub_integral_le [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    cgf (fun ω ↦ F (N ω) - ∫ ω', F (N ω') ∂P) P t ≤ (Λ univ).toReal * (exp t - t - 1) := by
  have := h.isProbabilityMeasure
  rw [cgf, Real.log_le_iff_le_exp (mgf_pos (integrable_exp_mul_centered h hFm hF t))]
  exact IsPoissonRandomMeasure.mgf_sub_integral_le h hFm hF ht

/-- **Bennett's concentration inequality** for `F(N)`: with `R = Λ(X) > 0` and `x ≥ 0`,
`P(F(N) - E F(N) ≥ x) ≤ exp (-((R + x) log (1 + x / R) - x))`. -/
theorem IsPoissonRandomMeasure.measureReal_le_sub_integral_le [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) (hΛ : 0 < (Λ univ).toReal) {x : ℝ}
    (hx : 0 ≤ x) :
    P.real {ω | x ≤ F (N ω) - ∫ ω', F (N ω') ∂P} ≤
      exp (-(((Λ univ).toReal + x) * log (1 + x / (Λ univ).toReal) - x)) := by
  have := h.isProbabilityMeasure
  set R := (Λ univ).toReal
  set t := log (1 + x / R)
  have h1 : 0 < 1 + x / R := by positivity
  have ht : 0 ≤ t := log_nonneg (by linarith [div_nonneg hx hΛ.le])
  have hexpt : exp t = 1 + x / R := exp_log h1
  have hI := integrable_exp_mul_centered h hFm hF t
  refine (measure_ge_le_exp_mul_mgf x ht hI).trans ?_
  calc exp (-t * x) * mgf (fun ω ↦ F (N ω) - ∫ ω', F (N ω') ∂P) P t
      ≤ exp (-t * x) * exp (R * (exp t - t - 1)) :=
        mul_le_mul_of_nonneg_left (IsPoissonRandomMeasure.mgf_sub_integral_le h hFm hF ht)
          (exp_pos _).le
    _ = _ := by
        rw [← exp_add, hexpt]
        congr 1
        field_simp
        ring

/-- For any intensity `Λ` and a measurable `S` with `Λ(S) < ∞`, Bennett's inequality holds for the
functional `F(N|_S)` of the restriction, with the constant `Λ(S)`. -/
theorem IsPoissonRandomMeasure.mgf_sub_integral_restrict_le (h : IsPoissonRandomMeasure P N Λ)
    {S : Set X} (hS : MeasurableSet S) (hΛS : Λ S ≠ ∞) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ F ((N ω).restrict S) - ∫ ω', F ((N ω').restrict S) ∂P) P t ≤
      exp ((Λ S).toReal * (exp t - t - 1)) := by
  have : IsFiniteMeasure (Λ.restrict S) := isFiniteMeasure_restrict.2 hΛS
  simpa [Measure.restrict_apply_univ] using
    IsPoissonRandomMeasure.mgf_sub_integral_le (h.restrict hS) hFm hF ht

end RandomMeasure

/-- Single-observable analogue of Ma, Shen, Wang, and Wu's Proposition 2.8, equation (2.4),
on an arbitrary measurable space. For a finite intensity `Λ` with `R = Λ(X) > 0`, a measurable
`F` with `|F (ξ + δₓ) - F ξ| ≤ 1` and a probability measure `ν` on configurations with
`KL(ν ‖ π_Λ) < ∞`, `R m(|∫ F dν - ∫ F dπ_Λ| / R) ≤ KL(ν ‖ π_Λ)`, `m(u) = klFun (1 + u)`. -/
theorem mul_klFun_le_toReal_klDiv_poissonLaw_of_abs_sub_le_one (Λ : Measure X)
    [IsFiniteMeasure Λ] (hΛ : 0 < (Λ univ).toReal) (hFm : Measurable F)
    (hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {ν : Measure (Measure X)}
    [IsProbabilityMeasure ν] (hKL : InformationTheory.klDiv ν Λ.poissonLaw ≠ ∞) :
    (Λ univ).toReal * InformationTheory.klFun
      (1 + |∫ ξ, F ξ ∂ν - ∫ ξ, F ξ ∂Λ.poissonLaw| / (Λ univ).toReal) ≤
        (InformationTheory.klDiv ν Λ.poissonLaw).toReal := by
  have h := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hF' : ∀ ξ x, |-F (ξ + Measure.dirac x) - -F ξ| ≤ 1 := fun ξ x ↦ by
    rw [← abs_neg]; convert hF ξ x using 2; ring
  exact InformationTheory.mul_klFun_le_toReal_klDiv_of_mgf_le hΛ hFm
    (integrable_exp_mul_poissonLaw Λ hFm hF)
    (fun _ ht ↦ by simpa using IsPoissonRandomMeasure.mgf_sub_integral_le h hFm hF ht)
    (fun _ ht ↦ by simpa using IsPoissonRandomMeasure.mgf_sub_integral_le h hFm.neg hF' ht) hKL

end ProbabilityTheory
