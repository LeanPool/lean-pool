/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovInfiniteActivity
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Girsanov densities in infinite activity: the Hellinger case

The Girsanov density of a random predictable factor `φ` for a random measure with compensator
`λ = ds ν(dz)`, `ν` σ-finite, under the Hellinger condition alone: the box densities converge in
`L¹` to the compensated limit `exp(∫ 1_S log φ d(ξ - λ) - ∫ 1_S (φ - 1 - log φ) dλ) · ∏_{atoms
off S} φ · exp ∫ 1_{Sᶜ} (1 - φ) dλ`. This extends Leskelä's deterministic Poisson likelihood
ratio (2024, Theorem 4) to random predictable factors, in the framework of Jacod (1979,
8.25–8.30).
`MarkedPointProcessGirsanovInfiniteActivity` treats the absolutely summable case
`∫ |φ - 1| dλ ≤ K`.

## Setting

The adapted random measure `ξ` on `ℝ≥0 × E` has a global predictable intensity `ψ₀` relative
to `λ = ds ν(dz)` with σ-finite `ν`, and `ψ₀ = 1` through time `T`. Almost surely `ξ` is
integer-valued with total mass at most one on every time slice and satisfies `IsTimeSimple`,
as required by the `L²` integral of `MarkedPointProcessCompensatedIntegral`. The factor `φ`
is predictable and takes values in `[0, ∞]`. The hypothesis is the **Hellinger bound**
`H_T = ∫_{[0, T] × E} (√φ - 1)² dλ ≤ K` almost surely.

## Main definitions

* `hellingerSq y = (√y - 1)²`, with the value `∞` at `y = ∞`.
* `hellingerCore = {y : ¼ ≤ y ≤ 9/4} = {|√y - 1| ≤ ½}`, the core `S` of the split.
* `girsanovCoreFactor φ = φ 1_S + 1_{Sᶜ}` (values in `[¼, 9/4]`) and
  `girsanovTailFactor φ = 1_S + φ 1_{Sᶜ}`; their product is `φ`.
* `girsanovCoreLog φ T = 1_{s ≤ T} log φ₁` and
  `girsanovCoreCorrection ν φ T B = ∫_{[0, T] × B} (φ₁ - 1 - log φ₁) dλ`.
* `girsanovHellingerDensity P ξ ν ψ₀ φ T`, the limit:
  `exp(∫ 1_S log φ d(ξ - λ) - ∫ 1_S (φ - 1 - log φ) dλ) · ∏_{atoms off S} φ ·
  exp ∫ 1_{Sᶜ} (1 - φ) dλ`, all over `[0, T] × E`: the first integral is the `L²` compensated
  integral `compensatedL2Integral` of `girsanovCoreLog φ T`, the product is the
  `girsanovHorizonDensity` of the tail factor.

## Main results

* `HasRandomMeasureIntensity.tendsto_girsanovBoxDensity_of_hellingerSq`: **the density in the
  Hellinger case** (the limit over boxes without an `L¹` hypothesis): if `H_T ≤ K` almost surely,
  the box densities `girsanovBoxDensity` on `[0, T] × Bₙ`, `Bₙ ↑ E`, `ν(Bₙ) < ∞`, converge in
  `L¹(P)` to `girsanovHellingerDensity`, and `E L_T = 1`;
  `IsPoissonRandomMeasure.tendsto_girsanovBoxDensity_of_hellingerSq`: the same for a Poisson
  random measure (marks in a standard Borel space).
* `HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_eq_one_of_hellingerSq`: `E L_B = 1` on
  every box.
* `HasRandomMeasureIntensity.setLIntegral_girsanovBoxDensity_le`: the uniform bound
  `E[L_B 1_A] ≤ t e^{7K} + t⁻¹ E[L_B(φ₂) 1_A]` for all `t` and events `A`.
* `HasRandomMeasureIntensity.ae_girsanovBoxDensity_eq`: on each box,
  `L_B = exp(∫_B log φ₁ d(ξ - λ)) e^{-∫_B (φ₁ - 1 - log φ₁) dλ} L_B(φ₂)` almost surely.
* `HasRandomMeasureIntensity.tendsto_compensatedIntegral_girsanovCoreLog`: the compensated
  integrals of the core logarithm over the boxes converge in `L²(P)`; `memLp_girsanovCoreLog`,
  `lintegral_eNorm_girsanovCoreLog_sq_le` (`E ∫ (log φ₁)² dλ ≤ 16 K`) and
  `ae_girsanovCoreCorrection_le` (the correction is at most `28 K`).
* Tools: `girsanovBoxDensity_mul` (`L_B(f g) = L_B(f) L_B(g)` when `f = 1` or `g = 1` at every
  point), `girsanovBoxDensity_eq_ofReal_exp` and `atomProduct_eq_ofReal_exp` (real forms for a
  factor in `[a, b]`, `a > 0`), `girsanovBoxDensity_girsanovCoreFactor_sq`
  (`L_B(φ₁)² = L_B(φ₁²) exp ∫_B (φ₁ - 1)² dλ`),
  `IsAdaptedRandomMeasure.aemeasurable_girsanovHorizonDensity`.

## Proof

Split `φ = φ₁ φ₂` on `S`. On `Sᶜ`, `|φ - 1| ≤ 5 (√φ - 1)²`, so the tail is in the summable case:
`L_B(φ₂)` converges in `L¹` to `girsanovHorizonDensity ξ ν φ₂ T`, and the family is uniformly
integrable. On `S`, `(φ - 1)² ≤ 7 (√φ - 1)²` and `(log φ)² ≤ 16 (√φ - 1)²`. **Uniform
integrability** of `L_B = L_B(φ₁) L_B(φ₂)` is a Cauchy–Schwarz step, written as `a ≤ t a² + t⁻¹`
and weighted by `L_B(φ₂)` rather than `∏ max(φ, 1)`: `L_B(φ₁)² ≤ e^{7K} L_B(φ₁²)` and
`L_B(φ₁²) L_B(φ₂) = L_B(φ₁² φ₂)` has mean at most one, so
`E[L_B 1_A] ≤ t e^{7K} + t⁻¹ E[L_B(φ₂) 1_A]`. **Identification**: on a box,
`L_B(φ₁) = exp(∫_B log φ₁ dξ + ∫_B (1 - φ₁) dλ)`, and `∫_B log φ₁ d(ξ - λ)` converges in `L²` to
the `L²` compensated integral. Every subsequence has a further subsequence along which both
pieces converge almost surely; Vitali's theorem then gives the `L¹` limit along it, hence along
the whole sequence, and `E L_T = lim E L_B = 1`. The route through `√Lₙ` Cauchy in `L²` (Jacod
1979, 8.25 and 8.30, where the density is split into an `H²` part and a part of finite
variation, as here) is not needed: the limit is identified directly.

## Conventions

* Time is `ℝ≥0` with `TauCeti.nnvolume`, the horizon `[0, T]`, `T < ∞`. The boxes and densities
  are those of `MarkedPointProcessGirsanovInfiniteActivity`.
* **The hypothesis** is an almost sure bound `H_T ≤ K`; the condition `H < ∞` almost surely
  (under the new law) is not treated. That `L_T P` has the intensity `φ` is
  `MarkedPointProcessGirsanovInfiniteIntensity`
  (`HasRandomMeasureIntensity.withDensity_girsanovHellingerDensity`).
* **The core** is `{|√φ - 1| ≤ ½}` rather than `{|φ - 1| ≤ ½}`, for cleaner constants. The limit
  does not depend on this choice: it is the `L¹` limit of the box densities.
* `hellingerSq ∞ = ∞`. lean-pool's `mppHellinger` uses `(√(φ.toReal) - 1)²`, which is `1` at
  `φ = ∞`; that bound would not exclude a factor `∞` on a set of positive measure, where every
  box density containing it vanishes.
* The `L²` compensated integral is an element of `L²(P)`: the limit density is defined up to a
  `P`-null set, and the `L¹` limit and the mean do not see it.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Chapter III, (3.18), §3c; Chapter VIII, 8.25, 8.27, 8.28, 8.30.
* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inf. Theory 70 (2024), doi:10.1109/TIT.2024.3472448, Theorem 4
  (arXiv:2404.00294, Theorem 4.4), for the deterministic Poisson likelihood ratio.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Real inequalities for the Hellinger split -/

section Real

/-- Off the core `[¼, 9/4]`, `|x - 1| ≤ 5 (√x - 1)²`. -/
private theorem abs_sub_one_le_five_mul_sqrt_sub_one_sq {x : ℝ} (hx : 0 ≤ x)
    (h : x < 1 / 4 ∨ 9 / 4 < x) : |x - 1| ≤ 5 * (√x - 1) ^ 2 := by
  set u := √x with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg x
  have hux : u ^ 2 = x := Real.sq_sqrt hx
  rcases h with h | h
  · have hu1 : u < 1 / 2 := by nlinarith
    rw [abs_of_neg (by nlinarith)]
    nlinarith
  · have hu1 : 3 / 2 < u := by nlinarith
    rw [abs_of_pos (by nlinarith)]
    nlinarith

/-- On the core, `(x - 1)² ≤ 7 (√x - 1)²`. -/
private theorem sub_one_sq_le_seven_mul_sqrt_sub_one_sq {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (9 / 4)) :
    (x - 1) ^ 2 ≤ 7 * (√x - 1) ^ 2 := by
  set u := √x with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg x
  have hux : u ^ 2 = x := Real.sq_sqrt (by linarith [hx.1])
  have hu1 : u ≤ 3 / 2 := by nlinarith [hx.2]
  have e : (x - 1) ^ 2 = (u - 1) ^ 2 * (u + 1) ^ 2 := by rw [← hux]; ring
  rw [e]
  have : (u + 1) ^ 2 ≤ 7 := by nlinarith
  nlinarith [sq_nonneg (u - 1)]

/-- On the core, `(log x)² ≤ 16 (√x - 1)²`. -/
private theorem log_sq_le_sixteen_mul_sqrt_sub_one_sq {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (9 / 4)) :
    Real.log x ^ 2 ≤ 16 * (√x - 1) ^ 2 := by
  set u := √x with hu
  have hx0 : 0 < x := by linarith [hx.1]
  have hu0 : 0 < u := Real.sqrt_pos.2 hx0
  have hux : u ^ 2 = x := Real.sq_sqrt hx0.le
  have hu1 : 1 / 2 ≤ u := by nlinarith [hx.1]
  have hlog : Real.log x = 2 * Real.log u := by
    rw [← hux, Real.log_pow]; push_cast; ring
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have h2 : 1 - u⁻¹ ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu0
  have h3 : 2 * (u - 1) ≤ 1 - u⁻¹ ∨ 1 ≤ u := by
    rcases le_total u 1 with h | h
    · left
      rw [show 1 - u⁻¹ = (u - 1) / u by field_simp, le_div_iff₀ hu0]
      nlinarith
    · exact Or.inr h
  have hsq : Real.log u ^ 2 ≤ 4 * (u - 1) ^ 2 := by
    rcases h3 with h3 | h3
    · have : 2 * (u - 1) ≤ Real.log u := h3.trans h2
      have hl0 : Real.log u ≤ 0 := by nlinarith
      nlinarith
    · have : 0 ≤ Real.log u := Real.log_nonneg h3
      nlinarith
  rw [hlog]
  nlinarith

/-- On the core, `|log x| ≤ 3`. -/
private theorem abs_log_le_three {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (9 / 4)) :
    |Real.log x| ≤ 3 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have h1 := Real.log_le_sub_one_of_pos hx0
  have h2 := Real.one_sub_inv_le_log_of_pos hx0
  have h3 : x⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hx0 (by norm_num)]; linarith [hx.1]
  rw [abs_le]
  constructor <;> linarith [hx.2]

/-- On the core, `0 ≤ x - 1 - log x ≤ 28 (√x - 1)²`. -/
private theorem sub_one_sub_log_le {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (9 / 4)) :
    0 ≤ x - 1 - Real.log x ∧ x - 1 - Real.log x ≤ 28 * (√x - 1) ^ 2 := by
  have hx0 : 0 < x := by linarith [hx.1]
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hx0], ?_⟩
  have h2 := Real.one_sub_inv_le_log_of_pos hx0
  have h3 : x - 1 - Real.log x ≤ (x - 1) ^ 2 / x := by
    have : (x - 1) ^ 2 / x = x - 2 + x⁻¹ := by field_simp; ring
    rw [this]; linarith
  have h4 : (x - 1) ^ 2 / x ≤ 4 * (x - 1) ^ 2 := by
    rw [div_le_iff₀ hx0]; nlinarith [sq_nonneg (x - 1), hx.1]
  have h5 := sub_one_sq_le_seven_mul_sqrt_sub_one_sq hx
  linarith

end Real

/-! ### The Hellinger integrand and the split of the factor -/

section Split

/-- **The Hellinger integrand** `(√y - 1)²` on `[0, ∞]`, with the value `∞` at `y = ∞`, its limit:
`∫ hellingerSq φ dλ` is the Hellinger integral of the factor `φ`. -/
noncomputable def hellingerSq (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ∞ then ∞ else ENNReal.ofReal ((√y.toReal - 1) ^ 2)

theorem measurable_hellingerSq : Measurable hellingerSq :=
  Measurable.ite (measurableSet_singleton ∞) measurable_const
    (ENNReal.measurable_ofReal.comp
      (((Real.continuous_sqrt.measurable.comp ENNReal.measurable_toReal).sub_const 1).pow_const 2))

theorem hellingerSq_of_ne_top {y : ℝ≥0∞} (hy : y ≠ ∞) :
    hellingerSq y = ENNReal.ofReal ((√y.toReal - 1) ^ 2) := by
  simp [hellingerSq, hy]

/-- **The core of the Hellinger split**: `{y : ¼ ≤ y ≤ 9/4} = {|√y - 1| ≤ ½}`. -/
def hellingerCore : Set ℝ≥0∞ := {y | y.toReal ∈ Icc (1 / 4 : ℝ) (9 / 4)}

theorem measurableSet_hellingerCore : MeasurableSet hellingerCore :=
  ENNReal.measurable_toReal measurableSet_Icc

theorem ne_top_of_mem_hellingerCore {y : ℝ≥0∞} (hy : y ∈ hellingerCore) : y ≠ ∞ := by
  rintro rfl
  have := hy.1
  norm_num at this

variable {α : Type*}

open scoped Classical in
/-- **The core factor** `φ 1_S + 1_{Sᶜ}`, `S = {|√φ - 1| ≤ ½}`: it takes values in `[¼, 9/4]`. -/
noncomputable def girsanovCoreFactor (φ : α → ℝ≥0∞) (y : α) : ℝ≥0∞ :=
  if φ y ∈ hellingerCore then φ y else 1

open scoped Classical in
/-- **The tail factor** `1_S + φ 1_{Sᶜ}`, `S = {|√φ - 1| ≤ ½}`. -/
noncomputable def girsanovTailFactor (φ : α → ℝ≥0∞) (y : α) : ℝ≥0∞ :=
  if φ y ∈ hellingerCore then 1 else φ y

theorem girsanovCoreFactor_mul_girsanovTailFactor (φ : α → ℝ≥0∞) :
    girsanovCoreFactor φ * girsanovTailFactor φ = φ := by
  funext y
  simp only [Pi.mul_apply, girsanovCoreFactor, girsanovTailFactor]
  split_ifs <;> simp

theorem girsanovCoreFactor_eq_one_or (φ : α → ℝ≥0∞) (y : α) :
    girsanovCoreFactor φ y = 1 ∨ girsanovTailFactor φ y = 1 := by
  simp only [girsanovCoreFactor, girsanovTailFactor]
  split_ifs <;> simp

theorem toReal_girsanovCoreFactor_mem (φ : α → ℝ≥0∞) (y : α) :
    (girsanovCoreFactor φ y).toReal ∈ Icc (1 / 4 : ℝ) (9 / 4) := by
  simp only [girsanovCoreFactor]
  split_ifs with h
  · exact h
  · norm_num

theorem girsanovCoreFactor_ne_top (φ : α → ℝ≥0∞) (y : α) : girsanovCoreFactor φ y ≠ ∞ := by
  simp only [girsanovCoreFactor]
  split_ifs with h
  · exact ne_top_of_mem_hellingerCore h
  · exact ENNReal.one_ne_top

theorem measurable_girsanovCoreFactor {m : MeasurableSpace α} {φ : α → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (girsanovCoreFactor φ) :=
  Measurable.ite (hφ measurableSet_hellingerCore) hφ measurable_const

theorem measurable_girsanovTailFactor {m : MeasurableSpace α} {φ : α → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (girsanovTailFactor φ) :=
  Measurable.ite (hφ measurableSet_hellingerCore) measurable_const hφ

/-- `(y - 1) + (1 - y) = |y - 1|` at a finite `y`. -/
theorem tsub_one_add_one_tsub_eq_ofReal {y : ℝ≥0∞} (hy : y ≠ ∞) :
    (y - 1) + (1 - y) = ENNReal.ofReal |y.toReal - 1| := by
  rcases le_total y 1 with h | h
  · have h' : y.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
    rw [tsub_eq_zero_of_le h, zero_add, abs_of_nonpos (by linarith), neg_sub,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hy]
  · have h' : 1 ≤ y.toReal := by simpa using ENNReal.toReal_mono hy h
    rw [tsub_eq_zero_of_le h, add_zero, abs_of_nonneg (by linarith),
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_toReal hy]

/-- On the tail, `|φ - 1| ≤ 5 (√φ - 1)²`. -/
theorem girsanovTailFactor_sub_le (φ : α → ℝ≥0∞) (y : α) :
    (girsanovTailFactor φ y - 1) + (1 - girsanovTailFactor φ y) ≤ 5 * hellingerSq (φ y) := by
  simp only [girsanovTailFactor]
  split_ifs with hS
  · simp
  · by_cases htop : φ y = ∞
    · simp [hellingerSq, htop]
    rw [tsub_one_add_one_tsub_eq_ofReal htop, hellingerSq_of_ne_top htop,
      ← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (abs_sub_one_le_five_mul_sqrt_sub_one_sq ENNReal.toReal_nonneg
      ?_)
    simp only [hellingerCore, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hS
    exact hS

/-- Everywhere, `|φ - 1| ≤ 5 (√φ - 1)² + 2`. -/
theorem tsub_one_add_one_tsub_le (y : ℝ≥0∞) : (y - 1) + (1 - y) ≤ 5 * hellingerSq y + 2 := by
  by_cases hS : y ∈ hellingerCore
  · refine le_add_left ?_
    rw [tsub_one_add_one_tsub_eq_ofReal (ne_top_of_mem_hellingerCore hS),
      ← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hS
    simp only [hellingerCore, mem_ofPred_eq, mem_Icc] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · refine le_add_right ?_
    have := girsanovTailFactor_sub_le (fun _ : Unit => y) ()
    simpa only [girsanovTailFactor, hS, ite_false] using this

private theorem ofReal_le_mul_hellingerSq_of_mem {y : ℝ≥0∞} (hy : y ∈ hellingerCore) {c : ℝ}
    {g : ℝ → ℝ} (hg : ∀ x ∈ Icc (1 / 4 : ℝ) (9 / 4), g x ≤ c * (√x - 1) ^ 2) (hc : 0 ≤ c) :
    ENNReal.ofReal (g y.toReal) ≤ ENNReal.ofReal c * hellingerSq y := by
  rw [hellingerSq_of_ne_top (ne_top_of_mem_hellingerCore hy), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hg _ hy)

/-- A function of the core factor that vanishes at `1` and is bounded by `c (√x - 1)²` on the
core is bounded by `c` times the Hellinger integrand. -/
private theorem ofReal_girsanovCoreFactor_le (φ : α → ℝ≥0∞) (y : α) {c : ℝ}
    {g : ℝ → ℝ} (hg : ∀ x ∈ Icc (1 / 4 : ℝ) (9 / 4), g x ≤ c * (√x - 1) ^ 2) (hc : 0 ≤ c)
    (hg1 : g 1 ≤ 0) :
    ENNReal.ofReal (g (girsanovCoreFactor φ y).toReal) ≤ ENNReal.ofReal c * hellingerSq (φ y) := by
  simp only [girsanovCoreFactor]
  split_ifs with hS
  · exact ofReal_le_mul_hellingerSq_of_mem hS hg hc
  · rw [ENNReal.toReal_one, ENNReal.ofReal_of_nonpos hg1]
    exact zero_le

/-- On the core, `(φ - 1)² ≤ 7 (√φ - 1)²`. -/
theorem ofReal_girsanovCoreFactor_sub_one_sq_le (φ : α → ℝ≥0∞) (y : α) :
    ENNReal.ofReal (((girsanovCoreFactor φ y).toReal - 1) ^ 2) ≤ 7 * hellingerSq (φ y) := by
  have := ofReal_girsanovCoreFactor_le φ y (c := 7) (g := fun x => (x - 1) ^ 2)
    (fun x hx => sub_one_sq_le_seven_mul_sqrt_sub_one_sq hx) (by norm_num) (by norm_num)
  simpa only [ENNReal.ofReal_ofNat] using this

/-- On the core, `(log φ)² ≤ 16 (√φ - 1)²`. -/
theorem ofReal_log_girsanovCoreFactor_sq_le (φ : α → ℝ≥0∞) (y : α) :
    ENNReal.ofReal (Real.log (girsanovCoreFactor φ y).toReal ^ 2) ≤ 16 * hellingerSq (φ y) := by
  have := ofReal_girsanovCoreFactor_le φ y (c := 16) (g := fun x => Real.log x ^ 2)
    (fun x hx => log_sq_le_sixteen_mul_sqrt_sub_one_sq hx) (by norm_num) (by simp)
  simpa only [ENNReal.ofReal_ofNat] using this

/-- On the core, `φ - 1 - log φ ≤ 28 (√φ - 1)²`. -/
theorem ofReal_girsanovCoreFactor_sub_log_le (φ : α → ℝ≥0∞) (y : α) :
    ENNReal.ofReal ((girsanovCoreFactor φ y).toReal - 1 - Real.log (girsanovCoreFactor φ y).toReal)
      ≤ 28 * hellingerSq (φ y) := by
  have := ofReal_girsanovCoreFactor_le φ y (c := 28) (g := fun x => x - 1 - Real.log x)
    (fun x hx => (sub_one_sub_log_le hx).2) (by norm_num) (by simp)
  simpa only [ENNReal.ofReal_ofNat] using this

theorem abs_log_girsanovCoreFactor_le (φ : α → ℝ≥0∞) (y : α) :
    |Real.log (girsanovCoreFactor φ y).toReal| ≤ 3 :=
  abs_log_le_three (toReal_girsanovCoreFactor_mem φ y)

end Split

/-! ### Products over atoms and drifts in real form -/

section RealForm

variable {X : Type*} [MeasurableSpace X]

/-- The product over the atoms is multiplicative for two factors one of which is `1` at every
point. -/
theorem atomProduct_mul_of_forall_eq_one (ρ : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f)
    (hfg : ∀ x, f x = 1 ∨ g x = 1) :
    atomProduct ρ (fun x => f x * g x) = atomProduct ρ f * atomProduct ρ g := by
  have h1 : ∀ x, (ENNReal.log (max (f x * g x) 1)).toENNReal =
      (ENNReal.log (max (f x) 1)).toENNReal + (ENNReal.log (max (g x) 1)).toENNReal := fun x => by
    rcases hfg x with h | h <;> simp [h]
  have h2 : ∀ x, (-ENNReal.log (min (f x * g x) 1)).toENNReal =
      (-ENNReal.log (min (f x) 1)).toENNReal + (-ENNReal.log (min (g x) 1)).toENNReal := fun x => by
    rcases hfg x with h | h <;> simp [h]
  unfold atomProduct
  rw [lintegral_congr h1, lintegral_congr h2,
    lintegral_add_left (f := fun x => (ENNReal.log (max (f x) 1)).toENNReal)
      (measurable_toENNReal_log_max.comp hf),
    lintegral_add_left (f := fun x => (-ENNReal.log (min (f x) 1)).toENNReal)
      (measurable_toENNReal_neg_log_min.comp hf)]
  simp only [EReal.coe_ennreal_add, EReal.exp_add, ENNReal.expNeg_add, ENNReal.coe_mul]
  ring

private theorem ereal_exp_coe_ofReal {u : ℝ} (hu : 0 ≤ u) :
    EReal.exp ((ENNReal.ofReal u : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp u) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hu, EReal.exp_coe]

private theorem coe_expNeg_ofReal_eq_ofReal_exp {v : ℝ} (hv : 0 ≤ v) :
    (ENNReal.expNeg (ENNReal.ofReal v) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-v)) := by
  change ((ENNReal.expNeg ((v.toNNReal : ℝ≥0) : ℝ≥0∞) : ℝ≥0) : ℝ≥0∞) = _
  rw [ENNReal.expNeg_coe, Real.coe_toNNReal v hv]
  rfl

private theorem toENNReal_coe_real (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

/-- **The product over the atoms in real form**: for a finite measure `ρ` and a factor with values
in `[a, b]`, `0 < a`, `∏ f = exp ∫ log f dρ`. -/
theorem atomProduct_eq_ofReal_exp {ρ : Measure X} [IsFiniteMeasure ρ] {f : X → ℝ≥0∞}
    (hf : Measurable f) {a b : ℝ} (ha : 0 < a) (hab : ∀ x, (f x).toReal ∈ Icc a b)
    (hfin : ∀ x, f x ≠ ∞) :
    atomProduct ρ f = ENNReal.ofReal (Real.exp (∫ x, Real.log (f x).toReal ∂ρ)) := by
  set g : X → ℝ := fun x => (f x).toReal with hg
  have hgm : Measurable g := ENNReal.measurable_toReal.comp hf
  have hfg : ∀ x, f x = ENNReal.ofReal (g x) := fun x => (ENNReal.ofReal_toReal (hfin x)).symm
  have hmax : ∀ x, 0 < max (g x) 1 := fun x => lt_max_of_lt_right one_pos
  have hmin : ∀ x, 0 < min (g x) 1 := fun x => lt_min (ha.trans_le (hab x).1) one_pos
  have h1 : ∀ x, (ENNReal.log (max (f x) 1)).toENNReal =
      ENNReal.ofReal (Real.log (max (g x) 1)) := fun x => by
    rw [hfg x, ← ENNReal.ofReal_one, ← ENNReal.ofReal_max, ENNReal.log_ofReal_of_pos (hmax x),
      toENNReal_coe_real]
  have h2 : ∀ x, (-ENNReal.log (min (f x) 1)).toENNReal =
      ENNReal.ofReal (-Real.log (min (g x) 1)) := fun x => by
    rw [hfg x, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ENNReal.log_ofReal_of_pos (hmin x),
      ← EReal.coe_neg, toENNReal_coe_real]
  set C : ℝ := |Real.log (min a 1)| + |Real.log (max b 1)| with hC
  have hbd : ∀ y, min a 1 ≤ y → y ≤ max b 1 → |Real.log y| ≤ C := fun y hy1 hy2 => by
    have hpos : 0 < min a 1 := lt_min ha one_pos
    have l1 := Real.log_le_log hpos hy1
    have l2 := Real.log_le_log (hpos.trans_le hy1) hy2
    rw [abs_le]
    constructor <;> [linarith [neg_abs_le (Real.log (min a 1)), abs_nonneg (Real.log (max b 1))];
      linarith [le_abs_self (Real.log (max b 1)), abs_nonneg (Real.log (min a 1))]]
  have hint : ∀ {k : ℝ → ℝ}, Measurable k → (∀ x, |k (g x)| ≤ C) →
      Integrable (fun x => k (g x)) ρ := fun {k} hk hkC =>
    Integrable.of_bound (hk.comp hgm).aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hkC x)
  have hmaxb : ∀ x, min a 1 ≤ max (g x) 1 ∧ max (g x) 1 ≤ max b 1 := fun x =>
    ⟨(min_le_right a 1).trans (le_max_right _ _), max_le_max (hab x).2 le_rfl⟩
  have hminb : ∀ x, min a 1 ≤ min (g x) 1 ∧ min (g x) 1 ≤ max b 1 := fun x =>
    ⟨min_le_min (hab x).1 le_rfl, (min_le_right _ _).trans (le_max_right _ _)⟩
  have hi1 : Integrable (fun x => Real.log (max (g x) 1)) ρ :=
    hint (k := fun y => Real.log (max y 1)) (Real.measurable_log.comp
      (measurable_id.max measurable_const)) fun x => hbd _ (hmaxb x).1 (hmaxb x).2
  have hi2 : Integrable (fun x => Real.log (min (g x) 1)) ρ :=
    hint (k := fun y => Real.log (min y 1)) (Real.measurable_log.comp
      (measurable_id.min measurable_const)) fun x => hbd _ (hminb x).1 (hminb x).2
  have hu0 : ∀ x, 0 ≤ Real.log (max (g x) 1) := fun x => Real.log_nonneg (le_max_right _ _)
  have hv0 : ∀ x, 0 ≤ -Real.log (min (g x) 1) := fun x =>
    neg_nonneg.2 (Real.log_nonpos (hmin x).le (min_le_right _ _))
  unfold atomProduct
  simp only [h1, h2]
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ hu0),
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x => -Real.log (min (g x) 1)) hi2.neg
      (ae_of_all _ hv0),
    ereal_exp_coe_ofReal (integral_nonneg hu0),
    coe_expNeg_ofReal_eq_ofReal_exp (integral_nonneg hv0),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, integral_neg, neg_neg,
    ← integral_add hi1 hi2]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rcases le_total (g x) 1 with h | h
  · rw [max_eq_right h, min_eq_left h, Real.log_one, zero_add]
  · rw [max_eq_left h, min_eq_right h, Real.log_one, add_zero]

/-- **The drift in real form**: for a finite measure `μ` and a bounded factor,
`e^{μ(X)} e^{-∫ f dμ} = exp ∫ (1 - f) dμ`. -/
theorem ereal_exp_mul_expNeg_eq_ofReal_exp {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ≥0∞}
    (hf : Measurable f) {C : ℝ≥0} (hfC : ∀ x, f x ≤ C) :
    EReal.exp ((μ univ : ℝ≥0∞) : EReal) * (ENNReal.expNeg (∫⁻ x, f x ∂μ) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (∫ x, (1 - (f x).toReal) ∂μ)) := by
  have hfin : ∀ x, f x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (hfC x)
  have hint : Integrable (fun x => (f x).toReal) μ :=
    Integrable.of_bound (ENNReal.measurable_toReal.comp hf).aestronglyMeasurable C
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_coe_of_le_coe (hfC x))
  have e1 : ∫⁻ x, f x ∂μ = ENNReal.ofReal (∫ x, (f x).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun x => (ENNReal.ofReal_toReal (hfin x)).symm
  rw [e1, ← ofReal_measureReal (measure_ne_top μ univ), ereal_exp_coe_ofReal measureReal_nonneg,
    coe_expNeg_ofReal_eq_ofReal_exp (integral_nonneg fun x => ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    integral_sub (integrable_const 1) hint,
    integral_const, smul_eq_mul, mul_one, sub_eq_add_neg]

end RealForm

/-! ### The box densities of the split factors -/

section BoxDensity

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ₀ φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0} {B : Set E}

private theorem mul_identity {Af Ag Em NA Nm NIf NIg : ℝ≥0∞} (hN : NIf * NIg = NA * Nm)
    (h1 : Em * Nm = 1) : Af * Ag * (Em * NA) = Af * (Em * NIf) * (Ag * (Em * NIg)) := by
  calc Af * Ag * (Em * NA) = Af * Ag * (Em * NA) * (Em * Nm) := by rw [h1, mul_one]
    _ = Af * Ag * Em * Em * (NA * Nm) := by ring
    _ = _ := by rw [← hN]; ring

/-- **The box density is multiplicative** over two factors one of which is `1` at every point:
`L_B(f g) = L_B(f) L_B(g)`. -/
theorem girsanovBoxDensity_mul [SFinite ν] (hνB : ν B ≠ ∞) {f g : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hf : Measurable f) (hfg : ∀ y, f y = 1 ∨ g y = 1) (ω : Ω) :
    girsanovBoxDensity ξ ν (fun y => f y * g y) T B ω =
      girsanovBoxDensity ξ ν f T B ω * girsanovBoxDensity ξ ν g T B ω := by
  have hm : (nnvolume.prod ν) (Iic T ×ˢ B) ≠ ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have hfω : Measurable fun x : ℝ≥0 × E => f ((x.1, ω), x.2) := hf.comp (by fun_prop)
  have key : ∫⁻ x in Iic T ×ˢ B, f ((x.1, ω), x.2) * g ((x.1, ω), x.2) ∂(nnvolume.prod ν) +
      (nnvolume.prod ν) (Iic T ×ˢ B) = ∫⁻ x in Iic T ×ˢ B, f ((x.1, ω), x.2) ∂(nnvolume.prod ν) +
        ∫⁻ x in Iic T ×ˢ B, g ((x.1, ω), x.2) ∂(nnvolume.prod ν) := by
    rw [← setLIntegral_one, ← lintegral_add_right _ measurable_const, ← lintegral_add_left hfω]
    refine lintegral_congr fun x => ?_
    rcases hfg ((x.1, ω), x.2) with h | h <;> simp [h, add_comm]
  unfold girsanovBoxDensity
  rw [atomProduct_mul_of_forall_eq_one _ hfω fun x => hfg _]
  refine mul_identity ?_ (exp_coe_mul_expNeg hm)
  rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← key, ENNReal.expNeg_add, ENNReal.coe_mul]

/-- **The box density in real form** for a factor with values in `[a, b]`, `0 < a`, on an outcome
with finitely many points in the box:
`L_B = exp(∫_{[0, T] × B} log f dξ + ∫_{[0, T] × B} (1 - f) dλ)`. -/
theorem girsanovBoxDensity_eq_ofReal_exp [SFinite ν] (hνB : ν B ≠ ∞)
    {f : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hf : Measurable f) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ y, (f y).toReal ∈ Icc a b) {ω : Ω} (hξω : ξ ω (Iic T ×ˢ B) ≠ ∞) :
    girsanovBoxDensity ξ ν f T B ω = ENNReal.ofReal (Real.exp
      (∫ x, Real.log (f ((x.1, ω), x.2)).toReal ∂(ξ ω).restrict (Iic T ×ˢ B) +
        ∫ x in Iic T ×ˢ B, (1 - (f ((x.1, ω), x.2)).toReal) ∂(nnvolume.prod ν))) := by
  have hm : (nnvolume.prod ν) (Iic T ×ˢ B) ≠ ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have : IsFiniteMeasure ((ξ ω).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hξω
  have : IsFiniteMeasure ((nnvolume.prod ν).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hm
  have hfω : Measurable fun x : ℝ≥0 × E => f ((x.1, ω), x.2) := hf.comp (by fun_prop)
  have hfin : ∀ y, f y ≠ ∞ := fun y htop => by
    have := (hab y).1
    rw [htop, ENNReal.toReal_top] at this
    linarith
  have hfC : ∀ y, f y ≤ (b.toNNReal : ℝ≥0∞) := fun y => by
    rw [← ENNReal.ofReal_toReal (hfin y)]
    exact ENNReal.ofReal_le_ofReal (hab y).2
  unfold girsanovBoxDensity
  rw [atomProduct_eq_ofReal_exp hfω ha (fun x => hab _) (fun x => hfin _),
    ← Measure.restrict_apply_univ (μ := nnvolume.prod ν) (Iic T ×ˢ B),
    ereal_exp_mul_expNeg_eq_ofReal_exp hfω (fun x => hfC _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]

/-- A continuous function of the core factor is integrable against a finite measure. -/
private theorem integrable_comp_girsanovCoreFactor {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f) {k : ℝ → ℝ}
    (hk : Continuous k) : Integrable (fun x => k (girsanovCoreFactor f x).toReal) μ := by
  have hc : IsCompact (Icc (1 / 4 : ℝ) (9 / 4)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hk.continuousOn
  exact Integrable.of_bound (hk.measurable.comp (ENNReal.measurable_toReal.comp
    (measurable_girsanovCoreFactor hf))).aestronglyMeasurable C
    (ae_of_all _ fun x => hC _ (toReal_girsanovCoreFactor_mem f x))

private theorem integrable_log_girsanovCoreFactor {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    Integrable (fun x => Real.log (girsanovCoreFactor f x).toReal) μ := by
  have hb : ∀ x, ‖Real.log (girsanovCoreFactor f x).toReal‖ ≤ 3 := fun x => by
    rw [Real.norm_eq_abs]; exact abs_log_girsanovCoreFactor_le f x
  exact Integrable.of_bound (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (measurable_girsanovCoreFactor hf))).aestronglyMeasurable 3 (ae_of_all _ hb)

/-- **The square of the core density**: `L_B(φ₁)² = L_B(φ₁²) exp ∫_{[0, T] × B} (φ₁ - 1)² dλ`. -/
theorem girsanovBoxDensity_girsanovCoreFactor_sq [SFinite ν] (hνB : ν B ≠ ∞)
    (hφ : Measurable φ) {ω : Ω} (hξω : ξ ω (Iic T ×ˢ B) ≠ ∞) :
    girsanovBoxDensity ξ ν (girsanovCoreFactor φ) T B ω ^ 2 =
      girsanovBoxDensity ξ ν (fun y => girsanovCoreFactor φ y * girsanovCoreFactor φ y) T B ω *
        ENNReal.ofReal (Real.exp (∫ x in Iic T ×ˢ B,
          ((girsanovCoreFactor φ ((x.1, ω), x.2)).toReal - 1) ^ 2 ∂(nnvolume.prod ν))) := by
  have hm : (nnvolume.prod ν) (Iic T ×ˢ B) ≠ ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have : IsFiniteMeasure ((ξ ω).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hξω
  have : IsFiniteMeasure ((nnvolume.prod ν).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hm
  have h1m := measurable_girsanovCoreFactor hφ
  have hsq : ∀ y, (girsanovCoreFactor φ y * girsanovCoreFactor φ y).toReal ∈
      Icc (1 / 16 : ℝ) (81 / 16) := fun y => by
    have := toReal_girsanovCoreFactor_mem φ y
    rw [ENNReal.toReal_mul]
    constructor <;> nlinarith [this.1, this.2]
  rw [girsanovBoxDensity_eq_ofReal_exp hνB h1m (by norm_num : (0 : ℝ) < 1 / 4)
      (toReal_girsanovCoreFactor_mem φ) hξω,
    girsanovBoxDensity_eq_ofReal_exp (f := fun y => girsanovCoreFactor φ y * girsanovCoreFactor φ y)
      hνB (h1m.mul h1m) (by norm_num : (0 : ℝ) < 1 / 16) hsq hξω,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 2
  set fω : ℝ≥0 × E → ℝ≥0∞ := fun x => φ ((x.1, ω), x.2) with hfω
  have hfωm : Measurable fω := hφ.comp (by fun_prop)
  have e1 : ∀ x : ℝ≥0 × E, girsanovCoreFactor φ ((x.1, ω), x.2) = girsanovCoreFactor fω x :=
    fun x => rfl
  simp only [e1, ENNReal.toReal_mul]
  have hlog : ∀ x, Real.log ((girsanovCoreFactor fω x).toReal * (girsanovCoreFactor fω x).toReal)
      = 2 * Real.log (girsanovCoreFactor fω x).toReal := fun x => by
    have h0 : (girsanovCoreFactor fω x).toReal ≠ 0 := by
      have := (toReal_girsanovCoreFactor_mem fω x).1; positivity
    rw [Real.log_mul h0 h0]; ring
  simp only [hlog]
  have i1 := integrable_log_girsanovCoreFactor (μ := (ξ ω).restrict (Iic T ×ˢ B)) hfωm
  have i2 := integrable_comp_girsanovCoreFactor (μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B))
    hfωm (k := fun r => 1 - r) (by fun_prop)
  have i3 := integrable_comp_girsanovCoreFactor (μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B))
    hfωm (k := fun r => 1 - r * r) (by fun_prop)
  have i4 := integrable_comp_girsanovCoreFactor (μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B))
    hfωm (k := fun r => (r - 1) ^ 2) (by fun_prop)
  rw [integral_const_mul, Nat.cast_ofNat]
  have e2 : 2 * ∫ x in Iic T ×ˢ B, (1 - (girsanovCoreFactor fω x).toReal) ∂(nnvolume.prod ν) =
      ∫ x in Iic T ×ˢ B, (1 - (girsanovCoreFactor fω x).toReal * (girsanovCoreFactor fω x).toReal)
        ∂(nnvolume.prod ν) +
      ∫ x in Iic T ×ˢ B, ((girsanovCoreFactor fω x).toReal - 1) ^ 2 ∂(nnvolume.prod ν) := by
    rw [← integral_add i3 i4, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  linarith [e2]

end BoxDensity

/-! ### The Hellinger case: definitions and the identity on a box -/

section Hellinger

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ₀ φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0} {B : Set E}

/-- **The logarithm of the core factor** up to the horizon, `1_{s ≤ T} log φ₁`, the integrand of
the compensated integral in the density (`log φ` on `S = {|√φ - 1| ≤ ½}`, `0` elsewhere). -/
noncomputable def girsanovCoreLog (φ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (T : ℝ≥0) :
    (ℝ≥0 × Ω) × E → ℝ :=
  {y | y.1.1 ≤ T}.indicator fun y => Real.log (girsanovCoreFactor φ y).toReal

/-- **The compensator correction of the core** on the box `[0, T] × B`:
`∫_{[0, T] × B} (φ₁ - 1 - log φ₁) dλ`, with a nonnegative integrand. -/
noncomputable def girsanovCoreCorrection (ν : Measure E) (φ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (T : ℝ≥0)
    (B : Set E) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Iic T ×ˢ B, ENNReal.ofReal ((girsanovCoreFactor φ ((x.1, ω), x.2)).toReal - 1 -
    Real.log (girsanovCoreFactor φ ((x.1, ω), x.2)).toReal) ∂(nnvolume.prod ν)

/-- **The density of the horizon in the Hellinger case**, the compensated limit of Leskelä's ratio
with a random factor:
`exp(∫_{[0, T] × E} 1_S log φ d(ξ - λ) - ∫_{[0, T] × E} 1_S (φ - 1 - log φ) dλ) ·
∏_{atoms off S} φ · exp ∫_{[0, T] × E} 1_{Sᶜ} (1 - φ) dλ`, `S = {|√φ - 1| ≤ ½}`. The first
integral is the `L²` compensated integral `compensatedL2Integral` of `girsanovCoreLog φ T`
(defined up to a null set), the last factor `girsanovHorizonDensity` of the tail factor. -/
noncomputable def girsanovHellingerDensity (P : Measure Ω) (ξ : Ω → Measure (ℝ≥0 × E))
    (ν : Measure E) [SigmaFinite ν] (ψ₀ φ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (compensatedL2Integral P ξ ν ψ₀ (girsanovCoreLog φ T) ω)) *
    ENNReal.expNeg (girsanovCoreCorrection ν φ T univ ω) *
      girsanovHorizonDensity ξ ν (girsanovTailFactor φ) T ω

omit [MeasurableSpace E] in
theorem measurable_girsanovCoreLog {mα : MeasurableSpace ((ℝ≥0 × Ω) × E)}
    (hT : MeasurableSet[mα] {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}) (hφ : Measurable[mα] φ) :
    Measurable[mα] (girsanovCoreLog φ T) :=
  (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (measurable_girsanovCoreFactor hφ))).indicator hT

/-- **`E L = 1` on a box in the Hellinger case**: if `∫_{[0, T] × B} (√φ - 1)² dλ ≤ K` almost
surely, `ν(B) < ∞`, the density on the box has mean one (by `|φ - 1| ≤ 5 (√φ - 1)² + 2`). -/
theorem HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_eq_one_of_hellingerSq
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ B, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) ≤ K) :
    ∫⁻ ω, girsanovBoxDensity ξ ν φ T B ω ∂P = 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  have hm : (nnvolume.prod ν) (Iic T ×ˢ B) ≠ ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  refine h.lintegral_girsanovBoxDensity_eq_one hψ₀ hξ hint hs hB hνB hφ
    (C := 5 * K + 2 * (nnvolume.prod ν) (Iic T ×ˢ B))
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hK,
      ENNReal.mul_ne_top (by norm_num) hm⟩) ?_
  filter_upwards [hφK] with ω hω
  calc ∫⁻ x in Iic T ×ˢ B, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2))) ∂(nnvolume.prod ν)
      ≤ ∫⁻ x in Iic T ×ˢ B, (5 * hellingerSq (φ ((x.1, ω), x.2)) + 2) ∂(nnvolume.prod ν) :=
        lintegral_mono fun x => tsub_one_add_one_tsub_le _
    _ = 5 * ∫⁻ x in Iic T ×ˢ B, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) +
          2 * (nnvolume.prod ν) (Iic T ×ˢ B) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul (f := fun x : ℝ≥0 × E => hellingerSq (φ ((x.1, ω), x.2))) _
            (measurable_hellingerSq.comp (hφm.comp (by fun_prop))),
          setLIntegral_const, mul_comm (2 : ℝ≥0∞)]
    _ ≤ _ := by gcongr

/-- The density of the horizon is almost surely measurable. -/
theorem IsAdaptedRandomMeasure.aemeasurable_girsanovHorizonDensity [SFinite ν]
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hφ : Measurable φ) :
    AEMeasurable (girsanovHorizonDensity ξ ν φ T) P := by
  have hφ' : Measurable fun p : Ω × (ℝ≥0 × E) => φ ((p.2.1, p.1), p.2.2) := hφ.comp (by fun_prop)
  have hJ : ∀ {g : ℝ≥0∞ → ℝ≥0∞}, Measurable g → Measurable fun ω =>
      ∫⁻ x in Iic T ×ˢ univ, g (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) := fun {g} hg =>
    (hg.comp hφ').lintegral_prod_right' (ν := (nnvolume.prod ν).restrict (Iic T ×ˢ univ))
  unfold girsanovHorizonDensity atomProduct
  exact ((EReal.measurable_exp.comp_aemeasurable (measurable_coe_ennreal_ereal.comp_aemeasurable
    (hξ.aemeasurable_setLIntegral_comp (T := T) hφ MeasurableSet.univ
      measurable_toENNReal_log_max))).mul (measurable_coe_nnreal_ennreal.comp_aemeasurable
      (ENNReal.measurable_expNeg.comp_aemeasurable (hξ.aemeasurable_setLIntegral_comp (T := T) hφ
        MeasurableSet.univ measurable_toENNReal_neg_log_min)))).mul
    ((EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp
      (hJ (measurable_const.sub measurable_id)))).mul (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (hJ (measurable_id.sub measurable_const))))).aemeasurable

/-- `‖a - b‖ = (a - b) + (b - a)` for finite `a, b ∈ [0, ∞]`. -/
private theorem enorm_toReal_sub_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ‖a.toReal - b.toReal‖ₑ = (a - b) + (b - a) := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total a b with hab | hab
  · rw [tsub_eq_zero_of_le hab, zero_add, abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb hab)),
      neg_sub, ← ENNReal.toReal_sub_of_le hab hb, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]
  · rw [tsub_eq_zero_of_le hab, add_zero, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha hab)),
      ← ENNReal.toReal_sub_of_le hab ha, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]

/-- The `L¹` distance of two a.s. finite random variables in `[0, ∞]`, in the two forms. -/
private theorem lintegral_tsub_add_tsub_eq_eLpNorm {F G : Ω → ℝ≥0∞} (hF : AEMeasurable F P)
    (hG : AEMeasurable G P) (hFf : ∀ᵐ ω ∂P, F ω ≠ ∞) (hGf : ∀ᵐ ω ∂P, G ω ≠ ∞) :
    ∫⁻ ω, ((F ω - G ω) + (G ω - F ω)) ∂P = eLpNorm (fun ω => (F ω).toReal - (G ω).toReal) 1 P := by
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun ω => (F ω).toReal - (G ω).toReal)
    (hF.ennreal_toReal.sub hG.ennreal_toReal).aestronglyMeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hFf, hGf] with ω h1 h2
  exact (enorm_toReal_sub_toReal h1 h2).symm

/-- **The density on a box, split**: almost surely,
`L_B = exp(∫_{[0, T] × B} log φ₁ d(ξ - λ)) e^{-∫_{[0, T] × B} (φ₁ - 1 - log φ₁) dλ} L_B(φ₂)`,
with `φ₁, φ₂` the core and tail factors. -/
theorem HasRandomMeasureIntensity.ae_girsanovBoxDensity_eq [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hφ : Measurable φ) (hB : MeasurableSet B) (hνB : ν B ≠ ∞) :
    ∀ᵐ ω ∂P, girsanovBoxDensity ξ ν φ T B ω =
      ENNReal.ofReal (Real.exp (compensatedIntegral ξ ν ψ₀
        ({y | y.2 ∈ B}.indicator (girsanovCoreLog φ T)) ω)) *
        ENNReal.expNeg (girsanovCoreCorrection ν φ T B ω) *
          girsanovBoxDensity ξ ν (girsanovTailFactor φ) T B ω := by
  filter_upwards [h.ae_measure_box_ne_top hψ₀ hB hνB] with ω hω
  have hbox : MeasurableSet (Iic T ×ˢ B) := measurableSet_Iic.prod hB
  have hm : (nnvolume.prod ν) (Iic T ×ˢ B) ≠ ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have : IsFiniteMeasure ((ξ ω).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hω
  have : IsFiniteMeasure ((nnvolume.prod ν).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hm
  have h1 := measurable_girsanovCoreFactor hφ
  have e0 : (fun y => girsanovCoreFactor φ y * girsanovTailFactor φ y) = φ :=
    girsanovCoreFactor_mul_girsanovTailFactor φ
  conv_lhs => rw [← e0, girsanovBoxDensity_mul hνB h1 (girsanovCoreFactor_eq_one_or φ)]
  rw [girsanovBoxDensity_eq_ofReal_exp hνB h1 (by norm_num : (0 : ℝ) < 1 / 4)
    (toReal_girsanovCoreFactor_mem φ) hω]
  congr 1
  set fω : ℝ≥0 × E → ℝ≥0∞ := fun x => φ ((x.1, ω), x.2) with hfω
  have hfωm : Measurable fω := hφ.comp (by fun_prop)
  have e1 : ∀ x : ℝ≥0 × E, girsanovCoreFactor φ ((x.1, ω), x.2) = girsanovCoreFactor fω x :=
    fun x => rfl
  -- the compensated integral
  have hK : ∀ x : ℝ≥0 × E, {y : (ℝ≥0 × Ω) × E | y.2 ∈ B}.indicator (girsanovCoreLog φ T)
      ((x.1, ω), x.2) = (Iic T ×ˢ B).indicator
        (fun x => Real.log (girsanovCoreFactor fω x).toReal) x := fun x => by
    by_cases hx1 : x.1 ≤ T <;> by_cases hx2 : x.2 ∈ B <;>
      simp [indicator, girsanovCoreLog, hx1, hx2, e1]
  have hint : (intensityMeasure ν ψ₀ ω).restrict (Iic T ×ˢ B) =
      (nnvolume.prod ν).restrict (Iic T ×ˢ B) := by
    rw [intensityMeasure, restrict_withDensity hbox,
      withDensity_congr_ae (g := 1)
        (ae_restrict_of_forall_mem hbox fun x hx => hψ₀ ((x.1, ω), x.2) hx.1),
      withDensity_one]
  have hcomp : compensatedIntegral ξ ν ψ₀ ({y | y.2 ∈ B}.indicator (girsanovCoreLog φ T)) ω =
      ∫ x in Iic T ×ˢ B, Real.log (girsanovCoreFactor fω x).toReal ∂ξ ω -
        ∫ x in Iic T ×ˢ B, Real.log (girsanovCoreFactor fω x).toReal ∂(nnvolume.prod ν) := by
    unfold compensatedIntegral
    simp only [hK]
    rw [integral_indicator hbox, integral_indicator hbox, hint]
  -- the correction
  have i1 := integrable_log_girsanovCoreFactor (μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B)) hfωm
  have i2 := integrable_comp_girsanovCoreFactor (μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B))
    hfωm (k := fun r => r - 1) (by fun_prop)
  have hc0 : ∀ x, 0 ≤ (girsanovCoreFactor fω x).toReal - 1 -
      Real.log (girsanovCoreFactor fω x).toReal := fun x =>
    (sub_one_sub_log_le (toReal_girsanovCoreFactor_mem fω x)).1
  have hcorr : girsanovCoreCorrection ν φ T B ω = ENNReal.ofReal (∫ x in Iic T ×ˢ B,
      ((girsanovCoreFactor fω x).toReal - 1 - Real.log (girsanovCoreFactor fω x).toReal)
        ∂(nnvolume.prod ν)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => (girsanovCoreFactor fω x).toReal - 1 -
      Real.log (girsanovCoreFactor fω x).toReal) (i2.sub i1) (ae_of_all _ hc0)]
    rfl
  rw [hcomp, hcorr, coe_expNeg_ofReal_eq_ofReal_exp (integral_nonneg hc0),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  simp only [e1]
  congr 2
  rw [integral_sub i2 i1, show (fun x => 1 - (girsanovCoreFactor fω x).toReal) =
    fun x => -((girsanovCoreFactor fω x).toReal - 1) from funext fun x => by ring, integral_neg]
  ring


/-- `a ≤ t a² + t⁻¹` in `[0, ∞]`. -/
private theorem le_mul_sq_add_inv (a t : ℝ≥0∞) : a ≤ t * a ^ 2 + t⁻¹ := by
  by_cases h : a ≤ t⁻¹
  · exact h.trans le_add_self
  refine le_add_right ?_
  rw [not_le] at h
  have ha0 : a ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases eq_or_ne t ∞ with rfl | ht
  · rw [ENNReal.top_mul (pow_ne_zero 2 ha0)]
    exact le_top
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : 1 ≤ t * a := by
    calc (1 : ℝ≥0∞) = t * t⁻¹ := (ENNReal.mul_inv_cancel ht0 ht).symm
      _ ≤ t * a := by gcongr
  calc a = 1 * a := (one_mul a).symm
    _ ≤ t * a * a := by gcongr
    _ = t * a ^ 2 := by ring

/-- **The uniform bound on a box**: with `C = exp(7K)`, for every `t` and every event `A`,
`E[L_B 1_A] ≤ t C + t⁻¹ E[L_B(φ₂) 1_A]`, `φ₂` the tail factor. The core density is controlled in
`L²` (`L_B(φ₁)² ≤ C L_B(φ₁²)`), and `L_B(φ₁²) L_B(φ₂) = L_B(φ₁² φ₂)` has mean at most one. -/
theorem HasRandomMeasureIntensity.setLIntegral_girsanovBoxDensity_le [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ B, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) ≤ K)
    (t : ℝ≥0∞) (A : Set Ω) :
    ∫⁻ ω in A, girsanovBoxDensity ξ ν φ T B ω ∂P ≤
      t * ENNReal.ofReal (Real.exp (7 * K.toReal)) +
        t⁻¹ * ∫⁻ ω in A, girsanovBoxDensity ξ ν (girsanovTailFactor φ) T B ω ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  set C := ENNReal.ofReal (Real.exp (7 * K.toReal)) with hC
  set φ₁ := girsanovCoreFactor φ with hφ₁
  set φ₂ := girsanovTailFactor φ with hφ₂
  have h1p : Measurable[ℱ.predictable.prod inferInstance] φ₁ := measurable_girsanovCoreFactor hφ
  have h2p : Measurable[ℱ.predictable.prod inferInstance] φ₂ := measurable_girsanovTailFactor hφ
  have h1m : Measurable φ₁ := h1p.mono hle le_rfl
  have hm : (nnvolume.prod ν) (Iic T ×ˢ B) ≠ ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have : IsFiniteMeasure ((nnvolume.prod ν).restrict (Iic T ×ˢ B)) := isFiniteMeasure_restrict.2 hm
  have hdisj : ∀ y, φ₁ y * φ₁ y = 1 ∨ φ₂ y = 1 := fun y => by
    rcases girsanovCoreFactor_eq_one_or φ y with h' | h'
    · left; rw [hφ₁, h', one_mul]
    · exact Or.inr h'
  set L₃ := girsanovBoxDensity ξ ν (fun y => φ₁ y * φ₁ y * φ₂ y) T B with hL₃
  have hpt : ∀ᵐ ω ∂P, girsanovBoxDensity ξ ν φ T B ω ≤
      t * C * L₃ ω + t⁻¹ * girsanovBoxDensity ξ ν φ₂ T B ω := by
    filter_upwards [h.ae_measure_box_ne_top hψ₀ hB hνB, hφK] with ω hω hKω
    have e0 : (fun y => φ₁ y * φ₂ y) = φ := girsanovCoreFactor_mul_girsanovTailFactor φ
    have hsplit : girsanovBoxDensity ξ ν φ T B ω =
        girsanovBoxDensity ξ ν φ₁ T B ω * girsanovBoxDensity ξ ν φ₂ T B ω := by
      conv_lhs => rw [← e0]
      exact girsanovBoxDensity_mul hνB h1m (girsanovCoreFactor_eq_one_or φ) ω
    have hsq := girsanovBoxDensity_girsanovCoreFactor_sq (T := T) hνB hφm hω
    set fω : ℝ≥0 × E → ℝ≥0∞ := fun x => φ ((x.1, ω), x.2) with hfω
    have hfωm : Measurable fω := hφm.comp (by fun_prop)
    have i4 := integrable_comp_girsanovCoreFactor (μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B))
      hfωm (k := fun r => (r - 1) ^ 2) (by fun_prop)
    have hQ : ∫ x in Iic T ×ˢ B, ((girsanovCoreFactor φ ((x.1, ω), x.2)).toReal - 1) ^ 2
        ∂(nnvolume.prod ν) ≤ 7 * K.toReal := by
      have e : ENNReal.ofReal (∫ x in Iic T ×ˢ B,
          ((girsanovCoreFactor fω x).toReal - 1) ^ 2 ∂(nnvolume.prod ν)) ≤ 7 * K := by
        rw [ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun x => sq_nonneg _)]
        calc ∫⁻ x in Iic T ×ˢ B, ENNReal.ofReal (((girsanovCoreFactor fω x).toReal - 1) ^ 2)
              ∂(nnvolume.prod ν)
            ≤ ∫⁻ x in Iic T ×ˢ B, 7 * hellingerSq (fω x) ∂(nnvolume.prod ν) :=
              lintegral_mono fun x => ofReal_girsanovCoreFactor_sub_one_sq_le fω x
          _ = 7 * ∫⁻ x in Iic T ×ˢ B, hellingerSq (fω x) ∂(nnvolume.prod ν) :=
              lintegral_const_mul _ (measurable_hellingerSq.comp hfωm)
          _ ≤ 7 * K := by gcongr
      rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) hK),
        ENNReal.toReal_mul, ENNReal.toReal_ofNat] at e
      exact e
    have hCQ : girsanovBoxDensity ξ ν φ₁ T B ω ^ 2 ≤
        girsanovBoxDensity ξ ν (fun y => φ₁ y * φ₁ y) T B ω * C := by
      rw [hsq, hC]
      gcongr
    have hmul3 : girsanovBoxDensity ξ ν (fun y => φ₁ y * φ₁ y) T B ω *
        girsanovBoxDensity ξ ν φ₂ T B ω = L₃ ω :=
      (girsanovBoxDensity_mul (f := fun y => φ₁ y * φ₁ y) hνB (h1m.mul h1m) hdisj ω).symm
    calc girsanovBoxDensity ξ ν φ T B ω
        = girsanovBoxDensity ξ ν φ₁ T B ω * girsanovBoxDensity ξ ν φ₂ T B ω := hsplit
      _ ≤ (t * girsanovBoxDensity ξ ν φ₁ T B ω ^ 2 + t⁻¹) * girsanovBoxDensity ξ ν φ₂ T B ω := by
          gcongr
          exact le_mul_sq_add_inv _ t
      _ ≤ (t * (girsanovBoxDensity ξ ν (fun y => φ₁ y * φ₁ y) T B ω * C) + t⁻¹) *
            girsanovBoxDensity ξ ν φ₂ T B ω := by gcongr
      _ = t * C * (girsanovBoxDensity ξ ν (fun y => φ₁ y * φ₁ y) T B ω *
            girsanovBoxDensity ξ ν φ₂ T B ω) + t⁻¹ * girsanovBoxDensity ξ ν φ₂ T B ω := by ring
      _ = t * C * L₃ ω + t⁻¹ * girsanovBoxDensity ξ ν φ₂ T B ω := by rw [hmul3]
  have hL₃m : AEMeasurable L₃ P :=
    hξ.aemeasurable_girsanovBoxDensity ((h1m.mul h1m).mul (h2p.mono hle le_rfl)) hB
  have hL₂m : AEMeasurable (girsanovBoxDensity ξ ν φ₂ T B) P :=
    hξ.aemeasurable_girsanovBoxDensity (h2p.mono hle le_rfl) hB
  have hL₃1 : ∫⁻ ω, L₃ ω ∂P ≤ 1 :=
    h.lintegral_girsanovBoxDensity_le hψ₀ hξ hint hs hB hνB ((h1p.mul h1p).mul h2p)
  calc ∫⁻ ω in A, girsanovBoxDensity ξ ν φ T B ω ∂P
      ≤ ∫⁻ ω in A, (t * C * L₃ ω + t⁻¹ * girsanovBoxDensity ξ ν φ₂ T B ω) ∂P :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = t * C * ∫⁻ ω in A, L₃ ω ∂P + t⁻¹ * ∫⁻ ω in A, girsanovBoxDensity ξ ν φ₂ T B ω ∂P := by
        rw [lintegral_add_left' ((hL₃m.restrict).const_mul _),
          lintegral_const_mul'' _ hL₃m.restrict,
          lintegral_const_mul'' _ hL₂m.restrict]
    _ ≤ t * C * 1 + t⁻¹ * ∫⁻ ω in A, girsanovBoxDensity ξ ν φ₂ T B ω ∂P := by
        gcongr
        exact (setLIntegral_le_lintegral A _).trans hL₃1
    _ = _ := by rw [mul_one]

/-- Integrals against the compensator measure of integrands vanishing after `T`, where the
intensity is `1`. -/
private theorem lintegral_compensatorMeasure_eq [SFinite ν] (hψ₀m : Measurable ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) {G : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hG : Measurable G)
    (hGT : ∀ y, T < y.1.1 → G y = 0) :
    ∫⁻ y, G y ∂compensatorMeasure P ν ψ₀ =
      ∫⁻ ω, ∫⁻ x in Iic T ×ˢ univ, G ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P := by
  rw [lintegral_compensatorMeasure hψ₀m hG]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_intensityMeasure hψ₀m ω (f := fun x => G ((x.1, ω), x.2)) (hG.comp (by fun_prop)),
    ← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x.1 ≤ T
  · rw [hψ₀ ((x.1, ω), x.2) hx, mul_one, indicator_of_mem (show x ∈ Iic T ×ˢ univ from
      ⟨hx, mem_univ _⟩)]
  · rw [hGT ((x.1, ω), x.2) (not_le.1 hx), zero_mul,
      indicator_of_notMem (fun (h : x ∈ Iic T ×ˢ univ) => hx h.1)]

/-- **The core logarithm is in `L²(P ⊗ λ)`**: `E ∫_{[0, T] × E} (log φ₁)² dλ ≤ 16 K` under the
Hellinger bound, since `(log φ₁)² ≤ 16 (√φ - 1)²`. -/
theorem lintegral_eNorm_girsanovCoreLog_sq_le [IsProbabilityMeasure P] [SFinite ν]
    (hψ₀m : Measurable ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hφ : Measurable φ) {K : ℝ≥0∞}
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    ∫⁻ y, ‖girsanovCoreLog φ T y‖ₑ ^ 2 ∂compensatorMeasure P ν ψ₀ ≤ 16 * K := by
  set H := girsanovCoreLog φ T with hHdef
  have hHm : Measurable H :=
    measurable_girsanovCoreLog (measurable_fst.fst measurableSet_Iic) hφ
  have hHT : ∀ y : (ℝ≥0 × Ω) × E, T < y.1.1 → H y = 0 := fun y hy =>
    indicator_of_notMem (fun (h' : y.1.1 ≤ T) => (not_le.2 hy) h') _
  have e : ∀ y, ‖H y‖ₑ ^ 2 = ENNReal.ofReal (H y ^ 2) := fun y => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e]
  rw [lintegral_compensatorMeasure_eq (G := fun y => ENNReal.ofReal (H y ^ 2)) hψ₀m hψ₀
    (ENNReal.measurable_ofReal.comp (hHm.pow_const 2)) fun y hy => by
      simp only [hHT y hy]; simp]
  calc ∫⁻ ω, ∫⁻ x in Iic T ×ˢ univ, ENNReal.ofReal (H ((x.1, ω), x.2) ^ 2) ∂(nnvolume.prod ν) ∂P
      ≤ ∫⁻ ω, 16 * ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
          ∂(nnvolume.prod ν) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← lintegral_const_mul (f := fun x : ℝ≥0 × E => hellingerSq (φ ((x.1, ω), x.2))) _
          (measurable_hellingerSq.comp (hφ.comp (by fun_prop)))]
        refine setLIntegral_mono ((measurable_hellingerSq.comp (hφ.comp (by fun_prop))).const_mul
          _) fun x hx => ?_
        rw [hHdef, girsanovCoreLog, indicator_of_mem (show ((x.1, ω), x.2) ∈
          {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T} from hx.1)]
        exact ofReal_log_girsanovCoreFactor_sq_le φ _
    _ ≤ ∫⁻ _, 16 * K ∂P := lintegral_mono_ae (hφK.mono fun ω hω => by gcongr)
    _ = 16 * K := by rw [lintegral_const, measure_univ, mul_one]

/-- **The `L²` compensated integral of the core logarithm is defined**: `girsanovCoreLog φ T`
is in `L²` of the compensator measure under the Hellinger bound. -/
theorem memLp_girsanovCoreLog [IsProbabilityMeasure P] [SFinite ν] (hψ₀m : Measurable ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hφ : Measurable φ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    MemLp (girsanovCoreLog φ T) 2 (compensatorMeasure P ν ψ₀) := by
  have hHm : Measurable (girsanovCoreLog φ T) :=
    measurable_girsanovCoreLog (measurable_fst.fst measurableSet_Iic) hφ
  have h2 : eLpNorm (girsanovCoreLog φ T) 2 (compensatorMeasure P ν ψ₀) ^ 2 ≠ ∞ := by
    rw [← lintegral_eNorm_sq_eq_eLpNorm_sq hHm.aestronglyMeasurable]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hK)
      (lintegral_eNorm_girsanovCoreLog_sq_le hψ₀m hψ₀ hφ hφK)
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun htop =>
    h2 (by rw [htop]; exact ENNReal.top_pow two_ne_zero))

/-- **The compensator correction is finite**: `∫_{[0, T] × E} (φ₁ - 1 - log φ₁) dλ ≤ 28 K`
almost surely under the Hellinger bound, since `φ₁ - 1 - log φ₁ ≤ 28 (√φ - 1)²` on the core. -/
theorem ae_girsanovCoreCorrection_le (hφ : Measurable φ) {K : ℝ≥0∞}
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    ∀ᵐ ω ∂P, girsanovCoreCorrection ν φ T univ ω ≤ 28 * K := by
  filter_upwards [hφK] with ω hω
  calc girsanovCoreCorrection ν φ T univ ω
      ≤ ∫⁻ x in Iic T ×ˢ univ, 28 * hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
        lintegral_mono fun x => ofReal_girsanovCoreFactor_sub_log_le φ _
    _ = 28 * ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
        lintegral_const_mul (f := fun x : ℝ≥0 × E => hellingerSq (φ ((x.1, ω), x.2))) _
          (measurable_hellingerSq.comp (hφ.comp (by fun_prop)))
    _ ≤ 28 * K := by gcongr

/-- **The compensated integrals of the core logarithm converge in `L²`** along the boxes
`Bₙ ↑ E` (`HasRandomMeasureIntensity.tendsto_compensatedL2Integral`): the core logarithm is
in `L²(P ⊗ λ)` since `(log φ₁)² ≤ 16 (√φ - 1)²`. -/
theorem HasRandomMeasureIntensity.tendsto_compensatedIntegral_girsanovCoreLog
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hts : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) :
    Tendsto (fun n => eLpNorm (compensatedIntegral ξ ν ψ₀
      ({y | y.2 ∈ B n}.indicator (girsanovCoreLog φ T)) -
        ⇑(compensatedL2Integral P ξ ν ψ₀ (girsanovCoreLog φ T))) 2 P) atTop (𝓝 0) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  have hψ₀m : Measurable ψ₀ := h.measurable_intensity.mono hle le_rfl
  set H := girsanovCoreLog φ T with hHdef
  set μψ := compensatorMeasure P ν ψ₀ with hμψ
  have hH : Measurable[ℱ.predictable.prod inferInstance] H :=
    measurable_girsanovCoreLog (measurableSet_predictable_time_le ℱ T) hφ
  have hHm : Measurable H := hH.mono hle le_rfl
  have hHT : ∀ y : (ℝ≥0 × Ω) × E, T < y.1.1 → H y = 0 := fun y hy =>
    indicator_of_notMem (fun (h' : y.1.1 ≤ T) => (not_le.2 hy) h') _
  set Kn : ℕ → (ℝ≥0 × Ω) × E → ℝ := fun n => {y | y.2 ∈ B n}.indicator H with hKn
  have hBp : ∀ n, MeasurableSet[ℱ.predictable.prod inferInstance]
      {y : (ℝ≥0 × Ω) × E | y.2 ∈ B n} :=
    fun n => (@measurable_snd (ℝ≥0 × Ω) E ℱ.predictable _) (hBm n)
  have hKp : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (Kn n) := fun n =>
    hH.indicator (hBp n)
  have hKm : ∀ n, Measurable (Kn n) := fun n => (hKp n).mono hle le_rfl
  -- `H ∈ L²`
  have hH2' := lintegral_eNorm_girsanovCoreLog_sq_le hψ₀m hψ₀ hφm hφK
  have hH2fin : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂μψ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hK) hH2'
  have hH2 : MemLp H 2 μψ := memLp_girsanovCoreLog hψ₀m hψ₀ hφm hK hφK
  -- the truncations are in `L¹ ∩ L²`
  have hKi : ∀ n, Integrable (Kn n) μψ := by
    intro n
    have hbox : (nnvolume.prod ν) (Iic T ×ˢ B n) ≠ ∞ := by
      rw [Measure.prod_prod, nnvolume_Iic]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hBf n)
    refine ⟨(hKm n).aestronglyMeasurable, ?_⟩
    set G : (ℝ≥0 × Ω) × E → ℝ≥0∞ :=
      {y | y.1.1 ≤ T ∧ y.2 ∈ B n}.indicator fun _ => 3 with hG
    have hGm : Measurable G := measurable_const.indicator
      ((measurable_fst.fst measurableSet_Iic).inter (measurable_snd (hBm n)))
    have hKG : ∀ y, ‖Kn n y‖ₑ ≤ G y := fun y => by
      by_cases hy : y.1.1 ≤ T ∧ y.2 ∈ B n
      · rw [hG, indicator_of_mem hy, hKn]
        dsimp only
        rw [indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.2 ∈ B n} from hy.2), hHdef,
          girsanovCoreLog, indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T} from hy.1),
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 3]
        exact ENNReal.ofReal_le_ofReal (abs_log_girsanovCoreFactor_le φ y)
      · rw [hG, indicator_of_notMem hy]
        simp only [hKn, hHdef, girsanovCoreLog, indicator]
        split_ifs with h1 h2 <;> simp_all
    refine lt_of_le_of_lt (lintegral_mono hKG) ?_
    rw [lintegral_compensatorMeasure_eq hψ₀m hψ₀ hGm fun y hy =>
      indicator_of_notMem (s := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T ∧ y.2 ∈ B n})
        (fun h' => (not_le.2 hy) h'.1) _]
    have hpt : ∀ ω, ∫⁻ x in Iic T ×ˢ univ, G ((x.1, ω), x.2) ∂(nnvolume.prod ν) ≤
        3 * (nnvolume.prod ν) (Iic T ×ˢ B n) := fun ω => by
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [← lintegral_indicator_const (measurableSet_Iic.prod (hBm n))]
      rfl
    calc ∫⁻ ω, ∫⁻ x in Iic T ×ˢ univ, G ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P
        ≤ ∫⁻ _, 3 * (nnvolume.prod ν) (Iic T ×ˢ B n) ∂P := lintegral_mono hpt
      _ < ∞ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (by norm_num) hbox)
  have hK2 : ∀ n, MemLp (Kn n) 2 μψ := fun n =>
    hH2.of_le (hKm n).aestronglyMeasurable (ae_of_all _ fun y => norm_indicator_le_norm_self _ _)
  -- the truncations converge in `L²`
  have hKH : Tendsto (fun n => eLpNorm (Kn n - H) 2 μψ) atTop (𝓝 0) := by
    have hdom : ∀ n y, ‖Kn n y - H y‖ₑ ≤ ‖H y‖ₑ := fun n y => by
      by_cases hy : y.2 ∈ B n
      · rw [hKn]; dsimp only
        rw [indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.2 ∈ B n} from hy), sub_self,
          eNorm_zero]
        exact zero_le
      · rw [hKn]; dsimp only
        rw [indicator_of_notMem (show y ∉ {y : (ℝ≥0 × Ω) × E | y.2 ∈ B n} from hy), zero_sub,
          eNorm_neg]
    have hconv : ∀ y, Tendsto (fun n => Kn n y - H y) atTop (𝓝 0) := fun y => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ y.2 : y.2 ∈ ⋃ n, B n)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      rw [hKn]; dsimp only
      rw [indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.2 ∈ B k} from hmono hk hm), sub_self]
    have hsq : Tendsto (fun n => ∫⁻ y, ‖Kn n y - H y‖ₑ ^ 2 ∂μψ) atTop (𝓝 0) := by
      have := tendsto_lintegral_of_dominated_convergence (μ := μψ) (f := fun _ => 0)
        (fun y => ‖H y‖ₑ ^ 2) (fun n => ((measurable_eNorm.comp ((hKm n).sub hHm)).pow_const 2))
        (fun n => Eventually.of_forall fun y => pow_le_pow_left₀ zero_le (hdom n y) 2) hH2fin
        (ae_of_all _ fun y => by
          have := ((ENNReal.continuous_pow 2).tendsto _).comp
            ((continuous_eNorm.tendsto _).comp (hconv y))
          rw [eNorm_zero, zero_pow two_ne_zero] at this
          exact this)
      rwa [lintegral_zero] at this
    have e : ∀ n, eLpNorm (Kn n - H) 2 μψ =
        (∫⁻ y, ‖Kn n y - H y‖ₑ ^ 2 ∂μψ) ^ ((2 : ℕ) : ℝ)⁻¹ := by
      intro n
      have := lintegral_eNorm_sq_eq_eLpNorm_sq (μ := μψ) (f := Kn n - H)
        ((hKm n).sub hHm).aestronglyMeasurable
      simp only [Pi.sub_apply] at this
      rw [this, ENNReal.pow_rpow_inv_natCast two_ne_zero]
    simp_rw [e]
    have := (ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0 |>.comp hsq
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this
  exact h.tendsto_compensatedL2Integral hξ hts hH hH2 hKp hKi hK2 hKH

/-- A random variable in `[0, ∞]` with finite mean has its real part in `L¹`. -/
private theorem memLp_one_toReal {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P)
    (hFi : ∫⁻ ω, F ω ∂P ≠ ∞) : MemLp (fun ω => (F ω).toReal) 1 P := by
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_one_eq_lintegral_eNorm hF.ennreal_toReal.aestronglyMeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lt_top_iff_ne_top.2 hFi)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- **The Girsanov density in infinite activity, the Hellinger case** (Leskelä's compensated limit
with a random factor; the limit over boxes without the `L¹` hypothesis of
`HasRandomMeasureIntensity.tendsto_girsanovBoxDensity`): for a random measure with intensity `1` on
`[0, T] × E`, almost surely integer-valued, with at most one point at each time and time-simple, and
a predictable factor `φ ≥ 0` with `∫_{[0, T] × E} (√φ - 1)² dλ ≤ K` almost surely, the densities on
the boxes `[0, T] × Bₙ` along an increasing measurable exhaustion of `E` with `ν(Bₙ) < ∞`
converge in `L¹(P)` to `girsanovHellingerDensity`,
the compensated limit
`exp(∫ 1_S log φ d(ξ - λ) - ∫ 1_S (φ - 1 - log φ) dλ) ∏_{atoms off S} φ exp ∫ 1_{Sᶜ} (1 - φ) dλ`,
`S = {|√φ - 1| ≤ ½}`, and the limit has mean one. -/
theorem HasRandomMeasureIntensity.tendsto_girsanovBoxDensity_of_hellingerSq
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hts : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) :
    Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity ξ ν φ T (B n) ω -
      girsanovHellingerDensity P ξ ν ψ₀ φ T ω) +
      (girsanovHellingerDensity P ξ ν ψ₀ φ T ω - girsanovBoxDensity ξ ν φ T (B n) ω)) ∂P)
        atTop (𝓝 0) ∧
      ∫⁻ ω, girsanovHellingerDensity P ξ ν ψ₀ φ T ω ∂P = 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  set φ₂ := girsanovTailFactor φ with hφ₂
  have h2p : Measurable[ℱ.predictable.prod inferInstance] φ₂ := measurable_girsanovTailFactor hφ
  have h2m : Measurable φ₂ := h2p.mono hle le_rfl
  set L : ℕ → Ω → ℝ≥0∞ := fun n => girsanovBoxDensity ξ ν φ T (B n) with hL
  set L₂ : ℕ → Ω → ℝ≥0∞ := fun n => girsanovBoxDensity ξ ν φ₂ T (B n) with hL₂
  set Lh : Ω → ℝ≥0∞ := girsanovHorizonDensity ξ ν φ₂ T with hLh
  set LT : Ω → ℝ≥0∞ := girsanovHellingerDensity P ξ ν ψ₀ φ T with hLT
  have hsub : ∀ n, Iic T ×ˢ B n ⊆ Iic T ×ˢ (univ : Set E) := fun n =>
    prod_mono subset_rfl (subset_univ _)
  have hφKn : ∀ n, ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ B n, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K := fun n =>
    hφK.mono fun ω hω => (lintegral_mono_set (hsub n)).trans hω
  -- the tail factor is in the summable case
  have h2K : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, ((φ₂ ((x.1, ω), x.2) - 1) +
      (1 - φ₂ ((x.1, ω), x.2))) ∂(nnvolume.prod ν) ≤ 5 * K := by
    filter_upwards [hφK] with ω hω
    calc _ ≤ ∫⁻ x in Iic T ×ˢ univ, 5 * hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
          lintegral_mono fun x => girsanovTailFactor_sub_le φ _
      _ = 5 * ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
          lintegral_const_mul (f := fun x : ℝ≥0 × E => hellingerSq (φ ((x.1, ω), x.2))) _
            (measurable_hellingerSq.comp (hφm.comp (by fun_prop)))
      _ ≤ 5 * K := by gcongr
  obtain ⟨hL2conv, hLh1⟩ := h.tendsto_girsanovBoxDensity hψ₀ hξ hint hs h2p
    (ENNReal.mul_ne_top (by norm_num) hK) h2K hBm hBf hmono hU
  -- measurability, means and finiteness
  have hLm : ∀ n, AEMeasurable (L n) P := fun n => hξ.aemeasurable_girsanovBoxDensity hφm (hBm n)
  have hL2m : ∀ n, AEMeasurable (L₂ n) P := fun n =>
    hξ.aemeasurable_girsanovBoxDensity h2m (hBm n)
  have hLhm : AEMeasurable Lh P := hξ.aemeasurable_girsanovHorizonDensity h2m
  have hL1 : ∀ n, ∫⁻ ω, L n ω ∂P = 1 := fun n =>
    h.lintegral_girsanovBoxDensity_eq_one_of_hellingerSq hψ₀ hξ hint hs (hBm n) (hBf n) hφ hK
      (hφKn n)
  have hL21 : ∀ n, ∫⁻ ω, L₂ n ω ∂P ≤ 1 := fun n =>
    h.lintegral_girsanovBoxDensity_le hψ₀ hξ hint hs (hBm n) (hBf n) h2p
  have hLfin : ∀ᵐ ω ∂P, ∀ n, L n ω ≠ ∞ := ae_all_iff.2 fun n =>
    (ae_lt_top' (hLm n) (by rw [hL1 n]; exact ENNReal.one_ne_top)).mono fun ω hω => hω.ne
  have hL2fin : ∀ᵐ ω ∂P, ∀ n, L₂ n ω ≠ ∞ := ae_all_iff.2 fun n =>
    (ae_lt_top' (hL2m n) (ne_top_of_le_ne_top ENNReal.one_ne_top (hL21 n))).mono
      fun ω hω => hω.ne
  have hLhfin : ∀ᵐ ω ∂P, Lh ω ≠ ∞ :=
    (ae_lt_top' hLhm (by rw [hLh1]; exact ENNReal.one_ne_top)).mono fun ω hω => hω.ne
  -- the tail in `L¹`, real form, and its uniform integrability
  have hL2real : Tendsto (fun n => eLpNorm (fun ω => (L₂ n ω).toReal - (Lh ω).toReal) 1 P) atTop
      (𝓝 0) := by
    refine hL2conv.congr fun n => ?_
    exact lintegral_tsub_add_tsub_eq_eLpNorm (hL2m n) hLhm (hL2fin.mono fun ω hω => hω n) hLhfin
  have hUI2 : UnifIntegrable (fun n ω => (L₂ n ω).toReal) 1 P :=
    unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun n => memLp_one_toReal (hL2m n) (ne_top_of_le_ne_top ENNReal.one_ne_top (hL21 n)))
      (memLp_one_toReal hLhm (by rw [hLh1]; exact ENNReal.one_ne_top)) hL2real
  -- the uniform integrability of the box densities
  have hUI : UnifIntegrable (fun n ω => (L n ω).toReal) 1 P := by
    rw [unifIntegrable_iff']
    intro ε hε
    by_cases hεt : ε = ∞
    · exact ⟨1, one_pos, fun _ _ _ _ => by rw [hεt]; exact le_top⟩
    set η := ε / 2 with hη
    have hη0 : η ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    have hηt : η ≠ ∞ := (ENNReal.div_lt_top hεt two_ne_zero).ne
    set C := ENNReal.ofReal (Real.exp (7 * K.toReal)) with hC
    have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
    set t := η / C with ht
    have ht0 : t ≠ 0 := (ENNReal.div_pos_iff.2 ⟨hη0, hCt⟩).ne'
    have htt : t ≠ ∞ := ENNReal.div_ne_top hηt hC0
    have htC : t * C = η := ENNReal.div_mul_cancel hC0 hCt
    obtain ⟨δ, hδ, hδ'⟩ := (unifIntegrable_iff'.1 hUI2) (t * η)
      (ENNReal.mul_pos ht0 hη0)
    refine ⟨δ, hδ, fun n A hA hAδ => ?_⟩
    have hb := h.setLIntegral_girsanovBoxDensity_le hψ₀ hξ hint hs (hBm n) (hBf n) hφ hK
      (hφKn n) t A
    have h2A : ∫⁻ ω in A, L₂ n ω ∂P ≤ t * η := by
      have := hδ' n A hA hAδ
      rw [eLpNorm_one_eq_lintegral_eNorm (hL2m n).ennreal_toReal.aestronglyMeasurable.restrict]
        at this
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) this
      filter_upwards [ae_restrict_of_ae hL2fin] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hω n)]
    rw [eLpNorm_one_eq_lintegral_eNorm (hLm n).ennreal_toReal.aestronglyMeasurable.restrict]
    calc ∫⁻ ω in A, ‖(L n ω).toReal‖ₑ ∂P ≤ ∫⁻ ω in A, L n ω ∂P := lintegral_mono fun ω => by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ ≤ t * C + t⁻¹ * ∫⁻ ω in A, L₂ n ω ∂P := hb
      _ ≤ η + t⁻¹ * (t * η) := by rw [htC]; gcongr
      _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 htt, one_mul, hη,
          ENNReal.add_halves]
  -- the core in `L²`, and the identity on the boxes
  have hL2c := h.tendsto_compensatedIntegral_girsanovCoreLog hψ₀ hξ hts hφ hK hφK hBm hBf hmono hU
  have hid := ae_all_iff.2 fun n => h.ae_girsanovBoxDensity_eq hψ₀ hφm (hBm n) (hBf n)
  have hcorr : ∀ ω, Tendsto (fun n => girsanovCoreCorrection ν φ T (B n) ω) atTop
      (𝓝 (girsanovCoreCorrection ν φ T univ ω)) := fun ω => by
    have h1ω : Measurable fun x : ℝ≥0 × E => girsanovCoreFactor φ ((x.1, ω), x.2) :=
      (measurable_girsanovCoreFactor hφm).comp (by fun_prop)
    exact tendsto_setLIntegral_Iic_prod _ (ENNReal.measurable_ofReal.comp
      (((ENNReal.measurable_toReal.comp h1ω).sub_const 1).sub
        (Real.measurable_log.comp (ENNReal.measurable_toReal.comp h1ω)))) hBm hmono hU
  -- along every subsequence, a further subsequence converges almost surely
  have hsubseq : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      Tendsto ms atTop atTop ∧ ∀ᵐ ω ∂P, Tendsto (fun i => L (ns (ms i)) ω) atTop (𝓝 (LT ω)) := by
    intro ns hns
    have h1 : TendstoInMeasure P (fun k ω => (L₂ (ns k) ω).toReal) atTop
        (fun ω => (Lh ω).toReal) :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hL2real.comp hns)
    obtain ⟨m₁, hm₁, hae₁⟩ := h1.exists_seq_tendsto_ae
    have h2 : TendstoInMeasure P (fun k => compensatedIntegral ξ ν ψ₀
        ({y | y.2 ∈ B (ns (m₁ k))}.indicator (girsanovCoreLog φ T))) atTop
        ⇑(compensatedL2Integral P ξ ν ψ₀ (girsanovCoreLog φ T)) :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hL2c.comp (hns.comp hm₁.tendsto_atTop))
    obtain ⟨m₂, hm₂, hae₂⟩ := h2.exists_seq_tendsto_ae
    refine ⟨fun i => m₁ (m₂ i), hm₁.tendsto_atTop.comp hm₂.tendsto_atTop, ?_⟩
    have hv : Tendsto (fun i => ns (m₁ (m₂ i))) atTop atTop :=
      hns.comp (hm₁.tendsto_atTop.comp hm₂.tendsto_atTop)
    filter_upwards [hid, hae₁, hae₂, hL2fin, hLhfin] with ω hidω h1ω h2ω hfin2 hfinh
    have h1ω' : Tendsto (fun i => L₂ (ns (m₁ i)) ω) atTop (𝓝 (Lh ω)) :=
      (ENNReal.tendsto_toReal_iff (fun i => hfin2 _) hfinh).1 h1ω
    refine Tendsto.congr (fun i => (hidω (ns (m₁ (m₂ i)))).symm) ?_
    have hA : Tendsto (fun i => ENNReal.ofReal (Real.exp (compensatedIntegral ξ ν ψ₀
        ({y | y.2 ∈ B (ns (m₁ (m₂ i)))}.indicator (girsanovCoreLog φ T)) ω))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (compensatedL2Integral P ξ ν ψ₀
          (girsanovCoreLog φ T) ω)))) :=
      ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp h2ω
    have hB' : Tendsto (fun i => (ENNReal.expNeg (girsanovCoreCorrection ν φ T
        (B (ns (m₁ (m₂ i)))) ω) : ℝ≥0∞)) atTop
        (𝓝 (ENNReal.expNeg (girsanovCoreCorrection ν φ T univ ω) : ℝ≥0∞)) :=
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto _).comp ((hcorr ω).comp hv)
    have hC' : Tendsto (fun i => L₂ (ns (m₁ (m₂ i))) ω) atTop (𝓝 (Lh ω)) :=
      h1ω'.comp hm₂.tendsto_atTop
    exact ENNReal.Tendsto.mul (ENNReal.Tendsto.mul hA (Or.inr ENNReal.coe_ne_top) hB'
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hfinh) hC'
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top))
  -- the limit: measurability, Fatou and finiteness
  obtain ⟨ms₀, -, hconv₀⟩ := hsubseq id tendsto_id
  have hLTm : AEMeasurable LT P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun i => hLm _) hconv₀
  have hLT1 : ∫⁻ ω, LT ω ∂P ≤ 1 := by
    calc ∫⁻ ω, LT ω ∂P = ∫⁻ ω, liminf (fun i => L (id (ms₀ i)) ω) atTop ∂P :=
          lintegral_congr_ae (hconv₀.mono fun ω hω => hω.liminf_eq.symm)
      _ ≤ liminf (fun i => ∫⁻ ω, L (id (ms₀ i)) ω ∂P) atTop := lintegral_liminf_le' fun i => hLm _
      _ = 1 := by simp only [id, hL1, liminf_const]
  have hLTfin : ∀ᵐ ω ∂P, LT ω ≠ ∞ :=
    (ae_lt_top' hLTm (ne_top_of_le_ne_top ENNReal.one_ne_top hLT1)).mono fun ω hω => hω.ne
  have hgT : MemLp (fun ω => (LT ω).toReal) 1 P :=
    memLp_one_toReal hLTm (ne_top_of_le_ne_top ENNReal.one_ne_top hLT1)
  -- Vitali along the subsequences, then along the whole sequence
  have hreal : Tendsto (fun n => eLpNorm (fun ω => (L n ω).toReal - (LT ω).toReal) 1 P) atTop
      (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, -, hconv⟩ := hsubseq ns hns
    refine ⟨ms, ?_⟩
    have hfg : ∀ᵐ ω ∂P, Tendsto (fun i => (L (ns (ms i)) ω).toReal) atTop
        (𝓝 (LT ω).toReal) := by
      filter_upwards [hconv, hLTfin] with ω h1 h2
      exact (ENNReal.tendsto_toReal h2).comp h1
    exact tendsto_Lp_finite_of_tendsto_ae (f := fun i ω => (L (ns (ms i)) ω).toReal) le_rfl
      ENNReal.one_ne_top (fun i => (hLm _).ennreal_toReal.aestronglyMeasurable) hgT
      (hUI.comp fun i => ns (ms i)) hfg
  have hconvL1 : Tendsto (fun n => ∫⁻ ω, ((L n ω - LT ω) + (LT ω - L n ω)) ∂P) atTop (𝓝 0) :=
    hreal.congr fun n => (lintegral_tsub_add_tsub_eq_eLpNorm (hLm n) hLTm
      (hLfin.mono fun ω hω => hω n) hLTfin).symm
  refine ⟨hconvL1, le_antisymm hLT1 ?_⟩
  have hlow : ∀ n, 1 ≤ ∫⁻ ω, LT ω ∂P + ∫⁻ ω, ((L n ω - LT ω) + (LT ω - L n ω)) ∂P := fun n => by
    rw [← hL1 n, ← lintegral_add_left' hLTm]
    exact lintegral_mono fun ω => le_add_tsub.trans (add_le_add le_rfl le_self_add)
  have := (tendsto_const_nhds (x := ∫⁻ ω, LT ω ∂P)).add hconvL1
  rw [add_zero] at this
  exact ge_of_tendsto' this hlow

end Hellinger

/-! ### The Poisson reference -/

section Poisson

open TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0}

/-- **The density in the Hellinger case, for a Poisson random measure**: for a Poisson random
measure `N` of intensity `ds ⊗ ν` (`ν` σ-finite, infinite activity allowed, marks in a standard
Borel space), its natural filtration, and a predictable factor `φ ≥ 0` with
`∫_{[0, T] × E} (√φ - 1)² dλ ≤ K` almost surely, the box densities converge in `L¹` to
`girsanovHellingerDensity`, which has mean one. -/
theorem IsPoissonRandomMeasure.tendsto_girsanovBoxDensity_of_hellingerSq [SigmaFinite ν]
    [StandardBorelSpace E] (h : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hφ : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) :
    Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity N ν φ T (B n) ω -
      girsanovHellingerDensity P N ν 1 φ T ω) +
      (girsanovHellingerDensity P N ν 1 φ T ω - girsanovBoxDensity N ν φ T (B n) ω)) ∂P)
        atTop (𝓝 0) ∧
      ∫⁻ ω, girsanovHellingerDensity P N ν 1 φ T ω ∂P = 1 := by
  have := h.isProbabilityMeasure
  have hI := IsPoissonRandomMeasure.hasRandomMeasureIntensity h
  exact hI.tendsto_girsanovBoxDensity_of_hellingerSq (fun _ _ => rfl)
    (IsPoissonRandomMeasure.isAdaptedRandomMeasure h
      (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h)) h.ae_isIntegerValued
    (IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one h)
    (IsPoissonRandomMeasure.ae_isTimeSimple h) hφ hK hφK hBm hBf hmono hU

end Poisson

end ProbabilityTheory.MarkedPointProcess
