/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanPool.StochasticAnalysisToolkit.SlutskyL2

/-!
# Gaussian convolution and deconvolution along a sequence

Let `U k` and `V k` be independent real random variables on a probability space `(Ω k, μ k)`
that may change with `k`, with `E[U k ^ 2] ≤ 1` and `E[V k ^ 2] ≤ 1`, and let `a k → a`,
`b k → b` with `a² + b² = 1`.

* **Convolution.** If `U k → N(0, 1)` (or `a = 0`) and `V k → N(0, 1)` (or `b = 0`) in
  distribution, then `a k U k + b k V k → N(0, 1)`.
* **Deconvolution.** If `b ≠ 0`, `U k → N(0, 1)` (or `a = 0`) and
  `a k U k + b k V k → N(0, 1)`, then `V k → N(0, 1)`.

Both are proved with characteristic functions: by independence the characteristic function of
`a U + b V` at `t` is `φ_U(a t) φ_V(b t)`, and `e^{-t²/2} = e^{-a² t²/2} e^{-b² t²/2}`; Lévy's
continuity theorem (Mathlib's `tendstoInDistribution_iff_tendsto_charFun`) turns pointwise
convergence of characteristic functions into convergence in distribution. The coefficients
`a k, b k` are replaced by their limits through the `L²` Slutsky lemma
`tendstoInDistribution_iff_of_integral_sq_sub`.

The deconvolution is the form in which the theorem is used when a statistic splits into two
independent parts, one of which is already known to be asymptotically normal.

## Main results

* `charFun_map_mul_add_mul`: `φ_{a U + b V}(t) = φ_U(a t) φ_V(b t)` for independent `U, V`;
* `tendstoInDistribution_gaussian_iff_charFun`: convergence to `N(0, 1)` iff
  `φ_{U k}(t) → e^{-t²/2}` for every `t`;
* `tendstoInDistribution_mul_add_mul_gaussian`: the convolution statement;
* `tendstoInDistribution_gaussian_of_mul_add_mul`: the deconvolution statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology

namespace ProbabilityTheory

/-- The characteristic function of `N(0, 1)`: `t ↦ e^{-t²/2}`. -/
theorem charFun_gaussianReal_zero_one (t : ℝ) :
    charFun (gaussianReal 0 1) t = cexp (-((t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- `φ_{a U + b V}(t) = φ_U(a t) φ_V(b t)` for independent `U` and `V`. -/
theorem charFun_map_mul_add_mul {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    [IsProbabilityMeasure P] {U V : Ω₀ → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hUV : IndepFun U V P) (a b t : ℝ) :
    charFun (P.map fun ω => a * U ω + b * V ω) t =
      charFun (P.map U) (a * t) * charFun (P.map V) (b * t) := by
  have hind : IndepFun (fun ω => a * U ω) (fun ω => b * V ω) P :=
    hUV.comp (measurable_const_mul a) (measurable_const_mul b)
  have h := IndepFun.charFun_map_fun_add_eq_mul (hU.const_mul a).aemeasurable
    (hV.const_mul b).aemeasurable hind
  rw [h, Pi.mul_apply, charFun_map_mul_comp hU.aemeasurable,
    charFun_map_mul_comp hV.aemeasurable]

variable {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)} {μ : (k : ℕ) → Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)]

/-- **Lévy's theorem for the Gaussian limit**: `U k → N(0, 1)` in distribution iff
`φ_{U k}(t) → e^{-t²/2}` for every `t`. -/
theorem tendstoInDistribution_gaussian_iff_charFun {U : (k : ℕ) → Ω k → ℝ}
    (hU : ∀ k, AEMeasurable (U k) (μ k)) :
    TendstoInDistribution U atTop id μ (gaussianReal 0 1) ↔
      ∀ t : ℝ, Tendsto (fun k => charFun ((μ k).map (U k)) t) atTop
        (𝓝 (cexp (-((t : ℂ) ^ 2 / 2)))) := by
  rw [tendstoInDistribution_iff_tendsto_charFun hU aemeasurable_id]
  simp only [Measure.map_id, charFun_gaussianReal_zero_one]

/-- If `a = 0` or `U k → N(0, 1)`, then `φ_{U k}(a t) → e^{-a² t²/2}`. -/
theorem tendsto_charFun_mul_of_or {U : (k : ℕ) → Ω k → ℝ} (hU : ∀ k, AEMeasurable (U k) (μ k))
    {a : ℝ} (h : a = 0 ∨ TendstoInDistribution U atTop id μ (gaussianReal 0 1)) (t : ℝ) :
    Tendsto (fun k => charFun ((μ k).map (U k)) (a * t)) atTop
      (𝓝 (cexp (-(((a * t : ℝ) : ℂ) ^ 2 / 2)))) := by
  rcases h with rfl | h
  · have h1 : ∀ k, charFun ((μ k).map (U k)) (0 * t) = 1 := fun k => by
      simp [charFun_zero]
    have h2 : cexp (-((((0 : ℝ) * t : ℝ) : ℂ) ^ 2 / 2)) = 1 := by simp
    rw [h2]
    exact tendsto_const_nhds.congr fun k => (h1 k).symm
  · exact (tendstoInDistribution_gaussian_iff_charFun hU).1 h (a * t)

/-- **Convolution of Gaussian limits, fixed coefficients.** If `U k` and `V k` are independent,
`a² + b² = 1`, `U k → N(0, 1)` unless `a = 0`, and `V k → N(0, 1)` unless `b = 0`, then
`a U k + b V k → N(0, 1)`. -/
theorem tendstoInDistribution_const_mul_add_const_mul {U V : (k : ℕ) → Ω k → ℝ}
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hind : ∀ k, IndepFun (U k) (V k) (μ k)) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hU : a = 0 ∨ TendstoInDistribution U atTop id μ (gaussianReal 0 1))
    (hV : b = 0 ∨ TendstoInDistribution V atTop id μ (gaussianReal 0 1)) :
    TendstoInDistribution (fun k ω => a * U k ω + b * V k ω) atTop id μ (gaussianReal 0 1) := by
  refine (tendstoInDistribution_gaussian_iff_charFun
    (U := fun k ω => a * U k ω + b * V k ω) fun k =>
    (((hUm k).const_mul a).add ((hVm k).const_mul b)).aemeasurable).2 fun t => ?_
  have e : ∀ k, charFun ((μ k).map fun ω => a * U k ω + b * V k ω) t =
      charFun ((μ k).map (U k)) (a * t) * charFun ((μ k).map (V k)) (b * t) := fun k =>
    charFun_map_mul_add_mul (hUm k) (hVm k) (hind k) a b t
  simp_rw [e]
  have h := (tendsto_charFun_mul_of_or (fun k => (hUm k).aemeasurable) hU t).mul
    (tendsto_charFun_mul_of_or (fun k => (hVm k).aemeasurable) hV t)
  convert h using 2
  rw [← Complex.exp_add]
  congr 1
  have : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast hab
  push_cast
  linear_combination ((t : ℂ) ^ 2 / 2) * this

/-- **Gaussian deconvolution, fixed coefficients.** If `U k` and `V k` are independent,
`a² + b² = 1`, `b ≠ 0`, `U k → N(0, 1)` unless `a = 0`, and `a U k + b V k → N(0, 1)`, then
`V k → N(0, 1)`. -/
theorem tendstoInDistribution_gaussian_of_const_mul_add_const_mul {U V : (k : ℕ) → Ω k → ℝ}
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hind : ∀ k, IndepFun (U k) (V k) (μ k)) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0)
    (hU : a = 0 ∨ TendstoInDistribution U atTop id μ (gaussianReal 0 1))
    (hS : TendstoInDistribution (fun k ω => a * U k ω + b * V k ω) atTop id μ
      (gaussianReal 0 1)) :
    TendstoInDistribution V atTop id μ (gaussianReal 0 1) := by
  refine (tendstoInDistribution_gaussian_iff_charFun fun k => (hVm k).aemeasurable).2 fun s => ?_
  set t := s / b
  have hts : b * t = s := by simp only [t]; field_simp
  have hSt := (tendstoInDistribution_gaussian_iff_charFun
    (U := fun k ω => a * U k ω + b * V k ω) fun k =>
    (((hUm k).const_mul a).add ((hVm k).const_mul b)).aemeasurable).1 hS t
  have e : ∀ k, charFun ((μ k).map fun ω => a * U k ω + b * V k ω) t =
      charFun ((μ k).map (U k)) (a * t) * charFun ((μ k).map (V k)) (b * t) := fun k =>
    charFun_map_mul_add_mul (hUm k) (hVm k) (hind k) a b t
  simp_rw [e] at hSt
  have hUt := tendsto_charFun_mul_of_or (fun k => (hUm k).aemeasurable) hU t
  have hne : cexp (-(((a * t : ℝ) : ℂ) ^ 2 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hdiv := hSt.div hUt hne
  have hev : ∀ᶠ k in atTop, charFun ((μ k).map (U k)) (a * t) ≠ 0 :=
    hUt.eventually_ne hne
  have hL : cexp (-((t : ℂ) ^ 2 / 2)) / cexp (-(((a * t : ℝ) : ℂ) ^ 2 / 2)) =
      cexp (-(((b * t : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_sub]
    congr 1
    have : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast hab
    push_cast
    linear_combination ((t : ℂ) ^ 2 / 2) * this
  rw [← hts, ← hL]
  exact (tendsto_congr' (hev.mono fun k hk => mul_div_cancel_left₀ _ hk)).1 hdiv

/-- `E[(c U + d V)²] ≤ 2 c² + 2 d²` when `E[U²], E[V²] ≤ 1`. -/
theorem integral_sq_mul_add_mul_le {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    {U V : Ω₀ → ℝ} (hU2 : MemLp U 2 P) (hV2 : MemLp V 2 P) (hU1 : ∫ ω, U ω ^ 2 ∂P ≤ 1)
    (hV1 : ∫ ω, V ω ^ 2 ∂P ≤ 1) (c d : ℝ) :
    ∫ ω, (c * U ω + d * V ω) ^ 2 ∂P ≤ 2 * c ^ 2 + 2 * d ^ 2 := by
  have hi : Integrable (fun ω => 2 * c ^ 2 * U ω ^ 2 + 2 * d ^ 2 * V ω ^ 2) P :=
    (hU2.integrable_sq.const_mul _).add (hV2.integrable_sq.const_mul _)
  calc ∫ ω, (c * U ω + d * V ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * c ^ 2 * U ω ^ 2 + 2 * d ^ 2 * V ω ^ 2) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hi
          (ae_of_all _ fun ω => by nlinarith [sq_nonneg (c * U ω - d * V ω)])
    _ = 2 * c ^ 2 * ∫ ω, U ω ^ 2 ∂P + 2 * d ^ 2 * ∫ ω, V ω ^ 2 ∂P := by
        rw [integral_add (hU2.integrable_sq.const_mul _) (hV2.integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * c ^ 2 * 1 + 2 * d ^ 2 * 1 := by gcongr
    _ = 2 * c ^ 2 + 2 * d ^ 2 := by ring

/-- Varying coefficients `a k → a`, `b k → b` can be replaced by their limits when
`E[U k ^ 2], E[V k ^ 2] ≤ 1`. -/
theorem tendstoInDistribution_mul_add_mul_iff_const {U V : (k : ℕ) → Ω k → ℝ}
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hU2 : ∀ k, MemLp (U k) 2 (μ k)) (hV2 : ∀ k, MemLp (V k) 2 (μ k))
    (hU1 : ∀ k, ∫ ω, U k ω ^ 2 ∂μ k ≤ 1) (hV1 : ∀ k, ∫ ω, V k ω ^ 2 ∂μ k ≤ 1)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoInDistribution (fun k ω => a k * U k ω + b k * V k ω) atTop id μ
        (gaussianReal 0 1) ↔
      TendstoInDistribution (fun k ω => a₀ * U k ω + b₀ * V k ω) atTop id μ
        (gaussianReal 0 1) := by
  have he : ∀ k ω, a₀ * U k ω + b₀ * V k ω - (a k * U k ω + b k * V k ω) =
      (a₀ - a k) * U k ω + (b₀ - b k) * V k ω := fun k ω => by ring
  refine tendstoInDistribution_iff_of_integral_sq_sub
    (fun k => (((hUm k).const_mul _).add ((hVm k).const_mul _)).aemeasurable)
    (fun k => (((hUm k).const_mul _).add ((hVm k).const_mul _)).aemeasurable)
    (fun k => ?_) ?_
  · simp_rw [he]
    exact (((hU2 k).const_mul _).add ((hV2 k).const_mul _)).integrable_sq
  · simp_rw [he]
    have hlim : Tendsto (fun k => 2 * (a₀ - a k) ^ 2 + 2 * (b₀ - b k) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => a₀ - a k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := a₀)).sub ha
      have h2 : Tendsto (fun k => b₀ - b k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := b₀)).sub hb
      simpa using ((h1.pow 2).const_mul 2).add ((h2.pow 2).const_mul 2)
    exact squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _)
      (fun k => integral_sq_mul_add_mul_le (hU2 k) (hV2 k) (hU1 k) (hV1 k) _ _) hlim

/-- **Convolution of Gaussian limits.** Let `U k`, `V k` be independent with `E[U k ^ 2] ≤ 1`
and `E[V k ^ 2] ≤ 1`, and `a k → a`, `b k → b` with `a² + b² = 1`. If `U k → N(0, 1)` unless
`a = 0` and `V k → N(0, 1)` unless `b = 0`, then `a k U k + b k V k → N(0, 1)`. -/
theorem tendstoInDistribution_mul_add_mul_gaussian {U V : (k : ℕ) → Ω k → ℝ}
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hind : ∀ k, IndepFun (U k) (V k) (μ k))
    (hU2 : ∀ k, MemLp (U k) 2 (μ k)) (hV2 : ∀ k, MemLp (V k) 2 (μ k))
    (hU1 : ∀ k, ∫ ω, U k ω ^ 2 ∂μ k ≤ 1) (hV1 : ∀ k, ∫ ω, V k ω ^ 2 ∂μ k ≤ 1)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hab : a₀ ^ 2 + b₀ ^ 2 = 1)
    (hU : a₀ = 0 ∨ TendstoInDistribution U atTop id μ (gaussianReal 0 1))
    (hV : b₀ = 0 ∨ TendstoInDistribution V atTop id μ (gaussianReal 0 1)) :
    TendstoInDistribution (fun k ω => a k * U k ω + b k * V k ω) atTop id μ
      (gaussianReal 0 1) :=
  (tendstoInDistribution_mul_add_mul_iff_const hUm hVm hU2 hV2 hU1 hV1 ha hb).2
    (tendstoInDistribution_const_mul_add_const_mul hUm hVm hind hab hU hV)

/-- **Gaussian deconvolution.** Let `U k`, `V k` be independent with `E[U k ^ 2] ≤ 1` and
`E[V k ^ 2] ≤ 1`, and `a k → a`, `b k → b` with `a² + b² = 1` and `b ≠ 0`. If `U k → N(0, 1)`
unless `a = 0`, and `a k U k + b k V k → N(0, 1)`, then `V k → N(0, 1)`. -/
theorem tendstoInDistribution_gaussian_of_mul_add_mul {U V : (k : ℕ) → Ω k → ℝ}
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hind : ∀ k, IndepFun (U k) (V k) (μ k))
    (hU2 : ∀ k, MemLp (U k) 2 (μ k)) (hV2 : ∀ k, MemLp (V k) 2 (μ k))
    (hU1 : ∀ k, ∫ ω, U k ω ^ 2 ∂μ k ≤ 1) (hV1 : ∀ k, ∫ ω, V k ω ^ 2 ∂μ k ≤ 1)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hab : a₀ ^ 2 + b₀ ^ 2 = 1) (hb₀ : b₀ ≠ 0)
    (hU : a₀ = 0 ∨ TendstoInDistribution U atTop id μ (gaussianReal 0 1))
    (hS : TendstoInDistribution (fun k ω => a k * U k ω + b k * V k ω) atTop id μ
      (gaussianReal 0 1)) :
    TendstoInDistribution V atTop id μ (gaussianReal 0 1) :=
  tendstoInDistribution_gaussian_of_const_mul_add_const_mul hUm hVm hind hab hb₀ hU
    ((tendstoInDistribution_mul_add_mul_iff_const hUm hVm hU2 hV2 hU1 hV1 ha hb).1 hS)

end ProbabilityTheory
