/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Convergence in distribution under a perturbation small in `L²`

Let `U n` and `W n` be real random variables on a probability space `(Ω n, μ n)` that may change
with `n`. If `U n` converges in distribution to `Y` and `E[(W n - U n)²] → 0`, then `W n`
converges in distribution to `Y`. Mathlib's Slutsky theorem
(`tendstoInDistribution_of_tendstoInMeasure_sub`) asks for one probability space for all `n`;
here the space varies, as for triangular arrays, and the perturbation is controlled in `L²`.

## Main results

* `tendstoInDistribution_of_integral_sq_sub`: the statement above;
* `tendstoInDistribution_iff_of_integral_sq_sub`: `U n → Y` iff `W n → Y` under the same
  hypotheses on `W n - U n`;
* `tendstoInDistribution_of_subseq`: the subsequence principle, for sequences of random
  variables on varying probability spaces.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MeasureTheory

section L2

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  {mΩ : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → ℝ}

/-- `|x| ≤ δ + x² / δ` for `δ > 0`. -/
theorem abs_le_add_sq_div {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |x| ≤ δ + x ^ 2 / δ := by
  rcases le_total |x| δ with h | h
  · have : 0 ≤ x ^ 2 / δ := by positivity
    linarith
  · have : |x| ≤ x ^ 2 / δ := by
      rw [le_div_iff₀ hδ, ← sq_abs]
      nlinarith [abs_nonneg x]
    linarith

/-- **Slutsky's lemma in `L²`, on varying probability spaces.** If `U i → Y` in distribution and
`E[(W i - U i)²] → 0`, then `W i → Y` in distribution. -/
theorem tendstoInDistribution_of_integral_sq_sub {U W : (i : ι) → Ω i → ℝ}
    (hU : TendstoInDistribution U l Y μ P') (hW : ∀ i, AEMeasurable (W i) (μ i))
    (hint : ∀ i, Integrable (fun ω => (W i ω - U i ω) ^ 2) (μ i))
    (h : Tendsto (fun i => ∫ ω, (W i ω - U i ω) ^ 2 ∂μ i) l (𝓝 0)) :
    TendstoInDistribution W l Y μ P' := by
  refine ⟨hW, hU.aemeasurable_limit, ?_⟩
  have hUt := (tendsto_iff_forall_lipschitz_integral_tendsto).1 hU.tendsto
  refine (tendsto_iff_forall_lipschitz_integral_tendsto).2 fun f hfb hfl => ?_
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨L, hL⟩ := hfl
  have hcont : Continuous f := hL.continuous
  have hbd : ∀ x, ‖f x‖ ≤ |f 0| + C := fun x => by
    have := hC x 0
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hiW : ∀ i, Integrable (fun ω => f (W i ω)) (μ i) := fun i =>
    Integrable.of_bound (hcont.measurable.comp_aemeasurable (hW i)).aestronglyMeasurable _
      (ae_of_all _ fun ω => hbd _)
  have hiU : ∀ i, Integrable (fun ω => f (U i ω)) (μ i) := fun i =>
    Integrable.of_bound (hcont.measurable.comp_aemeasurable
      (hU.forall_aemeasurable i)).aestronglyMeasurable
      _ (ae_of_all _ fun ω => hbd _)
  have hmapW : ∀ i, ∫ x, f x ∂((μ i).map (W i)) = ∫ ω, f (W i ω) ∂μ i := fun i =>
    integral_map (hW i) hcont.aestronglyMeasurable
  have hmapU : ∀ i, ∫ x, f x ∂((μ i).map (U i)) = ∫ ω, f (U i ω) ∂μ i := fun i =>
    integral_map (hU.forall_aemeasurable i) hcont.aestronglyMeasurable
  have hU' := hUt f ⟨C, hC⟩ ⟨L, hL⟩
  simp only [ProbabilityMeasure.coe_mk, hmapU] at hU'
  simp only [ProbabilityMeasure.coe_mk, hmapW]
  -- the difference tends to `0`
  have hdiff : Tendsto (fun i => ∫ ω, f (W i ω) ∂μ i - ∫ ω, f (U i ω) ∂μ i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε / (2 * ((L : ℝ) + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    filter_upwards [(Metric.tendsto_nhds.1 h) (δ ^ 2) (by positivity)] with i hi
    rw [Real.dist_eq, sub_zero] at hi ⊢
    have hI0 : 0 ≤ ∫ ω, (W i ω - U i ω) ^ 2 ∂μ i := integral_nonneg fun ω => sq_nonneg _
    rw [abs_of_nonneg hI0] at hi
    have hpt : ∀ ω, |f (W i ω) - f (U i ω)| ≤
        ((L : ℝ) + 1) * (δ + (W i ω - U i ω) ^ 2 / δ) := fun ω => by
      have h1 : |f (W i ω) - f (U i ω)| ≤ L * |W i ω - U i ω| := by
        have := hL.dist_le_mul (W i ω) (U i ω)
        simpa [Real.dist_eq] using this
      have h2 := abs_le_add_sq_div hδ0 (W i ω - U i ω)
      have h3 : (0 : ℝ) ≤ L := L.2
      nlinarith [abs_nonneg (W i ω - U i ω)]
    rw [← integral_sub (hiW i) (hiU i)]
    calc |∫ ω, (f (W i ω) - f (U i ω)) ∂μ i| ≤ ∫ ω, |f (W i ω) - f (U i ω)| ∂μ i :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((L : ℝ) + 1) * (δ + (W i ω - U i ω) ^ 2 / δ) ∂μ i := by
          refine integral_mono ((hiW i).sub (hiU i)).abs ?_ hpt
          exact (((integrable_const δ).add ((hint i).div_const δ))).const_mul _
      _ = ((L : ℝ) + 1) * (δ + (∫ ω, (W i ω - U i ω) ^ 2 ∂μ i) / δ) := by
          rw [integral_const_mul, integral_add (integrable_const δ) ((hint i).div_const δ),
            integral_const, probReal_univ, one_smul, integral_div]
      _ < ((L : ℝ) + 1) * (δ + δ ^ 2 / δ) := by
          gcongr
      _ = ε := by
          rw [hδ]
          field_simp
          ring
  simpa using hdiff.add hU'

/-- Under the hypotheses of `tendstoInDistribution_of_integral_sq_sub` on `W i - U i`, `U i → Y`
in distribution iff `W i → Y` in distribution. -/
theorem tendstoInDistribution_iff_of_integral_sq_sub {U W : (i : ι) → Ω i → ℝ}
    (hUm : ∀ i, AEMeasurable (U i) (μ i)) (hWm : ∀ i, AEMeasurable (W i) (μ i))
    (hint : ∀ i, Integrable (fun ω => (W i ω - U i ω) ^ 2) (μ i))
    (h : Tendsto (fun i => ∫ ω, (W i ω - U i ω) ^ 2 ∂μ i) l (𝓝 0)) :
    TendstoInDistribution U l Y μ P' ↔ TendstoInDistribution W l Y μ P' := by
  have hsym : ∀ i, (fun ω => (U i ω - W i ω) ^ 2) = fun ω => (W i ω - U i ω) ^ 2 := fun i =>
    funext fun ω => by ring
  refine ⟨fun hU => tendstoInDistribution_of_integral_sq_sub hU hWm hint h,
    fun hW => tendstoInDistribution_of_integral_sq_sub hW hUm (fun i => ?_) ?_⟩
  · rw [hsym]; exact hint i
  · simpa only [hsym] using h

end L2

/-! ### Subsequences -/

section Subsequence

variable {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)} {μ : (k : ℕ) → Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)]
  {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → E}

/-- Convergence in distribution passes to subsequences. -/
theorem TendstoInDistribution.comp_subseq {X : (k : ℕ) → Ω k → E}
    (h : TendstoInDistribution X atTop Y μ P') {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    TendstoInDistribution (fun k => X (ns k)) atTop Y (fun k => μ (ns k)) P' :=
  ⟨fun k => h.forall_aemeasurable (ns k), h.aemeasurable_limit, h.tendsto.comp hns⟩

/-- **The subsequence principle for convergence in distribution**: if every subsequence has a
further subsequence converging in distribution to `Y`, the whole sequence converges to `Y`. -/
theorem tendstoInDistribution_of_subseq {X : (k : ℕ) → Ω k → E}
    (hX : ∀ k, AEMeasurable (X k) (μ k)) (hY : AEMeasurable Y P')
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      TendstoInDistribution (fun k => X (ns (ms k))) atTop Y (fun k => μ (ns (ms k))) P') :
    TendstoInDistribution X atTop Y μ P' :=
  ⟨hX, hY, tendsto_of_subseq_tendsto fun ns hns => by
    obtain ⟨ms, hms⟩ := h ns hns
    exact ⟨ms, hms.tendsto⟩⟩

end Subsequence

end MeasureTheory
