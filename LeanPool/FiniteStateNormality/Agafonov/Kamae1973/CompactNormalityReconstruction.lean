/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactStepApproximation
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality

/-!
# Reconstruction of compact normality from finite quantizations

A continuous observable on a compact finite power is uniformly approximated
by a finite quantized observable. Weighted normality gives convergence for
the latter, and the uniform error transfers the limit to the original
observable. This is the compact-metric reconstruction in Kamae (1973),
Section 1, pp. 121–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction

private theorem compactAverage_abs_sub_le
    (N : ℕ) (f g : ℕ → ℝ) (ε : ℝ)
    (h : ∀ i, |f i - g i| ≤ ε) :
    |(∑ i ∈ Finset.range N, f i) / (N : ℝ) -
      (∑ i ∈ Finset.range N, g i) / (N : ℝ)| ≤ ε := by
  by_cases hN : N = 0
  · simpa [hN] using (abs_nonneg _).trans (h 0)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hfg :
      (∑ i ∈ Finset.range N, f i) ≤
        (∑ i ∈ Finset.range N, g i) + (N : ℝ) * ε := by
    calc
      (∑ i ∈ Finset.range N, f i) ≤
          ∑ i ∈ Finset.range N, (g i + ε) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : f i - g i ≤ ε := (abs_le.mp (h i)).2
        calc
          f i ≤ ε + g i := (sub_le_iff_le_add.mp hi')
          _ = g i + ε := add_comm _ _
      _ = (∑ i ∈ Finset.range N, g i) + (N : ℝ) * ε := by
        simp [Finset.sum_add_distrib]
  have hgf :
      (∑ i ∈ Finset.range N, g i) ≤
        (∑ i ∈ Finset.range N, f i) + (N : ℝ) * ε := by
    calc
      (∑ i ∈ Finset.range N, g i) ≤
          ∑ i ∈ Finset.range N, (f i + ε) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : -ε ≤ f i - g i := (abs_le.mp (h i)).1
        have hsub : g i - ε ≤ f i := by
          calc
            g i - ε = -ε + g i := by
              rw [sub_eq_add_neg, add_comm]
            _ ≤ (f i - g i) + g i := by linarith
            _ = f i := sub_add_cancel _ _
        exact sub_le_iff_le_add.mp hsub
      _ = (∑ i ∈ Finset.range N, f i) + (N : ℝ) * ε := by
        simp [Finset.sum_add_distrib]
  have hupper :
      (∑ i ∈ Finset.range N, f i) / (N : ℝ) ≤
        (∑ i ∈ Finset.range N, g i) / (N : ℝ) + ε := by
    apply (div_le_iff₀ hNpos).2
    calc
      (∑ i ∈ Finset.range N, f i) ≤
          (∑ i ∈ Finset.range N, g i) + (N : ℝ) * ε := hfg
      _ = ((∑ i ∈ Finset.range N, g i) / (N : ℝ) + ε) * (N : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hNpos),
          mul_comm ε (N : ℝ)]
  have hlower :
      (∑ i ∈ Finset.range N, g i) / (N : ℝ) ≤
        (∑ i ∈ Finset.range N, f i) / (N : ℝ) + ε := by
    apply (div_le_iff₀ hNpos).2
    calc
      (∑ i ∈ Finset.range N, g i) ≤
          (∑ i ∈ Finset.range N, f i) + (N : ℝ) * ε := hgf
      _ = ((∑ i ∈ Finset.range N, f i) / (N : ℝ) + ε) * (N : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hNpos),
          mul_comm ε (N : ℝ)]
  apply abs_le.mpr
  constructor
  · have hsub :
        (∑ i ∈ Finset.range N, g i) / (N : ℝ) - ε ≤
          (∑ i ∈ Finset.range N, f i) / (N : ℝ) :=
      (sub_le_iff_le_add).2 hlower
    have hsub' :
        -ε + (∑ i ∈ Finset.range N, g i) / (N : ℝ) ≤
          (∑ i ∈ Finset.range N, f i) / (N : ℝ) := by
      simpa [sub_eq_add_neg, add_comm] using hsub
    exact (le_sub_iff_add_le).2 hsub'
  · exact (sub_le_iff_le_add).2 (by simpa [add_comm] using hupper)

/-- A uniformly bounded pointwise error changes an integral against a
probability measure by at most the same error. -/
private theorem integral_abs_sub_le_of_probability
    {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (f g : Y → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (ε : ℝ) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ ε := by
  have hmass : μ.real Set.univ = 1 := by
    simp [measureReal_def]
  have hupper :
      (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + ε := by
    calc
      (∫ x, f x ∂μ) ≤ ∫ x, (g x + ε) ∂μ :=
        integral_mono hf (hg.add (integrable_const ε)) fun x => by
          have hx := (abs_le.mp (hfg x)).2
          linarith
      _ = (∫ x, g x ∂μ) + ε := by
        rw [integral_add hg (integrable_const ε), integral_const]
        simp [hmass]
  have hlower :
      (∫ x, g x ∂μ) ≤ (∫ x, f x ∂μ) + ε := by
    calc
      (∫ x, g x ∂μ) ≤ ∫ x, (f x + ε) ∂μ :=
        integral_mono hg (hf.add (integrable_const ε)) fun x => by
          have hx : -ε ≤ f x - g x := (abs_le.mp (hfg x)).1
          have hsub : g x - ε ≤ f x := by
            calc
              g x - ε = -ε + g x := by
                rw [sub_eq_add_neg, add_comm]
              _ ≤ (f x - g x) + g x := by linarith
              _ = f x := sub_add_cancel _ _
          exact sub_le_iff_le_add.mp hsub
      _ = (∫ x, f x ∂μ) + ε := by
        rw [integral_add hf (integrable_const ε), integral_const]
        simp [hmass]
  apply abs_le.mpr
  constructor
  · have hsub :
        (∫ x, g x ∂μ) - ε ≤ (∫ x, f x ∂μ) :=
      (sub_le_iff_le_add).2 hlower
    have hsub' :
        -ε + (∫ x, g x ∂μ) ≤ (∫ x, f x ∂μ) := by
      simpa [sub_eq_add_neg, add_comm] using hsub
    exact (le_sub_iff_add_le).2 hsub'
  · exact (sub_le_iff_le_add).2 (by simpa [add_comm] using hupper)

/-- Every continuous window observable has the required Cesàro limit if
the sequence is weighted-normal after every stage of the refining
quantization family. Kamae (1973), Section 1, pp. 121–124. -/
theorem compactNormal_of_all_quantized
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : CompactPartitionFamily X P)
    (ξ : ℕ → X)
    (hξ : ∀ m : ℕ,
      IsWeightedNormal (quantizationLetterLaw P (Q.stage m))
        (quantizeSequence (Q.stage m) ξ)) :
    IsCompactNormal P ξ := by
  classical
  intro r F hF
  let μ : Measure (Fin r → X) := Measure.pi (fun _ : Fin r => P)
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let avgF : ℕ → ℝ := fun N =>
    (∑ i ∈ Finset.range N, F (compactWindow ξ i r)) / (N : ℝ)
  change Tendsto avgF atTop (𝓝 (∫ w, F w ∂μ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨m, G, hG⟩ :=
    compactWindow_approx_step P Q r F hF δ hδ
  let q := Q.stage m
  let step : (Fin r → X) → ℝ :=
    fun w => G (quantizeWindow q w)
  let avgStep : ℕ → ℝ := fun N =>
    (∑ i ∈ Finset.range N, step (compactWindow ξ i r)) / (N : ℝ)
  have hquantizeWindow : Measurable (quantizeWindow q (r := r)) := by
    rw [measurable_pi_iff]
    intro j
    exact q.measurable_code.comp (measurable_pi_apply j)
  have hstepMeas : Measurable step := by
    change Measurable (G ∘ quantizeWindow q)
    exact (Measurable.of_discrete (f := G)).comp hquantizeWindow
  let C : ℝ := ∑ u : Fin r → Fin q.size, ‖G u‖
  have hstepBound : ∀ w, ‖step w‖ ≤ C := by
    intro w
    dsimp [step, C]
    exact Finset.single_le_sum
      (fun u hu => norm_nonneg (G u))
      (Finset.mem_univ _)
  have hstepInt : Integrable step μ :=
    Integrable.of_bound hstepMeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall hstepBound)
  have hFint : Integrable F μ := by
    let f : (Fin r → X) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
    exact BoundedContinuousFunction.integrable μ f
  let H : List (Fin q.size) → ℝ := fun w =>
    if hw : w.length = r then
      G (fun j : Fin r => w.get (Fin.cast hw.symm j))
    else 0
  have hH_word (u : Fin r → Fin q.size) :
      H (List.ofFn u) = G u := by
    simp [H]
  have hH_window (i : ℕ) :
      H (prefixList (fun j => (quantizeSequence q ξ) (i + j)) r) =
        step (compactWindow ξ i r) := by
    simp [H, step, prefixList, quantizeSequence]
    rfl
  have hseq :
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          H (prefixList (fun j => (quantizeSequence q ξ) (i + j)) r)) /
          (N : ℝ)) = avgStep := by
    funext N
    simp [avgStep, hH_window]
  have hsumLimit :
      (∑ u : Fin r → Fin q.size,
        (quantizationLetterLaw P q).wordMass (List.ofFn u) * H (List.ofFn u)) =
        ∫ w : Fin r → X, step w ∂μ := by
    calc
      _ = ∑ u : Fin r → Fin q.size,
          (quantizationLetterLaw P q).wordMass (List.ofFn u) * G u := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hH_word]
      _ = ∫ w : Fin r → X, step w ∂μ := by
        simpa [step, μ] using (compactQuantizedStep_integral P q r G).symm
  have hstepTendsto :
      Tendsto avgStep atTop (𝓝 (∫ w, step w ∂μ)) := by
    have h0 := (hξ m).windowAverage_tendsto r H
    change Tendsto
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          H (prefixList (fun j => (quantizeSequence q ξ) (i + j)) r)) /
          (N : ℝ))
      atTop
      (𝓝 (∑ u : Fin r → Fin q.size,
        (quantizationLetterLaw P q).wordMass (List.ofFn u) *
          H (List.ofFn u))) at h0
    rw [hseq, hsumLimit] at h0
    exact h0
  have hstepNear : ∀ᶠ N : ℕ in atTop,
      |avgStep N - (∫ w, step w ∂μ)| < ε / 3 := by
    have h := (Metric.tendsto_nhds.mp hstepTendsto) (ε / 3) (by positivity)
    simpa [Real.dist_eq] using h
  have hAverageApprox (N : ℕ) :
      |avgF N - avgStep N| ≤ δ := by
    simpa [avgF, avgStep] using
      (compactAverage_abs_sub_le N
        (fun i => F (compactWindow ξ i r))
        (fun i => step (compactWindow ξ i r))
        δ
        (fun i => le_of_lt (hG (compactWindow ξ i r))))
  have hIntegralApprox :
      |(∫ w, F w ∂μ) - (∫ w, step w ∂μ)| ≤ δ :=
    integral_abs_sub_le_of_probability μ F step hFint hstepInt δ
      (fun w => le_of_lt (hG w))
  have hIntegralApprox' :
      |(∫ w, step w ∂μ) - (∫ w, F w ∂μ)| ≤ δ := by
    rw [abs_sub_comm]
    exact hIntegralApprox
  filter_upwards [hstepNear] with N hN
  have htriangle :
      |avgF N - (∫ w, F w ∂μ)| ≤
        |avgF N - avgStep N| +
          |avgStep N - (∫ w, step w ∂μ)| +
          |(∫ w, step w ∂μ) - (∫ w, F w ∂μ)| := by
    calc
      |avgF N - (∫ w, F w ∂μ)| =
          |(avgF N - avgStep N) +
            (avgStep N - (∫ w, step w ∂μ)) +
            ((∫ w, step w ∂μ) - (∫ w, F w ∂μ))| := by
        congr 1
        ring
      _ ≤ |(avgF N - avgStep N) +
            (avgStep N - (∫ w, step w ∂μ))| +
            |(∫ w, step w ∂μ) - (∫ w, F w ∂μ)| := abs_add_le _ _
      _ ≤ |avgF N - avgStep N| +
            |avgStep N - (∫ w, step w ∂μ)| +
            |(∫ w, step w ∂μ) - (∫ w, F w ∂μ)| := by
        exact add_le_add (abs_add_le _ _) le_rfl
  have hfinal :
      |avgF N - (∫ w, F w ∂μ)| < ε := by
    calc
      |avgF N - (∫ w, F w ∂μ)| ≤
          δ + |avgStep N - (∫ w, step w ∂μ)| + δ := by
        exact htriangle.trans
          (add_le_add (add_le_add (hAverageApprox N) le_rfl)
            hIntegralApprox')
      _ < δ + ε / 3 + δ := by
        linarith
      _ = ε := by
        dsimp [δ]
        ring
  simpa [Real.dist_eq] using hfinal

/-- Compact normality is equivalent to weighted normality after every stage
of a refining compact quantization family. Kamae (1973), Section 1,
pp. 121–124. -/
theorem compactNormal_iff_all_quantized
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : CompactPartitionFamily X P)
    (ξ : ℕ → X) :
    IsCompactNormal P ξ ↔
      ∀ m : ℕ,
        IsWeightedNormal (quantizationLetterLaw P (Q.stage m))
          (quantizeSequence (Q.stage m) ξ) := by
  constructor
  · intro hξ m
    exact compactNormal_quantize P (Q.stage m) ξ hξ
  · intro hξ
    exact compactNormal_of_all_quantized P Q ξ hξ

end Agafonov.Kamae1973
