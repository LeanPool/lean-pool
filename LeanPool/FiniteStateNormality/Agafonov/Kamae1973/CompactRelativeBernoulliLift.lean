/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactCountableWindowTests
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityReconstruction

/-!
# Relative Bernoulli lifting to compact normality

A weighted-normal finite code determines the expected averages of every
continuous finite-window observable under the relative Bernoulli product.
The centered-window strong law then gives almost-sure convergence, first
on a countable dense family and then on all continuous observables by
uniform approximation. This is the relative lifting argument in
Kamae (1973), Section 1, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped BigOperators Topology

private noncomputable def compactWindowAverage
    {X : Type*} (r : ℕ)
    (F : (Fin r → X) → ℝ) (ω : ℕ → X) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, F (compactWindow ω i r)) / (N : ℝ)

private noncomputable def relativeExpectedWindowAverage
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N,
    relativeWindowExpectation P q r F
      (fun j : Fin r => y (i + j.val))) / (N : ℝ)

private noncomputable def relativeCenteredWindowAverage
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (ω : ℕ → X) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N,
    centeredRelativeWindow P q y r F i ω) / (N : ℝ)

private theorem compactWindowAverage_decomposition
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (ω : ℕ → X) (N : ℕ) :
    compactWindowAverage r F ω N =
      relativeCenteredWindowAverage P q y r F ω N +
        relativeExpectedWindowAverage P q y r F N := by
  simp only [compactWindowAverage, relativeCenteredWindowAverage,
    relativeExpectedWindowAverage, centeredRelativeWindow]
  rw [Finset.sum_sub_distrib]
  ring

private theorem relativeLift_average_abs_sub_le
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

private theorem relativeLift_integral_abs_sub_le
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

/-- Every continuous finite-window observable converges almost surely under
the relative Bernoulli product when the prescribed finite code is weighted
normal. Kamae (1973), Section 1, pp. 123–124. -/
theorem relativeBernoulli_ae_compactNormal
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size)
    (hy : IsWeightedNormal (quantizationLetterLaw P q) y) :
    ∀ᵐ ω ∂(relativeBernoulliMeasure P q y),
      IsCompactNormal P ω := by
  classical
  let μ : Measure (ℕ → X) := relativeBernoulliMeasure P q y
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact relativeBernoulli_probability P q y
  let family :
      ∀ r : ℕ, ∃ D : Set ((Fin r → X) → ℝ),
        D.Countable ∧
        (∀ F ∈ D, Continuous F) ∧
        (∀ F : (Fin r → X) → ℝ, Continuous F →
          ∀ ε : ℝ, 0 < ε →
            ∃ G ∈ D, ∀ w : Fin r → X, |F w - G w| < ε) :=
    fun r => exists_countable_window_test_family (X := X) r
  let D : (r : ℕ) → Set ((Fin r → X) → ℝ) :=
    fun r => Classical.choose (family r)
  have hD_spec (r : ℕ) := Classical.choose_spec (family r)
  have hD_count (r : ℕ) : (D r).Countable :=
    (hD_spec r).1
  have hD_cont (r : ℕ) :
      ∀ F ∈ D r, Continuous F :=
    (hD_spec r).2.1
  have hD_dense (r : ℕ) :
      ∀ F : (Fin r → X) → ℝ, Continuous F →
        ∀ ε : ℝ, 0 < ε →
          ∃ G ∈ D r, ∀ w : Fin r → X, |F w - G w| < ε :=
    (hD_spec r).2.2
  have hgood_for_length (r : ℕ) :
      ∀ᵐ ω ∂μ,
        ∀ G : {G : (Fin r → X) → ℝ // G ∈ D r},
          Tendsto
            (fun N : ℕ => compactWindowAverage r G.1 ω N)
            atTop
            (𝓝 (∫ w : Fin r → X, G.1 w ∂
              (Measure.pi (fun _ : Fin r => P)))) := by
    let : Countable {G : (Fin r → X) → ℝ // G ∈ D r} :=
      (hD_count r).to_subtype
    apply ae_all_iff.2
    intro G
    have hGcont : Continuous G.1 := hD_cont r G.1 G.2
    have hmean :=
      relativeExpectedMeans_tendsto P q y hy r G.1 hGcont
    have hcenter :=
      relativeCenteredAverage_ae P q y r G.1 hGcont
    filter_upwards [hcenter] with ω hcenter
    have hsum := hcenter.add hmean
    have hsum' :
        Tendsto
          (fun N : ℕ =>
            relativeCenteredWindowAverage P q y r G.1 ω N +
              relativeExpectedWindowAverage P q y r G.1 N)
          atTop
          (𝓝 (0 + ∫ w : Fin r → X, G.1 w ∂
            (Measure.pi (fun _ : Fin r => P)))) := by
      simpa [relativeCenteredWindowAverage,
        relativeExpectedWindowAverage] using hsum
    have hfun :
        (fun N : ℕ => compactWindowAverage r G.1 ω N) =
          fun N : ℕ =>
            relativeCenteredWindowAverage P q y r G.1 ω N +
              relativeExpectedWindowAverage P q y r G.1 N :=
      funext fun N => compactWindowAverage_decomposition P q y r G.1 ω N
    rw [hfun]
    simpa only [zero_add] using hsum'
  have hgood :
      ∀ᵐ ω ∂μ,
        ∀ r : ℕ,
          ∀ G : {G : (Fin r → X) → ℝ // G ∈ D r},
            Tendsto
              (fun N : ℕ => compactWindowAverage r G.1 ω N)
              atTop
              (𝓝 (∫ w : Fin r → X, G.1 w ∂
                (Measure.pi (fun _ : Fin r => P)))) := by
    exact ae_all_iff.2 hgood_for_length
  filter_upwards [hgood] with ω hω
  change ∀ (r : ℕ) (F : (Fin r → X) → ℝ), Continuous F →
    Tendsto
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N, F (compactWindow ω i r)) / (N : ℝ))
      atTop
      (𝓝 (∫ w : Fin r → X, F w ∂
        (Measure.pi (fun _ : Fin r => P))))
  intro r F hF
  change Tendsto
    (fun N : ℕ => compactWindowAverage r F ω N)
    atTop
    (𝓝 (∫ w : Fin r → X, F w ∂
      (Measure.pi (fun _ : Fin r => P))))
  let μr : Measure (Fin r → X) :=
    Measure.pi (fun _ : Fin r => P)
  have : IsProbabilityMeasure μr := by
    dsimp [μr]
    infer_instance
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨G, hGmem, hGapprox⟩ :=
    hD_dense r F hF δ hδ
  have hGlim :
      Tendsto
        (fun N : ℕ => compactWindowAverage r G ω N)
        atTop
        (𝓝 (∫ w : Fin r → X, G w ∂μr)) := by
    simpa [μr] using hω r ⟨G, hGmem⟩
  have hGnear : ∀ᶠ N : ℕ in atTop,
      |compactWindowAverage r G ω N -
        (∫ w : Fin r → X, G w ∂μr)| < ε / 3 := by
    have h := (Metric.tendsto_nhds.mp hGlim) (ε / 3) (by positivity)
    simpa [Real.dist_eq] using h
  have hAverageApprox (N : ℕ) :
      |compactWindowAverage r F ω N -
        compactWindowAverage r G ω N| ≤ δ := by
    simpa [compactWindowAverage] using
      (relativeLift_average_abs_sub_le N
        (fun i => F (compactWindow ω i r))
        (fun i => G (compactWindow ω i r))
        δ
        (fun i => le_of_lt (hGapprox (compactWindow ω i r))))
  have hFint : Integrable F μr := by
    let f : BoundedContinuousFunction (Fin r → X) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
    exact BoundedContinuousFunction.integrable μr f
  have hGint : Integrable G μr := by
    let g : BoundedContinuousFunction (Fin r → X) ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨G, hD_cont r G hGmem⟩
    exact BoundedContinuousFunction.integrable μr g
  have hIntegralApprox :
      |(∫ w : Fin r → X, F w ∂μr) -
        (∫ w : Fin r → X, G w ∂μr)| ≤ δ :=
    relativeLift_integral_abs_sub_le μr F G hFint hGint δ
      (fun w => le_of_lt (hGapprox w))
  have hIntegralApprox' :
      |(∫ w : Fin r → X, G w ∂μr) -
        (∫ w : Fin r → X, F w ∂μr)| ≤ δ := by
    rw [abs_sub_comm]
    exact hIntegralApprox
  filter_upwards [hGnear] with N hN
  have htriangle :
      |compactWindowAverage r F ω N -
        (∫ w : Fin r → X, F w ∂μr)| ≤
        |compactWindowAverage r F ω N -
          compactWindowAverage r G ω N| +
          |compactWindowAverage r G ω N -
            (∫ w : Fin r → X, G w ∂μr)| +
          |(∫ w : Fin r → X, G w ∂μr) -
            (∫ w : Fin r → X, F w ∂μr)| := by
    have h₁ := abs_sub_le (compactWindowAverage r F ω N) (compactWindowAverage r G ω N)
      (∫ w : Fin r → X, F w ∂μr)
    have h₂ := abs_sub_le (compactWindowAverage r G ω N) (∫ w : Fin r → X, G w ∂μr)
      (∫ w : Fin r → X, F w ∂μr)
    linarith only [h₁, h₂]
  have hfinal :
      |compactWindowAverage r F ω N -
        (∫ w : Fin r → X, F w ∂μr)| < ε := by
    calc
      |compactWindowAverage r F ω N -
          (∫ w : Fin r → X, F w ∂μr)| ≤
        δ +
          |compactWindowAverage r G ω N -
            (∫ w : Fin r → X, G w ∂μr)| + δ := by
          exact htriangle.trans
            (add_le_add (add_le_add (hAverageApprox N) le_rfl) hIntegralApprox')
      _ < δ + ε / 3 + δ := by
        linarith
      _ = ε := by
        dsimp [δ]
        ring
  simpa [Real.dist_eq] using hfinal

/-- A weighted-normal finite quantization has a compact-normal lift whose
quantization is exactly the prescribed sequence. Kamae (1973), Section 2.3,
pp. 123–124. -/
theorem exists_compactNormal_lift_of_quantization
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size)
    (hy : IsWeightedNormal (quantizationLetterLaw P q) y) :
    ∃ ξ : ℕ → X,
      IsCompactNormal P ξ ∧ quantizeSequence q ξ = y := by
  classical
  let μ : Measure (ℕ → X) := relativeBernoulliMeasure P q y
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact relativeBernoulli_probability P q y
  have hnormal := relativeBernoulli_ae_compactNormal P q y hy
  have hexact := relativeBernoulli_exact_code_ae P q y
  have hboth :
      ∀ᵐ ω ∂μ,
        IsCompactNormal P ω ∧ quantizeSequence q ω = y := by
    simpa [μ] using hnormal.and hexact
  have hnonempty :
      ∃ ω : ℕ → X, IsCompactNormal P ω ∧ quantizeSequence q ω = y := by
    by_contra h
    have hfalse :
        ∀ ω : ℕ → X, ¬ (IsCompactNormal P ω ∧ quantizeSequence q ω = y) :=
      not_exists.mp h
    have hbad : ∀ᵐ ω ∂μ, False :=
      hboth.mono (fun ω hω => hfalse ω hω)
    have hzero : μ Set.univ = 0 := by
      simpa using (ae_iff.mp hbad)
    have hmass : μ Set.univ = 1 := measure_univ
    rw [hzero] at hmass
    norm_num at hmass
  obtain ⟨ξ, hξ⟩ := hnonempty
  exact ⟨ξ, hξ.1, hξ.2⟩

end Agafonov.Kamae1973
