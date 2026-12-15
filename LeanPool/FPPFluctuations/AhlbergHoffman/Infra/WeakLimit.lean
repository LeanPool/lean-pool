/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Metrizable.Basic

/-!
# Weak limits of averaged laws

Toolkit for the stationary construction in `R418` (Proposition `exist`): averaged laws on a
countable product of Polish spaces have a weakly convergent subsequence, closed constraints and
the marginal on a coordinate persist, the limit is invariant under a continuous map moved only
slightly in total variation, and expectations of uniformly integrable continuous functions pass to
the limit.

* `isTightMeasureSet_pi`: coordinatewise tightness gives tightness on a countable product;
* `measure_compl_bind_le`: a mixture of measures that each give a set small complement;
* `exists_subseq_tendsto_of_isTightMeasureSet`, `exists_subseq_tendsto_pi`: Prokhorov, sequential;
* `measure_eq_one_of_tendsto`, `ae_forall_mem_of_tendsto`: closed constraints persist;
* `map_eq_self_of_tendsto`: invariance of the limit;
* `tendsto_integral_of_tendsto_of_uniformIntegrable`: convergence of expectations;
* `map_eq_of_tendsto`: the marginal of the limit.
-/

@[expose] public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AhlbergHoffman.WeakLimit

section Tightness

variable {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
  [∀ i, MeasurableSpace (E i)]

/-- Tightness on a countable product follows from tightness of each coordinate. -/
theorem isTightMeasureSet_pi {S : Set (Measure (∀ i, E i))}
    (h : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (E i), IsCompact K ∧
      ∀ μ ∈ S, μ ((fun x : ∀ i, E i => x i) ⁻¹' Kᶜ) ≤ ε) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ι
  choose K hK hKS using fun i => h i (δ i) (by exact_mod_cast hδ0 i)
  refine ⟨Set.pi univ K, isCompact_univ_pi hK, fun μ hμ => ?_⟩
  have : (Set.pi univ K)ᶜ = ⋃ i, (fun x : ∀ i, E i => x i) ⁻¹' (K i)ᶜ := by
    ext x; simp [Set.mem_pi]
  rw [this]
  calc μ _ ≤ ∑' i, μ ((fun x : ∀ i, E i => x i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' i, (δ i : ℝ≥0∞) := tsum_le_tsum fun i => hKS i μ hμ
    _ ≤ ε := hδ.le

end Tightness

/-- A mixture of probability laws gives a set the averaged mass: if each `κ t` gives `Kᶜ` mass at
most `ε`, so does `ν.bind κ`. -/
theorem measure_compl_bind_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (κ : Ω → Measure X) (hκ : Measurable κ)
    {K : Set X} (hK : MeasurableSet K) {ε : ℝ≥0∞} (h : ∀ t, κ t Kᶜ ≤ ε) :
    (ν.bind κ) Kᶜ ≤ ε := by
  rw [Measure.bind_apply hK.compl hκ.aemeasurable]
  calc ∫⁻ t, κ t Kᶜ ∂ν ≤ ∫⁻ _, ε ∂ν := lintegral_mono h
    _ = ε := by simp

section Subsequence

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [PseudoMetrizableSpace X] [SeparableSpace X] [T2Space X]

/-- Sequential Prokhorov: a tight sequence of probability measures has a weakly convergent
subsequence. -/
theorem exists_subseq_tendsto_of_isTightMeasureSet (μ : ℕ → ProbabilityMeasure X)
    (h : IsTightMeasureSet (range fun n => (μ n : Measure X))) :
    ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => μ (φ n)) atTop (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by
      convert h using 2
      ext m; simp)
  have : FirstCountableTopology (ProbabilityMeasure X) := inferInstance
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := μ) (fun n => subset_closure ⟨n, rfl⟩)
  exact ⟨ν, φ, hφ, hlim⟩

end Subsequence

/-- Sequential Prokhorov on a countable product of Polish spaces: if every coordinate of the
sequence is tight, a subsequence converges weakly. -/
theorem exists_subseq_tendsto_pi {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, BorelSpace (E i)] (μ : ℕ → ProbabilityMeasure (∀ i, E i))
    (h : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (E i), IsCompact K ∧
      ∀ n, (μ n : Measure (∀ i, E i)) ((fun x : ∀ i, E i => x i) ⁻¹' Kᶜ) ≤ ε) :
    ∃ (ν : ProbabilityMeasure (∀ i, E i)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => μ (φ n)) atTop (𝓝 ν) := by
  refine exists_subseq_tendsto_of_isTightMeasureSet μ (isTightMeasureSet_pi fun i ε hε => ?_)
  obtain ⟨K, hK, hKμ⟩ := h i ε hε
  exact ⟨K, hK, by rintro _ ⟨n, rfl⟩; exact hKμ n⟩

section Limits

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [PseudoMetrizableSpace X] [SeparableSpace X]

omit [SeparableSpace X] in
/-- A closed set that eventually has full mass keeps full mass in the weak limit. -/
theorem measure_eq_one_of_tendsto {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : Set X} (hF : IsClosed F)
    (h : ∀ᶠ n in atTop, (μ n : Measure X) F = 1) : (ν : Measure X) F = 1 := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF
  have h2 : limsup (fun n => (μ n : Measure X) F) atTop = 1 := by
    rw [limsup_congr (v := fun _ => (1 : ℝ≥0∞)) (by filter_upwards [h] with n hn using hn)]
    simp
  rw [h2] at h1
  exact le_antisymm prob_le_one h1

omit [SeparableSpace X] in
/-- Countably many closed constraints, each eventually of full mass, hold almost surely in the
weak limit. -/
theorem ae_forall_mem_of_tendsto {J : Type*} [Countable J] {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 ν)) {F : J → Set X}
    (hF : ∀ j, IsClosed (F j)) (h : ∀ j, ∀ᶠ n in atTop, (μ n : Measure X) (F j) = 1) :
    ∀ᵐ x ∂(ν : Measure X), ∀ j, x ∈ F j := by
  rw [ae_all_iff]
  intro j
  have h0 : (ν : Measure X) (F j)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (hF j).measurableSet).2 (measure_eq_one_of_tendsto hμ (hF j) (h j))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  simpa using hx

omit [SeparableSpace X] in
/-- **Invariance of the limit.** If the push-forward by a continuous `T` of the `n`-th law
exceeds the law on every measurable set by at most `ε n → 0` (in particular if
total variation distance between `T_* μ n` and `μ n` is at most `ε n`), the weak limit is
`T`-invariant. -/
theorem map_eq_self_of_tendsto {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {T : X → X} (hT : Continuous T) {ε : ℕ → ℝ≥0∞}
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, ∀ A, MeasurableSet A → (μ n : Measure X) (T ⁻¹' A) ≤ (μ n : Measure X) A + ε n) :
    ν.map T = ν := by
  have h1 : Tendsto (fun n => (μ n).map T) atTop (𝓝 (ν.map T)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hT
  have h2 : Tendsto (fun n => (μ n).map T) atTop (𝓝 ν) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
    have hle : ∀ n, ((μ n).map T : Measure X) F ≤ (μ n : Measure X) F + ε n := by
      intro n
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hT.measurable hF.measurableSet]
      exact h n F hF.measurableSet
    calc limsup (fun n => ((μ n).map T : Measure X) F) atTop
        ≤ limsup (fun n => (μ n : Measure X) F + ε n) atTop :=
          limsup_le_limsup (Eventually.of_forall hle)
      _ = limsup (fun n => (μ n : Measure X) F) atTop :=
          ENNReal.limsup_add_of_right_tendsto_zero hε _
      _ ≤ (ν : Measure X) F := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF
  exact tendsto_nhds_unique h1 h2

omit [PseudoMetrizableSpace X] [SeparableSpace X] in
/-- **Marginals.** If a continuous map pushes every `μ n` to the same law `κ`, it pushes the weak
limit to `κ`. -/
theorem map_eq_of_tendsto {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f : X → Y} (hf : Continuous f) {κ : ProbabilityMeasure Y}
    (h : ∀ n, (μ n).map f = κ) : ν.map f = κ := by
  have := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hf
  simp only [h] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- The `M`-truncation of a real number. -/
private def trunc (M t : ℝ) : ℝ := max (-M) (min M t)

private lemma abs_trunc_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |trunc M t| ≤ M := by
  unfold trunc
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma continuous_trunc (M : ℝ) : Continuous (trunc M) := by
  unfold trunc; fun_prop

private lemma abs_sub_trunc_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |t - trunc M t| ≤ max (|t| - M) 0 := by
  unfold trunc
  rcases le_total t (-M) with h | h
  · have h1 : min M t = t := min_eq_right (by linarith)
    rw [h1, max_eq_left h, abs_of_nonpos (by linarith : t - -M ≤ 0)]
    rw [abs_of_nonpos (by linarith : t ≤ 0)]
    exact le_max_of_le_left (by linarith)
  · rcases le_total t M with h' | h'
    · rw [min_eq_right h', max_eq_right h]; simp
    · rw [min_eq_left h', max_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith : 0 ≤ t - M), abs_of_nonneg (by linarith : 0 ≤ t)]
      exact le_max_of_le_left le_rfl

private lemma ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- An observable with a finite tail integral is integrable under a finite measure. -/
private lemma integrable_of_tail {Y : Type*} [MeasurableSpace Y] {P : Measure Y}
    [IsProbabilityMeasure P] {g : Y → ℝ} (hg : Measurable g) {M : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (|g x| - M) ∂P ≠ ∞) : Integrable g P := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖g x‖ₑ ∂P ≤ ∫⁻ x, (ENNReal.ofReal M + ENNReal.ofReal (|g x| - M)) ∂P := by
        refine lintegral_mono fun x => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        refine le_trans (ENNReal.ofReal_le_ofReal (by linarith : |g x| ≤ M + (|g x| - M))) ?_
        exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal M + ∫⁻ x, ENNReal.ofReal (|g x| - M) ∂P := by
        rw [lintegral_add_left measurable_const]; simp
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, h.lt_top⟩

omit [SeparableSpace X] in
/-- **Convergence of expectations.** If `μ n → ν` weakly and a continuous `g` is uniformly
integrable along the `μ n` (the tails `∫ (|g| - M)⁺ d(μ n)` are uniformly small), then `g` is
`ν`-integrable and `∫ g d(μ n) → ∫ g dν`. -/
theorem tendsto_integral_of_tendsto_of_uniformIntegrable {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 ν)) {g : X → ℝ} (hg : Continuous g)
    (hui : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∫⁻ x, ENNReal.ofReal (|g x| - M) ∂(μ n : Measure X) ≤ ENNReal.ofReal ε) :
    Integrable g (ν : Measure X) ∧
      Tendsto (fun n => ∫ x, g x ∂(μ n : Measure X)) atTop (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  -- tail bound for the limit
  have htail : ∀ M : ℝ, ∀ δ : ℝ≥0∞, (∀ n, ∫⁻ x, ENNReal.ofReal (|g x| - M) ∂(μ n : Measure X)
      ≤ δ) → ∫⁻ x, ENNReal.ofReal (|g x| - M) ∂(ν : Measure X) ≤ δ := by
    intro M δ hδ
    have hf : Continuous fun x => max (|g x| - M) 0 := by fun_prop
    have := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μ := (ν : Measure X)) (μs := fun n => (μ n : Measure X)) hf (fun x => le_max_right _ _)
      (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
    simp only [ofReal_max_zero] at this
    refine this.trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hδ n)
  obtain ⟨M₁, hM₁, hM₁'⟩ := hui 1 one_pos
  have hint : Integrable g (ν : Measure X) :=
    integrable_of_tail hg.measurable (M := M₁)
      ((htail M₁ _ hM₁').trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hM'⟩ := hui (ε / 3) (by positivity)
  have hν' := htail M _ hM'
  -- the truncation as a bounded continuous function
  let gM : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => trunc M (g x), (continuous_trunc M).comp hg⟩ (2 * M) (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := abs_trunc_le hM (g x)
      have h2 := abs_trunc_le hM (g y)
      calc |trunc M (g x) - trunc M (g y)| ≤ |trunc M (g x)| + |trunc M (g y)| := abs_sub _ _
        _ ≤ 2 * M := by linarith)
  have hgM : ∀ x, gM x = trunc M (g x) := fun x => rfl
  -- error of truncation under any measure with the tail bound
  have herr : ∀ (P : ProbabilityMeasure X), ∫⁻ x, ENNReal.ofReal (|g x| - M) ∂(P : Measure X)
      ≤ ENNReal.ofReal (ε / 3) → Integrable g (P : Measure X) →
      |∫ x, g x ∂(P : Measure X) - ∫ x, gM x ∂(P : Measure X)| ≤ ε / 3 := by
    intro P hP hPi
    have hgi : Integrable gM (P : Measure X) := gM.integrable _
    rw [← integral_sub hPi hgi]
    have hnn : (0 : ℝ) ≤ ε / 3 := by positivity
    calc |∫ x, (g x - gM x) ∂(P : Measure X)| ≤ ∫ x, |g x - gM x| ∂(P : Measure X) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, max (|g x| - M) 0 ∂(P : Measure X) := by
          refine integral_mono (hPi.sub hgi).abs ?_ fun x => ?_
          · refine hPi.abs.mono' (by fun_prop : Continuous fun x => max (|g x| - M)
          0).measurable.aestronglyMeasurable
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith) (abs_nonneg _)
          · rw [hgM]; exact abs_sub_trunc_le hM (g x)
      _ ≤ ε / 3 := by
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun x => (le_max_right _ _ : (0 : ℝ) ≤ max (|g x| - M) 0))
            (by fun_prop : Continuous fun x => max (|g x| - M) 0).measurable.aestronglyMeasurable]
          have : ∫⁻ x, ENNReal.ofReal (max (|g x| - M) 0) ∂(P : Measure X)
              ≤ ENNReal.ofReal (ε / 3) := by simpa [ofReal_max_zero] using hP
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
          rwa [ENNReal.toReal_ofReal hnn] at this
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) gM
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hμi : Integrable g (μ n : Measure X) :=
    integrable_of_tail hg.measurable (M := M)
      ((hM' n).trans_lt ENNReal.ofReal_lt_top).ne
  have e1 := herr (μ n) (hM' n) hμi
  have e2 := herr ν hν' hint
  have e3 := hN n hn
  rw [Real.dist_eq] at e3 ⊢
  have : ∫ x, g x ∂(μ n : Measure X) - ∫ x, g x ∂(ν : Measure X) =
      (∫ x, g x ∂(μ n : Measure X) - ∫ x, gM x ∂(μ n : Measure X)) +
      (∫ x, gM x ∂(μ n : Measure X) - ∫ x, gM x ∂(ν : Measure X)) -
      (∫ x, g x ∂(ν : Measure X) - ∫ x, gM x ∂(ν : Measure X)) := by ring
  rw [this]
  have := abs_sub (a := (∫ x, g x ∂(μ n : Measure X) - ∫ x, gM x ∂(μ n : Measure X)) +
      (∫ x, gM x ∂(μ n : Measure X) - ∫ x, gM x ∂(ν : Measure X)))
    (b := ∫ x, g x ∂(ν : Measure X) - ∫ x, gM x ∂(ν : Measure X))
  have := abs_add_le (∫ x, g x ∂(μ n : Measure X) - ∫ x, gM x ∂(μ n : Measure X))
    (∫ x, gM x ∂(μ n : Measure X) - ∫ x, gM x ∂(ν : Measure X))
  linarith

end Limits

end AhlbergHoffman.WeakLimit
