/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.PrelimitLaw
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.FddExt
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Passage to the limit in law (memo SH14, abstract form)

On one probability space let `R` have the law of DZ's tuple, let `W n` be `n + 1` independent
standard rows independent of `R`, and let the preliminary Airy sheets of `W n` converge to `S`
uniformly on compacts in probability. Then `(R_i ◇ S - (R_i ◇ S)(0))_i` has the law of `R`: the
finite-dimensional laws of the prelimit are those of `R` (`prelimHorizon_law`) and converge to those
of the limit (`prelimHorizon_tendsto`). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL

universe u

private theorem tendsto_zero_of_ofReal {u : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε) : Tendsto u atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  filter_upwards [h r (by exact_mod_cast hr0)] with n hn
  rw [ENNReal.ofReal_coe_nnreal] at hn
  exact hn.trans hr.le

/-- If all laws in a sequence converging in probability agree, the limit has the same law. -/
private theorem map_eq_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {Y : ℕ → Ω → E} {Z : Ω → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hY : ∀ n, AEMeasurable (Y n) μ) (hlaw : ∀ n, μ.map (Y n) = ν)
    (h : TendstoInMeasure μ Y atTop Z) : μ.map Z = ν := by
  have h1 := h.tendstoInDistribution hY
  have h2 : TendstoInDistribution Y atTop (id : E → E) (fun _ => μ) ν := by
    refine tendstoInDistribution_of_identDistrib 0 (fun j => ⟨hY 0, hY j, ?_⟩)
      ⟨hY 0, aemeasurable_id, ?_⟩
    · rw [hlaw, hlaw]
    · rw [hlaw, Measure.map_id]
  have h3 := tendstoInDistribution_unique Y h1 h2
  rwa [Measure.map_id] at h3

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
  {a : Fin k → ℝ} {R : Ω → Fin k → C(ℝ, ℝ)} {S : Ω → C(ℝ × ℝ, ℝ)}
  {W : (n : ℕ) → Fin (n + 1) → Ω → C(ℝ, ℝ)}

omit [IsProbabilityMeasure μ] in
private theorem coord_law (ha : StrictMono a) (hR : AEMeasurable R μ)
    (hlaw : μ.map R = horizonLaw 2 a) (i : Fin k) :
    AEMeasurable (fun ω => R ω i) μ ∧ μ.map (fun ω => R ω i) = bmLaw 2 (a i) := by
  refine ⟨(measurable_pi_apply i).comp_aemeasurable hR, ?_⟩
  have h := AEMeasurable.map_map_of_aemeasurable
    (measurable_pi_apply (X := fun _ : Fin k => C(ℝ, ℝ)) i).aemeasurable hR
  rw [hlaw, (measurePreserving_horizonLaw_eval ha i).map_eq] at h
  exact h.symm

/-- All pairs `(R_i, S)` are good almost surely. -/
theorem ae_tuple_goodPair (ha : StrictMono a) (hR : AEMeasurable R μ)
    (hlaw : μ.map R = horizonLaw 2 a) (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) μ)
    (hind : ∀ n, iIndepFun (W n) μ)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε) :
    ∀ᵐ ω ∂μ, ∀ i, (R ω i, S ω) ∈ GoodPair :=
  ae_all_iff.2 fun i => ae_mem_goodPair (coord_law ha hR hlaw i).1 (coord_law ha hR hlaw i).2
    hW hind hsmall

/-- Finite-dimensional laws of the limit. -/
private theorem limit_fdd (ha : StrictMono a) (hR : AEMeasurable R μ)
    (hlaw : μ.map R = horizonLaw 2 a) (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) μ)
    (hind : ∀ n, iIndepFun (W n) μ) (hRW : ∀ n, IndepFun (fun ω i => W n i ω) R μ)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε)
    {m : ℕ} (y : Fin m → ℝ) :
    μ.map (fun ω (i : Fin k) (j : Fin m) =>
      supConv (R ω i) (S ω) (y j) - supConv (R ω i) (S ω) 0) =
      (horizonLaw 2 a).map (tupleEval y) := by
  have hH := isProbabilityMeasure_horizonLaw a
  -- For large `n` the drift of the rescaled rows is below all slopes.
  obtain ⟨n₀, hn₀⟩ := eventually_scale_ge (1 + ∑ i, |a i|)
  have hs (n : ℕ) (i : Fin k) :
      -2 * rescaledMelonScale ⟨n + n₀ + 1, Nat.succ_pos _⟩ ^ 2 < a i := by
    have h1 := hn₀ (n + n₀) (Nat.le_add_left _ _)
    have h2 : |a i| ≤ ∑ i, |a i| :=
      Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := neg_abs_le (a i)
    have h4 := abs_nonneg (a i)
    nlinarith
  choose G hG hGlaw hGe using fun n => prelimHorizon_law ha hR hlaw (hW (n + n₀))
    (hind (n + n₀)) (hRW (n + n₀)) (hs n)
  refine map_eq_of_tendstoInMeasure (Y := fun n ω => tupleEval y (G n ω))
    (fun n => (measurable_tupleEval y).comp_aemeasurable (hG n)) (fun n => ?_) ?_
  · have h := AEMeasurable.map_map_of_aemeasurable (measurable_tupleEval (k := k) y).aemeasurable
      (hG n)
    rw [hGlaw] at h
    exact h.symm
  -- Convergence in probability of each coordinate.
  have hp (i : Fin k) (z : ℝ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n => μ {ω | δ <
      |prelimHorizon (n + n₀) (R ω i) (fun j => W (n + n₀) j ω) z - supConv (R ω i) (S ω) z|})
      atTop (𝓝 0) := by
    have h := tendsto_zero_of_ofReal fun ε hε => prelimHorizon_tendsto
      (coord_law ha hR hlaw i).1 (coord_law ha hR hlaw i).2 hW hind hsmall z hδ hε
    exact h.comp (tendsto_add_atTop_nat n₀)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hsum : Tendsto (fun n => ∑ i : Fin k, ∑ j : Fin m,
      (μ {ω | ε / 3 < |prelimHorizon (n + n₀) (R ω i) (fun j => W (n + n₀) j ω) (y j) -
        supConv (R ω i) (S ω) (y j)|} +
      μ {ω | ε / 3 < |prelimHorizon (n + n₀) (R ω i) (fun j => W (n + n₀) j ω) 0 -
        supConv (R ω i) (S ω) 0|})) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ =>
        (hp i (y j) hε3).add (hp i 0 hε3)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | ε ≤ ‖tupleEval y (G n ω) - fun (i : Fin k) (j : Fin m) =>
        supConv (R ω i) (S ω) (y j) - supConv (R ω i) (S ω) 0‖} →
      ω ∈ ⋃ i : Fin k, ⋃ j : Fin m,
        ({ω | ε / 3 < |prelimHorizon (n + n₀) (R ω i) (fun j => W (n + n₀) j ω) (y j) -
          supConv (R ω i) (S ω) (y j)|} ∪
        {ω | ε / 3 < |prelimHorizon (n + n₀) (R ω i) (fun j => W (n + n₀) j ω) 0 -
          supConv (R ω i) (S ω) 0|}) := by
    filter_upwards [hGe n] with ω hω hge
    by_contra hc
    simp only [mem_iUnion, mem_union, not_exists, not_or, mem_ofPred_eq, not_lt] at hc
    refine absurd hge (not_le.2 ?_)
    rw [pi_norm_lt_iff hε]
    intro i
    rw [pi_norm_lt_iff hε]
    intro j
    obtain ⟨c1, c2⟩ := hc i j
    change |G n ω i (y j) - _| < ε
    rw [← hω i (y j)]
    have d1 := abs_le.1 c1
    have d2 := abs_le.1 c2
    rw [abs_lt]
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2]
  calc _ ≤ _ := measure_mono_ae hsub
    _ ≤ _ := (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => measure_union_le _ _))

/-- **Node SH14, abstract form**: the recentered composition has the law of DZ's tuple. -/
theorem supConvCentered_tuple_law (ha : StrictMono a) (hR : AEMeasurable R μ)
    (hS : AEMeasurable S μ)
    (hlaw : μ.map R = horizonLaw 2 a) (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) μ)
    (hind : ∀ n, iIndepFun (W n) μ) (hRW : ∀ n, IndepFun (fun ω i => W n i ω) R μ)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε) :
    AEMeasurable (fun ω i => supConvCentered (R ω i) (S ω)) μ ∧
      μ.map (fun ω i => supConvCentered (R ω i) (S ω)) = horizonLaw 2 a := by
  have hgood := ae_tuple_goodPair ha hR hlaw hW hind hsmall
  have hm : AEMeasurable (fun ω i => supConvCentered (R ω i) (S ω)) μ :=
    aemeasurable_pi_iff.2 fun i => aemeasurable_supConvCentered
      (X := fun ω => (R ω i, S ω)) ((coord_law ha hR hlaw i).1.prodMk hS)
      (hgood.mono fun ω h => h i)
  have hH := isProbabilityMeasure_horizonLaw a
  refine ⟨hm, tuple_measure_ext fun m y => ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_tupleEval y).aemeasurable hm,
    ← limit_fdd ha hR hlaw hW hind hRW hsmall y]
  refine Measure.map_congr ?_
  filter_upwards [hgood] with ω hω
  funext i j
  exact supConvCentered_apply_of_mem_goodPair (hω i) (y j)

end KPZIdentification.StationaryHorizon
