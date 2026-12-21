/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Readout
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.UnitFieldLimit
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Environment
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabLimit

/-! # Fixed-slab marginals of a subsequential limit (DOV §11, first clause)

In the proof of DOV Theorem 11.1: "by the definition of `J_n` and the Airy sheet convergence
in Theorem 8.3, the marginals `J(·, t, ·, s)` are all rescaled Airy sheets." The package proves
the rescaling step (`brownian_fixed_slab_marginal_limit`) given a unit-slab field converging
to the Airy sheet; we supply that field (`blppUnitField_tendstoInDistribution`). -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

local notation "XD" => {z : Fin 4 → ℝ // z 2 < z 3}

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The DOV readouts at finitely many points of one fixed slab converge, on the completed
Brownian source, to the evaluations of a scaled Airy sheet. -/
theorem blpp_fixed_slab_readout_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ)
    (t s : ℝ) (hts : t < s) {m : ℕ} (p : Fin m → ℝ × ℝ) :
    TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => fun i =>
        blppLandscapeReadout W n (continuumMetricPoint (p i).1 (p i).2 t s hts) ω)
      atTop (fun f i => (s - t) ^ ((1 : ℝ) / 3) *
        f ((p i).1 * (s - t) ^ (-(2 : ℝ) / 3), (p i).2 * (s - t) ^ (-(2 : ℝ) / 3)))
      (fun _ => μ.completion) σ.toMeasure := by
  have hBc : ∀ j, @IsTwoSidedBrownianReal (NullMeasurableSpace Ω μ) _ (W j) μ.completion :=
    fun j => (hW j).completion
  have hindc := (iIndepFun_completion_iff μ W).2 hind
  have hU := blppUnitField_tendstoInDistribution μ.completion W hBc hindc σ hσ
  exact brownian_fixed_slab_marginal_limit μ.completion σ.toMeasure W hBc hindc
    (blppUnitField W) (fun f => f) hU (fun k hk a b ho ω => blppUnitField_eq_readout W k hk a b ho
      ω)
    (fun i => (p i).1) (fun i => (p i).2) t s hts _
    (fun n => aemeasurable_blppLandscapeReadout_vector μ.completion W hBc _ n)
    (fun n hn _ ho ω i => blppLandscapeReadout_of_guard W n _ ⟨hn, ho i⟩ ω)

/-- **First clause of DOV Definition 10.1 for subsequential limits.** If the padded
Brownian readouts along a strictly increasing subsequence converge in finite-dimensional
distributions to `Q`, then every fixed slab of `Q` is the correspondingly scaled Airy sheet. -/
theorem blpp_limit_slab_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ)
    (Q : ProbabilityMeasure C(XD, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) Q.toMeasure)
    (t s : ℝ) (hts : t < s) :
    Q.toMeasure.map (continuumLandscapeSlab t s hts) =
      σ.toMeasure.map (continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts)) := by
  have hslab : Measurable (continuumLandscapeSlab t s hts) := by
    unfold continuumLandscapeSlab
    exact (ContinuousMap.continuous_precomp _).measurable
  have hscale : Measurable (continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts)) := by
    unfold continuumLandscapeScaleSheet
    apply Continuous.measurable
    exact (continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)
  refine (identDistrib_continuous_of_fin_eval (U := continuumLandscapeSlab t s hts)
    (V := continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts))
    hslab.aemeasurable hscale.aemeasurable ?_).map_eq
  intro m p
  let z : Fin m → XD := fun i => continuumMetricPoint (p i).1 (p i).2 t s hts
  have hev : Measurable (fun g : C(XD, ℝ) => fun i => g (z i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (z i)
  have hev' : Measurable (fun f : C(ℝ × ℝ, ℝ) => fun i =>
      (s - t) ^ ((1 : ℝ) / 3) *
        f ((p i).1 * (s - t) ^ (-(2 : ℝ) / 3), (p i).2 * (s - t) ^ (-(2 : ℝ) / 3))) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).const_mul _
  refine ⟨(Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (p i)).comp hslab).aemeasurable, (Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (p i)).comp hscale).aemeasurable, ?_⟩
  -- Two limits of eventually equal laws coincide.
  have hA := (hlim m z).tendsto
  have hB0 := blpp_fixed_slab_readout_tendsto μ W hW hind σ hσ t s hts p
  have hB := hB0.tendsto.comp hφ.tendsto_atTop
  have heq : ∀ᶠ n in atTop,
      (⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
          brownianFiniteContinuumEvaluation W z (φ n) ω), inferInstance⟩ :
        ProbabilityMeasure (Fin m → ℝ)) =
      ⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ => fun i =>
          blppLandscapeReadout W (φ n) (z i) ω), inferInstance⟩ := by
    filter_upwards [hφ.tendsto_atTop.eventually
      (brownianFiniteContinuumEvaluation_eventually_eq W z)] with n hn
    apply Subtype.ext
    change μ.completion.map _ = μ.completion.map _
    congr 1
    funext ω
    exact hn ω
  have hlimeq := tendsto_nhds_unique (X := ProbabilityMeasure (Fin m → ℝ)) (hA.congr' heq) hB
  have hm := congrArg Subtype.val hlimeq
  change Q.toMeasure.map (fun g : C(XD, ℝ) => fun j => g (z j)) =
    σ.toMeasure.map (fun f i => (s - t) ^ ((1 : ℝ) / 3) *
      f ((p i).1 * (s - t) ^ (-(2 : ℝ) / 3), (p i).2 * (s - t) ^ (-(2 : ℝ) / 3))) at hm
  exact hm

end KPZIdentification.BLPPLandscape

end
