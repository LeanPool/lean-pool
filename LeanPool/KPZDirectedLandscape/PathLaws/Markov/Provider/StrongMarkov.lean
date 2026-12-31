/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.CountableStop
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.DyadicStop
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Provider for `PathLaws.brownian_strong_markov`

The finite-stop passage used in the strong Markov foundation for `lem:BBest`.
-/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

open Classical in
private theorem measurable_brownianIncrementPath_stopping
    (σ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hσ : IsStoppingTime brownianNaturalFiltration
      (fun w => (σ w : WithTop ℝ≥0))) :
    Measurable (fun w => brownianIncrementPath (σ w) w) := by
  have htime : Measurable σ := by
    simpa only [WithTop.untopD_coe] using hσ.measurable'.untopD 0
  have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2) :=
    continuous_eval.measurable
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (heval.comp (measurable_id.prodMk (htime.add_const u))).sub
    (heval.comp (measurable_id.prodMk htime))

open Classical in
/-- `lem:BBest (strong Markov input)`. At every pointwise finite natural stopping time, the whole
future increment path has Brownian law and is independent of the past. -/
theorem brownian_strong_markov_provider :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ (τ : C(ℝ≥0, ℝ) → ℝ≥0)
        (hτ : IsStoppingTime brownianNaturalFiltration (fun w => (τ w : WithTop ℝ≥0))),
        HasLaw (fun w => brownianIncrementPath (τ w) w)
          (W : Measure C(ℝ≥0, ℝ)) (W : Measure C(ℝ≥0, ℝ)) ∧
        Indep hτ.measurableSpace
          (MeasurableSpace.comap (fun w => brownianIncrementPath (τ w) w)
            (borel C(ℝ≥0, ℝ))) (W : Measure C(ℝ≥0, ℝ)) := by
  intro W hW τ hτ
  -- Upper dyadic stops preserve every event of the original stopped past.
  obtain ⟨σ, hσ, hcount, hupper, hlim⟩ := PathLaws.exists_upper_dyadic_stops τ hτ
  have hDs (n : ℕ) : Measurable (fun w => brownianIncrementPath (σ n w) w) :=
    measurable_brownianIncrementPath_stopping (σ n) (hσ n)
  have hcoord (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
      Tendsto (fun n => brownianIncrementPath (σ n w) w u) atTop
        (𝓝 (brownianIncrementPath (τ w) w u)) :=
    (w.continuous.continuousAt.tendsto.comp ((hlim w).add_const u)).sub
      (w.continuous.continuousAt.tendsto.comp (hlim w))
  -- Coordinate limits give measurability of the limiting increment path.
  have hD : Measurable (fun w => brownianIncrementPath (τ w) w) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact measurable_of_tendsto_metrizable
      (fun n => (ContinuousMap.measurable_eval u).comp (hDs n))
      (tendsto_pi_nhds.mpr fun w => hcoord w u)
  have hrestrict (E : Set C(ℝ≥0, ℝ)) (hE : MeasurableSet[hτ.measurableSpace] E) :
      (W.toMeasure.restrict E).map (fun w => brownianIncrementPath (τ w) w) =
        (W.toMeasure E) • W.toMeasure := by
    have happrox (n : ℕ) :
        (W.toMeasure.restrict E).map (fun w => brownianIncrementPath (σ n w) w) =
          (W.toMeasure E) • W.toMeasure := by
      apply PathLaws.map_brownianIncrementPath_restrict_of_countable_range W hW (σ n)
        (hσ n) (hcount n) E
      exact (hτ.measurableSpace_mono (hσ n) fun w =>
        WithTop.coe_le_coe.mpr (hupper n w)) E hE
    let : IsFiniteMeasure ((W.toMeasure E) • W.toMeasure) :=
      W.toMeasure.smul_finite (measure_ne_top _ _)
    -- Bounded continuous finite-vector tests pass through the restricted measure by DCT.
    apply eq_of_finset_eval_map_eq_on_dense _ _ (univ : Set ℝ≥0) dense_univ
    intro F
    let e : C(ℝ≥0, ℝ) → (F → ℝ) := fun w u => w u.val.val
    have he : Measurable e := .of_eval fun u => ContinuousMap.measurable_eval u.val.val
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have htest : Tendsto
        (fun n => ∫ w, f (e (brownianIncrementPath (σ n w) w)) ∂W.toMeasure.restrict E)
        atTop (𝓝 (∫ w, f (e (brownianIncrementPath (τ w) w)) ∂W.toMeasure.restrict E)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro n
        exact (f.continuous.measurable.comp (he.comp (hDs n))).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        exact ae_of_all _ fun w => f.norm_coe_le_norm _
      · exact ae_of_all _ fun w => f.continuous.continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun u => hcoord w u.val.val)
    have htest_eq (n : ℕ) :
        (∫ w, f (e (brownianIncrementPath (σ n w) w)) ∂W.toMeasure.restrict E) =
          ∫ x, f x ∂(((W.toMeasure E) • W.toMeasure).map e) := by
      rw [← happrox n, Measure.map_map he (hDs n)]
      exact (integral_map_of_stronglyMeasurable (he.comp (hDs n))
        f.continuous.stronglyMeasurable).symm
    have htest_limit := tendsto_nhds_unique htest
      (tendsto_const_nhds.congr fun n => (htest_eq n).symm)
    rw [Measure.map_map he hD,
      integral_map_of_stronglyMeasurable (he.comp hD) f.continuous.stronglyMeasurable]
    exact htest_limit
  -- The unrestricted identity gives the future law.
  have hlaw : W.toMeasure.map (fun w => brownianIncrementPath (τ w) w) = W.toMeasure := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using
      hrestrict univ MeasurableSet.univ
  refine ⟨⟨hD.aemeasurable, hlaw⟩, ?_⟩
  -- Evaluating the restricted identity on path Borel events gives independence.
  apply (Indep_iff _ _ _).mpr
  intro E A hE hA
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hset := congrArg (fun μ : Measure C(ℝ≥0, ℝ) => μ S) (hrestrict E hE)
  rw [Measure.map_apply hD hS, Measure.restrict_apply (hD hS),
    smul_apply, smul_eq_mul, inter_comm] at hset
  rw [hset]
  congr 1
  exact ((Measure.map_apply hD hS).symm.trans (congrArg (fun μ => μ S) hlaw)).symm

end PathLaws
