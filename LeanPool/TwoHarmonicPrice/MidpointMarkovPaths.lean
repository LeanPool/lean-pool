/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.MidpointLiftedPathLaws
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The midpoint product of a full path with the path-Markov property

The premise is a conditional law of the complete future given the complete
past, including the midpoint. Disintegration gives the forward product.
Actual reversal interchanges the outgoing legs, giving the reverse product.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace C201.AppendixB

private theorem compProd_comap_fst_eq_prod {Y A B : Type*} [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] (L : Kernel Y A) (K : Kernel Y B)
    [IsSFiniteKernel L] [IsSFiniteKernel K] :
    L.compProd (K.comap Prod.fst measurable_fst) = L.prod K := by
  apply Kernel.ext
  intro y
  ext s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]
  simp only [Kernel.comap_apply]

/-- If the full future given center and past depends only on the center,
the joint law is the composition product of their actual conditional kernels. -/
theorem midpointConditionalLaw_factorizes {Ω Y A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] (P : Measure Ω)
    [IsFiniteMeasure P] (center : Ω → Y) (past : Ω → A) (future : Ω → B)
    (hcenter : Measurable center) (hpast : Measurable past) (hfuture : Measurable future)
    (hMarkov :
      (fun ya =>
          condDistrib future (fun ω => (center ω, past ω)) P
            ya) =ᵐ[P.map (fun ω => (center ω, past ω))]
        fun ya => condDistrib future center P ya.1) :
    P.map (fun ω => (center ω, past ω, future ω)) =
      (P.map center).compProd
        ((condDistrib past center P).prod (condDistrib future center P)) := by
  have hpair : Measurable (fun ω => (center ω, past ω)) := hcenter.prodMk hpast
  have hcond :=
    (condDistrib_ae_eq_iff_measure_eq_compProd hpair.aemeasurable hfuture.aemeasurable
          ((condDistrib future center P).comap (Prod.fst : Y × A → Y)
            (by exact measurable_fst))).mp
      hMarkov
  calc
    P.map (fun ω => (center ω, past ω, future ω)) =
        (P.map (fun ω => ((center ω, past ω), future ω))).map MeasurableEquiv.prodAssoc := by
      exact (Measure.map_map MeasurableEquiv.prodAssoc.measurable (hpair.prodMk hfuture)).symm
    _ =
        (P.map center).compProd
          ((condDistrib past center P).prod (condDistrib future center P)) := by
      rw [hcond, ← compProd_map_condDistrib hcenter.aemeasurable hpast.aemeasurable,
        Measure.compProd_assoc', compProd_comap_fst_eq_prod]

variable {d : ℕ} (period : Fin d → ℝ)

theorem measurable_torusPathCenter : Measurable (torusPathCenter period) :=
  measurable_fst.comp (midpointTorusLiftedPathMeasurableEquiv period).measurable

theorem measurable_torusPathPast : Measurable (torusPathPast period) :=
  (measurable_fst.comp measurable_snd).comp
    (midpointTorusLiftedPathMeasurableEquiv period).measurable

theorem measurable_torusPathFuture : Measurable (torusPathFuture period) :=
  (measurable_snd.comp measurable_snd).comp
    (midpointTorusLiftedPathMeasurableEquiv period).measurable

theorem torusMidpoint_reverse_swap (p : TorusLiftedPath period) :
    midpointTorusLiftedPathMeasurableEquiv period (reverseTorusLiftedPath period p) =
      Prod.map id Prod.swap (midpointTorusLiftedPathMeasurableEquiv period p) :=
  midpointLiftedPath_reverse (liftedPathTorusQuotient period)
    (continuous_liftedPathTorusQuotient period) p

/-- The actual regular conditional reversed-past leg law at the midpoint. -/
abbrev torusMidpointPastKernel (P : Measure (TorusLiftedPath period)) [IsFiniteMeasure P] :=
  condDistrib (torusPathPast period) (torusPathCenter period) P

theorem torusMidpoint_forward_factorization (P : Measure (TorusLiftedPath period))
    [IsFiniteMeasure P] (hMarkov : TorusPathMarkovAtMidpoint period P) :
    P.map (midpointTorusLiftedPathMeasurableEquiv period) =
      (P.map (torusPathCenter period)).compProd
        ((torusMidpointPastKernel period P).prod (torusMidpointFutureKernel period P)) := by
  change
    P.map
        (fun p =>
          (torusPathCenter period p, torusPathPast period p, torusPathFuture period p)) =
      _
  unfold TorusPathMarkovAtMidpoint at hMarkov
  exact
    midpointConditionalLaw_factorizes P (torusPathCenter period) (torusPathPast period)
      (torusPathFuture period) (measurable_torusPathCenter period)
      (measurable_torusPathPast period) (measurable_torusPathFuture period) hMarkov

theorem torusMidpoint_reverse_factorization (P : Measure (TorusLiftedPath period))
    [IsFiniteMeasure P] (hMarkov : TorusPathMarkovAtMidpoint period P) :
    (P.map (reverseTorusLiftedPath period)).map
        (midpointTorusLiftedPathMeasurableEquiv period) =
      (P.map (torusPathCenter period)).compProd
        ((torusMidpointFutureKernel period P).prod (torusMidpointPastKernel period P)) := by
  let e := midpointTorusLiftedPathMeasurableEquiv period
  have hf :
    Measurable
      (Prod.map (id : LiftedPathTorus period → LiftedPathTorus period)
        (Prod.swap : BasedRealPath (Fin d → ℝ) × BasedRealPath (Fin d → ℝ) → _)) :=
    measurable_id.prodMap measurable_swap
  calc
    (P.map (reverseTorusLiftedPath period)).map e = (P.map e).map (Prod.map id Prod.swap) := by
      rw [Measure.map_map e.measurable (measurable_reverseTorusLiftedPath period),
        Measure.map_map hf e.measurable]
      exact
        Measure.map_congr (Filter.Eventually.of_forall (torusMidpoint_reverse_swap period))
    _ = _ := by
      change
        ((P.map (midpointTorusLiftedPathMeasurableEquiv period)).map
            (Prod.map id Prod.swap)) =
          _
      rw [torusMidpoint_forward_factorization period P hMarkov, ←
        Measure.compProd_map measurable_swap, Kernel.map_prod_swap]

/-- The outgoing one-leg law includes the same midpoint state. -/
theorem torusMidpoint_future_leg_law (P : Measure (TorusLiftedPath period))
    [IsFiniteMeasure P] :
    (P.map (torusPathCenter period)).compProd (torusMidpointFutureKernel period P) =
      P.map (fun p => (torusPathCenter period p, torusPathFuture period p)) :=
  compProd_map_condDistrib (measurable_torusPathCenter period).aemeasurable
    (measurable_torusPathFuture period).aemeasurable

/-- The reversed-past one-leg law includes the same midpoint state. -/
theorem torusMidpoint_past_leg_law (P : Measure (TorusLiftedPath period))
    [IsFiniteMeasure P] :
    (P.map (torusPathCenter period)).compProd (torusMidpointPastKernel period P) =
      P.map (fun p => (torusPathCenter period p, torusPathPast period p)) :=
  compProd_map_condDistrib (measurable_torusPathCenter period).aemeasurable
    (measurable_torusPathPast period).aemeasurable

theorem torusMidpoint_future_reverse_leg_law (P : Measure (TorusLiftedPath period)) :
    (P.map (reverseTorusLiftedPath period)).map
        (fun p => (torusPathCenter period p, torusPathFuture period p)) =
      P.map (fun p => (torusPathCenter period p, torusPathPast period p)) := by
  rw [Measure.map_map
      ((measurable_torusPathCenter period).prodMk (measurable_torusPathFuture period))
      (measurable_reverseTorusLiftedPath period)]
  apply Measure.map_congr
  exact
    Filter.Eventually.of_forall fun p =>
      congrArg
        (fun s :
            LiftedPathTorus period ×
              (BasedRealPath (Fin d → ℝ) × BasedRealPath (Fin d → ℝ)) =>
          (s.1, s.2.2))
        (torusMidpoint_reverse_swap period p)

theorem torusMidpoint_past_reverse_leg_law (P : Measure (TorusLiftedPath period)) :
    (P.map (reverseTorusLiftedPath period)).map
        (fun p => (torusPathCenter period p, torusPathPast period p)) =
      P.map (fun p => (torusPathCenter period p, torusPathFuture period p)) := by
  rw [Measure.map_map
      ((measurable_torusPathCenter period).prodMk (measurable_torusPathPast period))
      (measurable_reverseTorusLiftedPath period)]
  apply Measure.map_congr
  exact
    Filter.Eventually.of_forall fun p =>
      congrArg
        (fun s :
            LiftedPathTorus period ×
              (BasedRealPath (Fin d → ℝ) × BasedRealPath (Fin d → ℝ)) =>
          (s.1, s.2.1))
        (torusMidpoint_reverse_swap period p)

/-- Absolute continuity of the actual full law against its reversal gives
both conditional one-leg directions, by the two swapped marginals. -/
theorem torusMidpoint_conditionalLegs_ac (P : Measure (TorusLiftedPath period))
    [IsFiniteMeasure P] (hAC : P ≪ P.map (reverseTorusLiftedPath period)) :
    (∀ᵐ y ∂(P.map (torusPathCenter period)),
        torusMidpointFutureKernel period P y ≪ torusMidpointPastKernel period P y) ∧
      (∀ᵐ y ∂(P.map (torusPathCenter period)),
        torusMidpointPastKernel period P y ≪ torusMidpointFutureKernel period P y) := by
  have hF :=
    hAC.map ((measurable_torusPathCenter period).prodMk (measurable_torusPathFuture period))
  have hP :=
    hAC.map ((measurable_torusPathCenter period).prodMk (measurable_torusPathPast period))
  rw [torusMidpoint_future_reverse_leg_law, ← torusMidpoint_future_leg_law, ←
    torusMidpoint_past_leg_law] at hF
  rw [torusMidpoint_past_reverse_leg_law, ← torusMidpoint_past_leg_law, ←
    torusMidpoint_future_leg_law] at hP
  exact
    ⟨Measure.absolutelyContinuous_compProd_right_iff.mp hF,
      Measure.absolutelyContinuous_compProd_right_iff.mp hP⟩

/-- Midpoint doubling for the original path likelihood and its actual
reversal under the path-Markov premise and finite leg second moments. -/
theorem midpointDoubling_markovLiftedPaths (vis : Fin d)
    (P : Measure (TorusLiftedPath period)) [IsProbabilityMeasure P]
    (hMarkov : TorusPathMarkovAtMidpoint period P)
    (hAC : P ≪ P.map (reverseTorusLiftedPath period))
    (hPast₂ : Integrable (fun p => (torusPathPast period p).1 1 vis ^ 2) P)
    (hFuture₂ : Integrable (fun p => (torusPathFuture period p).1 1 vis ^ 2) P) :
    let π := P.map (torusPathCenter period)
    let K := torusMidpointFutureKernel period P
    let L := torusMidpointPastKernel period P
    let Q := P.map (reverseTorusLiftedPath period)
    (∫ p,
        midpointWeight (midpointRNLog P Q p) *
          p.2.1 1 vis ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) ≤
      2 *
          (∫ p,
            midpointWeight (midpointRNLog (π.compProd K) (π.compProd L) p) *
              p.2.1 1 vis ^ 2 ∂(π.compProd (midpointKernelAverage K L))) -
        2 *
          (∫ y,
            (∫ a,
                midpointWeight (midpointKernelLog K L (y, a)) *
                  a.1 1 vis ∂(midpointKernelAverage K L y)) ^
              2 ∂π) := by
  dsimp only
  obtain ⟨hKL, hLK⟩ := torusMidpoint_conditionalLegs_ac period P hAC
  have hZ : Measurable (fun p : TorusLiftedPath period => p.2.1 1 vis ^ 2) :=
    (((continuous_apply vis).comp
            (continuous_basedRealPath_eval continuous_snd
              continuous_const)).measurable).pow_const
      2
  have hmF :=
    ((integrable_map_measure hZ.aestronglyMeasurable
          ((measurable_torusPathCenter period).prodMk
              (measurable_torusPathFuture period)).aemeasurable).2
      hFuture₂)
  have hmP :=
    ((integrable_map_measure hZ.aestronglyMeasurable
          ((measurable_torusPathCenter period).prodMk
              (measurable_torusPathPast period)).aemeasurable).2
      hPast₂)
  rw [← torusMidpoint_future_leg_law] at hmF
  rw [← torusMidpoint_past_leg_law] at hmP
  apply
    midpointDoubling_liftedPaths period vis (P.map (torusPathCenter period))
      (torusMidpointFutureKernel period P) (torusMidpointPastKernel period P) hKL hLK P
      (P.map (reverseTorusLiftedPath period))
      (torusMidpoint_forward_factorization period P hMarkov)
      (torusMidpoint_reverse_factorization period P hMarkov)
  rw [midpointKernelAverage_compProd]
  exact (hmF.add_measure hmP).smul_measure ENNReal.ofReal_ne_top

end C201.AppendixB
