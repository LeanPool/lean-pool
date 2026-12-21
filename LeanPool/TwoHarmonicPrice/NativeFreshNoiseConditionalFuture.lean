/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-! # An actual conditional future law from independent reset noise

This is a measure-theoretic join, not an assumed Markov certificate.  A
literal future functional and independence of its actual noise determine
both conditional laws.  In the cell application the functional is the
original clock reset and the noise is the actual stopped Brownian future.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace C201.AppendixB.Path

/-- Push the fresh noise through the actual state-dependent future functional. -/
def nativeFunctionalNoiseKernel {Y N B : Type*} [MeasurableSpace Y] [MeasurableSpace N]
    [MeasurableSpace B] (ν : Measure N) (f : Y × N → B) : Kernel Y B :=
  ((Kernel.id : Kernel Y Y).prod (Kernel.const Y ν)).map f

instance nativeFunctionalNoiseKernel_finite {Y N B : Type*} [MeasurableSpace Y]
    [MeasurableSpace N] [MeasurableSpace B] (ν : Measure N) [IsFiniteMeasure ν]
    (f : Y × N → B) : IsFiniteKernel (nativeFunctionalNoiseKernel ν f) := by
  unfold nativeFunctionalNoiseKernel
  infer_instance

theorem nativeFunctionalNoiseKernel_apply {Y N B : Type*} [MeasurableSpace Y]
    [MeasurableSpace N] [MeasurableSpace B] (ν : Measure N) [IsFiniteMeasure ν]
    (f : Y × N → B) (hf : Measurable f) (y : Y) :
    nativeFunctionalNoiseKernel ν f y = ν.map (fun n => f (y, n)) := by
  rw [nativeFunctionalNoiseKernel, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem nativeFunctionalNoiseKernel_compProd {Y N B : Type*} [MeasurableSpace Y]
    [MeasurableSpace N] [MeasurableSpace B] (η : Measure Y) [IsFiniteMeasure η]
    (ν : Measure N) [IsFiniteMeasure ν] (f : Y × N → B) (hf : Measurable f) :
    η.compProd (nativeFunctionalNoiseKernel ν f) = (η.prod ν).map (fun yn => (yn.1, f yn)) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (measurable_fst.prodMk hf) hs,
    Measure.prod_apply ((measurable_fst.prodMk hf) hs)]
  apply lintegral_congr
  intro y
  rw [nativeFunctionalNoiseKernel_apply ν f hf,
    Measure.map_apply (f := fun n => f (y, n)) (hf.comp measurable_prodMk_left)
      (measurable_prodMk_left hs)]
  rfl

/-- Exact joint-law computation for the actual future functional and actual
independent noise, without assuming any conditional law. -/
theorem native_jointLaw_functionalFreshNoise {Ω Y N B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace N] [MeasurableSpace B] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → Y) (Z : Ω → N) (hA : Measurable A) (hZ : Measurable Z)
    (ν : Measure N) [IsProbabilityMeasure ν] (hLaw : HasLaw Z ν P) (hFresh : IndepFun A Z P)
    (f : Y × N → B) (hf : Measurable f) :
    P.map (fun ω => (A ω, f (A ω, Z ω))) =
      (P.map A).compProd (nativeFunctionalNoiseKernel ν f) := by
  have hprod := hFresh.map_prod_eq_prod_map_map hA.aemeasurable hZ.aemeasurable
  rw [hLaw.map_eq] at hprod
  calc
    _ = (P.map (fun ω => (A ω, Z ω))).map (fun yn => (yn.1, f yn)) := by
      rw [Measure.map_map (measurable_fst.prodMk hf) (hA.prodMk hZ)]
      rfl
    _ = ((P.map A).prod ν).map (fun yn => (yn.1, f yn)) := by rw [hprod]
    _ = _ := (nativeFunctionalNoiseKernel_compProd (P.map A) ν f hf).symm

/-- A genuine independent-noise reset gives the actual equality of
conditional future laws, including the entire preceding path in the past.
The application must prove the reset and the noise independence. -/
theorem native_condDistrib_future_of_independentNoise {Ω Y A N B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace N] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] (P : Measure Ω) [IsProbabilityMeasure P]
    (center : Ω → Y) (past : Ω → A) (future : Ω → B) (Z : Ω → N) (hcenter : Measurable center)
    (hpast : Measurable past) (hfuture : Measurable future) (hZ : Measurable Z)
    (ν : Measure N) [IsProbabilityMeasure ν] (hLaw : HasLaw Z ν P)
    (hFresh : IndepFun (fun ω => (center ω, past ω)) Z P) (f : Y × N → B) (hf : Measurable f)
    (hReset : future =ᵐ[P] fun ω => f (center ω, Z ω)) :
    (fun ya =>
        condDistrib future (fun ω => (center ω, past ω)) P
          ya) =ᵐ[P.map (fun ω => (center ω, past ω))]
      fun ya => condDistrib future center P ya.1 := by
  let K := nativeFunctionalNoiseKernel ν f
  let pair (ω : Ω) := (center ω, past ω)
  have hpair : Measurable pair := hcenter.prodMk hpast
  let g (p : (Y × A) × N) : B := f (p.1.1, p.2)
  have hg : Measurable g :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hK : nativeFunctionalNoiseKernel ν g = K.comap Prod.fst measurable_fst := by
    apply Kernel.ext
    intro ya
    rw [Kernel.comap_apply, nativeFunctionalNoiseKernel_apply ν g hg,
      nativeFunctionalNoiseKernel_apply ν f hf]
  have hJointPair :
    P.map (fun ω => (pair ω, future ω)) =
      (P.map pair).compProd (K.comap Prod.fst measurable_fst) := by
    calc
      _ = P.map (fun ω => (pair ω, g (pair ω, Z ω))) := by
        apply Measure.map_congr
        filter_upwards [hReset] with ω hω
        exact congrArg (pair ω, ·) hω
      _ = _ := by
        rw [native_jointLaw_functionalFreshNoise P pair Z hpair hZ ν hLaw hFresh g hg, hK]
  have hJointCenter : P.map (fun ω => (center ω, future ω)) = (P.map center).compProd K := by
    calc
      _ = P.map (fun ω => (center ω, f (center ω, Z ω))) := by
        apply Measure.map_congr
        filter_upwards [hReset] with ω hω
        exact congrArg (center ω, ·) hω
      _ = _ :=
        native_jointLaw_functionalFreshNoise P center Z hcenter hZ ν hLaw
          (hFresh.comp measurable_fst measurable_id) f hf
  have hPair :=
    condDistrib_ae_eq_of_measure_eq_compProd hpair.aemeasurable hfuture.aemeasurable
      hJointPair
  have hCenter :=
    condDistrib_ae_eq_of_measure_eq_compProd hcenter.aemeasurable hfuture.aemeasurable
      hJointCenter
  have hMap : (P.map pair).map Prod.fst = P.map center := by
    rw [Measure.map_map measurable_fst hpair]
    rfl
  have hCenter' :
    (fun ya : Y × A => condDistrib future center P ya.1) =ᵐ[P.map pair] fun ya => K ya.1 := by
    have hCenterMap : condDistrib future center P =ᵐ[(P.map pair).map Prod.fst] K :=
      hMap.symm ▸ hCenter
    exact
      (Measure.tendsto_ae_map (μ := P.map pair) measurable_fst.aemeasurable).eventually
        hCenterMap
  exact hPair.trans hCenter'.symm

end C201.AppendixB.Path
