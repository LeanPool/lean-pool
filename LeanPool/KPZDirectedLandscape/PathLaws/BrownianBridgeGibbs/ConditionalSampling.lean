/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UpdateAux
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional laws obtained by adjoining an independent random sample. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.BrownianBridgeGibbs

/-- An independent sample with a prescribed law gives the conditional
sampling kernel after any jointly measurable transformation.
Source: KM-OUTLINE-INT, §2, deterministic suffix conditioning. -/
theorem hasCondDistrib_sample_of_indep {Ω A Z Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ProbabilityMeasure Z)
    (X : Ω → A) (N : Ω → Z) (hX : Measurable X) (hN : Measurable N)
    (hi : IndepFun X N P) (hLaw : P.map N = (ν : Measure Z))
    (F : A → Z → Y) (hF : Measurable (Function.uncurry F)) :
    HasCondDistrib (fun ω => F (X ω) (N ω)) X (sampleKernel ν F hF) P := by
  refine ⟨(hX.prodMk (hF.comp (hX.prodMk hN))).aemeasurable, ?_⟩
  -- Independence identifies the joint law of the data and the innovation.
  have hpair := hi.map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable
  rw [hLaw] at hpair
  have hm : Measurable (fun p : A × Z => (p.1, F p.1 p.2)) :=
    measurable_fst.prodMk hF
  change P.map ((fun p : A × Z => (p.1, F p.1 p.2)) ∘ (fun ω => (X ω, N ω))) = _
  rw [← Measure.map_map hm (hX.prodMk hN), hpair]
  -- The pushforward of the product is the composition product with the sample kernel.
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  rw [sampleKernel_apply, Measure.map_apply hF.of_uncurry_left (measurable_prodMk_left hs)]
  rfl

end PathLaws.BrownianBridgeGibbs
