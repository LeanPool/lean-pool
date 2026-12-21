/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorRecipe
public import Mathlib.Probability.Independence.Integration

/-! # Native Selector Wiener Cut -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path

/-- The law of a scalar Brownian path starting at zero. -/
abbrev W :=
  nativeScalarBrownianPathLaw
/-- The continuous real paths on nonnegative time that start at zero. -/
abbrev Noise :=
  ScalarBrownianPath
/-- Stops a noise path at the cutoff and holds it constant thereafter. -/
def retain (t : ℝ≥0) (w : Noise) : Noise :=
  ⟨⟨fun u => w.1 (min u t), w.1.continuous.comp (continuous_id.min continuous_const)⟩, by
    change w.1 (min 0 t) = 0; simp [w.2]⟩

theorem retain_cont : Continuous (Function.uncurry retain) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.min (continuous_fst.comp continuous_fst)))

theorem retain_m (t : ℝ≥0) : Measurable (retain t) :=
  (retain_cont.comp (continuous_const.prodMk continuous_id)).measurable

private theorem extensional :
    MeasurableSpace.comap scalarBrownianPathEvaluations inferInstance =
      (inferInstance : MeasurableSpace Noise) := by
  change MeasurableSpace.comap (fun (w : Noise) (t : ℝ≥0) => w.1 t) inferInstance = _
  rw [MeasurableSpace.comap_process_pi]
  change
    (⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : Noise => w.1 t) inferInstance) =
      MeasurableSpace.comap Subtype.val
        (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ))
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

theorem split_W (t : ℝ≥0) :
    MeasurePreserving (fun w : Noise => (retain t w, halfLineIncrementShift t w)) W
      ((W.map (retain t)).prod W) := by
  have h := nativeScalarBrownianPathLaw_isPreBrownian
  let f (x : Iic t → ℝ) (u : ℝ≥0) := x ⟨min u t, min_le_right _ _⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have he :
    IndepFun (scalarBrownianPathEvaluations ∘ retain t)
      (scalarBrownianPathEvaluations ∘ halfLineIncrementShift t) W :=
    (h.indepFun_shift t).symm.comp hf measurable_id
  have hi : IndepFun (retain t) (halfLineIncrementShift t) W := by
    unfold IndepFun Kernel.IndepFun at *
    rw [← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp, extensional] at he
    exact he
  have hp := measurePreserving_basedBrownianShift h t
  refine ⟨(retain_m t).prodMk hp.measurable, ?_⟩
  rw [hi.map_prod_eq_prod_map_map (retain_m t).aemeasurable hp.aemeasurable, hp.map_eq]

theorem pair_pi (μ ν : ι → Measure Noise) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (ι → Noise) × (ι → Noise) => fun i => (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  let f (p : (ι → Noise) × (ι → Noise)) := fun i => (p.1 i, p.2 i)
  have hf : Measurable f :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hf, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let g (i : ι) (x : Noise) := ν i (Prod.mk x ⁻¹' s i)
  have hg (i) : Measurable (g i) := measurable_measure_prodMk_left (hs i)
  have he (x : ι → Noise) :
    Prod.mk x ⁻¹' (f ⁻¹' univ.pi s) = univ.pi (fun i => Prod.mk (x i) ⁻¹' s i) := by rfl
  have hm : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hf hm, Measure.prod_apply (hf hm)]
  simp_rw [he, Measure.pi_pi]
  change (∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i (x : ι → Noise) => g i (x i))
      (iIndepFun_pi (μ := μ) (X := g) (fun i => (hg i).aemeasurable))
      (fun i => (hg i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ x, g i (Function.eval i x) ∂Measure.pi μ) = _
  rw [(measurePreserving_eval μ i).lintegral_comp (hg i), Measure.prod_apply (hs i)]
end Restart
end C201.AppendixB.Selector.Common
