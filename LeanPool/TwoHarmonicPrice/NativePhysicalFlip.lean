/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalFlipW

/-! # Native Physical Flip -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

/-- Gives the operational sample law with Haar initial horizontal position. -/
abbrev μ₀ (ι : Type) [Fintype ι] : Measure (World ι) :=
  selectorOperationalLaw haar

/-- Advances the selector position and reverses the used segment of its noise. -/
def flipS (u : ℝ≥0) (z : SelectorState) : SelectorState :=
  ((selectorFlow R.γ u z).1, flipW u z.2)
/-- Reverses each block's noise over its elapsed selector clock time. -/
def flipB (u : ℝ≥0) (z : SelectorState) (b : Bank ι) : Bank ι := fun i =>
  flipW (clock R u z i.1) (b i)
/-- Builds a reversed sample from the endpoint and the reversed selector and block noises. -/
def rev (u : ℝ≥0) (x : World ι) : World ι :=
  ((op R u x).1, flipS R u x.2.1, flipB R u x.2.1 x.2.2)

theorem flipS_pres (u : ℝ≥0) : MeasurePreserving (flipS R u) selectorLaw selectorLaw := by
  have h : Measurable (fun w : Noise => selectorQuotient R.γ (w.1 u)) :=
    (selectorQuotient_continuous _).measurable.comp
      ((ContinuousMap.measurable_eval u).comp measurable_subtype_coe)
  exact
    ((MeasurePreserving.id selectorHaar).prod (preserves_W u)).comp
      (measurePreserving_independentHaarTranslate selectorHaar W h)

theorem flipB_pres (u : ℝ≥0) :
    MeasurePreserving (fun x : SelectorState × Bank ι => (flipS R u x.1, flipB R u x.1 x.2))
      (selectorLaw.prod blockNoiseLaw) (selectorLaw.prod blockNoiseLaw) := by
  have hf : Measurable (fun z : SelectorState × Bank ι => (z.1, flipB R u z.1 z.2)) := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro i
    exact
      fw_cont.measurable.comp
        (((measurable_pi_apply i.1).comp
              ((clock_cont R).measurable.comp
                (measurable_const.prodMk measurable_fst))).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  have fixed (z) : MeasurePreserving (flipB R u z) blockNoiseLaw blockNoiseLaw :=
    measurePreserving_pi _ _ fun i => preserves_W (clock R u z i.1)
  exact
    ((flipS_pres R u).prod (MeasurePreserving.id blockNoiseLaw)).comp
      (measurePreserving_variableFiber selectorLaw blockNoiseLaw (flipB R u) hf fixed)

theorem rev_pres (u : ℝ≥0) : MeasurePreserving (rev R u) (μ₀ ι) (μ₀ ι) := by
  let f := clockedDisplacement (selectorClock R.γ R.B.a R.B.ha (R.D.w R.p)) R.J R.σ
  have hc : Continuous (Function.uncurry f) :=
    clockedDisplacement_continuous _ (selectorClock_continuous R.γ R.B.a R.B.ha (R.D.w R.p))
      R.J R.σ
  have ma : Measurable (f u) :=
    (hc.comp (f := fun z => (u, z)) (continuous_const.prodMk continuous_id)).measurable
  have m := continuous_quotient.measurable.comp ma
  exact
    ((MeasurePreserving.id haar).prod (flipB_pres R u)).comp
      (measurePreserving_independentHaarTranslate haar (selectorLaw.prod blockNoiseLaw) m)

end Actual
end C201.AppendixB.Selector.Common.Restart
