/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorStoppedLaw
public import LeanPool.TwoHarmonicPrice.NativeFreshNoiseConditionalFuture

/-! # Native Selector Physical Markov -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

/-- Combines a physical point and future noises into a sample for restarting the flow. -/
def pack (z : Pt × Tail ι) : World ι :=
  (z.1.1, (z.1.2, z.2.1), z.2.2)
omit [Fintype ι] [Nonempty ι] in
theorem pack_m : Measurable (pack (ι := ι)) := by unfold pack; fun_prop

theorem resume_m (t : ℝ≥0) : Measurable (resume R t) :=
  continuous_halfLineIncrementShift.measurable.comp
      ((τm R t).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd))) |>.prodMk
    (shiftB_cont.measurable.comp
      (((clock_cont R).measurable.comp
            ((τm R t).prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)))

theorem reset (t : ℝ≥0) (x : World ι) : process R t x = pack (location R t x, resume R t x) :=
  rfl

theorem move_cocycle (t u : ℝ≥0) (x : World ι) :
    move R (t + u) x = move R t x + move R u (process R t x) := by
  have e : τ R (t + u) x = τ R t x + τ R u (process R t x) :=
    inverseTime_add_cocycle (op R) (speed R) _ _ t u x
  unfold move
  rw [e]
  have d (s r : ℝ≥0) :
    displacement R (s + r) x = displacement R s x + displacement R r (op R s x) := by
    apply Prod.ext
    · rw [add_comm s r]
      exact
        clockedDisplacement_add (selectorFlow R.γ)
          (selectorClock R.γ R.B.a R.B.ha (R.D.w R.p)) (selectorClock_continuous _ _ _ _)
          (selectorClock_zero _ _ _ _) (selectorClock_add _ _ _ _) R.J R.σ s r x.2
    · change
        Real.sqrt (2 * R.γ) * x.2.1.2.1 (s + r) =
          Real.sqrt (2 * R.γ) * x.2.1.2.1 s +
            Real.sqrt (2 * R.γ) * (x.2.1.2.1 (s + r) - x.2.1.2.1 s)
      ring
  exact d _ _

/-- For any observation of the full physical past, including lifted displacements,
the same time-independent kernel produces the entire restarted sample.
The sample contains the future Brownian blocks and determines every later position. -/
def Markov : Prop :=
  ∀ (t : ℝ≥0) (A : Type) [MeasurableSpace A] (a : World ι → A),
    Measurable[filtration R t] a →
      R.ν.map (fun x => ((location R t x, a x), process R t x)) =
        (R.ν.map (fun x => (location R t x, a x))).compProd
          (nativeFunctionalNoiseKernel (fresh ι)
            (fun z : (Pt × A) × Tail ι => pack (z.1.1, z.2)))

theorem physical_markov (h : IsProbabilityMeasure R.ν) : Markov R := by
  intro t A m a ha
  have hpair := (loc_ad R t).prodMk ha
  obtain ⟨hi, hl⟩ := restart R h t
  have ind : IndepFun (fun x => (location R t x, a x)) (resume R t) R.ν := fun b c hb hc =>
    hi b c (hpair.comap_le b hb) hc
  rw [funext (reset R t)]
  exact
    native_jointLaw_functionalFreshNoise R.ν (fun x => (location R t x, a x)) (resume R t)
      (hpair.mono ((filtration R).le _) le_rfl) (resume_m R t) (fresh ι) hl ind
      (fun z : (Pt × A) × Tail ι => pack (z.1.1, z.2))
      (pack_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem future_positions (s t : ℝ≥0) (x : World ι) :
    location R (s + t) x = location R t (pack (location R s x, resume R s x)) := by
  rw [← reset, add_comm]
  exact congrArg origin ((process R).map_add t s x)
end Restart
end C201.AppendixB.Selector.Common
