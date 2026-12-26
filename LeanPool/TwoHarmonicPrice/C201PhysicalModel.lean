/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.UnitInterval

/-!
# C201 Appendix B: sharp dissipation price in clock units

The model uses stationary signed periodic generators and keeps the full
unwrapped increments. The selected declarations bind the fixed-duration
bounds, the measured harmonic correlation and the sharp price limit.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace C201.AppendixB

section IntervalScopes
open scoped unitInterval

/-! ## The normalized and physical path spaces -/

/-- Consists of continuous paths on the unit interval that start at zero. -/
abbrev BasedRealPath (E : Type*) [TopologicalSpace E] [Zero E] :=
  { g : C(I, E) // g 0 = 0 }

instance (E : Type*) [TopologicalSpace E] [Zero E] [SecondCountableTopology E] :
    SecondCountableTopology (BasedRealPath E) :=
  (Topology.IsInducing.subtypeVal (t := {g : C(I, E) | g 0 = 0})).secondCountableTopology

instance basedRealPathMeasurableSpace (E : Type*) [TopologicalSpace E] [Zero E] :
    MeasurableSpace (BasedRealPath E) :=
  borel _

instance (E : Type*) [TopologicalSpace E] [Zero E] : BorelSpace (BasedRealPath E) :=
  ⟨rfl⟩

section PathCoordinates
variable {E T : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]

omit [IsTopologicalAddGroup E] in
theorem continuous_basedRealPath_eval {X : Type*} [TopologicalSpace X]
    {g : X → BasedRealPath E} {r : X → I} (hg : Continuous g) (hr : Continuous r) :
    Continuous fun x => (g x).val (r x) :=
  continuous_eval.comp ((continuous_subtypeVal.comp hg).prodMk hr)

end PathCoordinates

/-- Gives the midpoint of the unit interval at time one half. -/
def midpointTime : I :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- Runs from the midpoint back to time zero as the parameter increases. -/
def midpointPastTime (r : I) : I :=
  ⟨(1 - (r : ℝ)) / 2, by
    have hr₀ := r.property.1
    have hr₁ := r.property.2
    constructor <;> linarith⟩

/-- Runs from the midpoint to time one as the parameter increases. -/
def midpointFutureTime (r : I) : I :=
  ⟨(1 + (r : ℝ)) / 2, by
    have hr₀ := r.property.1
    have hr₁ := r.property.2
    constructor <;> linarith⟩

theorem continuous_midpointPastTime : Continuous midpointPastTime :=
  (continuous_const.sub continuous_subtypeVal |>.div_const 2).subtype_mk _

theorem continuous_midpointFutureTime : Continuous midpointFutureTime :=
  (continuous_const.add continuous_subtypeVal |>.div_const 2).subtype_mk _

@[simp]
theorem midpointPastTime_zero : midpointPastTime 0 = midpointTime :=
  Subtype.ext (by change (1 - 0 : ℝ) / 2 = 1 / 2; norm_num)

@[simp]
theorem midpointFutureTime_zero : midpointFutureTime 0 = midpointTime :=
  Subtype.ext (by change (1 + 0 : ℝ) / 2 = 1 / 2; norm_num)

section MidpointLegs
variable {E T : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]

/-- Reparametrizes a path along a time map and subtracts its midpoint value. -/
def midpointLeg (t : C(I, I)) (ht₀ : t 0 = midpointTime) (g : BasedRealPath E) :
    BasedRealPath E :=
  ⟨⟨fun r => g.val (t r) - g.val midpointTime,
      (g.val.continuous.comp t.continuous).sub continuous_const⟩,
    by change g.val (t 0) - g.val midpointTime = 0; rw [ht₀, sub_self]⟩

/-- Reads the first half backward as increments from the midpoint. -/
def midpointPast (g : BasedRealPath E) : BasedRealPath E :=
  midpointLeg ⟨midpointPastTime, continuous_midpointPastTime⟩ midpointPastTime_zero g

/-- Reads the second half forward as increments from the midpoint. -/
def midpointFuture (g : BasedRealPath E) : BasedRealPath E :=
  midpointLeg ⟨midpointFutureTime, continuous_midpointFutureTime⟩ midpointFutureTime_zero g

/-- Moves the starting point to the endpoint and reverses the lifted increments. -/
def reverseLiftedPath (q : E →+ T) (p : T × BasedRealPath E) : T × BasedRealPath E :=
  (p.1 + q (p.2.val 1),
    ⟨⟨fun r => p.2.val (unitInterval.symm r) - p.2.val 1,
        (p.2.val.continuous.comp unitInterval.continuous_symm).sub continuous_const⟩,
      by change p.2.val (unitInterval.symm 0) - p.2.val 1 = 0; simp⟩)

end MidpointLegs

/-- Forms the product of additive circles with the given coordinate periods. -/
abbrev LiftedPathTorus {d : ℕ} (period : Fin d → ℝ) :=
  ∀ i : Fin d, AddCircle (period i)

instance liftedPathTorusMeasurableSpace {d : ℕ} (period : Fin d → ℝ) :
    MeasurableSpace (LiftedPathTorus period) :=
  borel _

instance {d : ℕ} (period : Fin d → ℝ) : BorelSpace (LiftedPathTorus period) :=
  ⟨rfl⟩

/-- Reduces each real coordinate modulo its period by an additive homomorphism. -/
def liftedPathTorusQuotient {d : ℕ} (period : Fin d → ℝ) :
    (Fin d → ℝ) →+ (∀ i : Fin d, AddCircle (period i))
    where
  toFun x i := (x i : AddCircle (period i))
  map_zero' := funext fun _ => rfl
  map_add' _ _ := funext fun _ => rfl

theorem continuous_liftedPathTorusQuotient {d : ℕ} (period : Fin d → ℝ) :
    Continuous (liftedPathTorusQuotient period) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (period i)).comp (continuous_apply i)

instance (E : Type*) [MetricSpace E] [Zero E] [CompleteSpace E] [SecondCountableTopology E] :
    StandardBorelSpace (BasedRealPath E) := by
  have hclosed : IsClosed {g : C(I, E) | g 0 = 0} :=
    isClosed_eq (continuous_eval_const (0 : I)) continuous_const
  let : PolishSpace (BasedRealPath E) := hclosed.polishSpace
  infer_instance

instance (E : Type*) [TopologicalSpace E] [Zero E] : Nonempty (BasedRealPath E) :=
  ⟨⟨ContinuousMap.const I 0, rfl⟩⟩

/-- Pairs an initial torus point with the continuous real increments of a path. -/
abbrev TorusLiftedPath {d : ℕ} (period : Fin d → ℝ) :=
  LiftedPathTorus period × BasedRealPath (Fin d → ℝ)

section LiftedPaths
variable {d : ℕ} (period : Fin d → ℝ)

/-- The physical center of the original full path. -/
def torusPathCenter (p : TorusLiftedPath period) : LiftedPathTorus period :=
  p.1 + liftedPathTorusQuotient period (p.2.val midpointTime)

/-- The complete reversed past measured in real increments from the center. -/
def torusPathPast (p : TorusLiftedPath period) : BasedRealPath (Fin d → ℝ) :=
  midpointPast p.2

/-- The complete future measured in real increments from the center. -/
def torusPathFuture (p : TorusLiftedPath period) : BasedRealPath (Fin d → ℝ) :=
  midpointFuture p.2

/-- Reverses a lifted path using the coordinatewise quotient to update its start. -/
def reverseTorusLiftedPath : TorusLiftedPath period → TorusLiftedPath period :=
  reverseLiftedPath (liftedPathTorusQuotient period)

theorem measurable_reverseTorusLiftedPath : Measurable (reverseTorusLiftedPath period) := by
  apply Continuous.measurable
  apply Continuous.prodMk
  · exact
      continuous_fst.add
        ((continuous_liftedPathTorusQuotient period).comp
          (continuous_basedRealPath_eval continuous_snd continuous_const))
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change
      Continuous fun p : TorusLiftedPath period × I =>
        p.1.2.val (unitInterval.symm p.2) - p.1.2.val 1
    exact
      (continuous_basedRealPath_eval (continuous_snd.comp continuous_fst)
            (unitInterval.continuous_symm.comp continuous_snd)).sub
        (continuous_basedRealPath_eval (continuous_snd.comp continuous_fst) continuous_const)

/-- Gives the conditional law of future increments given the midpoint position. -/
abbrev torusMidpointFutureKernel (P : Measure (TorusLiftedPath period)) [IsFiniteMeasure P] :=
  condDistrib (torusPathFuture period) (torusPathCenter period) P

/-- Asserts that conditioning also on past increments leaves the future law unchanged. -/
def TorusPathMarkovAtMidpoint (P : Measure (TorusLiftedPath period)) [IsFiniteMeasure P] :
    Prop :=
  (fun ya =>
      condDistrib (torusPathFuture period)
        (fun p => (torusPathCenter period p, torusPathPast period p)) P
        ya) =ᵐ[P.map (fun p => (torusPathCenter period p, torusPathPast period p))]
    fun ya => torusMidpointFutureKernel period P ya.1

end LiftedPaths

/-- Consists of continuous trajectories on nonnegative time starting at zero. -/
abbrev BasedLiftedTrajectory (E : Type*) [TopologicalSpace E] [Zero E] :=
  { g : C(ℝ≥0, E) // g 0 = 0 }

instance (E : Type*) [TopologicalSpace E] [Zero E] [SecondCountableTopology E] :
    SecondCountableTopology (BasedLiftedTrajectory E) :=
  (Topology.IsInducing.subtypeVal (t := {g : C(ℝ≥0, E) | g 0 = 0})).secondCountableTopology

/-- Pairs an initial torus point with continuous real increments on nonnegative time. -/
abbrev TorusLiftedTrajectory {d : ℕ} (period : Fin d → ℝ) :=
  LiftedPathTorus period × BasedLiftedTrajectory (Fin d → ℝ)

instance torusLiftedTrajectoryMeasurableSpace {d : ℕ} (period : Fin d → ℝ) :
    MeasurableSpace (TorusLiftedTrajectory period) :=
  borel _

instance {d : ℕ} (period : Fin d → ℝ) : BorelSpace (TorusLiftedTrajectory period) :=
  ⟨rfl⟩

section Trajectories
variable {d : ℕ} (period : Fin d → ℝ)

/-- Adds the projected increment at the chosen time to the initial torus point. -/
def torusTrajectoryPosition (a : ℝ≥0) (p : TorusLiftedTrajectory period) :
    LiftedPathTorus period :=
  p.1 + liftedPathTorusQuotient period (p.2.val a)

theorem continuous_trajectoryIncrementEval {X : Type*} [TopologicalSpace X]
    {p : X → TorusLiftedTrajectory period} {time : X → ℝ≥0} (hp : Continuous p)
    (htime : Continuous time) : Continuous fun x => (p x).2.val (time x) :=
  continuous_eval.comp ((continuous_subtypeVal.comp (continuous_snd.comp hp)).prodMk htime)

theorem continuous_torusTrajectoryPositionEval :
    Continuous
      (fun p : TorusLiftedTrajectory period × ℝ≥0 =>
        torusTrajectoryPosition period p.2 p.1) :=
  (continuous_fst.comp continuous_fst).add
    ((continuous_liftedPathTorusQuotient period).comp
      (continuous_trajectoryIncrementEval period continuous_fst continuous_snd))

/-- Shifts the time origin and rebases both the torus point and lifted increments. -/
def torusTrajectoryShift (a : ℝ≥0) (p : TorusLiftedTrajectory period) :
    TorusLiftedTrajectory period :=
  (torusTrajectoryPosition period a p,
    ⟨⟨fun t => p.2.val (a + t) - p.2.val a,
        (p.2.val.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩,
      by change p.2.val (a + 0) - p.2.val a = 0; simp⟩)

/-- Extracts a window of given start and duration and rescales it to the unit interval. -/
def torusTrajectoryWindow (a h : ℝ≥0) (p : TorusLiftedTrajectory period) :
    TorusLiftedPath period :=
  (torusTrajectoryPosition period a p,
    ⟨⟨fun r => p.2.val (a + h * unitInterval.toNNReal r) - p.2.val a,
        (p.2.val.continuous.comp
              (continuous_const.add
                (continuous_const.mul unitInterval.toNNReal_continuous))).sub
          continuous_const⟩,
      by change p.2.val (a + h * unitInterval.toNNReal 0) - p.2.val a = 0; simp⟩)

/-- Pushes the trajectory measure to the lifted window starting at time zero. -/
def torusDurationLaw (P : Measure (TorusLiftedTrajectory period)) (h : ℝ≥0) :
    Measure (TorusLiftedPath period) :=
  P.map (torusTrajectoryWindow period 0 h)

instance (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] (h : ℝ≥0) :
    IsProbabilityMeasure (torusDurationLaw period P h) := by
  unfold torusDurationLaw
  infer_instance

/-- Asserts that every nonnegative time shift preserves the lifted trajectory law. -/
def TorusLiftedStationary (P : Measure (TorusLiftedTrajectory period)) : Prop :=
  ∀ a : ℝ≥0, P.map (torusTrajectoryShift period a) = P

theorem continuous_torusTrajectoryWindow_duration :
    Continuous
      (fun tp : ℝ × TorusLiftedTrajectory period =>
        torusTrajectoryWindow period 0 tp.1.toNNReal tp.2) := by
  apply Continuous.prodMk
  · exact
      (continuous_torusTrajectoryPositionEval period).comp
        (continuous_snd.prodMk continuous_const)
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change
      Continuous fun p : (ℝ × TorusLiftedTrajectory period) × I =>
        p.1.2.2.val (0 + p.1.1.toNNReal * unitInterval.toNNReal p.2) - p.1.2.2.val 0
    have hp : Continuous (fun p : (ℝ × TorusLiftedTrajectory period) × I => p.1.2) :=
      continuous_snd.comp continuous_fst
    have ht :
      Continuous
        (fun p : (ℝ × TorusLiftedTrajectory period) × I =>
          p.1.1.toNNReal * unitInterval.toNNReal p.2) :=
      (continuous_real_toNNReal.comp (continuous_fst.comp continuous_fst)).mul
        (unitInterval.toNNReal_continuous.comp continuous_snd)
    exact
      (continuous_trajectoryIncrementEval period hp (continuous_const.add ht)).sub
        (continuous_trajectoryIncrementEval period hp continuous_const)

theorem measurable_torusTrajectoryWindow_duration :
    Measurable
      (fun tp : ℝ × TorusLiftedTrajectory period =>
        torusTrajectoryWindow period 0 tp.1.toNNReal tp.2) :=
  (continuous_torusTrajectoryWindow_duration period).measurable

/-- Gives the forward path kernel with the real duration truncated below at zero. -/
def torusDurationForwardKernel (P : Measure (TorusLiftedTrajectory period)) :
    Kernel ℝ (TorusLiftedPath period) :=
  ((Kernel.id : Kernel ℝ ℝ).prod (Kernel.const ℝ P)).map fun tp =>
    torusTrajectoryWindow period 0 tp.1.toNNReal tp.2

instance (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] :
    IsMarkovKernel (torusDurationForwardKernel period P) :=
  Kernel.IsMarkovKernel.map _ (measurable_torusTrajectoryWindow_duration period)

/-- Pushes the forward duration kernel through lifted path reversal. -/
def torusDurationReverseKernel (P : Measure (TorusLiftedTrajectory period)) :
    Kernel ℝ (TorusLiftedPath period) :=
  (torusDurationForwardKernel period P).map (reverseTorusLiftedPath period)

instance (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] :
    IsMarkovKernel (torusDurationReverseKernel period P) :=
  Kernel.IsMarkovKernel.map _ (measurable_reverseTorusLiftedPath period)

end Trajectories

/-! ## The clock observation and weighted moment -/

section Kernels
variable {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]

/-- Forms the equal mixture of two Markov kernels. -/
def midpointKernelAverage (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] :
    Kernel E α :=
  (K + L).withDensity (fun _ _ => ENNReal.ofReal (1 / 2 : ℝ))

end Kernels

section Correlation
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrates the cosine of an integer harmonic of the displacement under the measure. -/
def physicalFrontierCorrelation (S : Measure Ω) (n : ℕ) (l : Ω → ℝ) : ℝ :=
  ∫ ω, Real.cos ((n : ℝ) * l ω) ∂S

end Correlation

open Real in
/-- Extends the quotient of hyperbolic sine by its argument to value one at zero. -/
def sinhc : ℝ → ℝ :=
  dslope Real.sinh 0

/-- Gives the likelihood weight as the continuous extension of tanh divided by its argument. -/
def midpointWeight (t : ℝ) : ℝ :=
  sinhc t / Real.cosh t

section HalfLikelihood
variable {α : Type*} [MeasurableSpace α]

/-- Gives half the log likelihood ratio of the two measures. -/
def midpointRNLog (P Q : Measure α) : α → ℝ := fun x => llr P Q x / 2

end HalfLikelihood

section Observations
variable {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)

/-- Reads the visible component of the total real displacement. -/
def torusVisibleDisplacement (p : TorusLiftedPath period) : ℝ :=
  p.2.val 1 vis

/-- Averages squared visible displacement weighted by the likelihood under the path mixture. -/
def torusPathWeightedMoment (P : Measure (TorusLiftedPath period)) : ℝ :=
  let Q := P.map (reverseTorusLiftedPath period)
  ∫ p,
    midpointWeight (midpointRNLog P Q p) *
      (torusVisibleDisplacement period vis p) ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))

/-- Averages the displacement cosine over a rate-one exponential clock and both time
directions. -/
def torusDurationClockCorrelation (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] (n : ℕ) : ℝ :=
  physicalFrontierCorrelation
    ((expMeasure 1).compProd
      (midpointKernelAverage (torusDurationForwardKernel period P)
        (torusDurationReverseKernel period P)))
    n (fun tp => torusVisibleDisplacement period vis tp.2)

end Observations

/-! ## The signed generator and its literal window -/

namespace Path

/-- Reads a point of the closed time window as a nonnegative real time. -/
def closedWindowNNReal {T : ℝ≥0} (r : Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 :=
  ⟨r.val, r.property.1⟩

/-- Converts an integer vector into a translation by the coordinate periods. -/
def nativeRectPeriod {d : Type*} (period : d → ℝ) (z : d → ℤ) : d → ℝ := fun i =>
  period i * (z i : ℝ)

/-- Distinguishes reference, forward, and reversed choices of the current. -/
inductive NativeCurrentSign
  | reference
  | forward
  | reversed

/-- Assigns zero, one, and negative one to the reference, forward, and reversed currents. -/
def NativeCurrentSign.value : NativeCurrentSign → ℝ
  | .reference => 0
  | .forward => 1
  | .reversed => -1

/-- Gives the closed unit interval used to parametrize a finite observation window. -/
abbrev NativePolygonalClock :=
  Icc (0 : ℝ) 1

/-- Maps the unit interval affinely onto the physical time window. -/
def nativePolygonalPhysicalClock {a b : ℝ} (ab : a ≤ b) : C(NativePolygonalClock, Icc a b)
    where
  toFun
    t :=
    ⟨a + (b - a) * (t : ℝ), by
      have hab : 0 ≤ b - a := sub_nonneg.mpr ab
      have h0 := mul_nonneg hab t.property.1
      have h1 := mul_le_mul_of_nonneg_left t.property.2 hab
      constructor <;> linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtypeVal)

/-- Reads a rescaled sample as a continuous path and uses zero for discontinuous samples. -/
def nativePolygonalLimitPath {Ω d : Type*} {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → d → ℝ) (ω : Ω) : C(NativePolygonalClock, d → ℝ) := by
  classical
    exact
    if h : Continuous (fun t ↦ X (nativePolygonalPhysicalClock ab t) ω) then
      ⟨fun t ↦ X (nativePolygonalPhysicalClock ab t) ω, h⟩
    else 0

/-- Projects the initial point of a real path to the torus and records its increments. -/
def nativePhysicalTorusPath {d : ℕ} (period : Fin d → ℝ)
    (p : C(NativePolygonalClock, Fin d → ℝ)) : TorusLiftedPath period :=
  (liftedPathTorusQuotient period (p 0),
    ⟨⟨fun r ↦ p r - p 0, p.continuous.sub continuous_const⟩, sub_self _⟩)

/-- Extracts the lifted torus path from each sample of the weak process on a window. -/
def nativeWeakPhysicalWindowPath {Ω : Type*} {d : ℕ} {a b : ℝ} (period : Fin d → ℝ)
    (ab : a ≤ b) (X : Icc a b → Ω → Fin d → ℝ) : Ω → TorusLiftedPath period :=
  nativePhysicalTorusPath period ∘ nativePolygonalLimitPath ab X

namespace Bridge

universe u_3 u_4

/-- Represents a real vector process indexed by nonnegative time and sample. -/
abbrev Field (Ω : Type u_3) (ι : Type u_4) :=
  ℝ≥0 → Ω → ι → ℝ

/-- Gives the real coordinate space of dimension `d`. -/
abbrev State (d : ℕ) :=
  Fin d → ℝ

/-- Gives the real square matrices acting on the coordinate space. -/
abbrev Mat (d : ℕ) :=
  Matrix (Fin d) (Fin d) ℝ

section Window
variable {Ω : Type*} {d : ℕ}

/-- Restricts the vector process to the closed time interval from zero to `T`. -/
def onWindow (T : ℝ≥0) (X : Field Ω (Fin d)) := fun t : Icc (0 : ℝ) (T : ℝ) =>
  X (closedWindowNNReal t)

end Window

section Operator
variable {d : ℕ}

/-- Evaluates the Fréchet derivative in the chosen coordinate direction. -/
def partialAt (i : Fin d) (f : State d → ℝ) (x : State d) :=
  fderiv ℝ f x (Pi.single i 1)

/-- Applies the density-weighted divergence-form generator with the signed current term. -/
def generator (ρ : State d → ℝ) (M : State d → Mat d) (v : State d → State d)
    (s : NativeCurrentSign) (f : State d → ℝ) (x : State d) :=
  (ρ x)⁻¹ * ∑ j, ∑ i, partialAt i (fun y => (ρ y * M y i j) * partialAt j f y) x +
    s.value * ∑ j, v x j * partialAt j f x

/-- Bundles the periodic density, diffusion matrix, and current with their regularity and
positivity. -/
structure Fields (p : State d) where
  /-- Gives the positive periodic density in the generator. -/
  ρ : State d → ℝ
  /-- Gives the positive definite periodic diffusion matrix in the generator. -/
  M : State d → Mat d
  /-- Gives the periodic current velocity in the signed generator term. -/
  v : State d → State d
  pp : ∀ i, 0 < p i
  rp : ∀ x, 0 < ρ x
  rc : ContDiff ℝ 2 ρ
  mc : ∀ i j, ContDiff ℝ 2 fun x => M x i j
  vc : ∀ i, ContDiff ℝ 1 fun x => v x i
  mp : ∀ x, (M x).PosDef
  rper : ∀ x z, ρ (x + nativeRectPeriod p z) = ρ x
  mper : ∀ x z, M (x + nativeRectPeriod p z) = M x
  vper : ∀ x z, v (x + nativeRectPeriod p z) = v x

end Operator

namespace Circle

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} {p : State d}

/-- Requires an adapted continuous process to solve the martingale problem for smooth periodic
tests. -/
structure Periodic (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : Field Ω (Fin d))
    (D : Fields p) (s : NativeCurrentSign) : Prop where
  ad : ∀ t, Measurable[F t] (X t)
  cont : ∀ ω, Continuous (fun t => X t ω)
  dynkin :
    ∀ f,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        (∀ x m, f (x + nativeRectPeriod p m) = f x) →
          Martingale
            (fun t ω =>
              f (X t ω) - ∫ u in (0 : ℝ)..(t : ℝ), generator D.ρ D.M D.v s f (X u.toNNReal ω))
            F P

end Circle
end Bridge
end Path
end IntervalScopes

open _root_.C201.AppendixB.Path Path.Bridge

section WindowBinding
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (period : Fin d → ℝ)

/-- Binds the weak window almost surely to the trajectory's initial torus point and real
increments. -/
def NativeWeakTrajectoryWindowBinding (μ : Measure Ω) (ξ : Ω → TorusLiftedTrajectory period)
    (h : ℝ≥0) (X : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ) : Prop :=
  ∀ᵐ ω ∂μ,
    liftedPathTorusQuotient period (X ⟨0, left_mem_Icc.2 (NNReal.coe_nonneg h)⟩ ω) = (ξ ω).1 ∧
      ∀ t, X t ω - X ⟨0, left_mem_Icc.2 (NNReal.coe_nonneg h)⟩ ω = (ξ ω).2.val (t : ℝ).toNNReal

end WindowBinding

open scoped ContDiff

/-- Bundles a stationary midpoint-Markov law with forward and reversed generator realizations. -/
structure GeneratorLaw (Ω : Type*) [mΩ : MeasurableSpace Ω] {d : ℕ} (p : State d)
    (vis : Fin d) where
  /-- Gives the periodic fields used by both signed generators. -/
  D : Fields p
  /-- Gives the probability measure on the common sample space. -/
  P : ProbabilityMeasure Ω
  angle : p vis = 2 * Real.pi
  /-- Assigns each sample its initial torus point and continuous lifted trajectory. -/
  ξ : Ω → TorusLiftedTrajectory p
  meas : Measurable ξ
  stat : TorusLiftedStationary p ((P : Measure Ω).map ξ)
  markov :
    ∀ h : ℝ≥0,
      0 < h → TorusPathMarkovAtMidpoint p (torusDurationLaw p ((P : Measure Ω).map ξ) h)
  /-- Gives the filtration for the forward generator realization. -/
  F : Filtration ℝ≥0 mΩ
  /-- Gives the filtration for the reversed generator realization. -/
  G : Filtration ℝ≥0 mΩ
  /-- Gives the real vector process that realizes the forward generator. -/
  X : Field Ω (Fin d)
  /-- Gives the real vector process whose windows realize the reversed path laws. -/
  Y : Field Ω (Fin d)
  forward : Bridge.Circle.Periodic F (P : Measure Ω) X D .forward
  backward : Bridge.Circle.Periodic G (P : Measure Ω) Y D .reversed
  bind : ∀ h, NativeWeakTrajectoryWindowBinding p (P : Measure Ω) ξ h (onWindow h X)
  reverse :
    ∀ h : ℝ≥0,
      (P : Measure Ω).map (nativeWeakPhysicalWindowPath p h.coe_nonneg (onWindow h Y)) =
        (torusDurationLaw p ((P : Measure Ω).map ξ) h).map (reverseTorusLiftedPath p)

namespace GeneratorLaw

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {p : State d} {vis : Fin d}
  (A : GeneratorLaw Ω p vis)

/-- Pushes the probability measure to the space of lifted torus trajectories. -/
abbrev law :=
  (A.P : Measure Ω).map A.ξ

instance prob : IsProbabilityMeasure A.law :=
  (Measure.isProbabilityMeasure_map_iff A.meas.aemeasurable).2 inferInstance

/-- Averages the visible diagonal entry of the diffusion matrix at time zero. -/
def m :=
  ∫ a, A.D.M (A.X 0 a) vis vis ∂(A.P : Measure Ω)

/-- Averages the current's quadratic form under the inverse diffusion matrix at time zero. -/
def σ :=
  ∫ a,
    dotProduct (A.D.v (A.X 0 a))
      ((A.D.M (A.X 0 a))⁻¹.mulVec (A.D.v (A.X 0 a))) ∂(A.P : Measure Ω)

/-- Gives the law's exponential-clock cosine correlation at a specified harmonic. -/
def C (n : ℕ) :=
  torusDurationClockCorrelation p vis A.law n

/-- Requires smooth fields, divergence-free density-weighted current, and the normalized
initial density. -/
structure Regular : Prop where
  density : ContDiff ℝ ∞ A.D.ρ
  matrix : ∀ i j, ContDiff ℝ ∞ fun x => A.D.M x i j
  current : ∀ i, ContDiff ℝ ∞ fun x => A.D.v x i
  divergence :
    ∀ x,
      (∑ i,
          deriv
            (fun t : ℝ =>
              let z := x + t • (Pi.single i 1 : State d)
              A.D.ρ z * A.D.v z i)
            0) =
        0
  initial :
    ∃ (η : Measure (LiftedPathTorus p)) (ρ : LiftedPathTorus p → ℝ),
      IsProbabilityMeasure η ∧
        η.IsAddLeftInvariant ∧
          Continuous ρ ∧
            (∀ x, ρ (liftedPathTorusQuotient p x) = A.D.ρ x) ∧
              (∫ x, ρ x ∂η) = 1 ∧
                ∀ g : LiftedPathTorus p → ℝ,
                  Measurable g → (∫ a, g (A.ξ a).1 ∂(A.P : Measure Ω)) = ∫ q, ρ q * g q ∂η

end GeneratorLaw

/-! ## The excursion frontier and the prescribed-observation price -/

/-- Extends the ratio of the tilt to its hyperbolic tangent to value one at zero. -/
def frontierTilt (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / Real.tanh u

/-- Gives the tilt factor times the normalized cosine deficit for an excursion. -/
def frontierMoment (n : ℕ) (l u : ℝ) : ℝ :=
  frontierTilt u * (2 * (1 - Real.cos ((n : ℝ) * l)) / l ^ 2)

/-- Gives the excursion energy as four times the square of tilt over length. -/
def frontierEnergy (l u : ℝ) : ℝ :=
  4 * u ^ 2 / l ^ 2

/-- Indexes the zero, Brownian, and bounded-length excursion generators of the frontier. -/
inductive FrontierGenerator
  | null
  | brownian
  |
  excursion (l u : ℝ) (length_pos : 0 < l) (length_le_pi : l ≤ Real.pi) (tilt_nonneg : 0 ≤ u)

/-- Stores two harmonic moments and an energy as a triple of real numbers. -/
abbrev FrontierTriple :=
  ℝ × ℝ × ℝ

/-- Assigns each frontier generator its two harmonic moments and energy. -/
def frontierVector : FrontierGenerator → FrontierTriple
  | .null => (0, 0, 0)
  | .brownian => (1, 4, 0)
  | .excursion l u _ _ _ => (frontierMoment 1 l u, frontierMoment 2 l u, frontierEnergy l u)

/-- Closes the convex hull of the upward energy rays through the generator vectors. -/
def frontierEpigraph : Set FrontierTriple :=
  closedConvexHull ℝ
    {x |
      ∃ g : FrontierGenerator,
        x.1 = (frontierVector g).1 ∧
          x.2.1 = (frontierVector g).2.1 ∧ (frontierVector g).2.2 ≤ x.2.2}

/-- Takes the infimum of nonnegative energies on the epigraph slice at moments `(1, r)`. -/
def lowerFrontier (r : ℝ) : ℝ≥0∞ :=
  ⨅ e : { e : ℝ // (1, r, e) ∈ frontierEpigraph }, ENNReal.ofReal e

namespace Selector

/-- Gives the real coordinate plane for the two measured correlations. -/
abbrev Plane :=
  ℝ × ℝ

namespace Common.Restart.Actual

/-- Gives the three witness periods with visible period twice pi and unit auxiliary periods. -/
def p : Fin 3 → ℝ :=
  ![2 * Real.pi, 1, 1]

end Common.Restart.Actual
end Selector

open Selector Selector.Common Selector.Common.Restart

/-- Collects the entropy-to-mobility ratios of regular laws with the prescribed mobility and
correlations. -/
def compatibleRates (b : ℝ) (T : Plane) : Set ℝ :=
  {e |
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (d : ℕ) (p : State d) (vis : Fin d) (A :
      GeneratorLaw Ω p vis), A.Regular ∧ A.m = b ∧ A.C 1 = T.1 ∧ A.C 2 = T.2 ∧ e = A.σ / A.m}

/-- Takes the infimum of the rates compatible with the prescribed mobility and two
correlations. -/
def compatiblePrice (b : ℝ) (T : Plane) :=
  sInf (compatibleRates b T)

end C201.AppendixB
