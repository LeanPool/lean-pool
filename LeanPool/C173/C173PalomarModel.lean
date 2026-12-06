/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.BrownianMotion.Basic

/-! The literal Gibbs-started quartic diffusion and scalar observation in C173. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal


namespace C173

variable {ι : Type*} [Fintype ι]

/-- The centered quartic potential of Eq. (2). -/
noncomputable def quarticPotential (g h : ι → ℝ) (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, K i j * x i * x j) / 2 + (∑ i, g i * x i ^ 4) / 4 + ∑ i, h i * x i

/-- The unnormalized Gibbs density from Section 2. -/
noncomputable def gibbsWeight (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-quarticPotential g h K x / T)

/-- The real Gibbs normalization. -/
noncomputable def gibbsNormalizer (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) : ℝ :=
  ∫ x, gibbsWeight g h K T x

/-- The normalized Gibbs law with respect to Lebesgue measure. -/
noncomputable def gibbsMeasure (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (gibbsWeight g h K T x / gibbsNormalizer g h K T)

namespace Pathwise

/-- The physical drift from Eq. (1). -/
noncomputable def drift (K : ι → ι → ℝ) (g h x : ι → ℝ) (i : ι) : ℝ :=
  -(∑ j, K i j * x j) - g i * x i ^ 3 - h i

end Pathwise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The additive Brownian forcing with amplitude √(2T). -/
noncomputable def additiveNoise (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ) (w : Ω) (s : ℝ) (i : ι) : ℝ :=
  Real.sqrt (2 * T) * W i s.toNNReal w

/-- The continuous adapted Gibbs-started realization in Eqs. (1)–(3). -/
structure GibbsQuarticPath (μ : Measure Ω) (K : ι → ι → ℝ) (g h : ι → ℝ) (T : ℝ) where
  /-- The Brownian driver indexed by spatial coordinate. -/
  noise : ι → ℝ≥0 → Ω → ℝ
  /-- The state after subtracting the additive Brownian forcing. -/
  shifted : Ω → ℝ → ι → ℝ
  brownian : ∀ i, IsPreBrownianReal (noise i) μ
  independentCoordinates : iIndepFun (fun i w t ↦ noise i t w) μ
  initial : HasLaw (fun w ↦ shifted w 0) (gibbsMeasure g h K T) μ
  /-- The sigma-algebra of events observable at each time. -/
  past : ℝ → MeasurableSpace Ω
  past_mono : MonotoneOn past (Ici 0)
  past_le : ∀ t, 0 ≤ t → past t ≤ (inferInstance : MeasurableSpace Ω)
  adapted : ∀ t, 0 ≤ t → Measurable[past t] (fun w ↦ shifted w t + additiveNoise noise T w t)
  future_independent : ∀ t, 0 ≤ t → ∀ s, 0 < s → Indep (past t)
    (MeasurableSpace.comap (fun w ↦ additiveNoise noise T w (t+s) - additiveNoise noise T w t)
      inferInstance) μ
  noise_joint : ∀ H, 0 < H →
    AEStronglyMeasurable (fun z : Ω × ℝ ↦ additiveNoise noise T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H)))
  state_joint : ∀ H, 0 < H →
    AEStronglyMeasurable (fun z : Ω × ℝ ↦ shifted z.1 z.2 + additiveNoise noise T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H)))
  pathwise : ∀ H, 0 < H → ∀ᵐ w ∂μ, ContinuousOn (additiveNoise noise T w) (Icc 0 H) ∧
    ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v ↦ shifted w v i)
      (Pathwise.drift K g h (shifted w s + additiveNoise noise T w s) i) s

namespace GibbsQuarticPath

variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- The physical state, including the additive forcing. -/
noncomputable def state (P : GibbsQuarticPath μ K g h T) (t : ℝ) (w : Ω) : ι → ℝ :=
  P.shifted w t + additiveNoise P.noise T w t

/-- The usual independent Brownian input to the initial Gibbs draw. -/
def InitialNoiseIndependent (P : GibbsQuarticPath μ K g h T) : Prop :=
  IndepFun (fun w ↦ P.shifted w 0) (fun w i t ↦ P.noise i t w) μ

end GibbsQuarticPath

namespace ObservedWords

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The calibrated unweighted scalar readout. -/
def scalarReadout (x : ι → ℝ) : ℝ := ∑ i, x i

/-- Equality of finite scalar observation laws on an interval. -/
def SameFiniteLawsOn (μ : Measure Ω) (ν : Measure Ω')
    (Y : ℝ → Ω → ℝ) (Y' : ℝ → Ω' → ℝ) (I : Set ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ I) →
    ∃ law : Measure (Fin n → ℝ),
      HasLaw (fun w i ↦ Y (t i) w) law μ ∧ HasLaw (fun w i ↦ Y' (t i) w) law ν

end ObservedWords

open ObservedWords

/-- Stationarity of the scalar observation under a common time shift. -/
def StationaryObservation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℝ → Ω → ℝ) : Prop :=
  ∀ a, 0 ≤ a → SameFiniteLawsOn μ μ (fun t w ↦ Y (t+a) w) Y (Ici 0)

end C173
