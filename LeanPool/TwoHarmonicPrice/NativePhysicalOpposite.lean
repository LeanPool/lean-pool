/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalForward

/-! # Native Physical Opposite -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

open _root_.C201.AppendixB.Path.Bridge
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

/-- Change only the signs of the horizontal currents. The noise, speed
function, probability and the two block diffusivities do not change. -/
def opposite : Recipe ι :=
  { R with J := -R.J }

theorem opp_v (x : State 3) (i : Fin 3) : (fields (opposite R)).v x i = -(fields R).v x i := by
  let q := projectPt (unpack x)
  change (opposite R).S.current (unpack x) (ix i) = -R.S.current (unpack x) (ix i)
  rw [Recipe.lift_v, R.lift_v]
  have neg : mixedFlux (R.rate q.2) (-R.J) = -mixedFlux (R.rate q.2) R.J := by
    simp [mixedFlux, Finset.sum_neg_distrib]
  change
    (R.π q)⁻¹ * selectorFlux (mixedFlux (R.rate q.2) (-R.J)) (ix i) =
      -((R.π q)⁻¹ * selectorFlux (mixedFlux (R.rate q.2) R.J) (ix i))
  rw [neg]
  cases ix i <;> simp [selectorFlux]

theorem opp_gen (f : State 3 → ℝ) (x : State 3) :
    generator (fields (opposite R)).ρ (fields (opposite R)).M (fields (opposite R)).v .forward
        f x =
      generator (fields R).ρ (fields R).M (fields R).v .reversed f x := by
  simp only [generator, opp_v, neg_mul, Finset.sum_neg_distrib,
    show NativeCurrentSign.forward.value = 1 from rfl,
    show NativeCurrentSign.reversed.value = -1 from rfl, one_mul]
  rfl

theorem minus (a : IsProbabilityMeasure R.ν) :
    Bridge.Circle.Periodic (filtration (opposite R)) R.ν (lift (opposite R)) (fields R)
      .reversed := by
  have u := forward (opposite R) a
  refine ⟨u.ad, u.cont, fun f c per => ?_⟩
  have v := u.dynkin f c per
  simp_rw [opp_gen] at v
  exact v

/-- Asserts that every reversed path window has the law of the opposite-current model. -/
def Reversal : Prop :=
  ∀ h : ℝ≥0,
    torusDurationLaw p (law (opposite R)) h =
      (torusDurationLaw p (law R) h).map (reverseTorusLiftedPath p)

end Actual
end C201.AppendixB.Selector.Common.Restart
