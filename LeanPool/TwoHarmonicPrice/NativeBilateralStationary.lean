/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeBilateralLift

/-! # Native Bilateral Stationary -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : ProbabilityMeasure Ω}
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {p : State d} {D : Fields p}

namespace Bilateral
variable {Z : Bilateral Ω d} {vis : Fin d} {G : Filtration ℝ≥0 mΩ}
/-- The pushforward law of the torus start and lifted increments at time zero. -/
abbrev law (Z : Bilateral Ω d) (p : State d) (P : ProbabilityMeasure Ω) :=
  (P : Measure Ω).map (Z.seg p 0)

/-- Requires every real starting time to induce the same forward-segment law. -/
def Stationary (Z : Bilateral Ω d) (p : State d) (P : ProbabilityMeasure Ω) :=
  ∀ a : ℝ, (P : Measure Ω).map (Z.seg p a) = Z.law p P

theorem Stationary.stationary (u : Z.Stationary p P) : TorusLiftedStationary p (Z.law p P) := by
  intro a
  rw [law,
    Measure.map_map (continuous_torusTrajectoryShift p a).measurable (Z.measurable_seg _ _),
    Z.shift_seg]
  exact u a

theorem Stationary.reverse (u : Z.Stationary p P) (h : ℝ≥0) :
    (P : Measure Ω).map
        (nativeWeakPhysicalWindowPath p h.coe_nonneg (onWindow h (Z.backward.ray 0))) =
      (torusDurationLaw p (Z.law p P) h).map (reverseTorusLiftedPath p) := by
  have c : ∀ ω, Continuous (onWindow h (Z.backward.ray 0) · ω) := fun ω =>
    (Z.backward.cont ω).comp
      (continuous_const.add (NNReal.continuous_coe.comp (continuous_closedWindowNNReal h)))
  rw [Measure.map_congr
      (nativeWeakPhysicalWindowPath_eq_torusTrajectoryWindow p _ _ _ (ae_of_all _ c)
        (Z.backward.bind p _ h)),
    Z.reverse_seg, torusDurationLaw, ← u (-(h : ℝ)),
    Measure.map_map (measurable_torusTrajectoryWindow p _ _) (Z.measurable_seg _ _),
    Measure.map_map (measurable_reverseTorusLiftedPath p)
      ((measurable_torusTrajectoryWindow p _ _).comp (Z.measurable_seg _ _))]

/-- Both signed tests are applied to rays of the same sample at the same origin. -/
structure Model (Z : Bilateral Ω d) (P : ProbabilityMeasure Ω) (D : Fields p) (vis : Fin d)
    (F G : Filtration ℝ≥0 mΩ) : Prop where
  angle : p vis = 2 * Real.pi
  stat : Z.Stationary p P
  markov : ∀ h : ℝ≥0, 0 < h → TorusPathMarkovAtMidpoint p (torusDurationLaw p (Z.law p P) h)
  pos : Solves F (P : Measure Ω) (Z.ray 0) D .forward
  neg : Solves G (P : Measure Ω) (Z.backward.ray 0) D .reversed

theorem Model.realize (u : Z.Model P D vis F G) (L : D.Factor) :
    ∃ J : NativeStationarySignedWeakTorus Ω Ω (Fin d) p vis,
      J.law = Z.law p P ∧ J.coefficients = D.weak L := by
  choose f hf using u.pos.window L
  choose g hg using u.neg.window L
  exact
    ⟨⟨u.angle, D.weak L, P, P, Z.seg p 0, Z.measurable_seg _ _, u.stat.stationary, u.markov,
        fun h _ => f h, fun h _ => g h, fun h _ => by rw [hf]; exact Z.bind _ _ _, fun h _ =>
        by rw [hg]; exact u.stat.reverse h⟩,
      rfl, rfl⟩

end Bilateral
end Bridge
end C201.AppendixB.Path
