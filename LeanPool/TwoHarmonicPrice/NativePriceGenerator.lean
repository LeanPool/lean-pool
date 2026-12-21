/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativeAppendixBSharp
public import LeanPool.TwoHarmonicPrice.NativePhysicalReversal

/-! # Native Price Generator -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

namespace GeneratorLaw
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {p : State d} {vis : Fin d}
  (A : GeneratorLaw Ω p vis)

/-- The bilateral formulation automatically supplies the reversal binding. -/
def bilateral {Z : Bilateral Ω d} {P : ProbabilityMeasure Ω} {F G : Filtration ℝ≥0 mΩ}
    {D : Fields p} (u : Z.PeriodicModel P D vis F G) : GeneratorLaw Ω p vis :=
  ⟨D, P, u.angle, Z.seg p 0, Z.measurable_seg _ _, u.stat.stationary, u.markov, F, G, Z.ray 0,
    Z.backward.ray 0, u.pos, u.neg, Z.bind _ _, u.stat.reverse⟩

theorem weak (L : A.D.Factor) :
    ∃ J : NativeStationarySignedWeakTorus Ω Ω (Fin d) p vis,
      J.law = A.law ∧ J.coefficients = A.D.weak L := by
  choose f hf using A.forward.window L
  choose g hg using A.backward.window L
  exact
    ⟨⟨A.angle, A.D.weak L, A.P, A.P, A.ξ, A.meas, A.stat, A.markov, fun h _ => f h, fun h _ =>
        g h, fun h _ => by rw [hf]; exact A.bind _, fun h _ => by rw [hg]; exact A.reverse h⟩,
      rfl, rfl⟩
end GeneratorLaw

end C201.AppendixB
