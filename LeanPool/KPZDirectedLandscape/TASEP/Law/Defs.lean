/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Attempt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.List.OfFn

/-!
# The finite TASEP transition law

The rate-one right-attempt clocks of MQR §2 give a Poisson count with rate
parameter `N * t` and, conditional on that count, independent uniform labels.
Applying the exclusion rule at each attempt gives the terminal configuration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

/-- The uniform distribution of one attempted update label. -/
noncomputable def attemptLabelMeasure (N : ℕ) : Measure (Fin N) :=
  Measure.uniformOfFinset Finset.univ

instance (N : ℕ) [Nonempty (Fin N)] : IsProbabilityMeasure (attemptLabelMeasure N) := by
  refine ⟨?_⟩
  rw [attemptLabelMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  have hN : 0 < N := by
    simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin N))
  exact ENNReal.div_self (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)

open Classical in
/-- The transition law obtained by superposing the labelled attempt clocks. -/
noncomputable def law {N : ℕ} (t : ℝ≥0) (y : Config N) : Measure (Config N) := by
  classical
  exact if h : 0 < N then
    letI : Nonempty (Fin N) := ⟨⟨0, h⟩⟩
    Measure.sum fun k : ℕ =>
      poissonMeasure ((N : ℝ≥0) * t) {k} •
        (Measure.pi fun _ : Fin k => attemptLabelMeasure N).map
          (fun labels => (List.ofFn labels).foldl attempt y)
  else Measure.dirac y

end KPZDirectedLandscape.TASEP
