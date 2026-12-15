/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedInputLaw
public import LeanPool.C173.C173PhysicalActionVariables

/-! # C173 Native Homogeneous Likelihood -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {T : ℝ}

/-- Equation (19) on the native graph state path. The density uses the
unchanged full harmonic reference, Gibbs normalizer, force and endpoints. -/
theorem homogeneous_graph_full_likelihood [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H) :
    P'.map (target.stateSegment H) =
      (P.map (path.stateSegment H)).withDensity (fun p ↦ ENNReal.ofReal
        (statePathWeight (NNReal.coe_nonneg H) (harmonicGraphMatrix G α κ) T u p)) := by
  apply homogeneous_graph_likelihood_of_stopped_input G hα hκ hu hT path target hH
  intro R
  exact native_stopped_input_hasLaw path target (a := α/2) (by positivity) hu
    (by positivity : 0 < ((R + 1 : ℕ) : ℝ)) hT (harmonicGraphMatrix_coercive G α hκ) hH

/-- The corresponding exact density on the unweighted scalar observation
path. The conditional kernel belongs to the same harmonic reference. -/
theorem homogeneous_graph_observed_likelihood [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H) :
    let Q := P.map (path.stateSegment H)
    let r := fun p ↦ ENNReal.ofReal
      (statePathWeight (NNReal.coe_nonneg H) (harmonicGraphMatrix G α κ) T u p)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    (P'.map (target.stateSegment H)).map obs =
      (Q.map obs).withDensity (fun v ↦ ∫⁻ x, r x ∂condDistrib id obs Q v) := by
  dsimp only
  exact Call16.observed_of_full_likelihood
    (ENNReal.measurable_ofReal.comp (continuous_statePathWeight _ _ _ _).measurable)
    (homogeneous_graph_full_likelihood G hα hκ hu hT path target hH)

end
end C173
