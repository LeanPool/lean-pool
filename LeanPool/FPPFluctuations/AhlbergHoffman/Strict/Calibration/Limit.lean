/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Tightness
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.BoxAverage

/-! # The stationary dominated cocycle on the weak-limit extension

Only finite-coordinate closed constraints are passed through the weak limit; passage-time
domination follows afterwards by taking the infimum over all finite walks.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

/-- Read the increment from `x` to `y` in a calibration state. -/
def increment (ξ : State) (x y : ℤ × ℤ) : ℝ := ξ (incrementIndex x y)

/-- Sum the state's edge weights along the darts of a walk. -/
def stateWalkCost (ξ : State) {x y : ℤ × ℤ} (path : grid.Walk x y) : ℝ :=
  (path.darts.map fun d => ξ (weightIndex ⟨d.edge, d.edge_mem⟩)).sum

theorem continuous_stateWalkCost {x y : ℤ × ℤ} (path : grid.Walk x y) :
    Continuous (fun ξ => stateWalkCost ξ path) :=
  continuous_list_sum _ fun _ _ => continuous_apply _

theorem stateWalkCost_finiteState (h : Plane →L[ℝ] ℝ) (n : ℕ)
    (z : ℤ × ℤ) (ω : Config) {x y : ℤ × ℤ} (path : grid.Walk x y) :
    stateWalkCost (finiteState h n z ω) path = (walkCost (Shape.shift z ω) path : ℝ) := by
  rw [stateWalkCost, walkCost, NNReal.coe_list_sum, List.map_map]
  rfl

theorem walkCost_environment {ξ : State} (hξ : ∀ e, 0 ≤ ξ (weightIndex e))
    {x y : ℤ × ℤ} (path : grid.Walk x y) :
    (walkCost (environment ξ) path : ℝ) = stateWalkCost ξ path := by
  rw [walkCost, NNReal.coe_list_sum, List.map_map, stateWalkCost]
  congr 1
  apply List.map_congr_left
  intro d _
  exact Real.coe_toNNReal _ (hξ _)

theorem abs_increment_le_passageTime {ξ : State} (hξ : ∀ e, 0 ≤ ξ (weightIndex e))
    {x y : ℤ × ℤ} (hb : ∀ path : grid.Walk x y,
      |increment ξ x y| ≤ stateWalkCost ξ path) :
    |increment ξ x y| ≤ (passageTime (environment ξ) x y : ℝ) := by
  have : Nonempty (grid.Walk x y) :=
    (CurvatureVariance.Infra.FPP.nonempty_walk (Bridge.toVertex x) (Bridge.toVertex y)).map
      (Bridge.walkEquiv x y).symm
  have h : Real.toNNReal |increment ξ x y| ≤ passageTime (environment ξ) x y := by
    apply le_ciInf
    intro path
    apply Real.toNNReal_le_iff_le_coe.2
    rw [walkCost_environment hξ]
    exact hb path
  exact Real.toNNReal_le_iff_le_coe.1 h

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {h : Plane →L[ℝ] ℝ} {ν : ProbabilityMeasure State} {φ : ℕ → ℕ}

theorem measurePreserving_environment
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hν : Tendsto (fun k => averagedProbability h P (φ k)) atTop (𝓝 ν)) :
    MeasurePreserving environment (ν : Measure State) P := by
  refine ⟨continuous_environment.measurable, ?_⟩
  have he := WeakLimit.map_eq_of_tendsto hν continuous_environment
    (κ := ⟨P, inferInstance⟩) (fun k => by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact map_environment_averagedLaw hPF h (φ k))
  have hc := congrArg (fun m : ProbabilityMeasure Config => (m : Measure Config)) he
  simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using hc

theorem measurePreserving_shiftState (hφ : StrictMono φ)
    (hν : Tendsto (fun k => averagedProbability h P (φ k)) atTop (𝓝 ν)) (u : ℤ × ℤ) :
    MeasurePreserving (shiftState u) (ν : Measure State) (ν : Measure State) := by
  refine ⟨(continuous_shiftState u).measurable, ?_⟩
  have he := WeakLimit.map_eq_self_of_tendsto hν (continuous_shiftState u)
    ((tendsto_boxTranslationError (translationRadius u)).comp hφ.tendsto_atTop)
    (fun k A hA => averagedLaw_shift_le h P (φ k) u hA)
  have hc := congrArg (fun m : ProbabilityMeasure State => (m : Measure State)) he
  simpa only [ProbabilityMeasure.toMeasure_map] using hc

theorem ae_limit_constraints
    (hν : Tendsto (fun k => averagedProbability h P (φ k)) atTop (𝓝 ν)) :
    ∀ᵐ ξ ∂(ν : Measure State), (∀ e, 0 ≤ ξ (weightIndex e)) ∧
      (∀ x y z, increment ξ x z = increment ξ x y + increment ξ y z) ∧
      ∀ x y, |increment ξ x y| ≤ (passageTime (environment ξ) x y : ℝ) := by
  have h1 := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun e : Edge => {ξ : State | 0 ≤ ξ (weightIndex e)})
    (fun _ => isClosed_le continuous_const (continuous_apply _))
    (fun _ => Eventually.of_forall fun k => averagedLaw_eq_one_of_forall h P (φ k)
      (isClosed_le continuous_const (continuous_apply _)).measurableSet
      fun z _ ω => NNReal.coe_nonneg _)
  have hc2 : ∀ q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), IsClosed
      {ξ : State | increment ξ q.1 q.2.2 =
        increment ξ q.1 q.2.1 + increment ξ q.2.1 q.2.2} := fun q =>
    isClosed_eq (continuous_apply _) ((continuous_apply (incrementIndex q.1 q.2.1)).add
      (continuous_apply (incrementIndex q.2.1 q.2.2)))
  have h2 := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) => {ξ : State |
      increment ξ q.1 q.2.2 = increment ξ q.1 q.2.1 + increment ξ q.2.1 q.2.2}) hc2
    (fun q => Eventually.of_forall fun k => averagedLaw_eq_one_of_forall h P (φ k)
      (hc2 q).measurableSet fun z _ ω => by
        simp only [mem_ofPred_eq, increment, incrementIndex, finiteState]
        ring)
  have h3 := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun q : Σ (x : ℤ × ℤ) (y : ℤ × ℤ), grid.Walk x y =>
      {ξ : State | |increment ξ q.1 q.2.1| ≤ stateWalkCost ξ q.2.2})
    (fun q => isClosed_le ((continuous_apply _).abs) (continuous_stateWalkCost _))
    (fun q => Eventually.of_forall fun k => averagedLaw_eq_one_of_forall h P (φ k)
      (isClosed_le ((continuous_apply _).abs) (continuous_stateWalkCost _)).measurableSet
      fun z _ ω => by
        rw [mem_ofPred_eq, stateWalkCost_finiteState]
        exact (abs_finiteState_le h (φ k) z ω (.inr (q.1, q.2.1))).trans
          (by exact_mod_cast Glue.passageTime_le (Shape.shift z ω) q.2.2))
  filter_upwards [h1, h2, h3] with ξ h1 h2 h3
  exact ⟨h1, fun x y z => h2 (x, y, z), fun x y =>
    abs_increment_le_passageTime h1 (fun path => h3 ⟨x, y, path⟩)⟩

end AhlbergHoffman.Strict.Calibration
