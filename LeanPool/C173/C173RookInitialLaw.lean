/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyObservedLikelihood
public import LeanPool.C173.C173StaticEq30Final

/-! # Theorem 5: the exact native date-zero marginal of the scalar window -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal

namespace C173.RookPath
open Pathwise RootDensity Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Evaluation of the actual scalar continuous observation at time zero. -/
def readInitial (H : ℝ≥0) (y : Call34.BrightPath H) : ℝ :=
  y ⟨0,⟨le_rfl,H.coe_nonneg⟩⟩

/-- Evaluation at time zero is measurable on the original observed Borel path. -/
theorem measurable_readInitial (H : ℝ≥0) : Measurable (readInitial H) :=
  ContinuousMap.measurable_eval _

/-- An actual native graph window has precisely its original scalar Gibbs
start as the date-zero marginal, at any physical quartic coupling carried
by the witness. This identifies the observed window’s initial law with the
stationary scalar law used in the manuscript’s comparison. -/
theorem native_window_initial_law (G : PairGraph) {α κ T u : ℝ}
    (R : GibbsQuarticPath P (pairStiffness G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H) :
    (homogeneousObservedLaw (H := H) R).map (readInitial H) =
      actualStaticObservedLaw G α κ T u := by
  let t : Horizon (H : ℝ) := ⟨0,⟨le_rfl,H.coe_nonneg⟩⟩
  let obs := Call34.observe (ι := Site) (H := (H : ℝ))
  have hObs : Measurable obs := (ContinuousMap.continuous_postcomp _).measurable
  have hRead : Measurable (initialBright : (Site → ℝ) → ℝ) := by
    unfold initialBright
    fun_prop
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hX := R.stateSegment_aemeasurable hHp
  change ((P.map (R.stateSegment H)).map obs).map (readInitial H) =
    (gibbsMeasure (fun _ ↦ u) 0 (pairStiffness G α κ) T).map initialBright
  rw [Measure.map_map (measurable_readInitial H) hObs,
    AEMeasurable.map_map_of_aemeasurable ((measurable_readInitial H).comp hObs).aemeasurable hX,
    ← R.state_initial.map_eq,
    AEMeasurable.map_map_of_aemeasurable hRead.aemeasurable R.state_initial.aemeasurable]
  apply Measure.map_congr
  filter_upwards [R.stateSegment_ae_extend hHp] with w hw
  have he := hw 0 t.property
  have hzero : (0 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨le_rfl,hHp.le⟩
  simp only [extendPath, projIcc_of_mem hHp.le hzero] at he
  change initialBright (R.stateSegment H w t) = initialBright (R.state 0 w)
  exact congrArg initialBright he

/-- The actual harmonic path reference has the precise stationary normal
date-zero marginal used by the printed Hermite contrast. -/
theorem native_window_initial_reference (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    {H : ℝ≥0} (hH : 0 < H) :
    (homogeneousObservedLaw (H := H) R).map (readInitial H) = staticReference α T := by
  have h := native_window_initial_law G (u := 0) R hH
  change (homogeneousObservedLaw (H := H) R).map (readInitial H) =
    observedReference G α κ T at h
  exact h.trans (observedReference_eq_gaussian G hα hκ hT)

end C173.RookPath
