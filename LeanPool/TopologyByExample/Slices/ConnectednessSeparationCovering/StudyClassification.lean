/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage
public import LeanPool.TopologyByExample.Slices.SparseDecision

/-!
Generated classification and cardinality bounds for an ordered property study.
Unresolved means absent from the listed witnesses, not open in the literature.

The generator was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/
-- Generated expressions and proof tables are not manually line-wrapped.
-- Exhaustive finite tables and case proofs can exceed the hand-written declaration limit.
@[expose] public section
namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Classification
universe u

theorem row_agreement (X : Type u) [TopologicalSpace X] :
    TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.studyRow X = fun i ↦ TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.topologyRow X (TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.projection i) := by
  funext i
  fin_cases i <;> rfl

theorem topology_cover (X : Type u) [TopologicalSpace X] :
    ∃ i, TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.studyRow X = TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.candidates i := by
  obtain ⟨i, hi⟩ := TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.topology_coverage X
  exact ⟨i, (row_agreement X).trans hi⟩

theorem cover (r : Fin 30 → Bool) (hr : r ∈ TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.realisedRows) :
    ∃ i, r = TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.candidates i := by
  obtain ⟨X, t, hx⟩ := hr
  let : TopologicalSpace X := t
  obtain ⟨i, hi⟩ := TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.topology_coverage X
  exact ⟨i, hx.symm.trans ((row_agreement X).trans hi)⟩

theorem upper_bound : TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.realisedRows.ncard ≤ 1467 :=
  TopologyByExample.Slices.Sparse.ncard_le_of_cover _ TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.candidates cover

theorem bounds : TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.realisedRows.ncard ∈ Set.Icc 1448 1467 :=
  ⟨TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.lower_bound, upper_bound⟩

/-- Classify an assignment using the selected witnesses and the exhaustive candidate cover. -/
def classify (r : Fin 30 → Bool) : TopologyByExample.Slices.Sparse.Outcome 1448 1467 :=
  TopologyByExample.Slices.Sparse.classify TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.witnessRows TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.candidates r

theorem classify_correct (r : Fin 30 → Bool) :
    TopologyByExample.Slices.Sparse.Outcome.Correct TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.realisedRows
      TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.witnessRows TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates.candidates r (classify r) :=
  TopologyByExample.Slices.Sparse.classify_correct _ _ _ TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.witnessRows_realised cover r

end TopologyByExample.Slices.ConnectednessSeparationCovering.Classification
