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
# Realizable profiles of separation, connectedness and covering properties

The unresolved cases are the candidates absent from the certified witness table. The upstream
certificate generator was written by Codex under the direction of David R. MacIver.
-/

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Classification

universe u

/-- The witness table uses the selected coordinates of the candidate theory in the same order. -/
theorem row_agreement (X : Type u) [TopologicalSpace X] :
    Witnesses.studyRow X = fun i ↦ Candidates.topologyRow X (Candidates.projection i) := by
  funext i
  fin_cases i <;> rfl

/-- The profile of each topological space occurs in the candidate table. -/
theorem topology_cover (X : Type u) [TopologicalSpace X] :
    ∃ i, Witnesses.studyRow X = Candidates.candidates i := by
  obtain ⟨i, hi⟩ := Candidates.topology_coverage X
  exact ⟨i, (row_agreement X).trans hi⟩

/-- Every realizable row occurs in the candidate table. -/
theorem cover (r : Fin 30 → Bool) (hr : r ∈ Witnesses.realisedRows) :
    ∃ i, r = Candidates.candidates i := by
  obtain ⟨X, t, hx⟩ := hr
  let : TopologicalSpace X := t
  obtain ⟨i, hi⟩ := Candidates.topology_coverage X
  exact ⟨i, hx.symm.trans ((row_agreement X).trans hi)⟩

/-- There are at most 1,467 realizable profiles. -/
theorem upper_bound : Witnesses.realisedRows.ncard ≤ 1467 :=
  Sparse.ncard_le_of_cover _ Candidates.candidates cover

/-- There are between 1,448 and 1,467 realizable profiles. -/
theorem bounds : Witnesses.realisedRows.ncard ∈ Set.Icc 1448 1467 :=
  ⟨Witnesses.lower_bound, upper_bound⟩

/-- Classify a profile using the witnesses and the exhaustive candidate cover. -/
@[irreducible] def classify (r : Fin 30 → Bool) : Sparse.Outcome 1448 1467 :=
  Sparse.classify Witnesses.witnessRows Candidates.candidates r

/-- The classifier gives a witness, an exclusion proof, or a remaining candidate with its index. -/
theorem classify_correct (r : Fin 30 → Bool) :
    Sparse.Outcome.Correct Witnesses.realisedRows Witnesses.witnessRows Candidates.candidates r
      (classify r) := by
  unfold classify
  with_reducible
    exact Sparse.classify_correct Witnesses.realisedRows Witnesses.witnessRows Candidates.candidates
      Witnesses.witnessRows_realised cover r

end TopologyByExample.Slices.ConnectednessSeparationCovering.Classification
