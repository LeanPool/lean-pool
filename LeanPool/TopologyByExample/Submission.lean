/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.StudyClassification
meta import LeanPoolLinters.Challenge

/-! # Separation, connectedness and covering profiles -/

challenge_pair

open TopologyByExample.Slices
open TopologyByExample.Slices.ConnectednessSeparationCovering

public theorem problem_bounds : Witnesses.realisedRows.ncard ∈ Set.Icc 1448 1467 :=
  Classification.bounds

public theorem problem_classify_correct : ∀ r : Fin 30 → Bool,
    Sparse.Outcome.Correct Witnesses.realisedRows Witnesses.witnessRows Candidates.candidates r
      (Classification.classify r) :=
  Classification.classify_correct
