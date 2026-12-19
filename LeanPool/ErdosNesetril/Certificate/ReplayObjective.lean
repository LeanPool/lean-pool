/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluing
public import LeanPool.ErdosNesetril.Certificate.ReplaySparse

/-! The linear objective from Lemma 3.4(iv), with numeric gluing inputs and
kernel-checkable sparse accumulation. -/

@[expose] public section

namespace EN.Certificate

/-- Extract the labelled patterns from the loss calculation before
canonicalizing or combining any repeated terms. -/
def replayObjectiveInputs : List ((Fin 6 × ReplayLabel) × ℚ) :=
  objectiveRecipe.map fun (p, c) => ((p.1, ReplayLabel.ofLabel p.2.data), c)

/-- Compute the canonical key of each term of the objective. -/
def replayObjectiveKeys (inputs : List ((Fin 6 × ReplayLabel) × ℚ)) : List (PatternKey × ℚ) :=
  inputs.map fun ((n, p), c) => ((replaySerializeData (p.toLabel n)).getD ⟨0, 0, 0, 0, #[]⟩, c)

theorem replayObjectiveKeys_eq :
    replayObjectiveKeys replayObjectiveInputs =
      objectivePatternTerms.map (fun (p, c) => (serialize p, c)) := by
  have h {n : Fin 6} (p : CertifiedLabel n) :
      replaySerializeData p.data = some (serialize p.pattern) := replaySerialize_eq p
  simp [replayObjectiveKeys, replayObjectiveInputs, objectivePatternTerms, List.map_map,
    Function.comp_def, ReplayLabel.toLabel_ofLabel, h]

theorem replayObjective_value {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hw : w ≠ 0)
    (le : PatternKey → PatternKey → Bool) (terms : List (PatternKey × ℚ))
    (h : replayObjectiveKeys replayObjectiveInputs = terms) :
    evaluate ((replayCollect le terms).foldl addSparseTerm ∅) (fun K => tK K H w D) =
      objectiveExpansion H w D := by
  subst terms
  rw [replayObjectiveKeys_eq]
  simp only [evaluate, coefficient, getD_sparseSum, coefficient_replayCollect]
  have he := dot_accumulatePatterns objectivePatternTerms (fun K => tK K H w D)
  rw [accumulatePatterns] at he
  simp only [getD_sparseSum] at he
  exact he.trans (objectivePatternTerms_value H w D hw)

end EN.Certificate
