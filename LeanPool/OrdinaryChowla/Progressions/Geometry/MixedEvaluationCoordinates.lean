/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.NativeBinaryAssignments

/-! # Mixed Evaluation Coordinates -/

@[expose] public section
namespace OAI

section

namespace Erdos3

/-- Embed `Fin s` as the replicas of the second mixed correlation coordinate. -/
def mixedEvaluationEmbedding (s : ℕ) : Fin s ↪ ReplicatedIndex (mixedCorrelationDegree s) where
  toFun k := ⟨1, k⟩
  inj' := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : ReplicatedIndex (mixedCorrelationDegree s) => z.2.val) hij)

/-- Set of the `s` replicated evaluation coordinates in a mixed correlation. -/
def mixedEvaluationCoordinates (s : ℕ) : Finset (ReplicatedIndex (mixedCorrelationDegree s)) :=
  Finset.univ.map (mixedEvaluationEmbedding s)

@[simp] theorem mem_mixedEvaluationCoordinates (s : ℕ) (j : ReplicatedIndex
  (mixedCorrelationDegree s)) :
    j ∈ mixedEvaluationCoordinates s ↔ j.1 = 1 := by
  constructor
  · intro hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    rfl
  · intro hj
    rcases j with ⟨j, k⟩
    dsimp only at hj
    subst j
    exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩

@[simp] theorem mixedEvaluationCoordinates_card (s : ℕ) :
    (mixedEvaluationCoordinates s).card = s := by
  simp only [mixedEvaluationCoordinates, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mixedEvaluationCoordinates_erase_card (s : ℕ)
    (i : ReplicatedIndex (mixedCorrelationDegree s)) (hi : i.1 = 1) :
    ((mixedEvaluationCoordinates s).erase i).card = s - 1 := by
  rw [Finset.card_erase_of_mem ((mem_mixedEvaluationCoordinates s i).mpr hi),
    mixedEvaluationCoordinates_card]

end Erdos3

end

end OAI
