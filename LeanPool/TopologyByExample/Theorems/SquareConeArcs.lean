/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcJoining
public import LeanPool.TopologyByExample.Spaces.AlexandroffSquare
public import LeanPool.TopologyByExample.Spaces.ConeLexicographicSquare

/-!
# Arcs in the Alexandroff square and the cone over the lexicographic square

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology OnePoint

namespace TopologyByExample

private theorem arcJoined_unit (s t : unitInterval) : ArcJoined s t :=
  arcConnectedSpace_unitInterval.exists_injective_path s t

/-- Vertical arcs and the diagonal join the points of the Alexandroff square. -/
theorem AlexandroffSquare.arcConnectedSpace : ArcConnectedSpace AlexandroffSquare := by
  have hv (p : AlexandroffSquare) : ArcJoined p (mk (fst p) (fst p)) :=
    (arcJoined_unit (snd p) (fst p)).map (continuous_vertical _)
      (isClosedEmbedding_vertical _).injective
  refine ⟨fun p q ↦ ((hv p).trans ?_).trans (hv q).symm⟩
  exact (arcJoined_unit (fst p) (fst q)).map continuous_diagonal
    isClosedEmbedding_diagonal.injective

namespace ConeLexicographicSquare

/-- Each ordinary point is joined to the apex by an arc parameterised by height. -/
private theorem arcJoined_infty (p : ConeLexicographicSquare) :
    ArcJoined p (∞ : ConeLexicographicSquare) := by
  induction p using OnePoint.rec with
  | infty => exact fun h ↦ (h rfl).elim
  | coe p =>
    let f (s : unitInterval) := ray p.1 (homeomorphUnitInterval.symm s)
    have hf : Continuous f := (continuous_ray _).comp homeomorphUnitInterval.symm.continuous
    have hi : Function.Injective f := fun s t he ↦ by
      simpa [f] using congrArg height he
    have h := (arcJoined_unit p.2.val 1).map hf hi
    simp only [f, homeomorphUnitInterval_symm_coe, homeomorphUnitInterval_symm_one] at h
    exact h

/-- Joining the rays at their common apex makes the cone arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace ConeLexicographicSquare :=
  ⟨fun p q ↦ (arcJoined_infty p).trans (arcJoined_infty q).symm⟩

end ConeLexicographicSquare

end TopologyByExample
