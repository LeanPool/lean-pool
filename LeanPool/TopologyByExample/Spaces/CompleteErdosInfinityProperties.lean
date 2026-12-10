/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompleteErdosProperties
public import LeanPool.TopologyByExample.Theorems.Compactness

/-!
# Compactness obstructions for the complete Erdős dispersion-point space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample.CompleteErdosInfinity

/-- Every original point is recovered from a point of the punctured extension. -/
theorem punctureRecover_surjective : Function.Surjective punctureRecover := by
  intro x
  refine ⟨⟨ofErdos x, ofErdos_ne_point x⟩, ?_⟩
  apply Subtype.ext
  exact NormInfinity.recover_embed x.val

/-- Sigma-compactness would pass to the punctured space and then to Erdős space. -/
theorem not_sigmaCompactSpace : ¬ SigmaCompactSpace CompleteErdosInfinity := by
  intro h
  let := h
  let D (n : ℕ) : Set CompleteErdosInfinity := {z | (1 / (n + 1 : ℝ)) ≤ dist z point}
  have hc (n : ℕ) : IsClosed (D n) :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have he : ({point}ᶜ : Set CompleteErdosInfinity) = ⋃ n, D n := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hz)
      exact mem_iUnion.mpr ⟨n, hn.le⟩
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      intro heq
      have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      change 1 / (n + 1 : ℝ) ≤ dist z point at hn
      rw [show z = point from heq, dist_self] at hn
      exact (not_lt_of_ge hn) hp
  have hsc : IsSigmaCompact ({point}ᶜ : Set CompleteErdosInfinity) := by
    rw [he]
    exact isSigmaCompact_iUnion D fun n ↦
      isSigmaCompact_univ.of_isClosed_subset (hc n) (subset_univ _)
  let : SigmaCompactSpace {z : CompleteErdosInfinity // z ≠ point} :=
    isSigmaCompact_iff_sigmaCompactSpace.mp hsc
  exact CompleteErdosSpace.not_sigmaCompactSpace
    (sigmaCompactSpace_of_surjective continuous_punctureRecover punctureRecover_surjective)

end TopologyByExample.CompleteErdosInfinity
