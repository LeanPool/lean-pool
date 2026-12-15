/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Resonance.Propagate.SeedDepth
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Probes.Tariff

/-!
# Depth support from holdings
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E : Type} {V : View Plane E}

/-- Holdings over a cell supply depth given by its support function,
after any probe stack. -/
theorem Tariff.supports (D : Tariff q V) (X : Batch q E) :
    (D.depth X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ D.holds X (hx _ (K.vertices_subset ha))) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
