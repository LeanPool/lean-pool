/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Binary function spaces of compact clopen reflections

A continuous reflection with a continuous section, through which every binary
function factors, identifies the compact-open binary function spaces. A compact
second-countable Hausdorff reflection gives a countable discrete Polish function
space, even when the original space is not locally compact.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.ClopenFunctionSpace

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]

/-- Binary continuous maps from a compact space form a discrete compact-open space. -/
theorem discreteTopology_binary [CompactSpace K] : DiscreteTopology C(K, Bool) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro f
  have he : {f} = ⋂ b : Bool, {g : C(K, Bool) | MapsTo g (f ⁻¹' {b}) {b}} := by
    ext g
    simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro rfl b x hx
      exact hx
    · intro h
      apply ContinuousMap.ext
      intro x
      exact h (f x) rfl
  rw [he]
  apply isOpen_iInter_of_finite
  intro b
  apply ContinuousMap.isOpen_setOfPred_mapsTo
  · exact (isClosed_singleton.preimage f.continuous).isCompact
  · exact isOpen_discrete _

/-- Binary maps on a compact second-countable Hausdorff space form a countable space. -/
theorem countable_binary [CompactSpace K] [SecondCountableTopology K] [T2Space K] :
    Countable C(K, Bool) := by
  let := discreteTopology_binary (K := K)
  exact separableSpace_iff_countable.mp inferInstance

/-- Binary maps on a compact second-countable Hausdorff space form a Polish space. -/
theorem polishSpace_binary [CompactSpace K] [SecondCountableTopology K] [T2Space K] :
    PolishSpace C(K, Bool) := by
  let := discreteTopology_binary (K := K)
  let := countable_binary (K := K)
  infer_instance

/-- Restriction to a section identifies binary maps with maps on an exact reflection. -/
def binaryFunctionHomeomorph (p : C(X, K)) (s : C(K, X))
    (hs : Function.LeftInverse p s)
    (hf : ∀ f : C(X, Bool), ∀ x, f x = f (s (p x))) : C(X, Bool) ≃ₜ C(K, Bool) where
  toFun f := f.comp s
  invFun g := g.comp p
  left_inv f := by ext x; exact (hf f x).symm
  right_inv g := by ext x; exact congrArg g (hs x)
  continuous_toFun := ContinuousMap.continuous_precomp s
  continuous_invFun := ContinuousMap.continuous_precomp p

/-- An exact compact reflection makes the binary function space discrete. -/
theorem discreteTopology_of_reflection [CompactSpace K]
    (p : C(X, K)) (s : C(K, X)) (hs : Function.LeftInverse p s)
    (hf : ∀ f : C(X, Bool), ∀ x, f x = f (s (p x))) : DiscreteTopology C(X, Bool) := by
  let := discreteTopology_binary (K := K)
  exact (binaryFunctionHomeomorph p s hs hf).isEmbedding.discreteTopology

/-- An exact compact second-countable Hausdorff reflection makes binary maps countable. -/
theorem countable_of_reflection [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    (p : C(X, K)) (s : C(K, X)) (hs : Function.LeftInverse p s)
    (hf : ∀ f : C(X, Bool), ∀ x, f x = f (s (p x))) : Countable C(X, Bool) := by
  let := countable_binary (K := K)
  exact (binaryFunctionHomeomorph p s hs hf).injective.countable

/-- An exact compact second-countable Hausdorff reflection makes binary maps Polish. -/
theorem polishSpace_of_reflection [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    (p : C(X, K)) (s : C(K, X)) (hs : Function.LeftInverse p s)
    (hf : ∀ f : C(X, Bool), ∀ x, f x = f (s (p x))) : PolishSpace C(X, Bool) := by
  let := polishSpace_binary (K := K)
  exact (binaryFunctionHomeomorph p s hs hf).isClosedEmbedding.polishSpace

end TopologyByExample.ClopenFunctionSpace
