/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
public import Mathlib.Topology.Separation.Regular

/-!
# Closed cores of sigma-locally finite bases

Taking the union of one layer's basis members whose closures lie in a given
open set produces an open set with closure still in that set. Regularity makes
these countably many sets cover the open set. The resulting separating covers
prove normality, without a Hausdorff assumption.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

namespace SigmaLocallyFiniteBase

variable (B : ℕ → Set (Set X))

/-- The union of one basis layer's members whose closures lie in a given set. -/
def innerUnion (n : ℕ) (U : Set X) : Set X :=
  ⋃ b : {b : B n // closure b.val ⊆ U}, b.val.val

/-- The union's closure remains inside the given set. -/
theorem closure_innerUnion_subset (hBf : ∀ n, LocallyFinite (fun b : B n ↦ b.val))
    (n : ℕ) (U : Set X) : closure (innerUnion B n U) ⊆ U := by
  have hf : LocallyFinite (fun b : {b : B n // closure b.val ⊆ U} ↦ b.val.val) :=
    (hBf n).comp_injective
    (Subtype.val_injective (p := fun b : B n ↦ closure b.val ⊆ U))
  rw [innerUnion, hf.closure_iUnion]
  exact iUnion_subset fun b ↦ b.property

/-- The inner unions are open when the original basis members are open. -/
theorem isOpen_innerUnion (hB : IsTopologicalBasis (⋃ n, B n)) (n : ℕ) (U : Set X) :
    IsOpen (innerUnion B n U) :=
  isOpen_iUnion fun b ↦ hB.isOpen (mem_iUnion.2 ⟨n, b.val.property⟩)

/-- Regularity ensures that the inner unions exhaust each open set. -/
theorem subset_iUnion_innerUnion [RegularSpace X] (hB : IsTopologicalBasis (⋃ n, B n))
    {U : Set X} (hU : IsOpen U) : U ⊆ ⋃ n, innerUnion B n U := by
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_closure_subset (hU.mem_nhds hx)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hV
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨⟨V, hn⟩, hVU⟩, hxV⟩⟩

end SigmaLocallyFiniteBase

/-- A regular space with a sigma-locally finite basis is normal. -/
theorem normalSpace_of_sigmaLocallyFiniteBase [RegularSpace X] [SigmaLocallyFiniteBase X] :
    NormalSpace X := by
  obtain ⟨B, hB, hBf⟩ := SigmaLocallyFiniteBase.exists_basis (X := X)
  have hc {s t : Set X} (ht : IsClosed t) (hst : Disjoint s t) :
      HasSeparatingCover s t := by
    refine ⟨fun n ↦ SigmaLocallyFiniteBase.innerUnion B n tᶜ, ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · intro x hx
      exact SigmaLocallyFiniteBase.subset_iUnion_innerUnion B hB ht.isOpen_compl
        (disjoint_left.1 hst hx)
    · exact SigmaLocallyFiniteBase.isOpen_innerUnion B hB n tᶜ
    · exact disjoint_left.2 fun _ hx ↦
        SigmaLocallyFiniteBase.closure_innerUnion_subset B hBf n tᶜ hx
  exact ⟨fun _ _ hs ht hd ↦ hasSeparatingCovers_iff_separatedNhds.1
    ⟨hc ht hd, hc hs hd.symm⟩⟩

end TopologyByExample
