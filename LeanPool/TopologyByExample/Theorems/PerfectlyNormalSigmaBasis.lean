/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.GDelta
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase

/-!
# Closed sets in regular spaces with sigma-locally finite bases

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Closed sets are Gδ in a regular space with a sigma-locally finite base. -/
theorem isGδ_of_regularSpace_of_sigmaLocallyFiniteBase {X : Type*} [TopologicalSpace X]
    [RegularSpace X] [SigmaLocallyFiniteBase X] {F : Set X} (hF : IsClosed F) : IsGδ F := by
  obtain ⟨B, hB, hlf⟩ := SigmaLocallyFiniteBase.exists_basis (X := X)
  let K (n : ℕ) : Set X := ⋃ b : {b : B n // closure (b : Set X) ⊆ Fᶜ}, closure (b.val : Set X)
  have hK (n : ℕ) : IsClosed (K n) :=
    ((hlf n).closure.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
  have heq : F = ⋂ n, (K n)ᶜ := by
    ext x
    constructor
    · intro hx
      refine mem_iInter.2 fun n hy ↦ ?_
      obtain ⟨b, hb⟩ := mem_iUnion.1 hy
      exact b.property hb hx
    · intro hx
      by_contra hxf
      obtain ⟨b, hb, hxb, hsub⟩ := hB.exists_closure_subset (hF.isOpen_compl.mem_nhds hxf)
      obtain ⟨n, hn⟩ := mem_iUnion.1 hb
      exact (mem_iInter.1 hx n) (mem_iUnion.2 ⟨⟨⟨b, hn⟩, hsub⟩, subset_closure hxb⟩)
  rw [heq]
  exact .iInter fun n ↦ (hK n).isOpen_compl.isGδ

/-- A regular normal space with a sigma-locally finite base is perfectly normal. -/
theorem perfectlyNormalSpace_of_regularSpace_of_normalSpace_of_sigmaLocallyFiniteBase
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [NormalSpace X] [SigmaLocallyFiniteBase X] :
    PerfectlyNormalSpace X where
  closed_gdelta := fun {_} h ↦ isGδ_of_regularSpace_of_sigmaLocallyFiniteBase h

end TopologyByExample
