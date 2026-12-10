/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Theorems.ClosedCountablyCompactCover
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace

/-!
# The complete Bernstein space over the irregular lattice topology

Applying `CompleteBernsteinSpace` to `IrregularLattice` yields a ZFC example of a functionally
Hausdorff, countably metacompact, connected, locally connected, totally path disconnected space
that is not regular.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set

namespace TopologyByExample

/-- The complete Bernstein space over the irregular lattice topology. -/
abbrev IrregularLatticeBernsteinSpace : Type := CompleteBernsteinSpace IrregularLattice

namespace IrregularLatticeBernsteinSpace

private instance nonempty_base : Nonempty IrregularLattice :=
  ⟨IrregularLattice.corner⟩

private instance nontrivial_base : Nontrivial IrregularLattice :=
  ⟨⟨IrregularLattice.corner, IrregularLattice.base 0, fun h ↦ by cases h⟩⟩

private theorem countablyMetacompactSpace_base : CountablyMetacompactSpace IrregularLattice := by
  obtain ⟨f, hf⟩ := exists_surjective_nat IrregularLattice
  refine countablyMetacompactSpace_of_closed_countablyCompact_cover (fun n ↦ {f n})
    (fun _ ↦ isClosed_singleton) (fun _ ↦ isCompact_singleton.isCountablyCompact) ?_
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, rfl⟩ := hf x
  exact mem_iUnion.2 ⟨n, rfl⟩

/-- `IrregularLatticeBernsteinSpace` is nonempty. -/
theorem nonempty : Nonempty IrregularLatticeBernsteinSpace := inferInstance

/-- `IrregularLatticeBernsteinSpace` is nontrivial. -/
theorem nontrivial : Nontrivial IrregularLatticeBernsteinSpace := inferInstance

/-- `IrregularLatticeBernsteinSpace` is functionally Hausdorff. -/
theorem functionallyHausdorffSpace :
    FunctionallyHausdorffSpace IrregularLatticeBernsteinSpace := inferInstance

/-- `IrregularLatticeBernsteinSpace` is not regular. -/
theorem not_regularSpace : ¬RegularSpace IrregularLatticeBernsteinSpace :=
  CompleteBernsteinSpace.not_regularSpace_of_not fun h ↦
    let _ : RegularSpace IrregularLattice := h
    IrregularLattice.not_semiregularSpace inferInstance

/-- `IrregularLatticeBernsteinSpace` is countably metacompact. -/
theorem countablyMetacompactSpace :
    CountablyMetacompactSpace IrregularLatticeBernsteinSpace := by
  let _ : CountablyMetacompactSpace IrregularLattice := countablyMetacompactSpace_base
  exact inferInstance

/-- `IrregularLatticeBernsteinSpace` is connected. -/
theorem connectedSpace : ConnectedSpace IrregularLatticeBernsteinSpace := inferInstance

/-- `IrregularLatticeBernsteinSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace IrregularLatticeBernsteinSpace := inferInstance

/-- `IrregularLatticeBernsteinSpace` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace IrregularLatticeBernsteinSpace :=
  inferInstance

/-- `IrregularLatticeBernsteinSpace` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace IrregularLatticeBernsteinSpace := inferInstance

/-- `IrregularLatticeBernsteinSpace` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace IrregularLatticeBernsteinSpace :=
  CompleteBernsteinSpace.not_stronglyConnectedSpace

/-- `IrregularLatticeBernsteinSpace` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace IrregularLatticeBernsteinSpace :=
  CompleteBernsteinSpace.not_biconnectedSpace

end IrregularLatticeBernsteinSpace

end TopologyByExample
