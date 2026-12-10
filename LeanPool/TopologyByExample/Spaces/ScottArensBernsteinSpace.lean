/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Metrizable.Urysohn
public import LeanPool.TopologyByExample.Spaces.ScottArensSquare
public import LeanPool.TopologyByExample.Theorems.ClosedCountablyCompactCover
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace

/-!
# The complete Bernstein space over Scott's modified Arens square

Applying `CompleteBernsteinSpace` to `ScottArensSquare` yields a ZFC example of an Urysohn,
countably metacompact, connected, locally connected, totally path disconnected space that is
neither functionally Hausdorff nor regular.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set

namespace TopologyByExample

/-- The complete Bernstein space over Scott's modified Arens square. -/
abbrev ScottArensBernsteinSpace : Type := CompleteBernsteinSpace ScottArensSquare

namespace ScottArensBernsteinSpace

private instance nonempty_base : Nonempty ScottArensSquare :=
  ⟨⟨ArensPlane.mk 0 0, ScottArensSquare.isArensSet.left_mem⟩⟩

private instance nontrivial_base : Nontrivial ScottArensSquare :=
  ⟨⟨⟨ArensPlane.mk 0 0, ScottArensSquare.isArensSet.left_mem⟩,
    ⟨ArensPlane.mk 1 0, ScottArensSquare.isArensSet.right_mem⟩,
    fun h ↦ by
      have hx : (ArensPlane.mk 0 0).x = (ArensPlane.mk 1 0).x :=
        congrArg (fun p : ScottArensSquare ↦ p.val.x) h
      norm_num at hx⟩⟩

private theorem countablyMetacompactSpace_base : CountablyMetacompactSpace ScottArensSquare := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ScottArensSquare
  refine countablyMetacompactSpace_of_closed_countablyCompact_cover (fun n ↦ {f n})
    (fun _ ↦ isClosed_singleton) (fun _ ↦ isCompact_singleton.isCountablyCompact) ?_
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, rfl⟩ := hf x
  exact mem_iUnion.2 ⟨n, rfl⟩

/-- `ScottArensBernsteinSpace` is nonempty. -/
theorem nonempty : Nonempty ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is nontrivial. -/
theorem nontrivial : Nontrivial ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is Urysohn (T₂½). -/
theorem t25Space : T25Space ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is not functionally Hausdorff. -/
theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace ScottArensBernsteinSpace :=
  CompleteBernsteinSpace.not_functionallyHausdorffSpace_of_not
    ScottArensSquare.not_functionallyHausdorffSpace

/-- `ScottArensBernsteinSpace` is not regular. -/
theorem not_regularSpace : ¬RegularSpace ScottArensBernsteinSpace := by
  refine CompleteBernsteinSpace.not_regularSpace_of_not fun h ↦ ?_
  let _ : RegularSpace ScottArensSquare := h
  let _ : T3Space ScottArensSquare := inferInstance
  let _ : TopologicalSpace.MetrizableSpace ScottArensSquare :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable ScottArensSquare
  let _ : NormalSpace ScottArensSquare := inferInstance
  let _ : CompletelyRegularSpace ScottArensSquare := inferInstance
  exact ScottArensSquare.not_functionallyHausdorffSpace inferInstance

/-- `ScottArensBernsteinSpace` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace ScottArensBernsteinSpace := by
  let _ : CountablyMetacompactSpace ScottArensSquare := countablyMetacompactSpace_base
  exact inferInstance

/-- `ScottArensBernsteinSpace` is connected. -/
theorem connectedSpace : ConnectedSpace ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace ScottArensBernsteinSpace := inferInstance

/-- `ScottArensBernsteinSpace` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace ScottArensBernsteinSpace :=
  CompleteBernsteinSpace.not_stronglyConnectedSpace

/-- `ScottArensBernsteinSpace` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace ScottArensBernsteinSpace :=
  CompleteBernsteinSpace.not_biconnectedSpace

end ScottArensBernsteinSpace

end TopologyByExample
