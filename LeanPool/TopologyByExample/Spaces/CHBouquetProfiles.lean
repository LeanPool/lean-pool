/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CHCommonPorts
public import LeanPool.TopologyByExample.Theorems.PortBouquet
public import LeanPool.TopologyByExample.Theorems.PortAdjunctionSeparation
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Theorems.MillerConeBlowUpBlocks
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes

/-!
# Three biconnected spaces under the continuum hypothesis

The bouquet over Balogh's space fails countable metacompactness while preserving hereditary
normality. Adding a Cantor cube to the fibre gives a normal example with a nonnormal
subspace. Taking the first uncountable ordinal as fibre instead gives countable
metacompactness and hereditary normality without perfect normality.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology Cardinal

namespace TopologyByExample.CHBouquet

variable (hCH : continuum.{0} = aleph 1)

/-- A distinguished port of the complete metric example. -/
def port : Conj5Complete.ports hCH :=
  ⟨_, (Conj5Complete.infinite_ports hCH).nonempty.some_mem⟩

/-- Replace a port in the complete metric example by the specified fibre. -/
abbrev Over (B : Type) := PortBouquet.Space B (port hCH)

/-- The bouquet whose fibre is the sum of Balogh's space and the Cantor cube of weight continuum. -/
abbrev BaloghCube := Over hCH (Balogh.Space ⊕ CantorContinuumCube)

/-- The bouquet whose fibre is Balogh's Dowker space. -/
abbrev BaloghOnly := Over hCH Balogh.Space

/-- The bouquet whose fibre is the space of countable ordinals. -/
abbrev Ordinal := Over hCH OmegaOne

private theorem closed_ports (s) (hs : s ⊆ Conj5Complete.ports hCH) : IsClosed s :=
  Conj5Complete.isClosed_of_subset_ports hCH hs

variable (B : Type) [TopologicalSpace B]

private theorem connected_profile [Nonempty B] [TotallyDisconnectedSpace B] :
    BiconnectedSpace (Over hCH B) ∧ ¬HasDispersionPoint (Over hCH B) := by
  apply PortBouquet.biconnected_no_dispersion B (port hCH) (closed_ports hCH)
    (Conj5Complete.infinite_ports hCH)
    (fun f hf ↦ (Conj5Complete.isConnected_compl_finite hCH f hf).isPreconnected)
  intro A D hA hD hn hm
  obtain ⟨z, hz, hp, ha, hd⟩ := Conj5Complete.common_port_avoiding hCH (port hCH) A D hA hD hn hm
  exact ⟨z, ⟨ha, hd⟩, hz, hp⟩

private theorem not_strong [Nonempty B] : ¬StronglyConnectedSpace (Over hCH B) := by
  apply PortBouquet.not_stronglyConnectedSpace
  intro h
  exact not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial (Conj5Complete.Space hCH))
    (subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace)

private theorem normal [NormalSpace B] : NormalSpace (Over hCH B) := by
  let : NormalSpace (B ⊕ PortBouquet.Other (port hCH)) := normalSpace_sum_iff.mpr
    ⟨inferInstance, inferInstance⟩
  exact PortAdjunction.normalSpace (closed_ports hCH)

private theorem completely_normal [CompletelyNormalSpace B] :
    CompletelyNormalSpace (Over hCH B) := by
  let : CompletelyNormalSpace (B ⊕ PortBouquet.Other (port hCH)) :=
    completelyNormalSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact PortAdjunction.completelyNormalSpace (closed_ports hCH)

private theorem hausdorff [NormalSpace B] [T1Space B] : T2Space (Over hCH B) := by
  let : NormalSpace (Over hCH B) := normal hCH B
  let : T1Space (Over hCH B) := PortAdjunction.t1Space (closed_ports hCH)
  infer_instance

private theorem embedding : IsClosedEmbedding (PortBouquet.base B (port hCH)) :=
  PortBouquet.isClosedEmbedding_base B (port hCH) (closed_ports hCH)

namespace BaloghCube

private local instance : TotallyDisconnectedSpace (Balogh.Space ⊕ CantorContinuumCube) :=
  totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩

theorem nonempty : Nonempty (BaloghCube hCH) := inferInstance

theorem nontrivial : Nontrivial (BaloghCube hCH) := inferInstance

theorem t2Space : T2Space (BaloghCube hCH) :=
  hausdorff hCH (Balogh.Space ⊕ CantorContinuumCube)

theorem biconnectedSpace : BiconnectedSpace (BaloghCube hCH) :=
  (connected_profile hCH (Balogh.Space ⊕ CantorContinuumCube)).1

theorem not_hasDispersionPoint : ¬HasDispersionPoint (BaloghCube hCH) :=
  (connected_profile hCH (Balogh.Space ⊕ CantorContinuumCube)).2

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (BaloghCube hCH) :=
  not_strong hCH (Balogh.Space ⊕ CantorContinuumCube)

theorem normalSpace : NormalSpace (BaloghCube hCH) := normal hCH _

theorem not_completelyNormalSpace : ¬CompletelyNormalSpace (BaloghCube hCH) := fun _ ↦
  CantorContinuumCube.not_completelyNormalSpace
    (completelyNormalSpace_sum_iff.mp
      (embedding hCH (Balogh.Space ⊕ CantorContinuumCube)).isInducing.completelyNormalSpace).2

theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace (BaloghCube hCH) := fun _ ↦
  Balogh.not_countablyMetacompactSpace
    (countablyMetacompactSpace_sum_iff.mp
      (embedding hCH (Balogh.Space ⊕ CantorContinuumCube)).countablyMetacompactSpace).1

end BaloghCube

namespace BaloghOnly

theorem nonempty : Nonempty (BaloghOnly hCH) := inferInstance

theorem nontrivial : Nontrivial (BaloghOnly hCH) := inferInstance

theorem t2Space : T2Space (BaloghOnly hCH) :=
  hausdorff hCH Balogh.Space

theorem biconnectedSpace : BiconnectedSpace (BaloghOnly hCH) :=
  (connected_profile hCH Balogh.Space).1

theorem not_hasDispersionPoint : ¬HasDispersionPoint (BaloghOnly hCH) :=
  (connected_profile hCH Balogh.Space).2

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (BaloghOnly hCH) :=
  not_strong hCH Balogh.Space

theorem completelyNormalSpace : CompletelyNormalSpace (BaloghOnly hCH) := completely_normal hCH _

theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace (BaloghOnly hCH) := fun _ ↦
  Balogh.not_countablyMetacompactSpace (embedding hCH _).countablyMetacompactSpace

end BaloghOnly

namespace Ordinal

private local instance : TotallySeparatedSpace OmegaOne := totallySeparatedSpace_of_wellFoundedLT

theorem nonempty : Nonempty (Ordinal hCH) := inferInstance

theorem nontrivial : Nontrivial (Ordinal hCH) := inferInstance

theorem t2Space : T2Space (Ordinal hCH) :=
  hausdorff hCH OmegaOne

theorem biconnectedSpace : BiconnectedSpace (Ordinal hCH) :=
  (connected_profile hCH OmegaOne).1

theorem not_hasDispersionPoint : ¬HasDispersionPoint (Ordinal hCH) :=
  (connected_profile hCH OmegaOne).2

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (Ordinal hCH) :=
  not_strong hCH OmegaOne

theorem completelyNormalSpace : CompletelyNormalSpace (Ordinal hCH) := completely_normal hCH _

theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace (Ordinal hCH) := fun _ ↦
  OmegaOne.not_perfectlyNormalSpace (embedding hCH _).isInducing.perfectlyNormalSpace

theorem countablyMetacompactSpace : CountablyMetacompactSpace (Ordinal hCH) := by
  let : CountablyMetacompactSpace (OmegaOne ⊕ PortBouquet.Other (port hCH)) :=
    countablyMetacompactSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact PortAdjunction.countablyMetacompactSpace (closed_ports hCH)

/-- The bouquet is not paracompact: `ω₁` is a closed subspace, and it is countably compact but
not compact. -/
theorem not_paracompactSpace : ¬ParacompactSpace (Ordinal hCH) := fun _ ↦
  let _ : ParacompactSpace OmegaOne := (embedding hCH OmegaOne).paracompactSpace
  OmegaOne.not_compactSpace compactSpace_of_paracompactSpace_of_countablyCompactSpace

end Ordinal

end TopologyByExample.CHBouquet
