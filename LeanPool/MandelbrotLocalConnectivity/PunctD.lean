/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PunctB
public import LeanPool.MandelbrotLocalConnectivity.PunctC
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverG

/-! # `SCov.PunctFact`: coverings of a punctured plane -/

public section

open Set Filter Topology

namespace MLC.Punct
open MLC.SCov

/--
a space with a local homeomorphism to a locally path connected space is locally path connected
-/
lemma lpc_of_local {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] {f : Y → X} (hf : IsLocalHomeomorph f) :
    LocallyPathConnectedSpace Y :=
  by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun y U hU hy => ?_
  obtain ⟨e, hye, rfl⟩ := hf y
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hyV : e y ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hye, by rw [mem_preimage, e.left_inv hye]; exact hy⟩
  have h1 := (hV.pathComponentIn (e y)).mem_nhds (mem_pathComponentIn_self hyV)
  filter_upwards [e.continuousAt hye |>.preimage_mem_nhds h1,
    e.open_source.mem_nhds hye] with u hu hus
  have h2 : IsPathConnected (e.symm '' pathComponentIn (e.target ∩ e.symm ⁻¹' U) (e y)) :=
    (isPathConnected_pathComponentIn hyV).image'
      (e.continuousOn_symm.mono (pathComponentIn_subset.trans inter_subset_left))
  refine
    h2.subset_pathComponentIn ⟨_, mem_pathComponentIn_self hyV, e.left_inv hye⟩ ?_
      ⟨_, hu, e.left_inv hus⟩
  rintro _ ⟨v, hv, rfl⟩; exact (pathComponentIn_subset hv).2

theorem punctFact : PunctFact := fun Y _ _ f P q D hP hf hfP _ hD =>
  by
  have hfin : P.Finite := finite_of_encard_le_coe hP
  let g : Y → ↥Pᶜ := fun y => ⟨f y, hfP y⟩
  let e : Y ≃ₜ ↥(f ⁻¹' Pᶜ) :=
    ⟨⟨fun y => ⟨y, hfP y⟩, fun y => y, fun _ => rfl, fun _ => rfl⟩, by fun_prop, by
      fun_prop⟩
  have hg : IsCoveringMap g := hf.isCoveringMap_restrictPreimage.comp_homeomorph e
  have : LocallyPathConnectedSpace ↥Pᶜ :=
    hfin.isClosed.isOpen_compl.locallyPathConnectedSpace
  have := lpc_of_local hg.isLocalHomeomorph
  have : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  refine Gen.mono (gen_cover hg (gen_plane hP) (D := D) fun x => ?_) (Nat.le_succ _)
  rw [show g ⁻¹' { x } = f ⁻¹' {(x : ℂ)} from ext fun y => Subtype.ext_iff]; exact hD _

end MLC.Punct
