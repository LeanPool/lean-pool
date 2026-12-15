/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.Product
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# The open-natural extension of Bernstein's connected set times the two-point indiscrete space

Applying `OpenNatExtension` to `BernsteinPlane.carrier × WithTopology Bool ⊤` yields a ZFC example
of a non-T₀, completely normal, ultraconnected (hence strongly connected and path connected),
locally connected space that is not arc connected, not locally path connected, not biconnected,
and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The open-natural extension of Bernstein's connected set times the two-point indiscrete
space. -/
abbrev OpenNatBernsteinIndiscrete : Type :=
  OpenNatExtension (BernsteinPlane.carrier × WithTopology Bool ⊤)

namespace OpenNatBernsteinIndiscrete

private instance nonempty_bernstein : Nonempty BernsteinPlane.carrier :=
  BernsteinPlane.isConnected_carrier.nonempty.to_subtype

/-- `OpenNatBernsteinIndiscrete` is nonempty. -/
theorem nonempty : Nonempty OpenNatBernsteinIndiscrete := inferInstance

/-- `OpenNatBernsteinIndiscrete` is nontrivial. -/
theorem nontrivial : Nontrivial OpenNatBernsteinIndiscrete := inferInstance

/-- `OpenNatBernsteinIndiscrete` is not T₀. -/
theorem not_t0Space : ¬T0Space OpenNatBernsteinIndiscrete :=
  OpenNatExtension.not_t0Space_of_not fun h ↦
    IndiscretePair.not_t0Space (t0Space_prod_iff.1 h).2

/-- `OpenNatBernsteinIndiscrete` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OpenNatBernsteinIndiscrete := inferInstance

/-- `OpenNatBernsteinIndiscrete` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OpenNatBernsteinIndiscrete := by
  have hind : Topology.IsInducing
      (Prod.fst : BernsteinPlane.carrier × WithTopology Bool ⊤ → BernsteinPlane.carrier) := by
    refine ⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      refine ⟨Prod.fst '' U, ?_, ?_⟩
      · rw [isOpen_iff_mem_nhds]
        rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
        obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hU x y hxy
        exact Filter.mem_of_superset (hu.mem_nhds hxu) fun x' hx' ↦ ⟨(x', y), huv ⟨hx', hyv⟩, rfl⟩
      · ext ⟨x, y⟩
        constructor
        · rintro ⟨⟨x', y'⟩, hmem, hx'⟩
          have hxx' : x' = x := hx'
          subst hxx'
          obtain ⟨u, v, _, hv, hxu, hy'v, huv⟩ := isOpen_prod_iff.1 hU x' y' hmem
          rcases (IndiscretePair.isOpen_iff v).1 hv with rfl | rfl
          · exact False.elim hy'v
          · exact huv ⟨hxu, trivial⟩
        · intro hxy
          exact ⟨(x, y), hxy, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      exact hV.preimage continuous_fst
  let _ : CompletelyNormalSpace (BernsteinPlane.carrier × WithTopology Bool ⊤) :=
    hind.completelyNormalSpace
  exact inferInstance

/-- `OpenNatBernsteinIndiscrete` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OpenNatBernsteinIndiscrete := by
  let _ : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
    BernsteinPlane.totally_path_disconnected
  refine OpenNatExtension.not_arcConnectedSpace_of_tpd_map Prod.fst continuous_fst fun x ↦ ?_
  have hsub : (Prod.fst ⁻¹' {x} : Set (BernsteinPlane.carrier × WithTopology Bool ⊤)) ⊆
      Set.range (fun b : WithTopology Bool ⊤ ↦ (x, b)) := by
    rintro ⟨a, b⟩ hab
    change a = x at hab
    subst hab
    exact ⟨b, rfl⟩
  exact (Set.countable_range _).mono hsub

/-- `OpenNatBernsteinIndiscrete` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OpenNatBernsteinIndiscrete := by
  let _ : LocallyConnectedSpace BernsteinPlane.carrier := BernsteinPlane.locallyConnectedSpace
  let _ : LocallyConnectedSpace (BernsteinPlane.carrier × WithTopology Bool ⊤) := inferInstance
  exact OpenNatExtension.locallyConnectedSpace_iff.2 inferInstance

/-- `OpenNatBernsteinIndiscrete` is not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace OpenNatBernsteinIndiscrete := fun h ↦ by
  let _ : LocallyPathConnectedSpace (BernsteinPlane.carrier × WithTopology Bool ⊤) :=
    OpenNatExtension.locallyPathConnectedSpace_iff.1 h
  let _ : LocallyPathConnectedSpace BernsteinPlane.carrier :=
    (locallyPathConnectedSpace_prod_iff (X := BernsteinPlane.carrier)
      (Y := WithTopology Bool ⊤)).1 inferInstance |>.1
  let _ : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
    BernsteinPlane.totally_path_disconnected
  let _ : DiscreteTopology BernsteinPlane.carrier :=
    TotallyPathDisconnectedSpace.discreteTopology
  let _ : PreconnectedSpace BernsteinPlane.carrier :=
    Subtype.preconnectedSpace BernsteinPlane.isPreconnected_carrier
  have hsub : Subsingleton BernsteinPlane.carrier :=
    subsingleton_of_discreteTopology_of_preconnectedSpace
  obtain ⟨x, hx0, hx⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 0)
  obtain ⟨y, hy1, hy⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 1)
  have heq : (⟨x, hx⟩ : BernsteinPlane.carrier) = ⟨y, hy⟩ := hsub.elim _ _
  have hfst : x.1 = y.1 := congrArg (fun p : BernsteinPlane.carrier ↦ p.val.1) heq
  change x.1 = 0 at hx0
  change y.1 = 1 at hy1
  linarith

/-- `OpenNatBernsteinIndiscrete` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OpenNatBernsteinIndiscrete :=
  OpenNatExtension.not_biconnectedSpace

/-- `OpenNatBernsteinIndiscrete` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace OpenNatBernsteinIndiscrete :=
  OpenNatExtension.not_countablyMetacompactSpace

end OpenNatBernsteinIndiscrete

end TopologyByExample
