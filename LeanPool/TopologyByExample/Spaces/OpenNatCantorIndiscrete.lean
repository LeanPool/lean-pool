/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Metrizable.Urysohn
public import LeanPool.TopologyByExample.Operators.CountablePower
public import LeanPool.TopologyByExample.Operators.Product
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# The open-natural extension of the Cantor set times the two-point indiscrete space

Applying `OpenNatExtension` to `(ℕ → Bool) × WithTopology Bool ⊤` yields a ZFC example of a
non-T₀, completely normal, ultraconnected (hence strongly connected and path connected) space
that is not arc connected, not locally connected, not biconnected, and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The open-natural extension of the Cantor set times the two-point indiscrete space. -/
abbrev OpenNatCantorIndiscrete : Type := OpenNatExtension ((ℕ → Bool) × WithTopology Bool ⊤)

namespace OpenNatCantorIndiscrete

/-- `OpenNatCantorIndiscrete` is nonempty. -/
theorem nonempty : Nonempty OpenNatCantorIndiscrete := inferInstance

/-- `OpenNatCantorIndiscrete` is nontrivial. -/
theorem nontrivial : Nontrivial OpenNatCantorIndiscrete := inferInstance

/-- `OpenNatCantorIndiscrete` is not T₀. -/
theorem not_t0Space : ¬T0Space OpenNatCantorIndiscrete :=
  OpenNatExtension.not_t0Space_of_not fun h ↦
    IndiscretePair.not_t0Space (t0Space_prod_iff.1 h).2

/-- `OpenNatCantorIndiscrete` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OpenNatCantorIndiscrete := inferInstance

/-- `OpenNatCantorIndiscrete` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OpenNatCantorIndiscrete := by
  let _ : TopologicalSpace.MetrizableSpace (ℕ → Bool) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (ℕ → Bool)
  have hind : Topology.IsInducing (Prod.fst : (ℕ → Bool) × WithTopology Bool ⊤ → ℕ → Bool) := by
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
  let _ : CompletelyNormalSpace ((ℕ → Bool) × WithTopology Bool ⊤) := hind.completelyNormalSpace
  exact inferInstance

/-- `OpenNatCantorIndiscrete` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OpenNatCantorIndiscrete := by
  refine OpenNatExtension.not_arcConnectedSpace_of_tpd_map Prod.fst continuous_fst fun x ↦ ?_
  have hsub : (Prod.fst ⁻¹' {x} : Set ((ℕ → Bool) × WithTopology Bool ⊤)) ⊆
      Set.range (fun b : WithTopology Bool ⊤ ↦ (x, b)) := by
    rintro ⟨a, b⟩ hab
    change a = x at hab
    subst hab
    exact ⟨b, rfl⟩
  exact (Set.countable_range _).mono hsub

/-- `OpenNatCantorIndiscrete` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OpenNatCantorIndiscrete := fun h ↦ by
  let _ : LocallyConnectedSpace ((ℕ → Bool) × WithTopology Bool ⊤) :=
    OpenNatExtension.locallyConnectedSpace_iff.1 h
  let _ : LocallyConnectedSpace (ℕ → Bool) :=
    (locallyConnectedSpace_prod_iff (X := ℕ → Bool) (Y := WithTopology Bool ⊤)).1 inferInstance
      |>.1
  have hpre : PreconnectedSpace Bool := (locallyConnectedSpace_pi_nat_iff.1 inferInstance).2
  exact not_subsingleton Bool subsingleton_of_discreteTopology_of_preconnectedSpace

/-- `OpenNatCantorIndiscrete` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OpenNatCantorIndiscrete :=
  OpenNatExtension.not_biconnectedSpace

/-- `OpenNatCantorIndiscrete` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace OpenNatCantorIndiscrete :=
  OpenNatExtension.not_countablyMetacompactSpace

end OpenNatCantorIndiscrete

end TopologyByExample
