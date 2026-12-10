/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteArcs

/-!
# Actual first-point retractions

The first-point gate to a closed connected set lies on every arc from the
starting point to that set. Gates are locally constant off the target and
remain in connected neighbourhoods meeting the target. This proves continuity
of the actual retraction. Its fibres are connected, and retractions onto
nested connected targets commute.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X)

include hX in
/-- Any point of an initial gate arc has the same gate. -/
theorem IsGate.of_mem_arcHull {K : Set X} {x p z : X} (hp : IsGate K x p)
    (hz : z ∈ arcHull x p) : IsGate K z p := by
  refine ⟨hp.1, Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨right_mem_arcHull z p, hp.1⟩)⟩
  rintro w ⟨hw, hwK⟩
  have hm : w ∈ arcHull x p ∩ K :=
    ⟨arcHull_subset_arcHull hX hz (right_mem_arcHull x p) hw, hwK⟩
  rwa [hp.2] at hm

/-- Choose the actual first-point gate to a nonempty closed set. -/
def gateMap (K : Set X) (hK : IsClosed K) (hne : K.Nonempty) (x : X) : X :=
  (exists_gate hK hne x).choose

omit [T2Space X] [LocallyPathConnectedSpace X] in
/-- The chosen point satisfies the full gate condition. -/
theorem gateMap_isGate {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) (x : X) :
    IsGate K x (gateMap K hK hne x) := (exists_gate hK hne x).choose_spec

include hX in
/-- Uniqueness identifies the chosen gate with any other gate. -/
theorem gateMap_eq_of_gate {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) {x p : X} (hp : IsGate K x p) : gateMap K hK hne x = p :=
  IsGate.unique hX hconn (gateMap_isGate hK hne x) hp

include hX in
/-- The first-point map fixes every point of its target. -/
theorem gateMap_eq_self {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) {x : X} (hx : x ∈ K) : gateMap K hK hne x = x :=
  gateMap_eq_of_gate hX hK hne hconn (isGate_self hx)

include hX in
/-- The gate lies on every arc from the starting point to the target. -/
theorem gateMap_mem_arcHull {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) (x : X) {y : X} (hy : y ∈ K) :
    gateMap K hK hne x ∈ arcHull x y := by
  obtain ⟨q, hq⟩ := exists_gate (hK.inter (isCompact_arcHull hX x y).isClosed)
    ⟨y, hy, right_mem_arcHull x y⟩ x
  have hsub : arcHull x q ⊆ arcHull x y :=
    arcHull_subset_arcHull hX (left_mem_arcHull x y) hq.1.2
  have hqK : IsGate K x q := by
    refine ⟨hq.1.1, Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨right_mem_arcHull x q, hq.1.1⟩)⟩
    rintro z ⟨hz, hzK⟩
    exact hq.2 ▸ ⟨hz, hzK, hsub hz⟩
  rw [gateMap_eq_of_gate hX hK hne hconn hqK]
  exact hq.1.2

include hX in
/-- The first-point map is constant on each connected subset disjoint from its target. -/
theorem gateMap_eq_on_connected_compl {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) {S : Set X} (hS : IsPreconnected S) (hSK : S ⊆ Kᶜ)
    {x z : X} (hx : x ∈ S) (hz : z ∈ S) : gateMap K hK hne x = gateMap K hK hne z := by
  let p := gateMap K hK hne z
  have hp := gateMap_isGate hK hne z
  apply gateMap_eq_of_gate hX hK hne hconn
  refine ⟨hp.1, Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨right_mem_arcHull x p, hp.1⟩)⟩
  rintro w ⟨hw, hwK⟩
  rcases arcHull_triangle_subset hX x z p hw with hw | hw
  · exact False.elim ((hSK (arcHull_subset hS hx hz hw)) hwK)
  · exact hp.2 ▸ ⟨hw, hwK⟩

include hX in
/-- The actual first-point map is continuous. -/
theorem continuous_gateMap {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) : Continuous (gateMap K hK hne) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ K
  · change Filter.Tendsto (gateMap K hK hne) (𝓝 x) (𝓝 (gateMap K hK hne x))
    rw [gateMap_eq_self hX hK hne hconn hx]
    apply Filter.tendsto_def.mpr
    intro V hV
    obtain ⟨U, hUV, hUo, hxU, hUc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace X) x V hV
    apply Filter.mem_of_superset (hUo.mem_nhds hxU)
    intro z hz
    exact hUV (arcHull_subset hUc.isPreconnected hz hxU
      (gateMap_mem_arcHull hX hK hne hconn z hx))
  · obtain ⟨U, hUK, hUo, hxU, hUc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace X) x Kᶜ (hK.isOpen_compl.mem_nhds hx)
    apply (continuousAt_const (y := gateMap K hK hne x)).congr_of_eventuallyEq
    filter_upwards [hUo.mem_nhds hxU] with z hz
    exact gateMap_eq_on_connected_compl hX hK hne hconn hUc.isPreconnected hUK hz hxU

/-- The actual continuous retraction onto a nonempty closed connected target. -/
def firstPointRetraction (K : Set X) (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) : C(X, K) :=
  ⟨fun x ↦ ⟨gateMap K hK hne x, (gateMap_isGate hK hne x).1⟩,
    (continuous_gateMap hX hK hne hconn).subtype_mk _⟩

/-- The bundled first-point retraction fixes the target pointwise. -/
theorem firstPointRetraction_apply {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) (x : K) : firstPointRetraction hX K hK hne hconn x.val = x :=
  Subtype.ext (gateMap_eq_self hX hK hne hconn x.property)

/-- The first-point retraction is onto its target. -/
theorem surjective_firstPointRetraction {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) : Function.Surjective (firstPointRetraction hX K hK hne hconn) :=
  fun x ↦ ⟨x.val, firstPointRetraction_apply hX hK hne hconn x⟩

include hX in
/-- Every gate fibre is connected. -/
theorem hasConnectedFibers_gateMap {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) : HasConnectedFibers (gateMap K hK hne) := by
  intro p
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hpX : IsGate K x p := hx ▸ gateMap_isGate hK hne x
  have hpY : IsGate K y p := hy ▸ gateMap_isGate hK hne y
  refine ⟨arcHull x p ∪ arcHull y p, ?_, Or.inl (left_mem_arcHull x p),
    Or.inr (left_mem_arcHull y p), ?_⟩
  · rintro z (hz | hz)
    · exact gateMap_eq_of_gate hX hK hne hconn (IsGate.of_mem_arcHull hX hpX hz)
    · exact gateMap_eq_of_gate hX hK hne hconn (IsGate.of_mem_arcHull hX hpY hz)
  · exact (isPreconnected_arcHull hX x p).union p (right_mem_arcHull x p)
      (right_mem_arcHull y p) (isPreconnected_arcHull hX y p)

include hX in
/-- First-point maps onto nested connected targets commute. -/
theorem gateMap_comp_of_subset {K L : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    (hKc : IsPreconnected K) (hL : IsClosed L) (hLn : L.Nonempty) (hLc : IsPreconnected L)
    (hKL : K ⊆ L) (x : X) :
    gateMap K hK hKn (gateMap L hL hLn x) = gateMap K hK hKn x := by
  have hp := gateMap_isGate hK hKn x
  have hz := gateMap_mem_arcHull hX hL hLn hLc x (hKL hp.1)
  exact gateMap_eq_of_gate hX hK hKn hKc (IsGate.of_mem_arcHull hX hp hz)

end TopologyByExample.DendriteTheory
