/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SineResolutionSelectedSets
public import LeanPool.TopologyByExample.Theorems.ContinuumwiseDenseSets

/-!
# An actual arcless hereditarily decomposable continuum

Start with a unit interval and its countable continuumwise-dense rational
coordinate set. At every stage resolve all selected points simultaneously,
then select rational heights on the new intervals. The actual inverse limit
is a nondegenerate compact connected metrizable space. Every path has
constant coordinate projections, while hereditary decomposability is
preserved by the hereditary monotone bonding maps.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.SineInsertionConstruction

open SineInsertion SequentialInverseLimit

/-- One complete stage of the recursive sine-insertion construction. -/
structure Stage where
  /-- The stage's carrier. -/
  carrier : Type
  /-- Its compatible metric. -/
  [metric : MetricSpace carrier]
  /-- Compactness of the stage. -/
  [compact : CompactSpace carrier]
  /-- Nonempty connectedness of the stage. -/
  [connected : ConnectedSpace carrier]
  /-- Every stage has at least two points. -/
  [nontrivial : Nontrivial carrier]
  /-- The selected points to resolve at the next step. -/
  selected : Set carrier
  /-- The selected set is countable. -/
  countable : selected.Countable
  /-- The selected set meets every nondegenerate subcontinuum. -/
  dense : IsContinuumwiseDense selected
  /-- Every nondegenerate subcontinuum is decomposable. -/
  decomposable : HereditarilyDecomposableSpace carrier

attribute [instance] Stage.metric Stage.compact Stage.connected Stage.nontrivial

/-- The initial interval and its explicit rational-coordinate selected set. -/
def initialStage : Stage := by
  let D := CountableLinearCover.ofRealInjection
    (⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)) Subtype.val_injective
  exact {
    carrier := unitInterval
    selected := D.rationalSet
    countable := D.countable_rationalSet
    dense := fun S hSc hS hSn ↦ D.rationalSet_meets_subcontinuum hSc hS hSn
    decomposable := hereditarilyDecomposableSpace_of_injective_real
      continuous_subtype_val Subtype.val_injective }

/-- Actual simultaneous resolution and the next countable selected set. -/
def nextStage (A : Stage) : Stage := by
  let : Countable A.selected := A.countable.to_subtype
  let : MetricSpace (Simultaneous A.selected) := metrizableSpaceMetric (Simultaneous A.selected)
  let : Nontrivial (Simultaneous A.selected) :=
    (surjective_simultaneousProjection A.selected).nontrivial
  exact {
    carrier := Simultaneous A.selected
    selected := nextSelected A.selected
    countable := countable_nextSelected A.selected
    dense := isContinuumwiseDense_nextSelected A.selected A.dense
    decomposable := hereditarilyDecomposableSpace_simultaneous A.selected A.decomposable }

/-- The chosen sequence of actual compact metric stages. -/
def stage : ℕ → Stage
  | 0 => initialStage
  | n + 1 => nextStage (stage n)

/-- Forget the heights inserted at one step. -/
def bonding (n : ℕ) : C((stage (n + 1)).carrier, (stage n).carrier) :=
  simultaneousProjection (stage n).selected

/-- All actual bonding maps are onto. -/
theorem surjective_bonding (n : ℕ) : Function.Surjective (bonding n) :=
  surjective_simultaneousProjection (stage n).selected

/-- Each bonding map remains monotone on every subcontinuum. -/
theorem hereditary_monotone_bonding (n : ℕ) : HasHereditarilyConnectedFibers (bonding n) :=
  hasHereditarilyConnectedFibers_simultaneousProjection (stage n).selected

/-- The arcless hereditarily decomposable continuum defined by the chosen sequence. -/
abbrev Space := Limit (X := fun n ↦ (stage n).carrier) bonding

instance : CompactSpace Space := inferInstanceAs
  (CompactSpace (Limit (X := fun n ↦ (stage n).carrier) bonding))

instance : ConnectedSpace Space := inferInstanceAs
  (ConnectedSpace (Limit (X := fun n ↦ (stage n).carrier) bonding))

instance : MetrizableSpace Space := inferInstanceAs
  (MetrizableSpace (Limit (X := fun n ↦ (stage n).carrier) bonding))

instance : Nontrivial Space :=
  (surjective_projection (X := fun n ↦ (stage n).carrier) bonding surjective_bonding 0).nontrivial

/-- Every subcontinuum of the chosen inverse limit is decomposable unless it is a singleton. -/
theorem hereditarilyDecomposableSpace : HereditarilyDecomposableSpace Space :=
  SequentialInverseLimit.hereditarilyDecomposableSpace bonding
    (fun n ↦ (stage n).decomposable) hereditary_monotone_bonding

/-- Every path in the inverse limit has equal endpoints. -/
theorem eq_of_joined {x y : Space} (h : Joined x y) : x = y := by
  apply Subtype.ext
  funext n
  have hn := simultaneousProjection_eq_of_joined (stage n).selected (stage n).dense
    (h.map (projection (X := fun n ↦ (stage n).carrier) bonding (n + 1)).continuous)
  have hn' : bonding n (projection (X := fun n ↦ (stage n).carrier) bonding (n + 1) x) =
      bonding n (projection (X := fun n ↦ (stage n).carrier) bonding (n + 1) y) := hn
  rw [bonding_projection (X := fun n ↦ (stage n).carrier) bonding n x,
    bonding_projection (X := fun n ↦ (stage n).carrier) bonding n y] at hn'
  exact hn'

/-- The constructed continuum has singleton path components. -/
instance : TotallyPathDisconnectedSpace Space := ⟨fun _ _ h ↦ eq_of_joined h⟩

end TopologyByExample.SineInsertionConstruction
