/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NonUrysohn
public import LeanPool.TopologyByExample.Theorems.CountableT1Metacompact
public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTreeSeparation

/-!
# Tychonoff corkscrew dispersion tree over the countable non-Urysohn space

Applying `TopologyByExample.CorkscrewDispersionTree` to `TopologyByExample.NonUrysohn` yields a ZFC
example of a nontrivial, Hausdorff, non-Urysohn, strongly connected, countably metacompact space
with a dispersion point.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace TopologyByExample

/-- The Tychonoff corkscrew dispersion tree over `NonUrysohn`. -/
abbrev S1ClusterCT2NonUrysohnCM : Type := CorkscrewDispersionTree NonUrysohn

namespace S1ClusterCT2NonUrysohnCM

/-- `S1ClusterCT2NonUrysohnCM` is nonempty. -/
theorem nonempty : Nonempty S1ClusterCT2NonUrysohnCM := inferInstance

/-- `S1ClusterCT2NonUrysohnCM` is nontrivial. -/
theorem nontrivial : Nontrivial S1ClusterCT2NonUrysohnCM := by
  have : Nonempty NonUrysohn := ⟨.pole false⟩
  exact inferInstance

/-- `S1ClusterCT2NonUrysohnCM` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton S1ClusterCT2NonUrysohnCM :=
  not_subsingleton_iff_nontrivial.mpr nontrivial

/-- `S1ClusterCT2NonUrysohnCM` is Hausdorff. -/
theorem t2Space : T2Space S1ClusterCT2NonUrysohnCM :=
  S1ClusterCTree.t2Space_of_t2Space

/-- `S1ClusterCT2NonUrysohnCM` is not Urysohn, since `NonUrysohn` embeds into stage `0`. -/
theorem not_t25Space : ¬T25Space S1ClusterCT2NonUrysohnCM :=
  S1ClusterCTree.not_t25Space_of_not NonUrysohn.not_t25Space

/-- `S1ClusterCT2NonUrysohnCM` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace S1ClusterCT2NonUrysohnCM :=
  CorkscrewDispersionTree.stronglyConnectedSpace

/-- `S1ClusterCT2NonUrysohnCM` has `.apex` as a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint S1ClusterCT2NonUrysohnCM :=
  S1ClusterCTree.hasDispersionPoint_of_totallyDisconnected

/-- `S1ClusterCT2NonUrysohnCM` is countably metacompact, since `NonUrysohn` is countable and T₁
(hence metacompact and countably metacompact). -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace S1ClusterCT2NonUrysohnCM := by
  have : MetacompactSpace NonUrysohn := metacompactSpace_of_countable_of_t1Space
  exact CorkscrewDispersionTree.countablyMetacompactSpace

end S1ClusterCT2NonUrysohnCM

end TopologyByExample
