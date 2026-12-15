/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Spaces.KnasterOmegaOneBouquet
public import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Theorems.CompactParacompactProfiles
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.PointAttachment
public import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD
public import LeanPool.TopologyByExample.Theorems.CompactBiconnectedAndIndiscreteTransfers

/-!
# Non-paracompact normal dispersion-point examples over `ω₁`

This file defines three ZFC examples of non-paracompact, countably metacompact, normal spaces with
a dispersion point that are neither strongly connected nor locally connected:

1. `TopologyByExample.KnasterOmegaOneTychonoffBouquet`: the Knaster–Kuratowski bouquet over
   `ω₁ ⊕ TychonoffPlank`, which is Hausdorff, normal, not completely normal, countably
   metacompact, and not paracompact.
2. `TopologyByExample.AttachedKnasterOmegaOneBouquet`: attaching an open point specializing to the
   apex of `KnasterOmegaOneBouquet`, yielding a T₀, non-T₁, completely normal, countably
   metacompact, non-paracompact dispersion-point space.
3. `TopologyByExample.AttachedKnasterOmegaOneTychonoffBouquet`: attaching an open point
   specializing to the apex of `KnasterOmegaOneTychonoffBouquet`, yielding a T₀, non-T₁, normal,
   non-completely-normal, countably metacompact, non-paracompact dispersion-point space.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- The disjoint sum of `ω₁` and the Tychonoff plank `OnePoint OmegaOne × OnePoint ℕ`. -/
abbrev OmegaOneSumTychonoffPlank : Type :=
  OmegaOne ⊕ (OnePoint OmegaOne × OnePoint ℕ)

/-- The Knaster–Kuratowski bouquet over `ω₁ ⊕ (OnePoint OmegaOne × OnePoint ℕ)`. -/
abbrev KnasterOmegaOneTychonoffBouquet : Type :=
  KnasterDowkerBouquet OmegaOneSumTychonoffPlank

namespace KnasterOmegaOneTychonoffBouquet

private theorem totallyDisconnectedBase : TotallyDisconnectedSpace OmegaOneSumTychonoffPlank := by
  have : TotallySeparatedSpace OmegaOne := totallySeparatedSpace_of_wellFoundedLT
  have : TotallySeparatedSpace (WithTop OmegaOne) := totallySeparatedSpace_of_wellFoundedLT
  have : TotallyDisconnectedSpace (OnePoint OmegaOne) :=
    (Homeomorph.totallyDisconnectedSpace_iff OmegaOnePlusOne.homeomorphWithTop).2 inferInstance
  have : TotallySeparatedSpace (Set.Iio (Ordinal.omega0 + 1 : Ordinal.{0})) :=
    totallySeparatedSpace_of_wellFoundedLT
  have : TotallyDisconnectedSpace (OnePoint ℕ) :=
    (Homeomorph.totallyDisconnectedSpace_iff TychonoffPlank.natHomeomorphIio).2 inferInstance
  exact totallyDisconnectedSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩

private theorem normalBase : NormalSpace OmegaOneSumTychonoffPlank := by
  have : NormalSpace OmegaOne := inferInstance
  have : NormalSpace (OnePoint OmegaOne × OnePoint ℕ) := inferInstance
  exact normalSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩

private theorem countablyMetacompactBase : CountablyMetacompactSpace OmegaOneSumTychonoffPlank := by
  have : CountablyMetacompactSpace OmegaOne := inferInstance
  have : CountablyMetacompactSpace (OnePoint OmegaOne × OnePoint ℕ) := inferInstance
  exact countablyMetacompactSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩

/-- `KnasterOmegaOneTychonoffBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterOmegaOneTychonoffBouquet := inferInstance

/-- `KnasterOmegaOneTychonoffBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterOmegaOneTychonoffBouquet := inferInstance

/-- `KnasterOmegaOneTychonoffBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterOmegaOneTychonoffBouquet := inferInstance

/-- `KnasterOmegaOneTychonoffBouquet` is normal. -/
theorem normalSpace : NormalSpace KnasterOmegaOneTychonoffBouquet := by
  have := normalBase
  exact inferInstance

/-- `KnasterOmegaOneTychonoffBouquet` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace KnasterOmegaOneTychonoffBouquet := by
  refine KnasterDowkerBouquet.not_completelyNormalSpace_of_not fun h ↦ ?_
  exact TychonoffPlank.not_completelyNormalSpace_onePoint (completelyNormalSpace_sum_iff.1 h).2

/-- `KnasterOmegaOneTychonoffBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace KnasterOmegaOneTychonoffBouquet := by
  have := countablyMetacompactBase
  exact inferInstance

/-- `KnasterOmegaOneTychonoffBouquet` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace KnasterOmegaOneTychonoffBouquet := fun _ ↦ by
  have hbase : ParacompactSpace OmegaOneSumTychonoffPlank :=
    (KnasterDowkerBouquet.isClosedEmbedding_base (D := OmegaOneSumTychonoffPlank)).paracompactSpace
  have : ParacompactSpace OmegaOne := (paracompactSpace_sum_iff.1 hbase).1
  exact OmegaOne.not_compactSpace compactSpace_of_paracompactSpace_of_countablyCompactSpace

/-- `KnasterOmegaOneTychonoffBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterOmegaOneTychonoffBouquet := by
  have := totallyDisconnectedBase
  exact inferInstance

/-- `KnasterOmegaOneTychonoffBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterOmegaOneTychonoffBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterOmegaOneTychonoffBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterOmegaOneTychonoffBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

/-- `KnasterOmegaOneTychonoffBouquet` has a closed point. -/
theorem hasClosedPoint : HasClosedPoint KnasterOmegaOneTychonoffBouquet :=
  ⟨KnasterDowkerBouquet.apex, isClosed_singleton⟩

end KnasterOmegaOneTychonoffBouquet

/-! ### `AttachedKnasterOmegaOneBouquet` -/

/-- `KnasterOmegaOneBouquet` with an open point specializing to its apex. -/
abbrev AttachedKnasterOmegaOneBouquet : Type :=
  PointAttachment (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet)

namespace AttachedKnasterOmegaOneBouquet

/-- `AttachedKnasterOmegaOneBouquet` is nonempty. -/
theorem nonempty : Nonempty AttachedKnasterOmegaOneBouquet :=
  ⟨PointAttachment.point _⟩

/-- `AttachedKnasterOmegaOneBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial AttachedKnasterOmegaOneBouquet :=
  ⟨⟨PointAttachment.point _, PointAttachment.base _ KnasterDowkerBouquet.apex,
    fun h ↦ true_ne_false (congrArg (fun z : AttachedKnasterOmegaOneBouquet ↦ z.val.2) h)⟩⟩

/-- `AttachedKnasterOmegaOneBouquet` is T₀. -/
theorem t0Space : T0Space AttachedKnasterOmegaOneBouquet := inferInstance

/-- `AttachedKnasterOmegaOneBouquet` is not T₁. -/
theorem not_t1Space : ¬T1Space AttachedKnasterOmegaOneBouquet :=
  PointAttachment.not_t1Space _

/-- `AttachedKnasterOmegaOneBouquet` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace AttachedKnasterOmegaOneBouquet :=
  inferInstance

/-- `AttachedKnasterOmegaOneBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace AttachedKnasterOmegaOneBouquet :=
  inferInstance

/-- `AttachedKnasterOmegaOneBouquet` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace AttachedKnasterOmegaOneBouquet := fun _ ↦
  CompactParacompactProfiles.knasterOmegaOneBouquet_not_paracompactSpace
    (PointAttachment.isClosedEmbedding_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet)).paracompactSpace

/-- `AttachedKnasterOmegaOneBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint AttachedKnasterOmegaOneBouquet := by
  have : TotallySeparatedSpace OmegaOne := totallySeparatedSpace_of_wellFoundedLT
  have : PreconnectedSpace KnasterOmegaOneBouquet :=
    BiconnectedSpace.toPreconnectedSpace (X := KnasterOmegaOneBouquet)
  exact PointAttachment.hasDispersionPoint _
    (KnasterDowkerBouquet.isTotallyDisconnected_compl_apex (D := OmegaOne))

/-- `AttachedKnasterOmegaOneBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace AttachedKnasterOmegaOneBouquet :=
  fun _ ↦ KnasterOmegaOneBouquet.not_stronglyConnectedSpace
    (PointAttachment.stronglyConnectedSpace_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet))

/-- `AttachedKnasterOmegaOneBouquet` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace AttachedKnasterOmegaOneBouquet :=
  fun _ ↦ by
    have : PathPreconnectedSpace KnasterOmegaOneBouquet :=
      PointAttachment.pathPreconnectedSpace_base
        (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet)
    have : HasDispersionPoint KnasterOmegaOneBouquet :=
      KnasterOmegaOneBouquet.hasDispersionPoint
    have : TotallyPathDisconnectedSpace KnasterOmegaOneBouquet :=
      BiconnectedSpace.totallyPathDisconnectedSpace
    have : Subsingleton KnasterOmegaOneBouquet := TotallyPathDisconnectedSpace.subsingleton
    exact KnasterOmegaOneBouquet.not_locallyConnectedSpace inferInstance

/-- `AttachedKnasterOmegaOneBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace AttachedKnasterOmegaOneBouquet :=
  fun _ ↦ KnasterOmegaOneBouquet.not_locallyConnectedSpace
    (PointAttachment.locallyConnectedSpace_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet))

/-- `AttachedKnasterOmegaOneBouquet` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace AttachedKnasterOmegaOneBouquet := fun _ ↦ by
  have : ScatteredSpace KnasterOmegaOneBouquet := ScatteredSpace.of_injective
    (PointAttachment.isClosedEmbedding_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet)).injective
    (PointAttachment.continuous_base _)
  have : PreconnectedSpace KnasterOmegaOneBouquet :=
    BiconnectedSpace.toPreconnectedSpace (X := KnasterOmegaOneBouquet)
  have : Subsingleton KnasterOmegaOneBouquet := subsingleton_of_preconnected_totallyDisconnected
  exact KnasterOmegaOneBouquet.not_locallyConnectedSpace inferInstance

/-- `AttachedKnasterOmegaOneBouquet` has a closed point. -/
theorem hasClosedPoint : HasClosedPoint AttachedKnasterOmegaOneBouquet := by
  refine ⟨PointAttachment.base _ KnasterDowkerBouquet.apex, ?_⟩
  simpa only [image_singleton] using
    (PointAttachment.isClosedEmbedding_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneBouquet)).isClosedMap _ isClosed_singleton

end AttachedKnasterOmegaOneBouquet

/-! ### `AttachedKnasterOmegaOneTychonoffBouquet` -/

/-- `KnasterOmegaOneTychonoffBouquet` with an open point specializing to its apex. -/
abbrev AttachedKnasterOmegaOneTychonoffBouquet : Type :=
  PointAttachment (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet)

namespace AttachedKnasterOmegaOneTychonoffBouquet

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is nonempty. -/
theorem nonempty : Nonempty AttachedKnasterOmegaOneTychonoffBouquet :=
  ⟨PointAttachment.point _⟩

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial AttachedKnasterOmegaOneTychonoffBouquet :=
  ⟨⟨PointAttachment.point _, PointAttachment.base _ KnasterDowkerBouquet.apex,
    fun h ↦ true_ne_false
      (congrArg (fun z : AttachedKnasterOmegaOneTychonoffBouquet ↦ z.val.2) h)⟩⟩

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is T₀. -/
theorem t0Space : T0Space AttachedKnasterOmegaOneTychonoffBouquet := inferInstance

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not T₁. -/
theorem not_t1Space : ¬T1Space AttachedKnasterOmegaOneTychonoffBouquet :=
  PointAttachment.not_t1Space _

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is normal. -/
theorem normalSpace : NormalSpace AttachedKnasterOmegaOneTychonoffBouquet := by
  have : NormalSpace KnasterOmegaOneTychonoffBouquet :=
    KnasterOmegaOneTychonoffBouquet.normalSpace
  exact inferInstance

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not completely normal. -/
theorem not_completelyNormalSpace :
    ¬CompletelyNormalSpace AttachedKnasterOmegaOneTychonoffBouquet := fun _ ↦ by
  have h := (PointAttachment.isClosedEmbedding_base
    (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet)).isInducing.completelyNormalSpace
  exact KnasterOmegaOneTychonoffBouquet.not_completelyNormalSpace h

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace :
    CountablyMetacompactSpace AttachedKnasterOmegaOneTychonoffBouquet := by
  have : CountablyMetacompactSpace KnasterOmegaOneTychonoffBouquet :=
    KnasterOmegaOneTychonoffBouquet.countablyMetacompactSpace
  exact inferInstance

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace AttachedKnasterOmegaOneTychonoffBouquet :=
  fun _ ↦ KnasterOmegaOneTychonoffBouquet.not_paracompactSpace
    (PointAttachment.isClosedEmbedding_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet)).paracompactSpace

/-- `AttachedKnasterOmegaOneTychonoffBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint AttachedKnasterOmegaOneTychonoffBouquet := by
  have : TotallySeparatedSpace OmegaOne := totallySeparatedSpace_of_wellFoundedLT
  have : TotallySeparatedSpace (WithTop OmegaOne) := totallySeparatedSpace_of_wellFoundedLT
  have : TotallyDisconnectedSpace (OnePoint OmegaOne) :=
    (Homeomorph.totallyDisconnectedSpace_iff OmegaOnePlusOne.homeomorphWithTop).2 inferInstance
  have : TotallySeparatedSpace (Set.Iio (Ordinal.omega0 + 1 : Ordinal.{0})) :=
    totallySeparatedSpace_of_wellFoundedLT
  have : TotallyDisconnectedSpace (OnePoint ℕ) :=
    (Homeomorph.totallyDisconnectedSpace_iff TychonoffPlank.natHomeomorphIio).2 inferInstance
  have : TotallyDisconnectedSpace OmegaOneSumTychonoffPlank :=
    totallyDisconnectedSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  have : HasDispersionPoint KnasterOmegaOneTychonoffBouquet :=
    KnasterOmegaOneTychonoffBouquet.hasDispersionPoint
  have : PreconnectedSpace KnasterOmegaOneTychonoffBouquet :=
    BiconnectedSpace.toPreconnectedSpace (X := KnasterOmegaOneTychonoffBouquet)
  exact PointAttachment.hasDispersionPoint _
    (KnasterDowkerBouquet.isTotallyDisconnected_compl_apex (D := OmegaOneSumTychonoffPlank))

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace :
    ¬StronglyConnectedSpace AttachedKnasterOmegaOneTychonoffBouquet := fun _ ↦
  KnasterOmegaOneTychonoffBouquet.not_stronglyConnectedSpace
    (PointAttachment.stronglyConnectedSpace_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet))

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not path connected. -/
theorem not_pathPreconnectedSpace :
    ¬PathPreconnectedSpace AttachedKnasterOmegaOneTychonoffBouquet := fun _ ↦ by
  have : PathPreconnectedSpace KnasterOmegaOneTychonoffBouquet :=
    PointAttachment.pathPreconnectedSpace_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet)
  have : HasDispersionPoint KnasterOmegaOneTychonoffBouquet :=
    KnasterOmegaOneTychonoffBouquet.hasDispersionPoint
  have : TotallyPathDisconnectedSpace KnasterOmegaOneTychonoffBouquet :=
    BiconnectedSpace.totallyPathDisconnectedSpace
  have : Subsingleton KnasterOmegaOneTychonoffBouquet := TotallyPathDisconnectedSpace.subsingleton
  exact KnasterOmegaOneTychonoffBouquet.not_locallyConnectedSpace inferInstance

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace :
    ¬LocallyConnectedSpace AttachedKnasterOmegaOneTychonoffBouquet := fun _ ↦
  KnasterOmegaOneTychonoffBouquet.not_locallyConnectedSpace
    (PointAttachment.locallyConnectedSpace_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet))

/-- `AttachedKnasterOmegaOneTychonoffBouquet` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace AttachedKnasterOmegaOneTychonoffBouquet := fun _ ↦ by
  have : ScatteredSpace KnasterOmegaOneTychonoffBouquet := ScatteredSpace.of_injective
    (PointAttachment.isClosedEmbedding_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet)).injective
    (PointAttachment.continuous_base _)
  have : HasDispersionPoint KnasterOmegaOneTychonoffBouquet :=
    KnasterOmegaOneTychonoffBouquet.hasDispersionPoint
  have : PreconnectedSpace KnasterOmegaOneTychonoffBouquet :=
    BiconnectedSpace.toPreconnectedSpace (X := KnasterOmegaOneTychonoffBouquet)
  have : Subsingleton KnasterOmegaOneTychonoffBouquet :=
    subsingleton_of_preconnected_totallyDisconnected
  exact KnasterOmegaOneTychonoffBouquet.not_locallyConnectedSpace inferInstance

/-- `AttachedKnasterOmegaOneTychonoffBouquet` has a closed point. -/
theorem hasClosedPoint : HasClosedPoint AttachedKnasterOmegaOneTychonoffBouquet := by
  refine ⟨PointAttachment.base _ KnasterDowkerBouquet.apex, ?_⟩
  simpa only [image_singleton] using
    (PointAttachment.isClosedEmbedding_base
      (KnasterDowkerBouquet.apex : KnasterOmegaOneTychonoffBouquet)).isClosedMap _
      isClosed_singleton

end AttachedKnasterOmegaOneTychonoffBouquet

end TopologyByExample
