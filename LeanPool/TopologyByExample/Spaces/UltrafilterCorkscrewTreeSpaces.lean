/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.NonUrysohn
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.CountableT1Metacompact
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.UltrafilterCorkscrewTree

/-!
# Six ultrafilter corkscrew tree spaces (Stage 3, Parcel 3)

Applying `TopologyByExample.UltrafilterCorkscrewTree` to six totally disconnected base spaces
realises in ZFC all six remaining `T₂..Reg~FH`, strongly connected, biconnected, dispersion-free
rows (both countably metacompact and non-countably-metacompact):

1. `TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn`:
   `B = NonUrysohn` — Hausdorff, not Urysohn, strongly connected, biconnected, no dispersion point,
   countably metacompact.
2. `TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin`:
   `B = NonUrysohn ⊕ RudinDowker.Space` — Hausdorff, not Urysohn, strongly connected, biconnected,
   no dispersion point, not countably metacompact.
3. `TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice`:
   `B = IrregularLattice` — Urysohn, not regular, strongly connected, biconnected, no dispersion
   point, countably metacompact.
4. `TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin`:
   `B = IrregularLattice ⊕ RudinDowker.Space` — Urysohn, not regular, strongly connected,
   biconnected, no dispersion point, not countably metacompact.
5. `TopologyByExample.UltrafilterCorkscrewTreeUnit`:
   `B = PUnit` — regular, T₁ (hence Hausdorff and Urysohn), not functionally Hausdorff, strongly
   connected, biconnected, no dispersion point, countably metacompact.
6. `TopologyByExample.UltrafilterCorkscrewTreeRudin`:
   `B = RudinDowker.Space` — regular, T₁, not functionally Hausdorff, strongly connected,
   biconnected, no dispersion point, not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Topology TopologicalSpace

namespace TopologyByExample

/-! ### 1. Hausdorff, not Urysohn, strongly connected, biconnected, dispersion-free, CM -/

/-- The ultrafilter corkscrew tree over `NonUrysohn`. -/
abbrev UltrafilterCorkscrewTreeNonUrysohn : Type :=
  UltrafilterCorkscrewTree NonUrysohn

namespace UltrafilterCorkscrewTreeNonUrysohn

/-- `UltrafilterCorkscrewTreeNonUrysohn` is nonempty. -/
theorem nonempty : Nonempty UltrafilterCorkscrewTreeNonUrysohn := inferInstance

/-- `UltrafilterCorkscrewTreeNonUrysohn` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCorkscrewTreeNonUrysohn :=
  UltrafilterCorkscrewTree.not_subsingleton

/-- `UltrafilterCorkscrewTreeNonUrysohn` is Hausdorff. -/
theorem t2Space : T2Space UltrafilterCorkscrewTreeNonUrysohn :=
  UltrafilterCorkscrewTree.t2Space

/-- `UltrafilterCorkscrewTreeNonUrysohn` is not Urysohn. -/
theorem not_t25Space : ¬T25Space UltrafilterCorkscrewTreeNonUrysohn :=
  UltrafilterCorkscrewTree.not_t25Space_of_not NonUrysohn.not_t25Space

/-- `UltrafilterCorkscrewTreeNonUrysohn` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace UltrafilterCorkscrewTreeNonUrysohn :=
  UltrafilterCorkscrewTree.stronglyConnectedSpace

/-- `UltrafilterCorkscrewTreeNonUrysohn` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterCorkscrewTreeNonUrysohn :=
  UltrafilterCorkscrewTree.biconnectedSpace

/-- `UltrafilterCorkscrewTreeNonUrysohn` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterCorkscrewTreeNonUrysohn :=
  UltrafilterCorkscrewTree.not_hasDispersionPoint

/-- `UltrafilterCorkscrewTreeNonUrysohn` is countably metacompact. -/
theorem countablyMetacompactSpace :
    CountablyMetacompactSpace UltrafilterCorkscrewTreeNonUrysohn := by
  let : MetacompactSpace NonUrysohn := metacompactSpace_of_countable_of_t1Space
  exact UltrafilterCorkscrewTree.countablyMetacompactSpace

end UltrafilterCorkscrewTreeNonUrysohn

/-! ### 2. Hausdorff, not Urysohn, strongly connected, biconnected, dispersion-free, ¬CM -/

/-- The ultrafilter corkscrew tree over `NonUrysohn ⊕ RudinDowker.Space`. -/
abbrev UltrafilterCorkscrewTreeNonUrysohnRudin : Type :=
  UltrafilterCorkscrewTree (NonUrysohn ⊕ RudinDowker.Space)

namespace UltrafilterCorkscrewTreeNonUrysohnRudin

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is nonempty. -/
theorem nonempty : Nonempty UltrafilterCorkscrewTreeNonUrysohnRudin := inferInstance

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCorkscrewTreeNonUrysohnRudin :=
  UltrafilterCorkscrewTree.not_subsingleton

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is Hausdorff. -/
theorem t2Space : T2Space UltrafilterCorkscrewTreeNonUrysohnRudin :=
  UltrafilterCorkscrewTree.t2Space

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is not Urysohn. -/
theorem not_t25Space : ¬T25Space UltrafilterCorkscrewTreeNonUrysohnRudin := by
  refine UltrafilterCorkscrewTree.not_t25Space_of_not fun _ ↦ ?_
  exact NonUrysohn.not_t25Space
    (S1ClusterCTree.t25Space_of_injective_continuous
      (f := (Sum.inl : NonUrysohn → NonUrysohn ⊕ RudinDowker.Space))
      Sum.inl_injective continuous_inl)

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is strongly connected. -/
theorem stronglyConnectedSpace :
    StronglyConnectedSpace UltrafilterCorkscrewTreeNonUrysohnRudin :=
  UltrafilterCorkscrewTree.stronglyConnectedSpace

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterCorkscrewTreeNonUrysohnRudin := by
  let : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  let : TotallyDisconnectedSpace (NonUrysohn ⊕ RudinDowker.Space) :=
    S1ClusterCTree.totallyDisconnectedSpace_sum
  exact UltrafilterCorkscrewTree.biconnectedSpace

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` has no dispersion point. -/
theorem not_hasDispersionPoint :
    ¬HasDispersionPoint UltrafilterCorkscrewTreeNonUrysohnRudin :=
  UltrafilterCorkscrewTree.not_hasDispersionPoint

/-- `UltrafilterCorkscrewTreeNonUrysohnRudin` is not countably metacompact. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace UltrafilterCorkscrewTreeNonUrysohnRudin := by
  refine UltrafilterCorkscrewTree.not_countablyMetacompactSpace_of_not fun _ ↦ ?_
  let : CountablyMetacompactSpace RudinDowker.Space :=
    (IsClosedEmbedding.inr (X := NonUrysohn)
      (Y := RudinDowker.Space)).countablyMetacompactSpace
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end UltrafilterCorkscrewTreeNonUrysohnRudin

/-! ### 3. Urysohn, not regular, strongly connected, biconnected, dispersion-free, CM -/

/-- The ultrafilter corkscrew tree over `IrregularLattice`. -/
abbrev UltrafilterCorkscrewTreeIrregularLattice : Type :=
  UltrafilterCorkscrewTree IrregularLattice

namespace UltrafilterCorkscrewTreeIrregularLattice

/-- `UltrafilterCorkscrewTreeIrregularLattice` is nonempty. -/
theorem nonempty : Nonempty UltrafilterCorkscrewTreeIrregularLattice := inferInstance

/-- `UltrafilterCorkscrewTreeIrregularLattice` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCorkscrewTreeIrregularLattice :=
  UltrafilterCorkscrewTree.not_subsingleton

/-- `UltrafilterCorkscrewTreeIrregularLattice` is Urysohn. -/
theorem t25Space : T25Space UltrafilterCorkscrewTreeIrregularLattice :=
  UltrafilterCorkscrewTree.t25Space

/-- `UltrafilterCorkscrewTreeIrregularLattice` is not regular. -/
theorem not_regularSpace : ¬RegularSpace UltrafilterCorkscrewTreeIrregularLattice :=
  UltrafilterCorkscrewTree.not_regularSpace_of_not fun _ ↦
    IrregularLattice.not_semiregularSpace inferInstance

/-- `UltrafilterCorkscrewTreeIrregularLattice` is strongly connected. -/
theorem stronglyConnectedSpace :
    StronglyConnectedSpace UltrafilterCorkscrewTreeIrregularLattice :=
  UltrafilterCorkscrewTree.stronglyConnectedSpace

/-- `UltrafilterCorkscrewTreeIrregularLattice` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterCorkscrewTreeIrregularLattice :=
  UltrafilterCorkscrewTree.biconnectedSpace

/-- `UltrafilterCorkscrewTreeIrregularLattice` has no dispersion point. -/
theorem not_hasDispersionPoint :
    ¬HasDispersionPoint UltrafilterCorkscrewTreeIrregularLattice :=
  UltrafilterCorkscrewTree.not_hasDispersionPoint

/-- `UltrafilterCorkscrewTreeIrregularLattice` is countably metacompact. -/
theorem countablyMetacompactSpace :
    CountablyMetacompactSpace UltrafilterCorkscrewTreeIrregularLattice := by
  let : MetacompactSpace IrregularLattice := metacompactSpace_of_countable_of_t1Space
  exact UltrafilterCorkscrewTree.countablyMetacompactSpace

end UltrafilterCorkscrewTreeIrregularLattice

/-! ### 4. Urysohn, not regular, strongly connected, biconnected, dispersion-free, ¬CM -/

/-- The ultrafilter corkscrew tree over `IrregularLattice ⊕ RudinDowker.Space`. -/
abbrev UltrafilterCorkscrewTreeIrregularLatticeRudin : Type :=
  UltrafilterCorkscrewTree (IrregularLattice ⊕ RudinDowker.Space)

namespace UltrafilterCorkscrewTreeIrregularLatticeRudin

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is nonempty. -/
theorem nonempty : Nonempty UltrafilterCorkscrewTreeIrregularLatticeRudin := inferInstance

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  UltrafilterCorkscrewTree.not_subsingleton

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is Urysohn. -/
theorem t25Space : T25Space UltrafilterCorkscrewTreeIrregularLatticeRudin := by
  let : T25Space (IrregularLattice ⊕ RudinDowker.Space) := S1ClusterCTree.t25Space_sum
  exact UltrafilterCorkscrewTree.t25Space

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is not regular. -/
theorem not_regularSpace : ¬RegularSpace UltrafilterCorkscrewTreeIrregularLatticeRudin := by
  refine UltrafilterCorkscrewTree.not_regularSpace_of_not fun _ ↦ ?_
  let : RegularSpace IrregularLattice :=
    (IsOpenEmbedding.inl (X := IrregularLattice)
      (Y := RudinDowker.Space)).isInducing.regularSpace
  exact IrregularLattice.not_semiregularSpace inferInstance

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is strongly connected. -/
theorem stronglyConnectedSpace :
    StronglyConnectedSpace UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  UltrafilterCorkscrewTree.stronglyConnectedSpace

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterCorkscrewTreeIrregularLatticeRudin := by
  let : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  let : TotallyDisconnectedSpace (IrregularLattice ⊕ RudinDowker.Space) :=
    S1ClusterCTree.totallyDisconnectedSpace_sum
  exact UltrafilterCorkscrewTree.biconnectedSpace

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` has no dispersion point. -/
theorem not_hasDispersionPoint :
    ¬HasDispersionPoint UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  UltrafilterCorkscrewTree.not_hasDispersionPoint

/-- `UltrafilterCorkscrewTreeIrregularLatticeRudin` is not countably metacompact. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace UltrafilterCorkscrewTreeIrregularLatticeRudin := by
  refine UltrafilterCorkscrewTree.not_countablyMetacompactSpace_of_not fun _ ↦ ?_
  let : CountablyMetacompactSpace RudinDowker.Space :=
    (IsClosedEmbedding.inr (X := IrregularLattice)
      (Y := RudinDowker.Space)).countablyMetacompactSpace
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end UltrafilterCorkscrewTreeIrregularLatticeRudin

/-! ### 5. Regular, T₁, strongly connected, biconnected, dispersion-free, CM -/

/-- The ultrafilter corkscrew tree over `PUnit`. -/
abbrev UltrafilterCorkscrewTreeUnit : Type :=
  UltrafilterCorkscrewTree PUnit

namespace UltrafilterCorkscrewTreeUnit

/-- `UltrafilterCorkscrewTreeUnit` is nonempty. -/
theorem nonempty : Nonempty UltrafilterCorkscrewTreeUnit := inferInstance

/-- `UltrafilterCorkscrewTreeUnit` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.not_subsingleton

/-- `UltrafilterCorkscrewTreeUnit` is T₁. -/
theorem t1Space : T1Space UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.t1Space

/-- `UltrafilterCorkscrewTreeUnit` is regular. -/
theorem regularSpace : RegularSpace UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.regularSpace

/-- `UltrafilterCorkscrewTreeUnit` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.stronglyConnectedSpace

/-- `UltrafilterCorkscrewTreeUnit` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.biconnectedSpace

/-- `UltrafilterCorkscrewTreeUnit` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.not_hasDispersionPoint

/-- `UltrafilterCorkscrewTreeUnit` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace UltrafilterCorkscrewTreeUnit :=
  UltrafilterCorkscrewTree.countablyMetacompactSpace

end UltrafilterCorkscrewTreeUnit

/-! ### 6. Regular, T₁, strongly connected, biconnected, dispersion-free, ¬CM -/

/-- The ultrafilter corkscrew tree over `RudinDowker.Space`. -/
abbrev UltrafilterCorkscrewTreeRudin : Type :=
  UltrafilterCorkscrewTree RudinDowker.Space

namespace UltrafilterCorkscrewTreeRudin

/-- `UltrafilterCorkscrewTreeRudin` is nonempty. -/
theorem nonempty : Nonempty UltrafilterCorkscrewTreeRudin := inferInstance

/-- `UltrafilterCorkscrewTreeRudin` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCorkscrewTreeRudin :=
  UltrafilterCorkscrewTree.not_subsingleton

/-- `UltrafilterCorkscrewTreeRudin` is T₁. -/
theorem t1Space : T1Space UltrafilterCorkscrewTreeRudin :=
  UltrafilterCorkscrewTree.t1Space

/-- `UltrafilterCorkscrewTreeRudin` is regular. -/
theorem regularSpace : RegularSpace UltrafilterCorkscrewTreeRudin :=
  UltrafilterCorkscrewTree.regularSpace

/-- `UltrafilterCorkscrewTreeRudin` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace UltrafilterCorkscrewTreeRudin :=
  UltrafilterCorkscrewTree.stronglyConnectedSpace

/-- `UltrafilterCorkscrewTreeRudin` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterCorkscrewTreeRudin := by
  let : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact UltrafilterCorkscrewTree.biconnectedSpace

/-- `UltrafilterCorkscrewTreeRudin` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterCorkscrewTreeRudin :=
  UltrafilterCorkscrewTree.not_hasDispersionPoint

/-- `UltrafilterCorkscrewTreeRudin` is not countably metacompact. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace UltrafilterCorkscrewTreeRudin :=
  UltrafilterCorkscrewTree.not_countablyMetacompactSpace_of_not fun _ ↦
    RudinDowker.not_countablyParacompactSpace
      countablyParacompactSpace_of_normal_countablyMetacompact

end UltrafilterCorkscrewTreeRudin

end TopologyByExample
