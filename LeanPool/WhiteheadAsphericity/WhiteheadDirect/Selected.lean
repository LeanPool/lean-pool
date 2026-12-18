/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RoseCW

/-! Geometric support of selected letters and relators in a marked presentation. -/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose.Marking
universe u
variable {X : Type u} [TopologicalSpace X] {J L : Type}
  {a : Attachment X J 2} {r : J → FreeGroup L} (m : Marking a r)

/-- The bouquet base point and the images of the selected generator loops. -/
def selectedGraph (B : Finset L) : Set X :=
  {x | x = m.pt.val ∨ ∃ l : B, ∃ t : I, (m.b.edge l.val t).val = x}

/-- The selected graph together with the images of the selected characteristic disks. -/
def selected (F : Finset J) (B : Finset L) : Set X :=
  {x | x ∈ m.selectedGraph B ∨ ∃ j : F, ∃ z, a.chart j.val z = x}

/-- The boundary loops of the selected disks lie in the selected graph. -/
def Supported (F : Finset J) (B : Finset L) : Prop :=
  ∀ j : F, ∀ t, (m.loop j.val t).val ∈ m.selectedGraph B

end WhiteheadDirect.Rose.Marking
