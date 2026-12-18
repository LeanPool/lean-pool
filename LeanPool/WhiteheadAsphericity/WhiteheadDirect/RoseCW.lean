/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BouquetGraph

/-!
# The one-vertex case of the graph cell structure

A marked bouquet already gives the graph and its edge parametrizations.
Apply the same chart construction as for any other finite graph.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose
universe u

namespace Charts

/-- The dimension-indexed cells of the bouquet and its attached disks. -/
abbrev Cell (J L : Type) := GraphSpace.Charts.Cell.{u} Unit L J

variable {X : Type u} [TopologicalSpace X] {J L : Type} {n : ℕ}
  {a : Attachment X J 2} {r : J → FreeGroup L} (m : Marking a r)

theorem no_cells (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} J L n) :=
  GraphSpace.Charts.no_cells n hn

variable [Finite L] [T2Space X]

/-- The graph realization of the bouquet. -/
abbrev graph : GraphSpace.{u} Unit L (fun _ => ()) := by
  letI : CompactSpace a.lower := m.b.quotient.surjective.compactSpace m.b.quotient.continuous
  exact m.b.asGraph (fun _ => true)

/-- Use the marked bouquet as the lower part of the attachment atlas. -/
def atlas : GraphSpace.Charts.Atlas (graph m) a := ⟨Homeomorph.refl _⟩

/-- The characteristic maps of the vertices, loops and disks from the atlas. -/
abbrev diskMap := GraphSpace.Charts.diskMap (atlas m)
/-- The characteristic partial equivalences from the atlas. -/
abbrev chart := GraphSpace.Charts.chart (atlas m)
/-- The total chart map on the full coordinate space. -/
abbrev total (c : Cell.{u} J L n) := GraphSpace.Charts.total (atlas m) c

theorem total_apply (c : Cell.{u} J L n) (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total m c z = diskMap m n c ⟨z,hz⟩ :=
  GraphSpace.Charts.total_apply (atlas m) c z hz

/-- The CW structure coming from the finite bouquet with its attached disks. -/
@[instance_reducible] def cw [Finite J] : CWComplex (univ : Set X) :=
  GraphSpace.Charts.cw (atlas m)

end Charts

variable {X : Type u} [TopologicalSpace X] {J L : Type}
    {a : Attachment X J 2} {r : J → FreeGroup L}

theorem Marking.joined (m : Marking a r) (x : X) : Joined m.pt.val x := by
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with y|⟨j,z⟩
  · obtain ⟨t,rfl⟩ := m.b.quotient.surjective y
    rcases t with _|⟨l,s⟩
    · exact Joined.refl _
    · let f := (incl a.lower).comp (m.b.edge l).toContinuousMap
      let p : Path 0 s := ⟨⟨fun t => min t s,continuous_id.min continuous_const⟩,
        min_eq_left bot_le,min_eq_right le_top⟩
      have h : Joined (f 0) (f s) := ⟨p.map f.continuous⟩
      have hz : f 0 = m.pt.val := congrArg Subtype.val (m.b.edge l).source
      rw [hz] at h
      exact h
  · have h : Joined (a.chart j (square 0 0)) (a.chart j z) :=
      ⟨(PathConnectedSpace.somePath (square 0 0) z).map (a.chart j).continuous⟩
    rw [m.sides j 0 0 (.inl rfl)] at h
    exact h

theorem Marking.finiteCW [T2Space X] [Finite J] [Finite L] (m : Marking a r) :
    letI := Charts.cw m; CWComplex.Finite (univ : Set X) :=
  GraphSpace.Charts.finiteStage (Charts.atlas m)

/-- Every finite marked presentation carries a connected, finite CW
structure of dimension at most two on the given Hausdorff space. -/
theorem Marking.stage [T2Space X] [Finite J] [Finite L] (m : Marking a r) :
    ∃ c : CWComplex (Set.univ : Set X), letI := c
    CWComplex.Finite (Set.univ : Set X) ∧ DimLETwo (Set.univ : Set X) ∧ ConnectedSpace X := by
  let : PathConnectedSpace X :=
    ⟨⟨m.pt.val⟩,fun x y => (m.joined x).symm.trans (m.joined y)⟩
  let : CWComplex (Set.univ : Set X) := Charts.cw m
  exact ⟨Charts.cw m,m.finiteCW,Charts.no_cells (J := J) (L := L),inferInstance⟩

end WhiteheadDirect.Rose
