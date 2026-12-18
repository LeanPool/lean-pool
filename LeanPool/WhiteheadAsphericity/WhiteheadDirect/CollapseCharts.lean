/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CollapseCWMap
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Survivors

/-!
# Surviving characteristic maps and the erased intervals

The old boundary subdivision can still be used on both quotient spaces.
Each retained interval traverses its old edge. Each erased interval is
constant, even upstairs where different components collapse independently.
-/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

theorem source_finite : CWComplex.Finite (P.sourceStage F L h).carrier :=
  letI := m.src.internal
  (P.sourceCW F L h).stageFinite

theorem target_finite : CWComplex.Finite (P.targetStage F L h).carrier :=
  letI := Rose.Charts.cw P.tgt.marking
  (P.targetCW F L h).stageFinite

/-- Identify the retained old disks with the two-cells of the collapsed source. -/
def newDisks :
    {j : (Σ j : Fin m.faces, Fin (m.X.k j)) // j.1 ∉ F} ≃
      RelCWComplex.cell (P.sourceStage F L h).carrier 2 :=
  (P.sourceSurvivingFaces F L h (P.projectSource F L h).proj).symm

/-- Identify the retained old edges with the one-cells of the collapsed source. -/
def newEdges :
    {e : Fin m.edges // m.X.letter (m.X.label (e, true)) ∉ L} ≃
      RelCWComplex.cell (P.sourceStage F L h).carrier 1 :=
  (P.sourceSurvivingEdges F L h (P.projectSource F L h).proj).symm

/-- Identify the retained old relators with the two-cells of the collapsed target. -/
def newFaces :
    {j : Fin m.faces // j ∉ F} ≃ RelCWComplex.cell (P.targetStage F L h).carrier 2 :=
  (P.targetSurvivingFaces F L h (P.projectTarget F L h).proj).symm

/-- Identify the retained old generators with the one-cells of the collapsed target. -/
def newLetters :
    {l : Fin m.letters // l ∉ L} ≃ RelCWComplex.cell (P.targetStage F L h).carrier 1 :=
  (P.targetSurvivingEdges F L h (P.projectTarget F L h).proj).symm

/-- Evaluate the characteristic map of a two-cell on its coordinate disk. -/
def chart (A : Stage.{u}) (j : RelCWComplex.cell A.carrier 2) (z : Disk 2) : A.carrier :=
  letI := A.internal
  RelCWComplex.map (C := (univ : Set A.carrier)) 2 j z.val

theorem source_chart (j : Σ j : Fin m.faces, Fin (m.X.k j)) (hj : j.1 ∉ F) (z : Disk 2) :
    chart (P.sourceStage F L h) (P.newDisks F L h ⟨j, hj⟩) z =
      P.sourceProj F L h (m.faceAt (P.face j) z) := by
  let := m.src.internal
  exact (P.sourceCW F L h).map_stage 2 (P.newDisks F L h ⟨j, hj⟩) z.val

theorem target_chart (j : Fin m.faces) (hj : j ∉ F) (z : Disk 2) :
    chart (P.targetStage F L h) (P.newFaces F L h ⟨j, hj⟩) z =
      P.targetProj F L h (P.tgt.disks.chart j z) := by
  let := Rose.Charts.cw P.tgt.marking
  refine ((P.targetCW F L h).map_stage 2 (P.newFaces F L h ⟨j, hj⟩) z.val).trans ?_
  exact congrArg (P.targetProj F L h)
    (Rose.Charts.total_apply P.tgt.marking (.face j) z.val z.property)

theorem maps_chart (j : Σ j : Fin m.faces, Fin (m.X.k j)) (hj : j.1 ∉ F) (z : Disk 2) :
    P.quotientMap F L h (chart (P.sourceStage F L h) (P.newDisks F L h ⟨j, hj⟩) z) =
      chart (P.targetStage F L h) (P.newFaces F L h ⟨j.1, hj⟩) z := by
  rw [P.source_chart, P.target_chart, ← P.maps j z]
  exact (DFunLike.congr_fun (P.quotient_commutes F L h) _).symm

theorem retained_walk (a : m.End) (ha : m.X.letter (m.X.label (a.1, true)) ∉ L) (t : I) :
    letI := (P.sourceStage F L h).internal
    EdgeMap.oriented (X := (P.sourceStage F L h).carrier) (P.newEdges F L h ⟨a.1, ha⟩) a.2 t =
      P.sourceProj F L h (m.walk P.src.edge a t) := by
  let := m.src.internal
  exact (P.sourceCW F L h).oriented (P.newEdges F L h ⟨a.1, ha⟩) a.2 t

theorem erased_walk (a : m.End) (ha : m.X.letter (m.X.label a) ∈ L) (s t : I) :
    P.sourceProj F L h (m.walk P.src.edge a s) =
      P.sourceProj F L h (m.walk P.src.edge a t) := by
  let := m.src.internal
  have he : m.X.letter (m.X.label (a.1, true)) ∈ L := by
    rcases a with ⟨e, b⟩
    cases b
    · change m.X.letter (m.X.label (e, !false)) ∈ L
      rwa [m.disks.consistent, m.X.letter_opp]
    · exact ha
  have hc := (P.preimage F L h).closedCell_subset_of_mem ((P.preimage_edge F L h a.1).mpr he)
  rw [← EdgeMap.oriented_range (X := m.src.carrier) _ a.2] at hc
  have pc : IsPathConnected (RelCWComplex.closedCell
      (C := (univ : Set m.src.carrier)) 1 (P.src.edge a.1)) :=
    (isPathConnected_closedBall zero_le_one).image' (RelCWComplex.continuousOn _ _)
  rw [← EdgeMap.oriented_range (X := m.src.carrier) _ a.2] at pc
  have ht := pc.joinedIn
    _ (Set.mem_range_self s) _ (Set.mem_range_self t)
  exact congrArg (P.sourceCW F L h).homeo
    (((P.projectSource F L h).fibers _ _).mpr (.inr (ht.mono hc)))

/-- The three constant sides remain constant. -/
theorem quotient_sides (j : Σ j : Fin m.faces, Fin (m.X.k j)) (hj : j.1 ∉ F)
    (u v : I) (side : u = 0 ∨ u = 1 ∨ v = 1) :
    chart (P.sourceStage F L h) (P.newDisks F L h ⟨j, hj⟩) (Rose.square u v) =
    chart (P.sourceStage F L h) (P.newDisks F L h ⟨j, hj⟩) (Rose.square 0 0) := by
  rw [P.source_chart, P.source_chart, P.sides j u v side]

/-- Every surviving disk still has its original subdivision. A deleted
letter gives a pause at the starting vertex of the corresponding lift. -/
theorem quotient_bottom (j : Fin m.faces) (hj : j ∉ F) (k : Fin (m.X.k j))
    (p : Fin m.positions) (u v : List (Fin m.positions))
    (word : P.tgt.positions j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    chart (P.sourceStage F L h) (P.newDisks F L h ⟨⟨j, k⟩, hj⟩) (Rose.square s 0) =
      P.sourceProj F L h (m.walk P.src.edge (m.disks.endAt p k.val)
        (if m.X.letter (m.W.start p) ∈ L then 0 else t)) := by
  rw [P.source_chart, P.bottom j k p u v word t s time]
  split
  · rename_i mem
    apply P.erased_walk F L h
    have own := (P.tgt.owner j p).mp (by simp [word])
    rwa [m.disks.labels p k.val (by rw [own]; exact k.isLt)]
  · rfl

end WhiteheadDirect.Model.Polygon
