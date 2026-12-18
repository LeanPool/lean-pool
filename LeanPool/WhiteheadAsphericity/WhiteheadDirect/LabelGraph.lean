/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PolygonGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OccurrenceList

/-!
# Relabelling the edges of a polygonal graph

Each unoriented edge receives a new name. The sign of its old direction
specifies the orientation of the new loop. All vertices map to the base
of the bouquet, so the maps of the closed edges glue on the graph.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage CyclicTowers.Counting
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)
  {L X : Type*} [TopologicalSpace X] {x : X}

/-- Realize a loop on each closed edge, taking the constant value at all
vertices, including any isolated vertices. -/
private theorem graphLoops (p : Fin m.edges → Path x x) :
    ∃ f : C(EdgeMap.graph m.src.carrier, X),
      (∀ v, f (EdgeMap.point (X := m.src.carrier) v) = x) ∧
      ∀ e t, f (EdgeMap.path (X := m.src.carrier) (P.src.edge e) t) = p e t := by
  let : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  let : CompactSpace m.src.carrier := isCompact_univ_iff.mp (finite_compact univ)
  let c := ContinuousMap.const (Skel (univ : Set m.src.carrier) 1) x
  let d (i : EdgeMap.edge m.src.carrier) : C(Disk 1, X) :=
    ⟨fun z => p (P.src.edge.symm i) (Rose.Charts.time z),
      (p (P.src.edge.symm i)).continuous.comp Rose.Charts.time.continuous⟩
  have rim (i : EdgeMap.edge m.src.carrier) (z : Boundary 1) :
      d i ⟨z.val, sphere_subset_closedBall z.property⟩ = c (boundarySkel 1 i z) := by
    let w : Disk 1 := ⟨z.val, sphere_subset_closedBall z.property⟩
    change p (P.src.edge.symm i) (Rose.Charts.time w) = x
    rcases Rose.Charts.time_boundary w z.property with h|h
    · rw [h, Path.source]
    · rw [h, Path.target]
  refine ⟨extendSkel (C := (univ : Set m.src.carrier)) 1 c d rim, ?_, ?_⟩
  · intro v
    exact extendSkel_prior 1 c d rim (charSkel 0 v (OAI.EilenbergGanea.CWCover.diskCenter 0))
  · intro e t
    let z := TwoSphere.pack (fun _ : Fin 1 => t)
    have ht : Rose.Charts.time z = t := congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
    refine (extendSkel_disk 1 c d rim (P.src.edge e) z).trans ?_
    change p (P.src.edge.symm (P.src.edge e)) (Rose.Charts.time z) = p e t
    rw [ht, P.src.edge.symm_apply_apply]

variable (b : Rose.Bouquet L x) (name : Fin m.edges → L)

/-- Relabel the source graph using the orientations of the original labels. -/
theorem labelGraph :
    ∃ f : C(EdgeMap.graph m.src.carrier, X),
      (∀ v, f (EdgeMap.point (X := m.src.carrier) v) = x) ∧
      ∀ (a : m.End) (t : I), f (walkPoint P a t) =
        b.edge (name a.1) (if (m.X.direction (m.X.label a)).2 then t else σ t) := by
  let p (e : Fin m.edges) := if (m.X.direction (m.X.label (e, true))).2 then
    b.edge (name e) else (b.edge (name e)).symm
  obtain ⟨f, pt, walk⟩ := P.graphLoops p
  refine ⟨f, pt, ?_⟩
  rintro ⟨e, _|_⟩ t
  · change f (EdgeMap.path (X := m.src.carrier) (P.src.edge e) (σ t)) =
      b.edge (name e) (if (m.X.direction (m.X.label (e, false))).2 then t else σ t)
    have inv : m.X.label (e, false) = m.X.opp (m.X.label (e, true)) := m.disks.consistent e true
    rw [walk, inv, Diagram.opp, Equiv.apply_symm_apply]
    cases h : (m.X.direction (m.X.label (e, true))).2 <;> simp [p, h]
  · change f (EdgeMap.path (X := m.src.carrier) (P.src.edge e) t) =
      b.edge (name e) (if (m.X.direction (m.X.label (e, true))).2 then t else σ t)
    rw [walk]
    cases h : (m.X.direction (m.X.label (e, true))).2 <;> simp [p, h]

/-- Every loop of the bouquet is covered when every name occurs. -/
theorem label_onto (sur : Function.Surjective name) (f : C(EdgeMap.graph m.src.carrier, X))
    (pt : ∀ v, f (EdgeMap.point (X := m.src.carrier) v) = x)
    (reads : ∀ (a : m.End) (t : I), f (walkPoint P a t) =
      b.edge (name a.1) (if (m.X.direction (m.X.label a)).2 then t else σ t)) :
    Function.Surjective f := by
  intro y
  obtain ⟨_|⟨l, t⟩, rfl⟩ := b.quotient.surjective y
  · obtain ⟨z⟩ := m.sc.toNonempty
    obtain ⟨v⟩ := EdgeMap.vertex_nonempty (X := m.src.carrier) m.src.dim z
    exact ⟨_, pt v⟩
  · obtain ⟨e, rfl⟩ := sur l
    let a : m.End := (e, true)
    change ∃ w, f w = b.edge (name a.1) t
    by_cases h : (m.X.direction (m.X.label a)).2 = true
    · exact ⟨walkPoint P a t, by rw [reads, ite_eq_left h]⟩
    · exact ⟨walkPoint P a (σ t), by rw [reads, ite_eq_right h, unitInterval.symm_symm]⟩

end WhiteheadDirect.Model.Polygon
