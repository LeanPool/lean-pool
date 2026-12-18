/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanIndex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortReading
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.IntervalTarget
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BoundaryIncidence

/-!
# Transporting a presentation to the numbered polygonal space
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

namespace Model.TargetData

section Relabel
variable {X : Type*} [TopologicalSpace X] [T2Space X] {D E : Type*} [Finite D]

/-- Reindex an attachment's disks along an equivalence of index types. -/
def renumberDisks (a : Attachment X E 2) [CompactSpace a.lower] (e : D ≃ E) :
    Attachment X D 2 where
  lower := a.lower
  closed_lower := a.closed_lower
  chart i := a.chart (e i)
  boundary i := a.boundary (e i)
  interior i := a.interior (e i)
  disjoint i j z w hz hw h :=
    (a.disjoint (e i) (e j) z w hz hw h).imp_left fun he => e.injective he
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_subtype_val,
        continuous_sigma fun j => (a.chart (e j)).continuous⟩)
    intro x
    obtain ⟨r, rfl⟩ := a.quotient.surjective x
    rcases r with y|⟨j, z⟩
    · exact ⟨.inl y, rfl⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨.inr ⟨i, z⟩, rfl⟩

/-- Reindex the generator loops of a bouquet without changing its underlying space. -/
def renumberBouquet {x : X} (b : Rose.Bouquet E x) (e : D ≃ E) :
    Rose.Bouquet D x where
  edge a := b.edge (e a)
  away a := b.away (e a)
  disjoint a c s t ne h :=
    (b.disjoint (e a) (e c) s t ne h).imp_left fun he => e.injective he
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_const, continuous_sigma fun a => (b.edge (e
        a)).continuous⟩)
    intro y
    obtain ⟨r, rfl⟩ := b.quotient.surjective y
    rcases r with u|⟨k, t⟩
    · exact ⟨.inl u, rfl⟩
    · obtain ⟨a, rfl⟩ := e.surjective k
      exact ⟨.inr ⟨a, t⟩, rfl⟩

end Relabel

end Model.TargetData

variable {V E L J R K : Type}
namespace Plan
variable {W : Plan V E L J R K}

/-- Multiply the oriented labels of a boundary word in the free group. -/
def relator (W : Plan V E L J R K) (j : J) : FreeGroup L :=
  ((W.word j).map Plan.letter).prod

namespace Index

variable (C : W.Index) (S : W.Space.{u}) (sc : ConnectedSpace S.A.stage.carrier) (e : E)

theorem read (w : List (Fin C.r)) :
    FreeGroup.map C.letter (readWord (C.table S).diagram (w.map (C.table S).words.start)) =
      (((w.map C.pos).map W.start).map Plan.letter).prod := by
  induction w with
  | nil => simp [readWord]
  | cons p w ih =>
    simp only [List.map_cons, readWord, List.prod_cons, map_mul] at ih ⊢
    rw [ih]
    congr 1
    change FreeGroup.map C.letter
      (if (C.dir (C.name (W.start (C.pos p)))).2 then
        FreeGroup.of (C.dir (C.name (W.start (C.pos p)))).1 else
        (FreeGroup.of (C.dir (C.name (W.start (C.pos p)))).1)⁻¹) = _
    simp only [name, Equiv.apply_symm_apply, Plan.letter]
    split <;> simp

theorem ambient (amb : Ambient.{u} W.relator) :
    Ambient.{u} (fun j => readWord (C.table S).diagram
      ((C.lists.word j).map (C.table S).words.start)) := by
  apply amb.renumber C.face C.letter
  intro j
  rw [C.read, C.lists.map]
  rfl

theorem interval (j : Fin C.j) (p : Fin C.r) (u v : List (Fin C.r))
    (w : C.lists.word j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((C.lists.word j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    S.B.loop (C.face j) s = S.B.b.edge (C.letter (C.dir (C.name (W.start (C.pos p)))).1)
      (if (C.dir (C.name (W.start (C.pos p)))).2 then t else unitInterval.symm t) := by
  simp only [name, Equiv.apply_symm_apply]
  apply S.B.interval (C.face j) (W.start (C.pos p))
    ((u.map C.pos).map W.start) ((v.map C.pos).map W.start) _ t s
  · simpa only [word, ← C.lists.map j, List.length_map] using time
  · rw [word, ← C.lists.map j, w, List.map_append, List.map_cons, List.map_append, List.map_cons]

open Model.TargetData in
/-- Construct target marking data for the finite model and the given ambient presentation. -/
def target (amb : Ambient.{u} W.relator) : Model.TargetData (C.model S sc e) := by
  letI : Finite L := Finite.of_surjective _ C.letter.surjective
  letI : CompactSpace S.B.disks.lower := S.B.b.quotient.surjective.compactSpace
    S.B.b.quotient.continuous
  let a := renumberDisks S.B.disks C.face
  let b := renumberBouquet S.B.b C.letter
  exact Model.intervalTarget (C.model S sc e) C.lists.word C.lists.nodup C.lists.cycle.mem
    a S.B.pt b
    (fun j => S.B.loop (C.face j)) (fun j => S.B.bottom _) (fun j => S.B.sides _)
    (C.interval S) (C.ambient S amb)

/-- The oriented characteristic path of a target generator read by its finite direction index. -/
def label (i : Fin C.d) : C(I, S.B.stage.carrier) :=
  if (C.dir i).2 then (incl S.B.disks.lower).comp (S.B.b.edge (C.letter (C.dir
    i).1)).toContinuousMap
  else (incl S.B.disks.lower).comp (S.B.b.edge (C.letter (C.dir i).1)).symm.toContinuousMap

theorem signs (i : Fin C.d) (t : I) :
    C.label S i t = (S.B.b.edge (C.letter (C.dir i).1)
      (if (C.dir i).2 then t else unitInterval.symm t)).val := by
  unfold label
  split <;> rfl

theorem reads (a : Fin C.e × Bool) (t : I) :
    S.f ((C.graph S).walk a t) = C.label S ((C.table S).label a) t := by
  have eq : C.decode (C.edge a.1, a.2) = a := by simp [decode]
  have h := C.walk S (C.edge a.1, a.2) t
  rw [eq] at h
  rw [h, S.edge, C.signs]
  simp only [table, name, Equiv.apply_symm_apply]

theorem chart (i : Σ j : Fin C.j, Fin (C.k j)) (z : Disk 2) :
    (C.model S sc e).faceAt (C.faces S i) z = S.A.disks.chart (C.cells i) z :=
  S.A.chart _ _

theorem bottom (j : Fin C.j) (k : Fin (C.k j)) (p : Fin C.r) (u v : List (Fin C.r))
    (w : C.lists.word j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((C.lists.word j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    (C.model S sc e).faceAt (C.faces S ⟨j, k⟩) (Rose.square s 0) =
      (C.graph S).walk ((C.table S).ends p k.val) t := by
  rw [C.chart]
  exact (C.table S).follows j k p u v w t s time

theorem sides (i : Σ j : Fin C.j, Fin (C.k j)) (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 1) :
    (C.model S sc e).faceAt (C.faces S i) (Rose.square s t) =
      (C.model S sc e).faceAt (C.faces S i) (Rose.square 0 0) := by
  rw [C.chart, C.chart, S.sides _ _ _ h]

theorem marked (amb : Ambient.{u} W.relator) : (C.model S sc e).Marked := by
  let t := C.target S sc e amb
  let a : Model.SourceData (C.model S sc e) := {
    edge := (C.graph S).edge
    label := C.label S
    starts := (C.graph S).starts
    reads := C.reads S
    incidence := Model.boundary_incidence t (C.graph S).edge (C.faces S)
      (C.bottom S sc e) (C.sides S sc e) }
  refine ⟨⟨a, t, C.faces S, C.signs S, ?_, C.lists.cycle.order, C.bottom S sc e, C.sides S sc e⟩⟩
  intro i z
  erw [C.chart S sc e i z]
  exact S.disk ⟨C.face i.1, i.2⟩ z

end Index
end Plan
end WhiteheadDirect
