/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OrientedEdge

/-!
# Pulling a supported target subcomplex back along a polygonal map

Each open source edge maps into the open edge of its signed label. Each
open source disk maps into the interior of its numbered disk. Thus the
inverse image of the selected closed subcomplex is a union of whole open
cells, including any isolated vertices it contains.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m)

private theorem interior_sign (t : I) (ht : ¬ (t = 0 ∨ t = 1)) (b : Bool) :
    ¬ ((if b then t else unitInterval.symm t) = 0 ∨
       (if b then t else unitInterval.symm t) = 1) := by
  cases b with
  | true => exact ht
  | false =>
    rintro (h|h)
    · exact ht (.inr (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_one.symm)))
    · exact ht (.inl (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_zero.symm)))

theorem maps_edge (a : m.End) :
    letI := m.src.internal
    letI := Rose.Charts.cw P.tgt.marking
    MapsTo m.f (RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 1 (P.src.edge a.1))
      (RelCWComplex.openCell (C := (univ : Set m.tgt.carrier)) 1
        (GraphSpace.Charts.Cell.edge (m.X.letter (m.X.label a)))) := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  intro x hx
  have hr := RelCWComplex.openCell_subset_closedCell (C := (univ : Set m.src.carrier))
    1 (P.src.edge a.1) hx
  rw [← EdgeMap.oriented_range (X := m.src.carrier) _ a.2] at hr
  obtain ⟨t, rfl⟩ := hr
  have ht : ¬ (t = 0 ∨ t = 1) := fun he =>
    (EdgeMap.oriented_notMem_openCell_iff (X := m.src.carrier) _ _ _).mpr he hx
  change m.f (m.walk P.src.edge a t) ∈ _
  rw [P.src.reads, P.signed]
  let b := (m.X.direction (m.X.label a)).2
  obtain ⟨z, hz⟩ := Rose.Charts.time_onto (if b then t else unitInterval.symm t)
  have ho : z.val ∈ ball 0 1 := by
    rw [mem_ball]
    apply lt_of_le_of_ne (mem_closedBall.mp z.property)
    intro hs
    have ht' := Rose.Charts.time_boundary z (mem_sphere.mpr hs)
    rw [hz] at ht'
    exact interior_sign t ht b ht'
  refine ⟨z.val, ho, ?_⟩
  let l := m.X.letter (m.X.label a)
  change Rose.Charts.total P.tgt.marking (.edge l) z.val = _
  rw [Rose.Charts.total_apply _ _ _ z.property]
  exact congrArg (fun s => (P.tgt.marking.b.edge l s).val) hz

theorem maps_face (j : Σ j : Fin m.faces, Fin (m.X.k j)) :
    letI := m.src.internal
    letI := Rose.Charts.cw P.tgt.marking
    MapsTo m.f (RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 2 (P.face j))
      (RelCWComplex.openCell (C := (univ : Set m.tgt.carrier)) 2
        (GraphSpace.Charts.Cell.face j.1)) := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, hz, ?_⟩
  exact (Rose.Charts.total_apply P.tgt.marking (.face j.1) z
    (ball_subset_closedBall hz)).trans (P.maps j ⟨z, ball_subset_closedBall hz⟩).symm

variable (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters)) (h : Supported m.X F L)

include h in
private theorem selected_iff {n : ℕ} (i : Rose.Charts.Cell.{u} (Fin m.faces) (Fin m.letters) n)
    {x : m.tgt.carrier} (hx : letI := Rose.Charts.cw P.tgt.marking
      x ∈ RelCWComplex.openCell (C := (univ : Set m.tgt.carrier)) n i) :
    x ∈ P.tgt.marking.selected F L ↔ i ∈ Rose.Marking.retained F L n := by
  let := Rose.Charts.cw P.tgt.marking
  let D := P.tgt.marking.subcomplex F L (P.tgt.support F L h)
  change x ∈ (D : Set m.tgt.carrier) ↔ i ∈ D.I n
  constructor
  · intro hm
    by_contra hn
    exact (D.disjoint_openCell_subcomplex_of_notMem hn).notMem_of_mem_left hx hm
  · intro hi
    exact D.openCell_subset_of_mem hi hx

include h in
theorem edge_preimage_iff (a : m.End) {x : m.src.carrier}
    (hx : letI := m.src.internal
      x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 1 (P.src.edge a.1)) :
    m.f x ∈ P.tgt.marking.selected F L ↔ m.X.letter (m.X.label a) ∈ L := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  exact P.selected_iff F L h (.edge _) (P.maps_edge a hx)

include h in
theorem face_preimage_iff (j : Σ j : Fin m.faces, Fin (m.X.k j)) {x : m.src.carrier}
    (hx : letI := m.src.internal
      x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 2 (P.face j)) :
    m.f x ∈ P.tgt.marking.selected F L ↔ j.1 ∈ F := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  exact P.selected_iff F L h (.face _) (P.maps_face j hx)

include h in
theorem preimage_whole :
    letI := m.src.internal
    ∀ n (i : RelCWComplex.cell (univ : Set m.src.carrier) n) (x y : m.src.carrier),
      x ∈ RelCWComplex.openCell n i → y ∈ RelCWComplex.openCell n i →
      m.f x ∈ P.tgt.marking.selected F L → m.f y ∈ P.tgt.marking.selected F L := by
  let := m.src.internal
  intro n i x y hx hy he
  match n with
  | 0 =>
    obtain ⟨z, _, rfl⟩ := hx
    obtain ⟨w, _, rfl⟩ := hy
    rwa [Subsingleton.elim w z]
  | 1 =>
    obtain ⟨e, rfl⟩ := P.src.edge.surjective i
    exact (P.edge_preimage_iff F L h (e, true) hy).mpr
      ((P.edge_preimage_iff F L h (e, true) hx).mp he)
  | 2 =>
    obtain ⟨j, rfl⟩ := P.face.surjective i
    exact (P.face_preimage_iff F L h j hy).mpr ((P.face_preimage_iff F L h j hx).mp he)
  | k+3 => exact ((m.src.dim (k+3) (by omega)).false i).elim

/-- The source subcomplex lying over the selected part of the target. -/
def preimage : letI := m.src.internal
    CWComplex.Subcomplex (Set.univ : Set m.src.carrier) := by
  letI := m.src.internal
  let D := m.f ⁻¹' P.tgt.marking.selected F L
  let cells (n : ℕ) := {i : RelCWComplex.cell (univ : Set m.src.carrier) n |
    RelCWComplex.openCell n i ⊆ D}
  refine RelCWComplex.Subcomplex.mk D cells ((P.tgt.closed F L h).preimage m.f.continuous) ?_
  rw [empty_union]
  apply Subset.antisymm
  · exact iUnion_subset fun _ => iUnion_subset fun i => i.property
  · intro x hx
    obtain ⟨⟨n, i⟩, hi⟩ := Stage.exists_part x
    have ho : x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) n i := by
      rw [Stage.internal_openCell]
      exact hi
    have ht : i ∈ cells n := fun y hy => P.preimage_whole F L h n i x y ho hy hx
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨i, ht⟩, ho⟩⟩

theorem preimage_carrier : letI := m.src.internal
    (P.preimage F L h).carrier = m.f ⁻¹' P.tgt.marking.selected F L := rfl

include h in
theorem preimageLocal :
    LocallyPathConnectedSpace (m.f ⁻¹' P.tgt.marking.selected F L : Set m.src.carrier) := by
  let := m.src.internal
  exact m.preimage_local _ ⟨P.preimage F L h, rfl⟩

end WhiteheadDirect.Model.Polygon
