/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Preimage
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.UnusedCell
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.VertexEnds

/-!
# An essential map survives deletion of a contractible support

If all faces are selected, the map takes values in the support except
possibly on unused edges. Those edges are bridges since the source has
no infinite cyclic quotient. Cutting them leaves maps into a contractible
space. In particular a counterexample has a face.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

private theorem vertex_to_point (ess : m.Essential) (v : EdgeMap.vertex m.src.carrier) :
    m.f (EdgeMap.point (X := m.src.carrier) v).val = P.tgt.marking.pt.val := by
  obtain ⟨w, rfl⟩ := m.vert.surjective v
  exact P.vertex_image ess w

include P in
theorem properSupport (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters))
    (h : Supported m.X F L) (ess : m.Essential) (z : m.NoZ)
    (ctr : ContractibleSpace (P.tgt.marking.selected F L)) : ∃ j, j ∉ F := by
  classical
  by_contra hn
  have all : ∀ j, j ∈ F := fun j => Classical.byContradiction fun hj => hn ⟨j, hj⟩
  let : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  let := m.sc
  let := m.src.localPathConnected
  let U (e : Fin m.edges) := RelCWComplex.openCell (C := (univ : Set m.src.carrier))
    1 (P.src.edge e)
  let s := Finset.univ.filter (fun e => ¬ m.disks.Uses e)
  apply ess
  apply null_off_bridges U s ctr m.f
  · intro x hx
    obtain ⟨⟨n, i⟩, hi⟩ := Stage.exists_part x
    have ho : x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) n i := by
      rw [Stage.internal_openCell]
      exact hi
    match n with
    | 0 =>
      obtain ⟨w, _, rfl⟩ := ho
      rw [Subsingleton.elim w 0] at hx
      exact (hx (Or.inl (Or.inl (P.vertex_to_point ess i)))).elim
    | 1 =>
      obtain ⟨e, rfl⟩ := P.src.edge.surjective i
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho⟩
      rintro ⟨p, t, ht, rfl⟩
      apply hx
      apply (P.edge_preimage_iff F L h (m.disks.endAt p t) ho).mpr
      rw [m.disks.labels p t ht]
      exact h (m.X.owner p) (all _) _ p ((m.W.occurs _ p).mpr rfl) rfl
    | 2 =>
      obtain ⟨j, rfl⟩ := P.face.surjective i
      exact (hx ((P.face_preimage_iff F L h j ho).mpr (all _))).elim
    | k+3 => exact ((m.src.dim (k+3) (by omega)).false i).elim
  · intro e he
    have unused := (Finset.mem_filter.mp he).2
    have avoid (j : RelCWComplex.cell (univ : Set m.src.carrier) 2) :
        Disjoint (RelCWComplex.cellFrontier 2 j) (U e) :=
      Classical.byContradiction fun hit => unused (P.src.incidence j e hit)
    let p := (incl (EdgeMap.graph m.src.carrier)).comp (EdgeMap.path (X := m.src.carrier)
      (P.src.edge e))
    obtain ⟨x, hx⟩ := z
    have free := EdgeMap.freeArc_deleteEdge (X := m.src.carrier) m.src.dim (P.src.edge e) avoid
    obtain ⟨q, b⟩ := free.bridge (Period.lift x hx)
    have endpoint (t : I) (ht : t = 0 ∨ t = 1) :
        m.f (p t) ∈ P.tgt.marking.selected F L := by
      obtain ⟨v, hv⟩ := EdgeMap.endpoint (X := m.src.carrier) (P.src.edge e) t ht
      exact Or.inl (Or.inl ((congrArg (fun a : EdgeMap.graph m.src.carrier => m.f a.val) hv).trans
        (P.vertex_to_point ess v)))
    exact ⟨EdgeMap.deleteEdge (X := m.src.carrier) m.src.dim (P.src.edge e) avoid, p, q, b,
      endpoint 0 (.inl rfl), endpoint 1 (.inr rfl), fun _ hy hrest => hrest hy⟩

include P in
/-- Apply the support argument to the target vertex alone. -/
theorem exists_face (ess : m.Essential) (z : m.NoZ) : Nonempty (Fin m.faces) := by
  let S := P.tgt.marking.selected ∅ ∅
  let x : S := ⟨_, Or.inl (Or.inl rfl)⟩
  have eq : ContinuousMap.id S = ContinuousMap.const _ x := by
    apply ContinuousMap.ext
    rintro ⟨y, hy⟩
    apply Subtype.ext
    rcases hy with (rfl|⟨l, _⟩)|⟨j, _⟩
    · rfl
    · exact (Finset.notMem_empty _ l.property).elim
    · exact (Finset.notMem_empty _ j.property).elim
  have ctr : ContractibleSpace S :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨x, by rw [eq]⟩
  obtain ⟨j, _⟩ := P.properSupport ∅ ∅ (by intro j hj; simp at hj) ess z ctr
  exact ⟨j⟩

end WhiteheadDirect.Model.Polygon
