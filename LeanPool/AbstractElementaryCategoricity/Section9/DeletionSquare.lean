/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionCover
public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionPair

/-! # Deletion square -/

@[expose] public section

namespace AEC.CubeScheme

universe u
open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {D : CubeScheme K n}
  {C : CubeScheme K (n + 1)} {E : CubeScheme K (n + 2)}
  {p : StationaryPrescription K _ C.W} {q : StationaryPrescription K _ D.W}
  {κ : Type u} {kd : MarkKinds C κ} {kd' : MarkKinds D κ} {i : Fin (n + 1)}
  {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}

/-- Two consecutive increments, with a deletion on their layers. The level condition is
obtained before choosing the second increment. -/
structure DeletionSquare (P : AxisDeletion C D i p q kd kd') (lower : Increment D C q)
    (upper : Increment C E p) (it : IteratedIncrement W r (n + 1) C p) : Prop where
  src : IsWorkingPackage C.W
  tgt : IsWorkingPackage D.W
  ready : ∀ {μ} (hμ : μ ∈ E.W.eligible), P.PairLevel (upper.lower.levels hμ)

namespace DeletionSquare

variable {P : AxisDeletion C D i p q kd kd'} {lo : Increment D C q} {up : Increment C E p}
  {it : IteratedIncrement W r (n + 1) C p} (G : DeletionSquare P lo up it)
  {μ ν : Cardinal.{u}} {hμ : μ ∈ E.W.eligible} {hν : ν ∈ E.W.eligible}

/-- The marked pair induced from a higher-dimensional object by the first deletion. -/
def pair (A : E.W.Object μ hμ) : MarkedPair K _ D.W q :=
  P.projectPair it (up.axis A).pair G.src G.tgt (G.ready hμ)

/-- A covering object for the projected pair in the lower increment. -/
noncomputable def cover (A : E.W.Object μ hμ) : lo.Cover (G.pair A) (up.lower.levels hμ) :=
  lo.cover _ _

variable (A : E.W.Object μ hμ) (B : E.W.Object ν hν)
  (f : SystemArrow K _ (E.W.asSystem hμ A) (E.W.asSystem hν B)) (hf : E.W.permitted A B f)

/-- The marked arrow on the pairs read from an arrow in the larger scheme. -/
noncomputable def pairArrow : MarkedArrow K _ D.W q (G.pair A) (G.pair B) :=
  P.projectArrow it ((up.arrows A B f).mp hf).choose G.src G.tgt (G.ready hμ) (G.ready hν)

/-- Transport the comparison of projected pairs to a system arrow between their covers. -/
noncomputable def arrow : SystemArrow K _ (C.W.asSystem _ (G.cover A).obj)
    (C.W.asSystem _ (G.cover B).obj) :=
  (G.cover A).arrow (G.cover B) (G.pairArrow A B f hf)

theorem arrow_permitted : C.W.permitted (G.cover A).obj (G.cover B).obj (G.arrow A B f hf) :=
  (G.cover A).arrow_permitted (G.cover B) _ (P.projectArrow_pos it _ G.src G.tgt (G.ready hμ)
    (G.ready hν)
    ((up.arrows A B f).mp hf).choose_spec.1)

/-- The chart carries its own source vertex. Reindexing the entire chart along a layer
equality avoids transporting elements of dependent vertex models separately. -/
structure Chart (w : (cubeShape.{u} (n + 1)).Vertex) where
  /-- The retained vertex addressed by this chart. -/
  vertex : (cubeShape.{u} (n + 2)).Vertex
  /-- The chart's comparison isomorphism at each eligible object of the larger scheme. -/
  iso : ∀ {μ} {hμ : μ ∈ E.W.eligible} (A : E.W.Object μ hμ),
    ((E.W.asSystem hμ A).obj vertex).carrier ≃[K.τ] ((C.W.asSystem _ (G.cover A).obj).obj w).carrier
  natural : ∀ {μ ν} {hμ : μ ∈ E.W.eligible} {hν : ν ∈ E.W.eligible}
    (A : E.W.Object μ hμ) (B : E.W.Object ν hν)
    (f : SystemArrow K _ (E.W.asSystem hμ A) (E.W.asSystem hν B)) (hf : E.W.permitted A B f) (x),
    (G.arrow A B f hf).onVertex w (iso A x) = iso B (f.onVertex vertex x)

/-- The vertex index of the selected layer along the deletion square. -/
noncomputable def leg (b : Bool) (v : (cubeShape n).Vertex) :
    ((D.W.asSystem _ (P.obj ((up.layer b).obj A))).obj v).carrier ≃[K.τ]
      ((D.W.asSystem _ ((lo.layer b).obj (G.cover A).obj)).obj v).carrier := by
  cases b
  · exact infra79sVertexEquiv (G.cover A).iso.onX (G.cover A).bijX v
  · exact infra79sVertexEquiv (G.cover A).iso.onY (G.cover A).bijY v

/-- The comparison isomorphism for a vertex in one layer of the deletion square. -/
noncomputable def layerIso (b : Bool) (v : (cubeShape n).Vertex) :
    ((E.W.asSystem hμ A).obj ((up.layer b).vmap (P.vmap v))).carrier ≃[K.τ]
      ((C.W.asSystem _ (G.cover A).obj).obj ((lo.layer b).vmap v)).carrier :=
  ((lo.layer b).iso (G.cover A).obj v).symm.comp ((G.leg A b v).comp
    ((P.iso ((up.layer b).obj A) v).comp ((up.layer b).iso A (P.vmap v))))

theorem layerIso_natural (b : Bool) (v : (cubeShape n).Vertex) (x) :
    (G.arrow A B f hf).onVertex ((lo.layer b).vmap v) (G.layerIso A b v x) =
      G.layerIso B b v (f.onVertex ((up.layer b).vmap (P.vmap v)) x) := by
  let a := ((up.arrows A B f).mp hf).choose
  have h := ((up.arrows A B f).mp hf).choose_spec.2
  cases b
  · apply (lo.lower.iso (G.cover B).obj v).injective
    refine (lo.glue_lower _ (lo.verticalComm_of_markedArrow
      ((G.cover A).conjugate (G.cover B) (G.pairArrow A B f hf))) v (G.layerIso A false v
        x)).trans ?_
    let c := infra79sVertexEquiv (G.cover A).iso.onX (G.cover A).bijX v
    let z := P.iso (up.lower.obj A) v (up.lower.iso A (P.vmap v) x)
    change (G.cover B).iso.onX.onVertex v ((P.arr _ _ a.onX a.onX_arrow).onVertex v
        (c.symm (lo.lower.iso _ v ((lo.lower.iso _ v).symm (c z))))) =
      lo.lower.iso _ v ((lo.lower.iso _ v).symm ((G.cover B).iso.onX.onVertex v _))
    erw [(lo.lower.iso (G.cover A).obj v).apply_symm_apply,
      (lo.lower.iso (G.cover B).obj v).apply_symm_apply, c.symm_apply_apply]
    exact congrArg ((G.cover B).iso.onX.onVertex v) ((P.arr_comm _ _ a.onX a.onX_arrow v _).trans
      (congrArg (P.iso _ v) (h.1 (P.vmap v) x)))
  · apply (lo.upper.iso (G.cover B).obj v).injective
    refine (lo.glue_upper _ (lo.verticalComm_of_markedArrow
      ((G.cover A).conjugate (G.cover B) (G.pairArrow A B f hf))) v (G.layerIso A true v
        x)).trans ?_
    let c := infra79sVertexEquiv (G.cover A).iso.onY (G.cover A).bijY v
    let z := P.iso (up.upper.obj A) v (up.upper.iso A (P.vmap v) x)
    change (G.cover B).iso.onY.onVertex v ((P.arr _ _ a.onY a.onY_arrow).onVertex v
        (c.symm (lo.upper.iso _ v ((lo.upper.iso _ v).symm (c z))))) =
      lo.upper.iso _ v ((lo.upper.iso _ v).symm ((G.cover B).iso.onY.onVertex v _))
    erw [(lo.upper.iso (G.cover A).obj v).apply_symm_apply,
      (lo.upper.iso (G.cover B).obj v).apply_symm_apply, c.symm_apply_apply]
    exact congrArg ((G.cover B).iso.onY.onVertex v) ((P.arr_comm _ _ a.onY a.onY_arrow v _).trans
      (congrArg (P.iso _ v) (h.2 (P.vmap v) x)))

/-- Package the chart associated to a layer and its vertex. -/
noncomputable def layerChart (b : Bool) (v : (cubeShape n).Vertex) : G.Chart ((lo.layer b).vmap
    v) :=
  ⟨(up.layer b).vmap (P.vmap v), fun A => G.layerIso A b v, fun A B f hf =>
    G.layerIso_natural A B f hf b v⟩

/-- Choose the comparison chart for a retained vertex, using its layer. -/
noncomputable def chart (w : (cubeShape (n + 1)).Vertex) : G.Chart w :=
  lo.layer_vmap_base w ▸ G.layerChart (Increment.side w) (Increment.base w)

theorem chart_layer (b : Bool) (s : (cubeShape n).Vertex) :
    G.chart ((lo.layer b).vmap s) = G.layerChart b s := by
  have uniq {b' s'} (h : (lo.layer b').vmap s' = (lo.layer b).vmap s) :
      (h ▸ G.layerChart b' s' : G.Chart ((lo.layer b).vmap s)) = G.layerChart b s := by
    obtain ⟨rfl, rfl⟩ := lo.layer_vmap_inj h
    rfl
  exact uniq (lo.layer_vmap_base _)

/-- Assemble the charts and arrow comparisons into the scheme projection. -/
noncomputable def projection : SchemeProjection E.W C.W where
  vmap w := (G.chart w).vertex
  levels := up.lower.levels
  obj A := (G.cover A).obj
  iso A w := (G.chart w).iso A
  arr := G.arrow
  arr_permitted := G.arrow_permitted
  arr_comm A B f hf w := (G.chart w).natural A B f hf

theorem face (s : Set (Fin (n + 1))) :
    (G.projection.vmap ⟨s⟩).down = i.castSucc.succAbove '' s := by
  suffices H : ∀ w : (cubeShape.{u} (n + 1)).Vertex,
      (G.chart w).vertex.down = i.castSucc.succAbove '' w.down from H ⟨s⟩
  intro w
  obtain ⟨b, v, rfl⟩ := lo.exists_layer_vmap w
  rw [G.chart_layer]
  change ((up.layer b).vmap (P.vmap v)).down = _
  rw [up.layer_vmap_down, lo.layer_vmap_down, show (P.vmap v).down = _ from P.face v.down]
  have old : Fin.castSucc '' (i.succAbove '' v.down) = i.castSucc.succAbove '' (Fin.castSucc ''
    v.down) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext j
    exact Fin.castSucc_succAbove_castSucc.symm
  cases b
  · exact old
  · simp only [layerFace, ite_true, Set.image_insert_eq, Fin.succAbove_castSucc_of_le i (Fin.last n)
      (Fin.le_last _), old]
    rfl

end DeletionSquare
end AEC.CubeScheme
