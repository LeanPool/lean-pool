/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IteratedIncrement
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86PairSystem

/-! # Doubled cube -/

@[expose] public section

namespace AEC.CubeScheme.Doubling

universe u

open FirstOrder

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

/-- Project an inclusion of doubled faces to the old coordinates. -/
theorem old_subset {b c : Bool} {s t : Set (Fin n)} (h : layerFace b s ⊆ layerFace c t) :
    s ⊆ t := by
  have h' := Set.preimage_mono (f := Fin.castSucc) h
  simpa only [castSucc_preimage_layerFace] using h'

/-- An upper face cannot lie inside a lower face. -/
theorem not_down {s t : Set (Fin n)} (h : layerFace true s ⊆ layerFace false t) : False
    := by
  obtain ⟨i, _, hi⟩ := h (show Fin.last n ∈ layerFace true s from Set.mem_insert ..)
  exact Fin.castSucc_ne_last i hi

/-- The vertices of the doubled cube shape before identifying it with a larger cube. -/
abbrev Vertex (n : ℕ) := (cubeShape.{u} n).doubled.Vertex

/-- The specified vertex relation on the doubled cube. -/
abbrev Includes (i j : Vertex.{u} n) : Prop :=
  ((doubledFaceEquiv n) i).down ⊆ ((doubledFaceEquiv n) j).down

/-- Every subset inclusion is a horizontal edge, or a vertical edge followed by
an upper horizontal edge. This choice makes sense even for a template on an order
which is not of eligible size. -/
noncomputable def edge (X : SystemObject K (cubeShape n).doubled) :
    ∀ {i j : Vertex.{u} n}, Includes i j →
      Language.Embedding K.τ (X.obj i).carrier (X.obj j).carrier
  | .inl _, .inl _, h => X.edge (old_subset (b := false) (c := false) h)
  | .inr _, .inr _, h => X.edge (old_subset (b := true) (c := true) h)
  | .inl i, .inr j, h => (X.edge (i := .inr i) (j := .inr j)
      (old_subset (b := false) (c := true) h)).comp (X.edge (i := .inl i) (j := .inr i) rfl)
  | .inr _, .inl _, h => (not_down h).elim

theorem edge_strong (X : SystemObject K (cubeShape n).doubled) {i j} (h : Includes i j) :
    K.Strong (edge X h) := by
  rcases i with i | i <;> rcases j with j | j
  · exact X.edge_strong (i := .inl i) (j := .inl j) _
  · exact K.strong_trans _ _ (X.edge_strong (i := .inl i) (j := .inr i) rfl)
      (X.edge_strong (i := .inr i) (j := .inr j) _)
  · exact (not_down h).elim
  · exact X.edge_strong (i := .inr i) (j := .inr j) _

theorem edge_comm {X Y : SystemObject K (cubeShape n).doubled}
    (f : SystemArrow K _ X Y) {i j} (h : Includes i j) :
    (f.onVertex j).comp (edge X h) = (edge Y h).comp (f.onVertex i) := by
  rcases i with i | i <;> rcases j with j | j
  · exact f.comm (i := .inl i) (j := .inl j) _
  · ext x
    let v := X.edge (i := .inl i) (j := .inr i) rfl
    have a := DFunLike.congr_fun (f.comm (i := .inr i) (j := .inr j)
      (old_subset (b := false) (c := true) h)) (v x)
    have b := DFunLike.congr_fun (f.comm (i := .inl i) (j := .inr i) rfl) x
    exact a.trans (congrArg (Y.edge (i := .inr i) (j := .inr j) _) b)
  · exact (not_down h).elim
  · exact f.comm (i := .inr i) (j := .inr j) _

theorem decode_subset {s t : (cubeShape.{u} (n + 1)).Vertex} (h : s.down ⊆ t.down) :
    Includes ((doubledFaceEquiv n).symm s) ((doubledFaceEquiv n).symm t) := by
  simpa only [Includes, Equiv.apply_symm_apply] using h

/-- Transport a diagram on the doubled cube to the corresponding higher-dimensional cube shape. -/
noncomputable def system (X : SystemObject K (cubeShape n).doubled) :
    SystemObject K (cubeShape (n + 1)) where
  obj s := X.obj ((doubledFaceEquiv n).symm s)
  inK s := X.inK ((doubledFaceEquiv n).symm s)
  edge {s t} h := edge X (decode_subset (s := s) (t := t) h)
  edge_strong {s t} h := edge_strong X (decode_subset (s := s) (t := t) h)

/-- Transfer a system arrow along the identification of the two shapes. -/
noncomputable def arrow {X Y : SystemObject K (cubeShape n).doubled} (f : SystemArrow K _ X Y) :
    SystemArrow K _ (system X) (system Y) where
  onVertex s := f.onVertex ((doubledFaceEquiv n).symm s)
  onVertex_strong _ := f.onVertex_strong _
  comm {s t} h := edge_comm f (decode_subset (s := s) (t := t) h)

private theorem includes_same (u : Bool) {i j : (cubeShape.{u} n).Vertex} (h : i.down ⊆ j.down) :
    layerFace u i.down ⊆ layerFace u j.down := by
  cases u
  · exact Set.image_mono h
  · exact Set.insert_subset_insert (Set.image_mono h)

/-- No extra constraint is imposed on maps by adding the composite edges. Conversely,
the original vertical map is recovered by cancelling the upper horizontal self-embedding;
we need not assume the template already interprets that self-edge as an identity. -/
noncomputable def arrowEquiv {X Y : SystemObject K (cubeShape n).doubled} :
    SystemArrow K _ X Y ≃ SystemArrow K _ (system X) (system Y) := by
  let e := doubledFaceEquiv.{u} n
  let fam := Equiv.piCongrLeft' (fun v =>
    Language.Embedding K.τ (X.obj v).carrier (Y.obj v).carrier) e
  let undo (f : SystemArrow K _ (system X) (system Y)) := fam.symm f.onVertex
  have val (f : SystemArrow K _ (system X) (system Y)) (s) :
      undo f (e.symm s) = f.onVertex s := congrFun (fam.apply_symm_apply f.onVertex) s
  have undoComm (f : SystemArrow K _ (system X) (system Y)) {i j} (h : Includes i j) :
      ((undo f) j).comp (edge X h) = (edge Y h).comp ((undo f) i) := by
    obtain ⟨s, rfl⟩ := e.symm.surjective i
    obtain ⟨t, rfl⟩ := e.symm.surjective j
    have hst : s.down ⊆ t.down := by
      change (e (e.symm s)).down ⊆ (e (e.symm t)).down at h
      simpa only [Equiv.apply_symm_apply] using h
    rw [val, val]
    exact f.comm (i := s) (j := t) hst
  let back (f : SystemArrow K _ (system X) (system Y)) : SystemArrow K _ X Y :=
    { onVertex := undo f
      onVertex_strong := by
        intro i
        obtain ⟨s, rfl⟩ := e.symm.surjective i
        rw [val]
        exact f.onVertex_strong s
      comm := by
        rintro (i | i) (j | j) h
        · exact undoComm f (i := .inl i) (j := .inl j) (includes_same false h)
        · obtain rfl : i = j := h
          let s := Y.edge (i := .inr i) (j := .inr i) (Set.Subset.refl _)
          have v := undoComm f (i := .inl i) (j := .inr i) (Set.subset_insert ..)
          have a := undoComm f (i := .inr i) (j := .inr i) Set.Subset.rfl
          ext x
          apply s.injective
          exact (DFunLike.congr_fun a ((X.edge (i := .inl i) (j := .inr i) rfl) x)).symm.trans
            (DFunLike.congr_fun v x)
        · exact False.elim h
        · exact undoComm f (i := .inr i) (j := .inr j) (includes_same true h) }
  refine ⟨arrow, back, fun f => SystemArrow.ext ?_, fun f => SystemArrow.ext (val f)⟩
  exact fun v => congrFun (fam.symm_apply_apply f.onVertex) v


/-- Identify occurrences on the doubled shape with occurrences on the higher-dimensional cube. -/
noncomputable def occEquiv (X : SystemObject K (cubeShape n).doubled) :
    Occurrence K _ (system X) ≃ Occurrence K _ X :=
  Equiv.sigmaCongrLeft (β := fun v => (X.obj v).carrier) (doubledFaceEquiv n).symm

theorem occ_arrow {X Y : SystemObject K (cubeShape n).doubled} (f : SystemArrow K _ X Y)
    (x : Occurrence K _ (system X)) :
    occEquiv Y ((arrow f).mapOcc x) = f.mapOcc (occEquiv X x) := rfl

/-- The identification of the model at a vertex with its transported vertex model. -/
noncomputable def readVertex (X : SystemObject K (cubeShape n).doubled) (v : Vertex.{u} n) :
    ((system X).obj (doubledFaceEquiv n v)).carrier ≃[K.τ] (X.obj v).carrier :=
  equivOfEq (congrArg X.obj ((doubledFaceEquiv n).symm_apply_apply v))

theorem read_edge (X : SystemObject K (cubeShape n).doubled) {i j : Vertex.{u} n}
    (h : Includes i j) (x) :
    readVertex X j ((system X).edge (i := doubledFaceEquiv n i) (j := doubledFaceEquiv n j) h x) =
      edge X h (readVertex X i x) := by
  have move {a b : Vertex.{u} n} (hi : a = i) (hj : b = j) (hh : Includes a b) (y) :
      equivOfEq (congrArg X.obj hj) (edge X hh y) = edge X h (equivOfEq (congrArg X.obj hi) y) := by
    subst a b
    rfl
  exact move ((doubledFaceEquiv n).symm_apply_apply i) ((doubledFaceEquiv n).symm_apply_apply j)
    (decode_subset (s := doubledFaceEquiv n i) (t := doubledFaceEquiv n j) h) x

theorem read_arrow {X Y : SystemObject K (cubeShape n).doubled} (f : SystemArrow K _ X Y)
    (i : Vertex.{u} n) (x) :
    readVertex Y i ((arrow f).onVertex (doubledFaceEquiv n i) x) =
      f.onVertex i (readVertex X i x) := by
  have move {a : Vertex.{u} n} (h : a = i) (y) :
      equivOfEq (congrArg Y.obj h) (f.onVertex a y) = f.onVertex i (equivOfEq (congrArg X.obj h)
        y) := by
    subst a
    rfl
  exact move ((doubledFaceEquiv n).symm_apply_apply i) x

/-- Transport an order template from the doubled shape to the higher-dimensional cube. -/
noncomputable def template (F : TermTemplate K (cubeShape n).doubled) :
    TermTemplate K (cubeShape (n + 1)) where
  present I := system (F.present I)
  onOrder g := arrow (F.onOrder g)
  onOrder_id _ x := F.onOrder_id _ x
  onOrder_comp f g _ x := F.onOrder_comp f g _ x

variable {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}

theorem edge_refl (M : MarkedPair K _ C.W p) (i : Vertex.{u} n) :
    edge M.asDoubled (i := i) (j := i) Set.Subset.rfl = Language.Embedding.refl K.τ _ := by
  rcases i with i | i
  · exact C.edge_refl _ M.X i.down
  · exact C.edge_refl _ M.Y i.down

theorem edge_trans (M : MarkedPair K _ C.W p) {i j k : Vertex.{u} n}
    (h : Includes i j) (g : Includes j k) :
    edge M.asDoubled (i := i) (j := k) (h.trans g) = (edge M.asDoubled g).comp (edge M.asDoubled
      h) := by
  rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k
  · exact C.edge_trans _ M.X _ _
  · let a := old_subset (b := false) (c := false) h
    let b := old_subset (b := false) (c := true) g
    ext x
    change (C.faces _ M.Y).incl (a.trans b) (M.incl.onVertex i x) =
      (C.faces _ M.Y).incl b (M.incl.onVertex j ((C.faces _ M.X).incl a x))
    rw [(C.faces _ M.Y).incl_trans a b]
    exact congrArg ((C.faces _ M.Y).incl b) (DFunLike.congr_fun (M.incl.comm a) x).symm
  · exact (not_down g).elim
  · let a := old_subset (b := false) (c := true) h
    let b := old_subset (b := true) (c := true) g
    ext x
    exact DFunLike.congr_fun ((C.faces _ M.Y).incl_trans a b) (M.incl.onVertex i x)
  · exact (not_down h).elim
  · exact (not_down h).elim
  · exact (not_down g).elim
  · exact C.edge_trans _ M.Y _ _

/-- The actual successor faces of any input marked pair, including all mixed inclusions. -/
noncomputable def faces (M : MarkedPair K _ C.W p) : FaceFamily K (n + 1) where
  obj s := (system M.asDoubled).obj ⟨s⟩
  inK s := (system M.asDoubled).inK ⟨s⟩
  incl {s t} h := (system M.asDoubled).edge (i := ⟨s⟩) (j := ⟨t⟩) h
  incl_strong {s t} h := (system M.asDoubled).edge_strong (i := ⟨s⟩) (j := ⟨t⟩) h
  incl_refl s := edge_refl M ((doubledFaceEquiv n).symm ⟨s⟩)
  incl_trans {s t r} h g := edge_trans M (decode_subset (s := ⟨s⟩) (t := ⟨t⟩) h)
    (decode_subset (s := ⟨t⟩) (t := ⟨r⟩) g)

end AEC.CubeScheme.Doubling
