/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Results
public import LeanPool.AbstractElementaryCategoricity.Section9.CubeScheme
public import LeanPool.AbstractElementaryCategoricity.Section9.Projection

/-! # Iterated increment -/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- The new prescription lives in the retained sorts and projects, in the prescribed order, to
the old prescription. Using a common retained representative avoids identifying different hosts
of a Galois type. The representative is at the base level, as in the same-level clause of
Proposition 9.1. In particular iterating this condition lifts the *given* root prescription. -/
def SchemeProjection.LiftsPrescription {S S' : SystemShape.{u}}
    {W : WorkingScheme K S} {W' : WorkingScheme K S'} (π : SchemeProjection W W')
    (p : StationaryPrescription K S W) (r : StationaryPrescription K S' W') : Prop :=
  ∃ h : p.n = r.n, ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    ∃ (t : π.RetainedOver hμ X) (e : t.idx ≃ Fin p.n),
      t.ν = μ ∧
      SameGaloisType t.toFull (p.assign hμ X) (e.trans (p.arity hμ X).symm) (Equiv.refl _) ∧
      SameGaloisType t.toProj (r.assign (π.levels hμ) (π.obj X))
        ((e.trans (finCongr h)).trans (r.arity _ _).symm) (Equiv.refl _)

theorem sameGaloisType_vertex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {base : W.Object μ hμ} {ι : Type u}
    {t q : TupleOver K S W hμ base} (e : t.idx ≃ ι) (d : q.idx ≃ ι)
    (h : SameGaloisType t q e d) (i : ι) :
    (t.val (e.symm i)).1 = (q.val (d.symm i)).1 := by
  obtain ⟨ρ, hρ, top, f, g, hf, hg, hbase, hval⟩ := h
  exact congrArg Sigma.fst (hval i)

namespace SchemeProjection

theorem LiftsPrescription.assignmentVertex
    {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    {W : WorkingScheme K S} {W' : WorkingScheme K S'}
    {π : SchemeProjection W W'} {p : StationaryPrescription K S W}
    {r : StationaryPrescription K S' W'} (lift : π.LiftsPrescription p r)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ) (i : Fin p.n) :
    ((p.assign hμ X).val ((p.arity hμ X).symm i)).1 =
      π.vmap ((r.assign (π.levels hμ) (π.obj X)).val
        ((r.arity (π.levels hμ) (π.obj X)).symm (finCongr (Classical.choose lift) i))).1 := by
  obtain ⟨hn, hLift⟩ := lift
  obtain ⟨t, e, ht, hFull, hProj⟩ := hLift μ hμ X
  let pidx := (p.arity hμ X).symm i
  let ridx := (r.arity (π.levels hμ) (π.obj X)).symm (finCongr hn i)
  let j : t.idx := e.symm i
  have hjFull : (e.trans (p.arity hμ X).symm).symm pidx = j := by
    simp [pidx, j]
  have hjProj :
      ((e.trans (finCongr hn)).trans (r.arity (π.levels hμ) (π.obj X)).symm).symm ridx = j := by
    simp [ridx, j]
  have h1 := sameGaloisType_vertex (t := t.toFull) (q := p.assign hμ X)
    (e.trans (p.arity hμ X).symm) (Equiv.refl _) hFull pidx
  have h2 := sameGaloisType_vertex (t := t.toProj)
    (q := r.assign (π.levels hμ) (π.obj X))
    ((e.trans (finCongr hn)).trans (r.arity (π.levels hμ) (π.obj X)).symm)
    (Equiv.refl _) hProj ridx
  change ((p.assign hμ X).val ((p.arity hμ X).symm i)).1 =
    π.vmap ((r.assign (π.levels hμ) (π.obj X)).val
      ((r.arity (π.levels hμ) (π.obj X)).symm (finCongr hn i))).1
  calc
    _ = (t.toFull.val j).1 := by
      rw [← hjFull]
      exact h1.symm
    _ = π.vmap ((t.toProj.val j).1) := by rfl
    _ = π.vmap ((r.assign (π.levels hμ) (π.obj X)).val
        ((r.arity (π.levels hμ) (π.obj X)).symm (finCongr hn i))).1 := by
      change π.vmap ((t.toProj.val j).1) =
        π.vmap ((r.assign (π.levels hμ) (π.obj X)).val ridx).1
      rw [← hjProj]
      exact congrArg π.vmap h2

end SchemeProjection

namespace CubeScheme

variable {n : ℕ} {C : CubeScheme K n} {D : CubeScheme K (n + 1)}

/-- The two copies of a face in the doubled shape of Theorem 8.6, written in subset coordinates.
The new axis is the last one. -/
def layerFace (upper : Bool) (s : Set (Fin n)) : Set (Fin (n + 1)) :=
  if upper then insert (Fin.last n) (Fin.castSucc '' s) else Fin.castSucc '' s

private theorem layerFace_mono (upper : Bool) : Monotone (layerFace (n := n) upper) := by
  intro s t h
  cases upper
  · exact Set.image_mono h
  · exact Set.insert_subset_insert (Set.image_mono h)

/-- Every face on the lower layer is a proper face of the successor cube. -/
theorem layerFace_lower_proper (s : Set (Fin n)) :
    IsProper (layerFace (n := n) false s) := by
  intro heq
  have hlast : Fin.last n ∈ layerFace (n := n) false s := by
    rw [heq]
    simp
  have himage : Fin.last n ∈ Fin.castSucc '' s := by
    simp [layerFace] at hlast
  rcases himage with ⟨i, hi, hEq⟩
  exact Fin.castSucc_ne_last i hEq

/-- The upper layer of a proper face is proper in the successor cube. -/
theorem layerFace_upper_proper {s : Set (Fin n)} (hs : IsProper s) :
    IsProper (layerFace (n := n) true s) := by
  intro heq
  apply hs
  ext i
  constructor
  · intro _
    simp
  · intro _
    by_contra hi
    have hmem : Fin.castSucc i ∈ layerFace (n := n) true s := by
      rw [heq]
      simp
    simp only [layerFace] at hmem
    rcases hmem with hlast | ⟨j, hj, hEq⟩
    · exact Fin.castSucc_ne_last i hlast
    · exact hi (Fin.castSucc_injective _ hEq ▸ hj)

theorem castSucc_preimage_layerFace (upper : Bool) (s : Set (Fin n)) :
    Fin.castSucc ⁻¹' layerFace upper s = s := by
  ext i
  cases upper <;> simp [layerFace, Fin.castSucc_ne_last]

/-- Reindex the vertices of the actual doubled shape of Theorem 8.6. Removing the last
axis recovers the old face; testing its membership recovers the layer. The full cube also
specifies the composite inclusions, which are determined by `CubeScheme.edge_trans`. -/
noncomputable def doubledFaceEquiv (n : ℕ) :
    (cubeShape.{u} n).doubled.Vertex ≃ (cubeShape.{u} (n + 1)).Vertex := by
  classical
  refine ⟨Sum.elim (fun s => ⟨layerFace false s.down⟩) (fun s => ⟨layerFace true s.down⟩),
    fun t => if Fin.last n ∈ t.down then Sum.inr ⟨Fin.castSucc ⁻¹' t.down⟩
      else Sum.inl ⟨Fin.castSucc ⁻¹' t.down⟩, ?_, ?_⟩
  · rintro (⟨⟨s⟩⟩ | ⟨⟨s⟩⟩)
    · have hlast : Fin.last n ∉ layerFace false s := by
        simp [layerFace, Set.mem_image, Fin.castSucc_ne_last]
      change (if Fin.last n ∈ layerFace false s then
        Sum.inr (ULift.up (Fin.castSucc ⁻¹' layerFace false s)) else
        Sum.inl (ULift.up (Fin.castSucc ⁻¹' layerFace false s)) :
          ULift.{u} (Set (Fin n)) ⊕ ULift.{u} (Set (Fin n))) = Sum.inl (ULift.up s)
      rw [ite_eq_right hlast, castSucc_preimage_layerFace]
    · have hlast : Fin.last n ∈ layerFace true s := by simp [layerFace]
      change (if Fin.last n ∈ layerFace true s then
        Sum.inr (ULift.up (Fin.castSucc ⁻¹' layerFace true s)) else
        Sum.inl (ULift.up (Fin.castSucc ⁻¹' layerFace true s)) :
          ULift.{u} (Set (Fin n)) ⊕ ULift.{u} (Set (Fin n))) = Sum.inr (ULift.up s)
      rw [ite_eq_left hlast, castSucc_preimage_layerFace]
  · rintro ⟨t⟩
    by_cases h : Fin.last n ∈ t <;> simp only [h, Sum.elim] <;>
      apply ULift.ext <;> ext i <;> induction i using Fin.lastCases <;>
      simp_all [layerFace, Set.mem_image, Fin.castSucc_ne_last]

/-- Projection to a particular layer of the successor cube. The comparison isomorphisms
identify not just the models at its vertices but their specified inclusions. -/
structure Layer (D : CubeScheme K (n + 1)) (C : CubeScheme K n) (upper : Bool)
    extends SchemeProjection D.W C.W where
  face : ∀ s : Set (Fin n), (vmap ⟨s⟩).down = layerFace upper s
  edge : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    {s t : Set (Fin n)} (h : s ⊆ t) (x),
    iso A ⟨t⟩ ((D.faces hμ A).incl (show (vmap ⟨s⟩).down ⊆ (vmap ⟨t⟩).down by
      rw [face, face]; exact layerFace_mono upper h) x) =
      (C.faces (levels hμ) (obj A)).incl h (iso A ⟨s⟩ x)

namespace Layer

variable {upper : Bool} {L : Layer D C upper}
variable {μ ν : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
variable (A : D.W.Object μ hμ) (B : D.W.Object ν hν)

/-- Transport a map on one boundary face through the layer comparison isomorphisms. -/
def inducedFaceMap
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B))
    (s : Set (Fin n)) (hs : IsProper ((L.vmap ⟨s⟩).down)) :
    Language.Embedding K.τ
      ((C.faces (L.levels hμ) (L.obj A)).obj s).carrier
      ((C.faces (L.levels hν) (L.obj B)).obj s).carrier :=
  (L.iso B ⟨s⟩).toEmbedding.comp
    ((h.onFace hs).comp (L.iso A ⟨s⟩).symm.toEmbedding)

/-- The transported face map is strong. -/
theorem inducedFaceMap_strong
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B))
    (s : Set (Fin n)) (hs : IsProper ((L.vmap ⟨s⟩).down)) :
    K.Strong (L.inducedFaceMap A B h s hs) := by
  unfold inducedFaceMap
  exact K.strong_trans _ _
    (K.strong_trans _ _ (strong_of_equiv K (L.iso A ⟨s⟩).symm
      ((C.faces (L.levels hμ) (L.obj A)).inK s)) (h.onFace_strong hs))
    (strong_of_equiv K (L.iso B ⟨s⟩)
      ((D.faces hν B).inK ((L.vmap ⟨s⟩).down)))

/-- Transported maps commute with the face inclusions. -/
theorem inducedFaceMap_compat
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B))
    {s t : Set (Fin n)} (hst : s ⊆ t)
    (hs : IsProper ((L.vmap ⟨s⟩).down)) (ht : IsProper ((L.vmap ⟨t⟩).down)) :
    ((L.inducedFaceMap A B h t ht).comp
        ((C.faces (L.levels hμ) (L.obj A)).incl hst)) =
      (((C.faces (L.levels hν) (L.obj B)).incl hst).comp
        (L.inducedFaceMap A B h s hs)) := by
  let hst' : (L.vmap ⟨s⟩).down ⊆ (L.vmap ⟨t⟩).down := by
    rw [L.face, L.face]
    exact layerFace_mono upper hst
  apply Language.Embedding.ext
  intro x
  simp only [inducedFaceMap]
  have hAedge0 :
      (L.iso A ⟨t⟩)
          ((D.faces hμ A).incl hst' ((L.iso A ⟨s⟩).symm x)) =
        (C.faces (L.levels hμ) (L.obj A)).incl hst
          ((L.iso A ⟨s⟩) ((L.iso A ⟨s⟩).symm x)) := by
    exact L.edge A hst ((L.iso A ⟨s⟩).symm x)
  have hsx : (L.iso A ⟨s⟩) ((L.iso A ⟨s⟩).symm x) = x :=
    Language.Equiv.apply_symm_apply _ _
  have hAedge' :
      (L.iso A ⟨t⟩)
          ((D.faces hμ A).incl hst' ((L.iso A ⟨s⟩).symm x)) =
        (C.faces (L.levels hμ) (L.obj A)).incl hst x :=
    hAedge0.trans (congrArg ((C.faces (L.levels hμ) (L.obj A)).incl hst) hsx)
  have hAback :
      (L.iso A ⟨t⟩).symm
          ((C.faces (L.levels hμ) (L.obj A)).incl hst x) =
        (D.faces hμ A).incl hst' ((L.iso A ⟨s⟩).symm x) := by
    exact (congrArg (L.iso A ⟨t⟩).symm hAedge'.symm).trans
      (Language.Equiv.symm_apply_apply _ _)
  have hcompat :
      h.onFace ht ((D.faces hμ A).incl hst' ((L.iso A ⟨s⟩).symm x)) =
        (D.faces hν B).incl hst' (h.onFace hs ((L.iso A ⟨s⟩).symm x)) := by
    calc
      _ = ((h.onFace ht).comp ((D.faces hμ A).incl hst'))
          ((L.iso A ⟨s⟩).symm x) := rfl
      _ = (((D.faces hν B).incl hst').comp (h.onFace hs))
          ((L.iso A ⟨s⟩).symm x) :=
        DFunLike.congr_fun (h.compat hs ht hst') ((L.iso A ⟨s⟩).symm x)
      _ = _ := rfl
  have hBedge :
      (L.iso B ⟨t⟩)
          ((D.faces hν B).incl hst' (h.onFace hs ((L.iso A ⟨s⟩).symm x))) =
        (C.faces (L.levels hν) (L.obj B)).incl hst
          ((L.iso B ⟨s⟩) (h.onFace hs ((L.iso A ⟨s⟩).symm x))) := by
    exact L.edge B hst (h.onFace hs ((L.iso A ⟨s⟩).symm x))
  have h1 := congrArg (L.iso B ⟨t⟩) (congrArg (h.onFace ht) hAback)
  have h2 := congrArg (L.iso B ⟨t⟩) hcompat
  exact h1.trans (h2.trans hBedge)

/-- Restrict a boundary map on a successor cube to the boundary of either layer. -/
def inducedBoundaryMap
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B))
    (faceProper : ∀ s : Set (Fin n), IsProper s →
      IsProper (layerFace (n := n) upper s)) :
    BoundaryMap K (C.faces (L.levels hμ) (L.obj A))
      (C.faces (L.levels hν) (L.obj B)) where
  onFace hs := by
    exact L.inducedFaceMap A B h _ (by
      rw [L.face]
      exact faceProper _ hs)
  onFace_strong hs := by
    exact L.inducedFaceMap_strong A B h _ (by
      rw [L.face]
      exact faceProper _ hs)
  compat hs ht hst :=
    L.inducedFaceMap_compat A B h hst
      (by rw [L.face]; exact faceProper _ hs)
      (by rw [L.face]; exact faceProper _ ht)

/-- If every face in a layer lies in the successor boundary, the induced maps form a full
system arrow on the previous cube. -/
def inducedSystemArrow
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B))
    (faceProper : ∀ s : Set (Fin n), IsProper (layerFace (n := n) upper s)) :
    SystemArrow K (cubeShape.{u} n)
      (C.W.asSystem (L.levels hμ) (L.obj A))
      (C.W.asSystem (L.levels hν) (L.obj B)) where
  onVertex v := L.inducedFaceMap A B h v.down (by
    rw [L.face]
    exact faceProper v.down)
  onVertex_strong v := L.inducedFaceMap_strong A B h v.down (by
    rw [L.face]
    exact faceProper v.down)
  comm := by
    intro i j hst
    exact L.inducedFaceMap_compat A B h hst
      (by rw [L.face]; exact faceProper i.down)
      (by rw [L.face]; exact faceProper j.down)

/-- The lower layer of an increment is entirely contained in the successor boundary, so a
boundary map induces a full arrow on its projected working schemes. -/
def lowerSystemArrow {L : Layer D C false}
    (A : D.W.Object μ hμ) (B : D.W.Object ν hν)
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B)) :
    SystemArrow K (cubeShape.{u} n)
      (C.W.asSystem (L.levels hμ) (L.obj A))
      (C.W.asSystem (L.levels hν) (L.obj B)) :=
  L.inducedSystemArrow A B h (layerFace_lower_proper (n := n))

/-- The upper layer of an increment inherits a boundary map on its proper faces. -/
def upperBoundaryMap {L : Layer D C true}
    (A : D.W.Object μ hμ) (B : D.W.Object ν hν)
    (h : BoundaryMap K (D.faces hμ A) (D.faces hν B)) :
    BoundaryMap K (C.faces (L.levels hμ) (L.obj A))
      (C.faces (L.levels hν) (L.obj B)) :=
  L.inducedBoundaryMap A B h (fun _s hs => layerFace_upper_proper (n := n) hs)

end Layer


/-- The upper copy of a face is proper exactly when the face is. -/
theorem layerFace_upper_proper_iff (s : Set (Fin n)) :
    IsProper (layerFace (n := n) true s) ↔ IsProper s := by
  refine ⟨fun h hs => h ?_, layerFace_upper_proper⟩
  subst hs
  ext i
  induction i using Fin.lastCases <;> simp [layerFace]

/-- Every vertex of the lower layer is a proper vertex of the successor cube. -/
theorem Layer.lower_vmap_proper (L : Layer D C false) (v : (cubeShape.{u} n).Vertex) :
    IsProper (L.vmap v).down := by
  rw [show v = ⟨v.down⟩ from rfl, L.face]
  exact layerFace_lower_proper _

theorem Layer.vmap_injective {upper : Bool} (L : Layer D C upper) :
    Function.Injective L.vmap := by
  rintro ⟨s⟩ ⟨t⟩ hst
  have h := congrArg (fun w => Fin.castSucc ⁻¹' w.down) hst
  simp only [L.face, castSucc_preimage_layerFace] at h
  rw [h]

/-- Read an occurrence of a layer as an occurrence of the successor cube, at its own vertex. -/
def Layer.pullOcc {upper : Bool} (L : Layer D C upper) {μ : Cardinal.{u}}
    {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj A))) :
    Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ A) :=
  ⟨L.vmap o.1, (L.iso A o.1).symm o.2⟩

theorem Layer.pullOcc_injective {upper : Bool} (L : Layer D C upper) {μ : Cardinal.{u}}
    {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) : Function.Injective (L.pullOcc A) := by
  rintro ⟨v, x⟩ ⟨w, y⟩ h
  simp only [pullOcc, Sigma.mk.inj_iff] at h
  obtain ⟨hv, hxy⟩ := h
  obtain rfl := L.vmap_injective hv
  obtain rfl := (L.iso A v).symm.injective (eq_of_heq hxy)
  rfl

/-- Definition 8.1 on the two actual layers of `A`: the vertical edge is a permitted
inclusion, the mark realizes `p`, and the upper layer is all-dominated over the lower layer
together with the mark. -/
structure AxisMark (L : Layer D C false) (U : Layer D C true)
    (p : StationaryPrescription K _ C.W) {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) where
  /-- The arrow from the lower layer to the upper layer along the new axis. -/
  incl : SystemArrow K _ (C.W.asSystem (L.levels hμ) (L.obj A))
    (C.W.asSystem (U.levels hμ) (U.obj A))
  permitted : C.W.permitted (X := L.obj A) (Y := U.obj A) incl
  vertical : ∀ (s : Set (Fin n)) (x),
    U.iso A ⟨s⟩ ((D.faces hμ A).incl (show (L.vmap ⟨s⟩).down ⊆ (U.vmap ⟨s⟩).down by
      rw [L.face, U.face]; exact Set.subset_insert ..) x) = incl.onVertex ⟨s⟩ (L.iso A ⟨s⟩ x)
  /-- The occurrences in the upper layer that realize the mark for the lower layer. -/
  mark : (p.assign (L.levels hμ) (L.obj A)).idx →
    Occurrence K _ (C.W.asSystem (U.levels hμ) (U.obj A))
  realizes : SameGaloisType (asTuple incl permitted mark) (p.assign (L.levels hμ) (L.obj A))
    (Equiv.refl _) (Equiv.refl _)
  dominated : AllDominated incl permitted _ mark

/-- Read the two layers, the vertical inclusion, and the prescribed mark as a Section 8 object.
Index the tuple by the prescription's positions, not by an arbitrary permutation. -/
def AxisMark.pair {L : Layer D C false} {U : Layer D C true}
    {p : StationaryPrescription K _ C.W} {μ} {hμ : μ ∈ D.W.eligible} {A : D.W.Object μ hμ}
    (m : AxisMark L U p A) : MarkedPair K _ C.W p where
  μ := μ
  hμ := L.levels hμ
  X := L.obj A
  Y := U.obj A
  incl := m.incl
  incl_arrow := m.permitted
  bIdx := (p.assign (L.levels hμ) (L.obj A)).idx
  b := m.mark
  realEq := Equiv.refl _
  realizes := m.realizes
  dominated := m.dominated

/-- A presentation of `D = C^b` (Theorem 8.6), using the two subset-indexed layers instead
of the two summands of `SystemShape.doubled`. Every marked pair at a retained level occurs up
to marked isomorphism. The permitted arrows, even between distinct levels, are exactly the
componentwise strong arrows inducing position-preserving `MarkedArrow`s on those same pairs. -/
structure Increment (C : CubeScheme K n) (D : CubeScheme K (n + 1))
    (p : StationaryPrescription K _ C.W) where
  levels : EligibleSubclass C.W.eligible D.W.eligible
  /-- The layer read by setting the new coordinate to false. -/
  lower : Layer D C false
  /-- The layer read by setting the new coordinate to true. -/
  upper : Layer D C true
  lower_comparison : lower.toSchemeProjection.Comparison
  /-- The inclusion and marked data along the new axis at each object. -/
  axis : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ), AxisMark lower upper p A
  covers : ∀ (M : MarkedPair K _ C.W p) (h : M.μ ∈ D.W.eligible),
    ∃ (A : D.W.Object M.μ h) (a : MarkedArrow K _ C.W p M (axis A).pair),
      a.markMap = (M.realEq.trans (p.arity M.hμ M.X)).trans (p.arity _ (lower.obj A)).symm ∧
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧ ∀ v, Function.Bijective (a.onY.onVertex v)
  arrows : ∀ {μ ν} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (B : D.W.Object ν hν)
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B)),
    D.W.permitted (X := A) (Y := B) f ↔
      ∃ a : MarkedArrow K _ C.W p (axis A).pair (axis B).pair,
        a.markMap = (p.arity _ (lower.obj A)).trans (p.arity _ (lower.obj B)).symm ∧
        (∀ v x, a.onX.onVertex v (lower.iso A v x) = lower.iso B v (f.onVertex (lower.vmap v) x)) ∧
        (∀ v x, a.onY.onVertex v (upper.iso A v x) = upper.iso B v (f.onVertex (upper.vmap v) x))
  /-- Definition 8.1 ("The inclusions and the mark are part of the structure"); aec.tex 4078
  ("the old mark is the nonalgebraic mark of that layer … Face isomorphisms preserve the
  marks"). The specified marks of `D` are the marks of the lower layer, the marks of the upper
  layer and the axis mark, each at its own vertex. The labels record which of the three it is. -/
  markLabel : C.markData.Label ⊕ C.markData.Label ⊕ Fin p.n → D.markData.Label
  markLabel_injective : Function.Injective markLabel
  /-- The correspondence of the new mark indices with those supplied by the layers. -/
  markIdx : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ),
    D.markData.idx A ≃ C.markData.idx (lower.obj A) ⊕ C.markData.idx (upper.obj A) ⊕
      (p.assign (lower.levels hμ) (lower.obj A)).idx
  mark_lower : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) i,
    D.markData.dat A ((markIdx A).symm (.inl i)) =
        lower.pullOcc A (C.markData.dat (lower.obj A) i) ∧
      D.markData.lab A ((markIdx A).symm (.inl i)) =
        markLabel (.inl (C.markData.lab (lower.obj A) i))
  mark_upper : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) i,
    D.markData.dat A ((markIdx A).symm (.inr (.inl i))) =
        upper.pullOcc A (C.markData.dat (upper.obj A) i) ∧
      D.markData.lab A ((markIdx A).symm (.inr (.inl i))) =
        markLabel (.inr (.inl (C.markData.lab (upper.obj A) i)))
  mark_axis : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) j,
    D.markData.dat A ((markIdx A).symm (.inr (.inr j))) = upper.pullOcc A ((axis A).mark j) ∧
      D.markData.lab A ((markIdx A).symm (.inr (.inr j))) =
        markLabel (.inr (.inr (p.arity (lower.levels hμ) (lower.obj A) j)))

/-- A zero-cube is the original one-vertex scheme in subset coordinates. On its levels the
projection identifies the objects, arrows and bounded diagrams; the sole face is `∅`. The root
may carry fixed named data (Theorem 9.3: "allowing fixed bounded named data of a fixed
diagram"); they are the zero cube's marks, which its permitted arrows preserve. -/
structure AtZero (C : CubeScheme K 0) (W : WorkingScheme K oneVertexShape)
    extends SchemeProjection C.W W where
  eligible : C.W.eligible = W.eligible
  objects : ∀ μ (hμ : μ ∈ C.W.eligible), Function.Bijective (obj (hμ := hμ))
  comparison : toSchemeProjection.Comparison
  full : ∀ {μ ν} {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (A : C.W.Object μ hμ) (B : C.W.Object ν hν)
    (a : SystemArrow K _ (W.asSystem (levels hμ) (obj A)) (W.asSystem (levels hν) (obj B))),
    W.permitted (X := obj A) (Y := obj B) a →
    ∃ (f : SystemArrow K _ (C.W.asSystem hμ A) (C.W.asSystem hν B))
      (hf : C.W.permitted (X := A) (Y := B) f), arr A B f hf = a

/-- The finite iteration, indexed by its *actual output* and the stationary prescription
lying over the original `r`. `zero` reindexes the single model; `succ` applies Definition 8.1
to the preceding working cube and lifts its prescription along the lower projection for the
next step. This is a specification by witnesses, not a choice function for Theorem 8.6. -/
inductive IteratedIncrement (W : WorkingScheme K oneVertexShape)
    (r : StationaryPrescription K _ W) :
    (n : ℕ) → (C : CubeScheme K n) → StationaryPrescription K _ C.W → Prop where
  | zero {C p} (root : AtZero C W) (lift : root.toSchemeProjection.LiftsPrescription p r)
      (iso : p.CommutesWithIso) (tied : p.TiedAlongGeneral) :
      IteratedIncrement W r 0 C p
  | succ {n C p D q} (prev : IteratedIncrement W r n C p) (working : C.IsMarked)
      (step : Increment C D p) (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
      (iso : q.CommutesWithIso) (tied : q.TiedAlongGeneral) :
      IteratedIncrement W r (n + 1) D q

theorem IteratedIncrement.assignment_vertex_empty
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {n : ℕ} {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}
    (it : IteratedIncrement W r n C p) :
    ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ) (i : Fin p.n),
      ((p.assign hμ X).val ((p.arity hμ X).symm i)).1 = ⟨∅⟩ := by
  induction it with
  | zero root lift iso tied =>
    intro μ hμ X i
    have hv := SchemeProjection.LiftsPrescription.assignmentVertex lift X i
    have hroot :
        ((r.assign (root.levels hμ) (root.obj X)).val
          ((r.arity (root.levels hμ) (root.obj X)).symm
            (finCongr (Classical.choose lift) i))).1 = PUnit.unit :=
      Subsingleton.elim _ _
    rw [hroot] at hv
    have hzero : root.vmap PUnit.unit = (⟨∅⟩ : (cubeShape.{u} 0).Vertex) :=
      ULift.ext (Set.eq_empty_of_isEmpty _)
    exact hv.trans hzero
  | succ prev working step lift iso tied ih =>
    intro μ hμ X i
    have hv := SchemeProjection.LiftsPrescription.assignmentVertex lift X i
    have hprev := ih μ (step.lower.levels hμ) (step.lower.obj X)
      (finCongr (Classical.choose lift) i)
    rw [hprev] at hv
    have hzero : step.lower.vmap ⟨∅⟩ = ⟨∅⟩ := by
      apply ULift.ext
      rw [step.lower.face]
      simp [layerFace]
    exact hv.trans hzero

theorem Increment.axisMark_vertex
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {n : ℕ} {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (n + 1)} (it : IteratedIncrement W r n C p)
    (step : Increment C D p) {μ : Cardinal.{u}} {hμ : μ ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (i : Fin p.n) :
    (step.upper.pullOcc A ((step.axis A).mark ((p.arity (step.lower.levels hμ)
      (step.lower.obj A)).symm i))).1.down = {Fin.last n} := by
  let m := step.axis A
  let j := (p.arity (step.lower.levels hμ) (step.lower.obj A)).symm i
  have htype := sameGaloisType_vertex
    (t := AEC.asTuple m.incl m.permitted m.mark)
    (q := p.assign (step.lower.levels hμ) (step.lower.obj A))
    (Equiv.refl _) (Equiv.refl _) m.realizes j
  have hroot := it.assignment_vertex_empty μ (step.lower.levels hμ)
    (step.lower.obj A) i
  have htype' : (m.mark j).1 =
      ((p.assign (step.lower.levels hμ) (step.lower.obj A)).val j).1 := by
    change (m.mark j).1 = ((p.assign (step.lower.levels hμ) (step.lower.obj A)).val j).1 at htype
    exact htype
  have hroot' :
      ((p.assign (step.lower.levels hμ) (step.lower.obj A)).val j).1 = ⟨∅⟩ := by
    simpa [j] using hroot
  have hvertex : (m.mark j).1 = (⟨∅⟩ : (cubeShape.{u} n).Vertex) := by
    exact htype'.trans hroot'
  change (step.upper.vmap ⟨(m.mark j).1.down⟩).down = {Fin.last n}
  rw [step.upper.face]
  rw [hvertex]
  simp [layerFace]

theorem IsProper.fin_last_singleton (n : ℕ) (hn : 0 < n) :
    IsProper ({Fin.last n} : Set (Fin (n + 1))) := by
  intro h
  have hmem : Fin.castSucc (⟨0, hn⟩ : Fin n) ∈ ({Fin.last n} : Set (Fin (n + 1))) := by
    rw [h]
    simp
  exact Fin.castSucc_ne_last _ (Set.mem_singleton_iff.mp hmem)

end CubeScheme

/-- Some entry of the prescribed tuple lies outside the base, at every object. Definition 8.1
also permits algebraic or empty tuples, for which strict inclusions need not be proper. -/
def StationaryPrescription.AddsNewEntry {S : SystemShape.{u}} {W : WorkingScheme K S}
    (r : StationaryPrescription K S W) : Prop :=
  ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    let t := r.assign hμ X
    ∃ i, t.val i ∉ Set.range t.incl.mapOcc

end AEC
