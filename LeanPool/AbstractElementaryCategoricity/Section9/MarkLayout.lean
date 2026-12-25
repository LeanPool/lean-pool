/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IteratedIncrement
public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMarks

/-!
# Mark layout of an increment (board node `fid_96_mark_placement`)

`CubeScheme.Increment` fixes the specified marks of `D = C^b` as the lower-layer marks, the
upper-layer marks and the axis mark, each at its own vertex (`Increment.markIdx`,
`mark_lower`, `mark_upper`, `mark_axis`). So `BoundaryMap.PreservesMarks` can no longer be
satisfied vacuously by placing every mark at the top vertex. This file proves that a
mark-preserving boundary map of `D` preserves the marks of each layer:

* `Increment.lower_preserves`: the induced full lower arrow preserves `C.markData`, so it is
  `C`-permitted when `C` is marked (`Increment.lower_permitted`);
* `Increment.upper_preservesMarks`: the induced upper boundary map is mark-preserving for `C`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

namespace CubeScheme

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)}

/-- The marks of a layer sit, label-tagged and at their own vertices, among the marks of the
successor cube; every successor mark with such a tag comes from the layer. -/
structure Layer.MarkEmbedding {upper : Bool} (L : Layer D C upper) where
  /-- Transport a label of the lower-dimensional mark into the higher-dimensional label type. -/
  tag : C.markData.Label → D.markData.Label
  tag_injective : Function.Injective tag
  /-- The induced map on the chosen indices of distinguished occurrences. -/
  idx : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ),
    C.markData.idx (L.obj A) → D.markData.idx A
  idx_injective : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ),
    Function.Injective (idx A)
  dat : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) i,
    D.markData.dat A (idx A i) = L.pullOcc A (C.markData.dat (L.obj A) i)
  lab : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) i,
    D.markData.lab A (idx A i) = tag (C.markData.lab (L.obj A) i)
  onto : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) d l,
    D.markData.lab A d = tag l → ∃ i, idx A i = d

/-- A boundary element pulled back from a layer, moved by the boundary map, is the pulled
back image under the transported face map. -/
theorem Layer.boundaryOcc_pullOcc {upper : Bool} (L : Layer D C upper) {μ : Cardinal.{u}}
    {hμ : μ ∈ D.W.eligible} {J Kf : D.W.Object μ hμ}
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj J)))
    (hp' : IsProper (L.vmap ⟨o.1.down⟩).down) :
    ∀ (x : Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ J)), x = L.pullOcc J o →
      ∀ hp : IsProper x.1.down,
        D.boundaryOcc Kf _ (h.onFace hp x.2) =
          L.pullOcc Kf ⟨o.1, L.inducedFaceMap J Kf h _ hp' o.2⟩ := by
  rintro x rfl hp
  obtain ⟨v, y⟩ := o
  change (⟨L.vmap v, h.onFace hp ((L.iso J v).symm y)⟩ :
      Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ Kf)) =
    ⟨L.vmap v, (L.iso Kf v).symm ((L.iso Kf v) (h.onFace hp' ((L.iso J v).symm y)))⟩
  exact congrArg (Sigma.mk (L.vmap v)) (Language.Equiv.symm_apply_apply (L.iso Kf v) _).symm

/-- **Mark transfer to a layer.** A mark-preserving boundary map of the successor cube carries
the layer marks at successor-proper vertices bijectively, label by label, through the
transported face maps. -/
theorem Layer.MarkEmbedding.transfer {upper : Bool} {L : Layer D C upper}
    (M : L.MarkEmbedding) {μ : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} {J Kf : D.W.Object μ hμ}
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D) :
    ∃ τ : {i : C.markData.idx (L.obj J) //
          IsProper (L.vmap ⟨(C.markData.dat (L.obj J) i).1.down⟩).down} ≃
        {k : C.markData.idx (L.obj Kf) //
          IsProper (L.vmap ⟨(C.markData.dat (L.obj Kf) k).1.down⟩).down},
      ∀ i, C.markData.lab (L.obj Kf) (τ i).val = C.markData.lab (L.obj J) i.val ∧
        (⟨(C.markData.dat (L.obj J) i.val).1,
            L.inducedFaceMap J Kf h _ i.property (C.markData.dat (L.obj J) i.val).2⟩ :
          Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj Kf))) =
          C.markData.dat (L.obj Kf) (τ i).val := by
  obtain ⟨σ, hσ⟩ := hm
  have prop : ∀ (A : D.W.Object μ hμ) (i : C.markData.idx (L.obj A)),
      IsProper (L.vmap ⟨(C.markData.dat (L.obj A) i).1.down⟩).down →
        IsProper (D.markData.dat A (M.idx A i)).1.down := by
    intro A i hi
    rw [M.dat]
    exact hi
  have back : ∀ (A : D.W.Object μ hμ) (i : C.markData.idx (L.obj A)),
      IsProper (D.markData.dat A (M.idx A i)).1.down →
        IsProper (L.vmap ⟨(C.markData.dat (L.obj A) i).1.down⟩).down := by
    intro A i hi
    rw [M.dat] at hi
    exact hi
  let fwd : ∀ i : {i : C.markData.idx (L.obj J) //
      IsProper (L.vmap ⟨(C.markData.dat (L.obj J) i).1.down⟩).down}, D.ProperMarkIdx J :=
    fun i => ⟨M.idx J i.val, prop J i.val i.property⟩
  have hk : ∀ i, ∃ k, M.idx Kf k = (σ (fwd i)).val := fun i =>
    M.onto Kf _ (C.markData.lab (L.obj J) i.val) ((hσ (fwd i)).1.trans (M.lab J i.val))
  choose f hf using hk
  have fprop : ∀ i, IsProper (L.vmap ⟨(C.markData.dat (L.obj Kf) (f i)).1.down⟩).down :=
    fun i => back Kf (f i) (by rw [hf]; exact (σ (fwd i)).property)
  let g : _ → {k : C.markData.idx (L.obj Kf) //
      IsProper (L.vmap ⟨(C.markData.dat (L.obj Kf) k).1.down⟩).down} := fun i => ⟨f i, fprop i⟩
  have g_inj : Function.Injective g := by
    intro i i' hii
    have h1 : f i = f i' := congrArg Subtype.val hii
    have h2 : σ (fwd i) = σ (fwd i') := Subtype.ext ((hf i).symm.trans (h1 ▸ hf i'))
    have h3 := congrArg Subtype.val (σ.injective h2)
    exact Subtype.ext (M.idx_injective J h3)
  have g_surj : Function.Surjective g := by
    rintro ⟨k, hkp⟩
    set e := σ.symm ⟨M.idx Kf k, prop Kf k hkp⟩ with he
    have hse : σ e = ⟨M.idx Kf k, prop Kf k hkp⟩ := σ.apply_symm_apply _
    have hlab : D.markData.lab J e.val = M.tag (C.markData.lab (L.obj Kf) k) := by
      rw [← (hσ e).1, hse]
      exact M.lab Kf k
    obtain ⟨i, hi⟩ := M.onto J e.val _ hlab
    have hip : IsProper (L.vmap ⟨(C.markData.dat (L.obj J) i).1.down⟩).down :=
      back J i (by rw [hi]; exact e.property)
    refine ⟨⟨i, hip⟩, Subtype.ext (M.idx_injective Kf ?_)⟩
    have : fwd ⟨i, hip⟩ = e := Subtype.ext hi
    rw [hf, this, hse]
  refine ⟨Equiv.ofBijective g ⟨g_inj, g_surj⟩, fun i => ⟨?_, ?_⟩⟩
  · apply M.tag_injective
    change M.tag (C.markData.lab (L.obj Kf) (f i)) = _
    rw [← M.lab, hf, (hσ (fwd i)).1, M.lab]
  · apply L.pullOcc_injective Kf
    change _ = L.pullOcc Kf (C.markData.dat (L.obj Kf) (f i))
    rw [← M.dat, hf, ← (hσ (fwd i)).2]
    exact (L.boundaryOcc_pullOcc h _ i.property _ (M.dat J i.val) _).symm

namespace Increment

variable {p : StationaryPrescription K _ C.W}

theorem markIdx_inl_of_lab (step : Increment C D p) {μ} {hμ : μ ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (d : D.markData.idx A) (l : C.markData.Label)
    (hd : D.markData.lab A d = step.markLabel (.inl l)) :
    ∃ i, (step.markIdx A).symm (.inl i) = d := by
  rcases hE : step.markIdx A d with i | i | j
  · exact ⟨i, by rw [← hE, Equiv.symm_apply_apply]⟩
  · have := (step.mark_upper A i).2
    rw [← hE, Equiv.symm_apply_apply, hd] at this
    cases step.markLabel_injective this
  · have := (step.mark_axis A j).2
    rw [← hE, Equiv.symm_apply_apply, hd] at this
    cases step.markLabel_injective this

theorem markIdx_upper_of_lab (step : Increment C D p) {μ} {hμ : μ ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (d : D.markData.idx A) (l : C.markData.Label)
    (hd : D.markData.lab A d = step.markLabel (.inr (.inl l))) :
    ∃ i, (step.markIdx A).symm (.inr (.inl i)) = d := by
  rcases hE : step.markIdx A d with i | i | j
  · have := (step.mark_lower A i).2
    rw [← hE, Equiv.symm_apply_apply, hd] at this
    cases step.markLabel_injective this
  · exact ⟨i, by rw [← hE, Equiv.symm_apply_apply]⟩
  · have := (step.mark_axis A j).2
    rw [← hE, Equiv.symm_apply_apply, hd] at this
    cases step.markLabel_injective this

/-- The lower-layer marks inside the successor marks. -/
def lowerMarks (step : Increment C D p) : step.lower.MarkEmbedding where
  tag l := step.markLabel (.inl l)
  tag_injective _ _ h := Sum.inl_injective (step.markLabel_injective h)
  idx A i := (step.markIdx A).symm (.inl i)
  idx_injective A _ _ h := Sum.inl_injective ((step.markIdx A).symm.injective h)
  dat A i := (step.mark_lower A i).1
  lab A i := (step.mark_lower A i).2
  onto A d l hd := step.markIdx_inl_of_lab A d l hd

/-- The upper-layer marks inside the successor marks. -/
def upperMarks (step : Increment C D p) : step.upper.MarkEmbedding where
  tag l := step.markLabel (.inr (.inl l))
  tag_injective _ _ h :=
    Sum.inl_injective (Sum.inr_injective (step.markLabel_injective h))
  idx A i := (step.markIdx A).symm (.inr (.inl i))
  idx_injective A _ _ h :=
    Sum.inl_injective (Sum.inr_injective ((step.markIdx A).symm.injective h))
  dat A i := (step.mark_upper A i).1
  lab A i := (step.mark_upper A i).2
  onto A d l hd := step.markIdx_upper_of_lab A d l hd

/-- A mark-preserving boundary map of `D` induces a lower-layer arrow of `C` that preserves the
specified marks of `C`. -/
theorem lower_preserves (step : Increment C D p) {μ} {hμ : μ ∈ D.W.eligible}
    {J Kf : D.W.Object μ hμ} (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    (hm : h.PreservesMarks D) :
    C.markData.Preserves (Layer.lowerSystemArrow (L := step.lower) J Kf h) := by
  obtain ⟨τ, hτ⟩ := step.lowerMarks.transfer h hm
  have hJ : ∀ i : C.markData.idx (step.lower.obj J),
      IsProper (step.lower.vmap ⟨(C.markData.dat (step.lower.obj J) i).1.down⟩).down :=
    fun _ => step.lower.lower_vmap_proper _
  have hK : ∀ k : C.markData.idx (step.lower.obj Kf),
      IsProper (step.lower.vmap ⟨(C.markData.dat (step.lower.obj Kf) k).1.down⟩).down :=
    fun _ => step.lower.lower_vmap_proper _
  refine ⟨((Equiv.subtypeUnivEquiv hJ).symm.trans τ).trans (Equiv.subtypeUnivEquiv hK),
    fun i => ?_⟩
  obtain ⟨hl, hd⟩ := hτ ⟨i, hJ i⟩
  exact ⟨hl, hd⟩

/-- Hence, over a marked `C`, the induced lower-layer arrow is `C`-permitted. -/
theorem lower_permitted (step : Increment C D p) (working : C.IsMarked)
    {μ} {hμ : μ ∈ D.W.eligible} {J Kf : D.W.Object μ hμ}
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D) :
    C.W.permitted (X := step.lower.obj J) (Y := step.lower.obj Kf)
      (Layer.lowerSystemArrow (L := step.lower) J Kf h) :=
  (working.arrows _ _ _).2 ⟨(Layer.lowerSystemArrow J Kf h).onVertex_strong,
    step.lower_preserves h hm⟩

/-- A mark-preserving boundary map of `D` induces a mark-preserving boundary map on the upper
layer. -/
theorem upper_preservesMarks (step : Increment C D p) {μ} {hμ : μ ∈ D.W.eligible}
    {J Kf : D.W.Object μ hμ} (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    (hm : h.PreservesMarks D) :
    (Layer.upperBoundaryMap (L := step.upper) J Kf h).PreservesMarks C := by
  obtain ⟨τ, hτ⟩ := step.upperMarks.transfer h hm
  have hiff : ∀ (A : D.W.Object μ hμ) (i : C.markData.idx (step.upper.obj A)),
      IsProper (step.upper.vmap ⟨(C.markData.dat (step.upper.obj A) i).1.down⟩).down ↔
        IsProper (C.markData.dat (step.upper.obj A) i).1.down := by
    intro A i
    rw [step.upper.face]
    exact layerFace_upper_proper_iff _
  refine ⟨((Equiv.subtypeEquivRight (hiff J)).symm.trans τ).trans
    (Equiv.subtypeEquivRight (hiff Kf)), fun i => ?_⟩
  obtain ⟨hl, hd⟩ := hτ ⟨i.val, (hiff J i.val).2 i.property⟩
  exact ⟨hl, hd⟩

theorem axisMark_boundary_map
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {n : ℕ} {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (n + 1)} (it : CubeScheme.IteratedIncrement W r n C p)
    (step : Increment C D p) (hD : D.IsMarked)
    {μ : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} (J Kf : D.W.Object μ hμ)
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    (hm : h.PreservesMarks D) (hn : 0 < n) (i : Fin p.n) :
    (let jJ := (p.arity (step.lower.levels hμ) (step.lower.obj J)).symm i
     let jK := (p.arity (step.lower.levels hμ) (step.lower.obj Kf)).symm i
     let dJ := (step.markIdx J).symm (.inr (.inr jJ))
     let dK := (step.markIdx Kf).symm (.inr (.inr jK))
     ∃ hs : IsProper (D.markData.dat J dJ).1.down,
       D.boundaryOcc Kf _ (h.onFace hs (D.markData.dat J dJ).2) =
         D.markData.dat Kf dK) := by
  dsimp only
  let jJ := (p.arity (step.lower.levels hμ) (step.lower.obj J)).symm i
  let jK := (p.arity (step.lower.levels hμ) (step.lower.obj Kf)).symm i
  let dJ := (step.markIdx J).symm (.inr (.inr jJ))
  let dK := (step.markIdx Kf).symm (.inr (.inr jK))
  have hvJ : (D.markData.dat J dJ).1.down = {Fin.last n} := by
    rw [(step.mark_axis J jJ).1]
    exact step.axisMark_vertex it J i
  have hproperJ : IsProper (D.markData.dat J dJ).1.down := by
    rw [hvJ]
    exact CubeScheme.IsProper.fin_last_singleton n hn
  let idxJ : D.ProperMarkIdx J := ⟨dJ, hproperJ⟩
  obtain ⟨σ, hσ⟩ := hm
  have hlabels : D.markData.lab Kf (σ idxJ).val = D.markData.lab Kf dK := by
    calc
      _ = D.markData.lab J dJ := (hσ idxJ).1
      _ = step.markLabel (.inr (.inr i)) := by
        simpa [dJ, jJ] using (step.mark_axis J jJ).2
      _ = D.markData.lab Kf dK := by
        simpa [dK, jK] using (step.mark_axis Kf jK).2.symm
  have hidx : (σ idxJ).val = dK :=
    hD.label_injective Kf hlabels
  have hocc := (hσ idxJ).2
  rw [hidx] at hocc
  refine ⟨hproperJ, ?_⟩
  simpa [dJ, dK] using hocc

/-- The newest mark, read in the predecessor cube, lies at its root and is carried
positionally by the induced upper boundary map when that root is proper. -/
theorem axisMark_upper_boundary_map
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    (it : CubeScheme.IteratedIncrement W r n C p) (step : Increment C D p)
    (hD : D.IsMarked) {μ : Cardinal.{u}} {hμ : μ ∈ D.W.eligible}
    (J Kf : D.W.Object μ hμ)
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    (hm : h.PreservesMarks D) (hn : 0 < n)
    (i : (p.assign (step.lower.levels hμ) (step.lower.obj J)).idx) :
    ∃ hp : IsProper ((step.axis J).mark i).1.down,
      (⟨((step.axis J).mark i).1,
        (Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace hp
          ((step.axis J).mark i).2⟩ :
        Occurrence K _ (C.W.asSystem (step.upper.levels hμ) (step.upper.obj Kf))) =
        (step.axis Kf).mark
          (((p.arity _ (step.lower.obj J)).trans (p.arity _ (step.lower.obj Kf)).symm) i) := by
  obtain ⟨pos, rfl⟩ := (p.arity _ (step.lower.obj J)).symm.surjective i
  let i := (p.arity _ (step.lower.obj J)).symm pos
  have hv := sameGaloisType_vertex
    (t := asTuple (step.axis J).incl (step.axis J).permitted (step.axis J).mark)
    (q := p.assign _ (step.lower.obj J))
    (Equiv.refl _) (Equiv.refl _) (step.axis J).realizes i
  have hroot := it.assignment_vertex_empty μ (step.lower.levels hμ) (step.lower.obj J) pos
  change ((step.axis J).mark i).1 = ((p.assign _ (step.lower.obj J)).val i).1 at hv
  have hzero : ((step.axis J).mark i).1 = ⟨∅⟩ := by
    exact hv.trans hroot
  have hp : IsProper ((step.axis J).mark i).1.down := by
    rw [hzero]
    change IsProper (∅ : Set (Fin n))
    intro he
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Set (Fin n)) := by rw [he]; trivial
    exact Set.notMem_empty _ hmem
  obtain ⟨hd, hval⟩ := step.axisMark_boundary_map it hD J Kf h hm hn pos
  have hp' : IsProper (step.upper.vmap ⟨((step.axis J).mark i).1.down⟩).down := by
    rw [step.upper.face]
    exact (layerFace_upper_proper_iff _).2 hp
  have move := step.upper.boundaryOcc_pullOcc h ((step.axis J).mark i) hp'
    _ (step.mark_axis J i).1 hd
  refine ⟨hp, step.upper.pullOcc_injective Kf ?_⟩
  simpa only [i, Layer.upperBoundaryMap, Layer.inducedBoundaryMap,
    Equiv.trans_apply, Equiv.apply_symm_apply] using
    move.symm.trans (hval.trans (step.mark_axis Kf _).1)

/-- A layer arrow that matches `f` vertexwise carries pulled-back occurrences along `f`. -/
theorem _root_.AEC.CubeScheme.Layer.mapOcc_pullOcc {upper : Bool} (L : Layer D C upper)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
    {A : D.W.Object μ hμ} {B : D.W.Object ν hν}
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B))
    (g : SystemArrow K _ (C.W.asSystem (L.levels hμ) (L.obj A))
      (C.W.asSystem (L.levels hν) (L.obj B)))
    (hg : ∀ v x, g.onVertex v (L.iso A v x) = L.iso B v (f.onVertex (L.vmap v) x)) (o) :
    f.mapOcc (L.pullOcc A o) = L.pullOcc B (g.mapOcc o) := by
  obtain ⟨v, y⟩ := o
  have := hg v ((L.iso A v).symm y)
  rw [Language.Equiv.apply_symm_apply] at this
  change (⟨L.vmap v, f.onVertex (L.vmap v) ((L.iso A v).symm y)⟩ :
      Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hν B)) =
    ⟨L.vmap v, (L.iso B v).symm (g.onVertex v y)⟩
  rw [this, Language.Equiv.symm_apply_apply]

/-- **Consistency of the mark layout with the arrow law.** Over a marked `C`, every permitted
arrow of `D` (a `MarkedArrow` of the axis pairs, by `Increment.arrows`) preserves the
specified marks of `D`, as `D.IsMarked` requires. -/
theorem permitted_preserves (step : Increment C D p) (working : C.IsMarked)
    {μ ν} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (B : D.W.Object ν hν)
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B))
    (hf : D.W.permitted (X := A) (Y := B) f) : D.markData.Preserves f := by
  obtain ⟨a, hmarkMap, hX, hY⟩ := (step.arrows A B f).1 hf
  obtain ⟨σX, hσX⟩ : C.markData.Preserves (X := step.lower.obj A) (Y := step.lower.obj B) a.onX :=
    ((working.arrows _ _ a.onX).1 a.onX_arrow).2
  obtain ⟨σY, hσY⟩ : C.markData.Preserves (X := step.upper.obj A) (Y := step.upper.obj B) a.onY :=
    ((working.arrows _ _ a.onY).1 a.onY_arrow).2
  let σM : (p.assign (step.lower.levels hμ) (step.lower.obj A)).idx ≃
      (p.assign (step.lower.levels hν) (step.lower.obj B)).idx := a.markMap
  refine ⟨((step.markIdx A).trans (Equiv.sumCongr σX (Equiv.sumCongr σY σM))).trans
    (step.markIdx B).symm, fun d => ?_⟩
  rcases hE : step.markIdx A d with i | i | j
  · obtain rfl : d = (step.markIdx A).symm (.inl i) := by rw [← hE, Equiv.symm_apply_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inl]
    refine ⟨?_, ?_⟩
    · rw [(step.mark_lower B _).2, (step.mark_lower A i).2, (hσX i).1]
    · rw [(step.mark_lower B _).1, (step.mark_lower A i).1,
        step.lower.mapOcc_pullOcc f a.onX hX, (hσX i).2]
  · obtain rfl : d = (step.markIdx A).symm (.inr (.inl i)) := by
      rw [← hE, Equiv.symm_apply_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr]
    refine ⟨?_, ?_⟩
    · rw [(step.mark_upper B _).2, (step.mark_upper A i).2, (hσY i).1]
    · rw [(step.mark_upper B _).1, (step.mark_upper A i).1,
        step.upper.mapOcc_pullOcc f a.onY hY, (hσY i).2]
  · obtain rfl : d = (step.markIdx A).symm (.inr (.inr j)) := by
      rw [← hE, Equiv.symm_apply_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr]
    refine ⟨?_, ?_⟩
    · have hpos :
          p.arity (step.lower.levels hν) (step.lower.obj B) (σM j) =
            p.arity (step.lower.levels hμ) (step.lower.obj A) j := by
        have hmarkMap' :
            σM =
              (p.arity (step.lower.levels hμ) (step.lower.obj A)).trans
                (p.arity (step.lower.levels hν) (step.lower.obj B)).symm := by
          simpa [σM, AxisMark.pair] using hmarkMap
        have hcoord := congrArg (fun e => e j) hmarkMap'
        rw [hcoord]
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [(step.mark_axis B (σM j)).2, (step.mark_axis A j).2, hpos]
    · rw [(step.mark_axis B _).1, (step.mark_axis A j).1,
        step.upper.mapOcc_pullOcc f a.onY hY]
      exact congrArg (step.upper.pullOcc B) (a.preserves_mark j)

end Increment

end CubeScheme

end
end AEC
