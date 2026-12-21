/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IteratedIncrement

/-! # Increment strictness -/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}

private theorem mem_mapOcc_range {X Y : SystemObject K S} (f : SystemArrow K S X Y)
    {v : S.Vertex} {y : (Y.obj v).carrier} :
    (⟨v, y⟩ : Occurrence K S Y) ∈ Set.range f.mapOcc ↔ y ∈ Set.range (f.onVertex v) := by
  constructor
  · rintro ⟨⟨w, x⟩, h⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp h
    exact ⟨x, eq_of_heq he⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨v, x⟩, rfl⟩

/-- The fresh-occurrence condition at the specified stage and chosen data. -/
def FreshAt {W : WorkingScheme K S} {μ} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} (q : TupleOver K S W hμ X) (v : S.Vertex) : Prop :=
  ∃ i, (q.val i).1 = v ∧ q.val i ∉ Set.range q.incl.mapOcc

private theorem fresh_of_sameType {W : WorkingScheme K S} {μ} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {t q : TupleOver K S W hμ X} {ι : Type u}
    {e : t.idx ≃ ι} {d : q.idx ≃ ι} {v} (h : SameGaloisType t q e d)
    (ht : FreshAt t v) : FreshAt q v := by
  obtain ⟨_, _, _, f, g, _, _, hbase, hval⟩ := h
  obtain ⟨i, hv, hi⟩ := ht
  have he : f.mapOcc (t.val (e.symm (e i))) = g.mapOcc (q.val (d.symm (e i))) :=
    hval (e i)
  rw [Equiv.symm_apply_apply] at he
  refine ⟨_, (congrArg Sigma.fst he).symm.trans hv, ?_⟩
  rintro ⟨x, hx⟩
  apply hi
  refine ⟨x, f.mapOcc_injective ?_⟩
  rw [he, ← hx]
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (hbase x.1) x.2)

private theorem fresh_of_lift {W : WorkingScheme K S} {W' : WorkingScheme K S'}
    {P : SchemeProjection W W'} {p : StationaryPrescription K S W}
    {r : StationaryPrescription K S' W'} (lift : P.LiftsPrescription p r)
    {μ} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ) {v : S'.Vertex}
    (h : FreshAt (r.assign _ (P.obj X)) v) : FreshAt (p.assign hμ X) (P.vmap v) := by
  obtain ⟨_, hLift⟩ := lift
  obtain ⟨t, _, _, hf, hp⟩ := hLift _ hμ X
  apply fresh_of_sameType hf
  obtain ⟨i, hv, hi⟩ := fresh_of_sameType (SameGaloisType.symm hp) h
  change (t.val i).1 = v at hv
  refine ⟨i, congrArg P.vmap hv, ?_⟩
  intro hmem
  obtain ⟨x, hx⟩ := (mem_mapOcc_range t.incl (v := P.vmap (t.val i).1)
    (y := (t.val i).2)).1 hmem
  apply hi
  refine ⟨⟨(t.val i).1, P.iso X _ x⟩, congrArg (Sigma.mk (t.val i).1) ?_⟩
  exact (P.arr_comm X t.host t.incl t.incl_arrow _ x).trans (congrArg (P.iso t.host _) hx)

namespace CubeScheme

variable {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
  {n : ℕ} {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}

theorem root_fresh (it : IteratedIncrement W r n C p) (hr : r.AddsNewEntry) :
    ∀ {μ} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ), FreshAt (p.assign hμ X) ⟨∅⟩ := by
  induction it with
  | zero root lift _ _ =>
    intro μ hμ X
    obtain ⟨i, hi⟩ := hr μ _ (root.obj X)
    have h := fresh_of_lift lift X (v := PUnit.unit) ⟨i, Subsingleton.elim _ _, hi⟩
    have hv : root.vmap PUnit.unit = ⟨∅⟩ := ULift.ext (Set.eq_empty_of_isEmpty _)
    rwa [hv] at h
  | succ prev working step lift iso tied ih =>
    intro μ hμ X
    have h := fresh_of_lift lift X (ih (step.lower.obj X))
    have hv : step.lower.vmap ⟨∅⟩ = ⟨∅⟩ := by
      apply ULift.ext
      rw [step.lower.face]
      simp [layerFace]
    rwa [hv] at h

/-- In the square along a specified edge, a same-level permitted arrow cannot take an old
upper element into the image of a *new* lower element. Match the upper singleton by a
structural isomorphism, then use its lower component to pull the preimage back. -/
private theorem surjective_down_edge {W : WorkingScheme K S} {μ} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted X Y f) {v w : S.Vertex} (h : S.specified v w)
    (hs : Function.Surjective (f.onVertex w)) : Function.Surjective (f.onVertex v) := by
  intro y
  obtain ⟨x, hx⟩ := hs ((W.asSystem hμ Y).edge h y)
  let xs := fun _ : PUnit.{u+1} => (⟨w, x⟩ : Occurrence K S (W.asSystem hμ X))
  have hb := (Cardinal.lt_aleph0_of_finite PUnit.{u+1}).trans_le (W.eligible_infinite μ hμ)
  obtain ⟨g, hg, hm⟩ := (W.diagram_iso X Y xs _ hb).1 (W.diagram_preserved X Y f hf xs hb hb)
  have hmatch : f.onVertex w x = g.onVertex w x := eq_of_heq (Sigma.mk.inj_iff.mp (hm PUnit.unit)).2
  obtain ⟨z, hz⟩ := (W.isStructIso_bijective X Y g hg v).2 y
  have he : (W.asSystem hμ X).edge h z = x := (g.onVertex w).injective (by
    rw [← hmatch, hx, ← hz]
    exact DFunLike.congr_fun (g.comm h) z)
  refine ⟨z, ((W.asSystem hμ Y).edge h).injective ?_⟩
  calc
    _ = f.onVertex w ((W.asSystem hμ X).edge h z) := (DFunLike.congr_fun (f.comm h) z).symm
    _ = _ := he ▸ hx

private theorem surj_faces_congr (F : FaceFamily K n) {s s' t t' : Set (Fin n)}
    (hs : s = s') (ht : t = t') {h : s ⊆ t} {h' : s' ⊆ t'} :
    Function.Surjective (F.incl h) ↔ Function.Surjective (F.incl h') := by
  subst s' t'
  rfl

private theorem vertical_strict {D : CubeScheme K (n + 1)} (step : Increment C D p)
    (it : IteratedIncrement W r n C p) (hr : r.AddsNewEntry)
    {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) (s : Set (Fin n)) :
    ¬ Function.Surjective ((D.faces hμ A).incl (s := layerFace false s) (t := layerFace true s)
      (Set.subset_insert ..)) := by
  let m := step.axis A
  obtain ⟨i, hv, hi⟩ := fresh_of_sameType (SameGaloisType.symm m.realizes)
    (root_fresh it hr (step.lower.obj A))
  intro hs
  have hsurj : Function.Surjective (m.incl.onVertex ⟨s⟩) := by
    have hle : (step.lower.vmap ⟨s⟩).down ⊆ (step.upper.vmap ⟨s⟩).down := by
      rw [step.lower.face, step.upper.face]
      exact Set.subset_insert ..
    have hs' : Function.Surjective ((D.faces hμ A).incl hle) :=
      (surj_faces_congr _ (step.lower.face s) (step.upper.face s)).2 hs
    intro y
    obtain ⟨x, hx⟩ := hs' ((step.upper.iso A ⟨s⟩).symm y)
    refine ⟨step.lower.iso A ⟨s⟩ x, ?_⟩
    rw [← m.vertical, hx, Language.Equiv.apply_symm_apply]
  have hroot := surjective_down_edge m.incl m.permitted (v := ⟨∅⟩) (w := ⟨s⟩)
    (Set.empty_subset _) hsurj
  change (m.mark i).1 = ⟨∅⟩ at hv
  change m.mark i ∉ Set.range m.incl.mapOcc at hi
  rcases he : m.mark i with ⟨v, y⟩
  rw [he] at hv hi
  change v = ⟨∅⟩ at hv
  subst v
  exact hi ((mem_mapOcc_range _).2 (hroot y))

private theorem preimage_layer (b : Bool) (s : Set (Fin n)) :
    Fin.castSucc ⁻¹' layerFace b s = s := by
  cases b <;> ext x <;> simp [layerFace, Fin.castSucc_ne_last]

private theorem layer_strict {D : CubeScheme K (n + 1)} {b : Bool} (L : Layer D C b)
    {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    (s t : Set (Fin n)) (h : layerFace b s ⊂ layerFace b t)
    (ih : ∀ (s t : Set (Fin n)) (h : s ⊂ t),
      ¬ Function.Surjective ((C.faces _ (L.obj A)).incl h.subset)) :
    ¬ Function.Surjective ((D.faces hμ A).incl h.subset) := by
  have hst : s ⊆ t := by
    simpa only [preimage_layer] using Set.preimage_mono (f := Fin.castSucc) h.subset
  have hp : s ⊂ t := hst.ssubset_of_ne (fun he => h.ne (he ▸ rfl))
  intro hs
  apply ih s t hp
  have hs' : Function.Surjective ((D.faces hμ A).incl
      (s := (L.vmap ⟨s⟩).down) (t := (L.vmap ⟨t⟩).down)
      (by rw [L.face, L.face]; exact h.subset)) :=
    (surj_faces_congr _ (L.face s) (L.face t)).2 hs
  intro y
  obtain ⟨x, hx⟩ := hs' ((L.iso A ⟨t⟩).symm y)
  exact ⟨L.iso A ⟨s⟩ x, (L.edge A hst x).symm.trans
    ((congrArg (L.iso A ⟨t⟩) hx).trans ((L.iso A ⟨t⟩).apply_symm_apply y))⟩

/-- In every iterated marked cube, strict inclusions of faces are proper if the root
prescription has a new entry. No extra independence or intersection axiom is needed. -/
theorem IteratedIncrement.strictFaces (it : IteratedIncrement W r n C p)
    (hr : r.AddsNewEntry) : ∀ μ (hμ : μ ∈ C.W.eligible) (A : C.W.Object μ hμ)
      (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ A).incl h.subset) := by
  induction it with
  | zero =>
    intro μ hμ A s t h
    exact (h.ne ((Set.eq_empty_of_isEmpty s).trans (Set.eq_empty_of_isEmpty t).symm)).elim
  | @succ n C p D q prev working step lift iso tied ih =>
    intro μ hμ A s t
    obtain ⟨v, hv⟩ := (doubledFaceEquiv.{u} n).surjective ⟨s⟩
    obtain ⟨w, hw⟩ := (doubledFaceEquiv.{u} n).surjective ⟨t⟩
    have hs := congrArg ULift.down hv
    have ht := congrArg ULift.down hw
    change (doubledFaceEquiv n v).down = s at hs
    change (doubledFaceEquiv n w).down = t at ht
    subst s t
    rcases v with ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> rcases w with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩ <;> intro h
    · exact layer_strict step.lower A s t h (ih μ _ _)
    · change layerFace false s ⊂ layerFace true t at h
      have hst : s ⊆ t := by
        simpa only [preimage_layer] using Set.preimage_mono (f := Fin.castSucc) h.subset
      have h₁ : layerFace false s ⊆ layerFace false t := Set.image_mono hst
      have h₂ : layerFace false t ⊆ layerFace true t := Set.subset_insert ..
      intro hall
      apply vertical_strict step prev hr A t
      intro y
      obtain ⟨x, hx⟩ := hall y
      refine ⟨(D.faces hμ A).incl h₁ x, ?_⟩
      exact (DFunLike.congr_fun ((D.faces hμ A).incl_trans h₁ h₂) x).symm.trans hx
    · change layerFace true s ⊂ layerFace false t at h
      have hlast := h.subset (Set.mem_insert (Fin.last n) (Fin.castSucc '' s))
      obtain ⟨i, _, he⟩ := hlast
      exact (Fin.castSucc_ne_last i he).elim
    · exact layer_strict step.upper A s t h (ih μ _ _)

end CubeScheme
end AEC
