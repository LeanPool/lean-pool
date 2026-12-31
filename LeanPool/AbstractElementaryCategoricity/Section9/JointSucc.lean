/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part5JointOne
public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementTransfer
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part5BaseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary), reduction of the successor step
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:504-508
- step: the type claim for bounded upper boundary lists gives the full boundary diagrams.
- excerpt: "To pass from this type equality to the full pair diagrams, retain an arbitrary
  bounded tuple a from the lower face X⁻. ... Every bounded boundary list is of this form. Thus
  its full C_n-diagram is preserved, including cross-face equalities."

The type claim is a hypothesis here, so that the paired induction of Lemma 9.5 and Theorem 9.6
(`PairedInduction.lean`) can supply it from completion in the preceding dimension.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_9_5_zero_boundary_diagram {K : AbstractElementaryClass.{u}}
    (C : CubeScheme K 0) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (J : C.W.Object μ hμ) (Kf : C.W.Object ν hν) {α : Type u}
    (xs : α → BoundaryElt (C.faces hμ J))
    (ys : α → BoundaryElt (C.faces hν Kf)) :
    C.W.DiagramEq (X := J) (Y := Kf)
      (fun i => C.boundaryOcc J (xs i).1.val (xs i).2)
      (fun i => C.boundaryOcc Kf (ys i).1.val (ys i).2) := by
  let : IsEmpty α :=
    ⟨fun i => (boundaryElt_isEmpty_fin_zero (C.faces hμ J)).false (xs i)⟩
  let e : α ≃ PEmpty.{u + 1} := Equiv.equivOfIsEmpty _ _
  let xso : α → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ J) :=
    fun i => C.boundaryOcc J (xs i).1.val (xs i).2
  let yso : α → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hν Kf) :=
    fun i => C.boundaryOcc Kf (ys i).1.val (ys i).2
  apply (C.W.diagram_reindex J Kf e xso yso).2
  have hx : (fun b : PEmpty.{u + 1} => xso (e.symm b)) = fun b => b.elim := by
    funext b
    exact b.elim
  have hy : (fun b : PEmpty.{u + 1} => yso (e.symm b)) = fun b => b.elim := by
    funext b
    exact b.elim
  rw [hx, hy]
  exact C.W.diagram_empty J Kf

/-- **Lemma 9.5, successor step (`n = m + 2`).** Reduction of the boundary diagrams to the type
claim (text.md:157): split a bounded boundary list into its lower-layer entries `a` and its
upper-layer entries `v`; the type claim (`infra_9_5_type_claim`) identifies the type of
`(v, b⁻)` over `X⁻` with the restriction along `e` of that of `(h(v), b⁺)`; base homogeneity
replaces `e` by an isomorphism agreeing with it on `a` and on the lower preimages of `v`
(`infra_9_5_base_iso`); pointed Lemma 8.2 extends it to an isomorphism of the marked pairs
matching `(a, v)` with `(e(a), h(v))`; gluing its two layers gives a permitted arrow of `C_n`
(`Increment.boundary_diagram_of_markedArrow`), which preserves the full diagram. -/
theorem infra_9_5_joint_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] {m : ℕ}
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {C : CubeScheme K (m + 1)} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (m + 1 + 1)} {q : StationaryPrescription K _ D.W}
    (prev : CubeScheme.IteratedIncrement W r (m + 1) C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p)
    (_lift : step.lower.toSchemeProjection.LiftsPrescription q p)
    (_iso : q.CommutesWithIso) (_tied : q.TiedAlongGeneral) (_hD : D.IsMarked)
    (typeClaim : ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D)
        {ι : Type u} (v : ι → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J))),
        #ι < μ →
        SameGaloisType
          (asTuple (step.axis J).pair.incl (step.axis J).pair.incl_arrow
            (Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.val (v i).2)
              (step.axis J).pair.b))
          (markedJointOver (step.axis J).pair (step.axis Kf).pair
            (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
            (step.lower_permitted working h hm)
            ((step.axis J).pair.realEq.trans
              (((p.arity (step.axis J).pair.hμ (step.axis J).pair.X).trans
                (p.arity (step.axis Kf).pair.hμ (step.axis Kf).pair.X).symm).trans
                (step.axis Kf).pair.realEq.symm))
            (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.val
              ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace
                (v i).1.property (v i).2)))
          (Equiv.refl _) (Equiv.refl _)) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)), h.PreservesMarks D →
        ∀ {α : Type u} (xs : α → BoundaryElt (D.faces hμ J)), #α < μ →
          D.W.DiagramEq (X := J) (Y := Kf)
            (fun i => D.boundaryOcc J (xs i).1.val (xs i).2)
            (fun i => D.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2)) := by
  have hiso : p.CommutesWithIso := prev.commutesWithIso
  obtain ⟨T1, hT1, H82⟩ := infra_82_pointed_eligible C.W p working.package working.arrows hiso
    working.componentwiseIso working.eligible
  obtain ⟨T2, hT2, HTR⟩ := infra_9_5_base_iso C.W p working.package hiso C.W.eligible
    working.eligible
  obtain ⟨T3, hT3, HTC⟩ := typeClaim
  have hC12 := (hT1.inter hT2).inter step.levels
  have hD12 : EligibleSubclass D.W.eligible ((T1 ∩ T2) ∩ D.W.eligible) :=
    ⟨fun μ hμ => hμ.2, hC12.2.1, hC12.2.2⟩
  refine ⟨((T1 ∩ T2) ∩ D.W.eligible) ∩ T3, hD12.inter hT3, ?_⟩
  rintro μ hμ ⟨⟨⟨hμ1, hμ2⟩, -⟩, hμ3⟩ J Kf h hm α xs hα
  classical
  let M := (step.axis J).pair
  let N := (step.axis Kf).pair
  let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
  have he : C.W.permitted (X := M.X) (Y := N.X) e := step.lower_permitted working h hm
  let σ : M.bIdx ≃ N.bIdx := M.realEq.trans
    (((p.arity M.hμ M.X).trans (p.arity N.hμ N.X).symm).trans N.realEq.symm)
  -- split the boundary list by layer
  let isLow : α → Prop := fun i =>
    ∃ o, step.lower.pullOcc J o = D.boundaryOcc J (xs i).1.val (xs i).2
  have hupEx : ∀ i : {i // ¬ isLow i},
      ∃ o, step.upper.pullOcc J o = D.boundaryOcc J (xs i.val).1.val (xs i.val).2 :=
    fun i => (step.pullOcc_cases J _).resolve_left i.property
  let tU : {i // ¬ isLow i} →
      Occurrence K _ (C.W.asSystem (step.upper.levels hμ) (step.upper.obj J)) :=
    fun i => Classical.choose (hupEx i)
  have htU : ∀ i, step.upper.pullOcc J (tU i) = D.boundaryOcc J (xs i.val).1.val (xs i.val).2 :=
    fun i => Classical.choose_spec (hupEx i)
  have htUp : ∀ i, IsProper (tU i).1.down := by
    intro i
    have hw : (step.upper.vmap ⟨(tU i).1.down⟩).down = (xs i.val).1.val :=
      congrArg (fun w : Occurrence K _ (D.W.asSystem hμ J) => w.1.down) (htU i)
    have hp' : IsProper (step.upper.vmap ⟨(tU i).1.down⟩).down := hw ▸ (xs i.val).1.property
    rw [step.upper.face] at hp'
    exact (CubeScheme.layerFace_upper_proper_iff _).1 hp'
  let v : {i // ¬ isLow i} → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J)) :=
    fun i => ⟨⟨(tU i).1.down, htUp i⟩, (tU i).2⟩
  let t : {i // ¬ isLow i} → Occurrence K _ (C.W.asSystem M.hμ M.Y) :=
    fun i => C.boundaryOcc (step.upper.obj J) (v i).1.val (v i).2
  let t' : {i // ¬ isLow i} → Occurrence K _ (C.W.asSystem N.hμ N.Y) :=
    fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.val
      ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace (v i).1.property (v i).2)
  -- lower entries, and lower preimages of upper entries
  let a₀ : {i // isLow i} → Occurrence K _ (C.W.asSystem M.hμ M.X) :=
    fun i => Classical.choose i.property
  have ha₀ : ∀ i, step.lower.pullOcc J (a₀ i) = D.boundaryOcc J (xs i.val).1.val (xs i.val).2 :=
    fun i => Classical.choose_spec i.property
  let isIncl : {i // ¬ isLow i} → Prop := fun i => ∃ x, t i = M.incl.mapOcc x
  let a₁ : {i // isIncl i} → Occurrence K _ (C.W.asSystem M.hμ M.X) :=
    fun i => Classical.choose i.property
  have ha₁ : ∀ i, t i.val = M.incl.mapOcc (a₁ i) := fun i => Classical.choose_spec i.property
  -- cardinal bounds
  have hι : #{i // ¬ isLow i} < μ := (Cardinal.mk_subtype_le _).trans_lt hα
  have hβ : #({i // isLow i} ⊕ {i // isIncl i}) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (C.W.eligible_infinite μ M.hμ)
      ((Cardinal.mk_subtype_le _).trans_lt hα) ((Cardinal.mk_subtype_le _).trans_lt hι)
  -- the type claim, the base isomorphism, and pointed Lemma 8.2
  have hTC := HTC μ hμ hμ3 J Kf h hm v hι
  obtain ⟨e', he', hbij, hagree, hSGT⟩ :=
    HTR M N hμ2 rfl e he t t' hι hTC (Sum.elim a₀ a₁) hβ
  have hclause : ∀ i (x : Occurrence K _ (C.W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
      t' i = N.incl.mapOcc (e'.mapOcc x) := by
    intro i x hx
    have hxi : x = a₁ ⟨i, x, hx⟩ :=
      SystemArrow.mapOcc_injective M.incl (hx.symm.trans (ha₁ ⟨i, x, hx⟩))
    have hex : e'.mapOcc x = e.mapOcc x := by
      rw [hxi]
      exact hagree (Sum.inr ⟨i, x, hx⟩)
    rw [hex]
    exact step.upperBoundaryMap_axis_mapOcc h (t i) (htUp i) x hx
  obtain ⟨arr, hX, hσ, -, hmap⟩ :=
    (H82 M N e' hμ1 hμ1 hbij he' σ t t' hι).2 ⟨hclause, hSGT⟩
  -- glue the two layers and conclude
  refine step.boundary_diagram_of_markedArrow h xs hα arr
    (hσ.trans (Equiv.ext fun _ => rfl)) ?_ ?_
  · intro i o ho
    have hi : isLow i := ⟨o, ho⟩
    have hoi : o = a₀ ⟨i, hi⟩ :=
      step.lower.pullOcc_injective J (ho.trans (ha₀ ⟨i, hi⟩).symm)
    subst hoi
    exact (congrArg (fun f => SystemArrow.mapOcc f (a₀ ⟨i, hi⟩)) hX).trans
      (hagree (Sum.inl ⟨i, hi⟩))
  · intro i o ho hs
    have hi : ¬ isLow i := by
      rintro ⟨o₁, ho₁⟩
      exact step.lower_pullOcc_ne_upper J o₁ o (ho₁.trans ho.symm)
    have hoi : o = tU ⟨i, hi⟩ :=
      step.upper.pullOcc_injective J (ho.trans (htU ⟨i, hi⟩).symm)
    subst hoi
    exact hmap ⟨i, hi⟩

end
end AEC
