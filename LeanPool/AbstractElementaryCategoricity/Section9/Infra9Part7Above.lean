/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.PairedInduction
public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMarks
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section6.General615
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull

/-!
- result: Lemma 9.7 (fixing list)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:569-577
- step: Reduce the boundary action to a same-level type comparison using two sections over a common
  base.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem eq_to_heq {α : Sort u} {x y : α} (h : x = y) : x ≍ y := by
  cases h
  rfl

private theorem boundaryElt_card_le {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    (X : C.W.Object μ hμ) :
    #(BoundaryElt (C.faces hμ X)) ≤ μ := by
  calc
    #(BoundaryElt (C.faces hμ X)) ≤
        #(Occurrence K (cubeShape n) (C.W.asSystem hμ X)) :=
      Cardinal.mk_le_of_injective
        (f := fun x : BoundaryElt (C.faces hμ X) =>
          C.boundaryOcc X x.1.val x.2) (by
        intro x y hxy
        rcases x with ⟨⟨s, hs⟩, x⟩
        rcases y with ⟨⟨t, ht⟩, y⟩
        have htag : (C.boundaryOcc X s x).1 = (C.boundaryOcc X t y).1 :=
          congrArg (fun o : Occurrence K (cubeShape n) (C.W.asSystem hμ X) => o.1) hxy
        have hst : s = t := congrArg (fun v : ULift (Set (Fin n)) => v.down) htag
        subst t
        have hxy' : x = y :=
          eq_of_heq (Sigma.mk.inj_iff.mp hxy |>.2)
        subst y
        rfl)
    _ ≤ μ := General.cardOcc X

private theorem boundaryMap_mapBoundary_injective {K : AbstractElementaryClass.{u}} {n : ℕ}
    {J Kf : FaceFamily K n} (h : BoundaryMap K J Kf) :
    Function.Injective h.mapBoundary := by
  intro x y hxy
  rcases x with ⟨⟨s, hs⟩, x⟩
  rcases y with ⟨⟨t, ht⟩, y⟩
  have htag := congrArg Sigma.fst hxy
  have hst : s = t := congrArg Subtype.val htag
  subst t
  have hval : h.onFace hs x = h.onFace hs y := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
  have hxy' : x = y := (h.onFace hs).injective hval
  subst y
  rfl

private theorem boundary_factor_of_lifts {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) {μ ν : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    {hν : ν ∈ C.W.eligible} {Y Z : C.W.Object ν hν} {J : C.W.Object μ hμ}
    (j : SystemArrow K _ (C.W.asSystem hν Y) (C.W.asSystem hμ J))
    (_hj : C.W.permitted (X := Y) (Y := J) j)
    (k : SystemArrow K _ (C.W.asSystem hν Z) (C.W.asSystem hμ J))
    (_hk : C.W.permitted (X := Z) (Y := J) k)
    (h : BoundaryMap K (C.faces hμ J) (C.faces hμ J))
    (val : BoundaryElt (C.faces hν Y) → Occurrence K _ (C.W.asSystem hν Z))
    (hval : ∀ y, k.mapOcc (val y) =
      C.boundaryOcc J (h.mapBoundary ((C.boundaryMap j).mapBoundary y)).1.val
        (h.mapBoundary ((C.boundaryMap j).mapBoundary y)).2) :
    ∃ d : BoundaryMap K (C.faces hν Y) (C.faces hν Z),
      ∀ s (hs : IsProper s) x,
        k.onVertex ⟨s⟩ (d.onFace hs x) =
          h.onFace hs (j.onVertex ⟨s⟩ x) := by
  classical
  let face (s : Set (Fin n)) (hs : IsProper s) :=
    factorEmbedding
      ((h.onFace hs).comp (j.onVertex ⟨s⟩))
      (k.onVertex ⟨s⟩)
      (by
        intro x
        let y : BoundaryElt (C.faces hν Y) := ⟨⟨s, hs⟩, x⟩
        cases hv : val y with
        | mk v z =>
          have he := hval y
          rw [hv] at he
          simp only [SystemArrow.mapOcc] at he
          obtain ⟨hv, hz⟩ := Sigma.mk.inj_iff.mp he
          cases hv
          have hdirect : k.onVertex ⟨s⟩ z =
              h.onFace hs (j.onVertex ⟨s⟩ x) := eq_of_heq hz
          exact ⟨z, hdirect.trans (Language.Embedding.comp_apply _ _ _).symm⟩)
  refine ⟨{
    onFace := fun {s} hs => face s hs
    onFace_strong := fun {s} hs =>
      strong_factorEmbedding _ _ (K.strong_trans _ _
        (j.onVertex_strong ⟨s⟩) (h.onFace_strong hs))
        (k.onVertex_strong ⟨s⟩) _
    compat := ?_ }, ?_⟩
  · intro s t hs ht hst
    ext x
    apply (k.onVertex ⟨t⟩).injective
    have hjraw := DFunLike.congr_fun (j.comm hst) x
    have hjcomm :
        j.onVertex ⟨t⟩ ((C.faces hν Y).incl hst x) =
          (C.faces hμ J).incl hst (j.onVertex ⟨s⟩ x) :=
      (Language.Embedding.comp_apply (j.onVertex ⟨t⟩)
        ((C.faces hν Y).incl hst) x).symm.trans
        (hjraw.trans (Language.Embedding.comp_apply
          ((C.faces hμ J).incl hst) (j.onVertex ⟨s⟩) x))
    have hhraw :=
      DFunLike.congr_fun (h.compat hs ht hst) (j.onVertex ⟨s⟩ x)
    have hhcomm :
        h.onFace ht ((C.faces hμ J).incl hst (j.onVertex ⟨s⟩ x)) =
          (C.faces hμ J).incl hst (h.onFace hs (j.onVertex ⟨s⟩ x)) :=
      (Language.Embedding.comp_apply (h.onFace ht)
        ((C.faces hμ J).incl hst) (j.onVertex ⟨s⟩ x)).symm.trans
        (hhraw.trans (Language.Embedding.comp_apply
          ((C.faces hμ J).incl hst) (h.onFace hs) (j.onVertex ⟨s⟩ x)))
    have hkraw := DFunLike.congr_fun (k.comm hst) ((face s hs) x)
    have hkcomm :
        k.onVertex ⟨t⟩ ((C.faces hν Z).incl hst ((face s hs) x)) =
          (C.faces hμ J).incl hst (k.onVertex ⟨s⟩ ((face s hs) x)) :=
      (Language.Embedding.comp_apply (k.onVertex ⟨t⟩)
        ((C.faces hν Z).incl hst) ((face s hs) x)).symm.trans
        (hkraw.trans (Language.Embedding.comp_apply
          ((C.faces hμ J).incl hst) (k.onVertex ⟨s⟩) ((face s hs) x)))
    have hft (y : ((C.faces hν Y).obj t).carrier) :
        k.onVertex ⟨t⟩ ((face t ht) y) = h.onFace ht (j.onVertex ⟨t⟩ y) :=
      (factorEmbedding_apply _ _ _ y).trans
        (Language.Embedding.comp_apply (h.onFace ht) (j.onVertex ⟨t⟩) y)
    have hfs (y : ((C.faces hν Y).obj s).carrier) :
        k.onVertex ⟨s⟩ ((face s hs) y) = h.onFace hs (j.onVertex ⟨s⟩ y) :=
      (factorEmbedding_apply _ _ _ y).trans
        (Language.Embedding.comp_apply (h.onFace hs) (j.onVertex ⟨s⟩) y)
    have hstep2 :
        k.onVertex ⟨t⟩ ((face t ht) ((C.faces hν Y).incl hst x)) =
          h.onFace ht (j.onVertex ⟨t⟩ ((C.faces hν Y).incl hst x)) :=
      hft ((C.faces hν Y).incl hst x)
    have hfirst :
        k.onVertex ⟨t⟩ (((face t ht).comp ((C.faces hν Y).incl hst)) x) =
          k.onVertex ⟨t⟩ ((face t ht) ((C.faces hν Y).incl hst x)) :=
      congrArg (k.onVertex ⟨t⟩)
        (Language.Embedding.comp_apply (face t ht) ((C.faces hν Y).incl hst) x)
    have h3 := congrArg (h.onFace ht) hjcomm
    have h5 := congrArg ((C.faces hμ J).incl hst) (hfs x).symm
    have h7 := congrArg (k.onVertex ⟨t⟩)
      (Language.Embedding.comp_apply ((C.faces hν Z).incl hst) (face s hs) x).symm
    have h67 := hkcomm.symm.trans h7
    have h567 := h5.trans h67
    have h4567 := hhcomm.trans h567
    have h34567 := h3.trans h4567
    have h234567 := hstep2.trans h34567
    exact hfirst.trans h234567
  · intro s hs x
    change k.onVertex ⟨s⟩ ((face s hs) x) =
      h.onFace hs (j.onVertex ⟨s⟩ x)
    exact (factorEmbedding_apply _ _ _ x).trans
      (Language.Embedding.comp_apply (h.onFace hs) (j.onVertex ⟨s⟩) x)

private theorem boundary_factor_preserves_marks {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) (hC : C.IsMarked) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    {X Y Z : C.W.Object ν hν} {J : C.W.Object μ hμ}
    (a : SystemArrow K _ (C.W.asSystem hν X) (C.W.asSystem hν Y))
    (ha : C.W.permitted (X := X) (Y := Y) a)
    (b : SystemArrow K _ (C.W.asSystem hν X) (C.W.asSystem hν Z))
    (hb : C.W.permitted (X := X) (Y := Z) b)
    (i : SystemArrow K _ (C.W.asSystem hν X) (C.W.asSystem hμ J))
    (j : SystemArrow K _ (C.W.asSystem hν Y) (C.W.asSystem hμ J))
    (_hj : C.W.permitted (X := Y) (Y := J) j)
    (k : SystemArrow K _ (C.W.asSystem hν Z) (C.W.asSystem hμ J))
    (_hk : C.W.permitted (X := Z) (Y := J) k)
    (h : BoundaryMap K (C.faces hμ J) (C.faces hμ J))
    (d : BoundaryMap K (C.faces hν Y) (C.faces hν Z))
    (hcomm : ∀ s (hs : IsProper s) x,
      k.onVertex ⟨s⟩ (d.onFace hs x) = h.onFace hs (j.onVertex ⟨s⟩ x))
    (haj : a.comp j = i) (hbk : b.comp k = i)
    (hfix : ∀ y : BoundaryElt (C.faces hν X),
      h.onFace y.1.property (i.onVertex ⟨y.1.val⟩ y.2) = i.onVertex ⟨y.1.val⟩ y.2) :
    d.PreservesMarks C := by
  have hma := C.boundaryMap_preservesMarks a ((hC.arrows X Y a).mp ha).2
  have hmb := C.boundaryMap_preservesMarks b ((hC.arrows X Z b).mp hb).2
  obtain ⟨ea, hea⟩ := hma
  obtain ⟨eb, heb⟩ := hmb
  refine ⟨ea.symm.trans eb, ?_⟩
  intro iy
  let ix := ea.symm iy
  have hix : ea ix = iy := Equiv.apply_symm_apply ea iy
  have hixVal : (ea ix).val = iy.val := congrArg Subtype.val hix
  refine ⟨?_, ?_⟩
  · calc
      C.markData.lab Z (eb ix).val = C.markData.lab X ix.val := (heb ix).1
      _ = C.markData.lab Y (ea ix).val := (hea ix).1.symm
      _ = C.markData.lab Y iy.val := congrArg (C.markData.lab Y) hixVal
  · have hcomp : j.mapOcc (C.markData.dat Y iy.val) =
        i.mapOcc (C.markData.dat X ix.val) := by
      calc
        j.mapOcc (C.markData.dat Y iy.val) =
            j.mapOcc (C.markData.dat Y (ea ix).val) := by
          exact congrArg (fun m => j.mapOcc (C.markData.dat Y m)) hixVal.symm
        _ = j.mapOcc (C.boundaryOcc Y
              (C.markData.dat X ix.val).1.down
              (a.onVertex (C.markData.dat X ix.val).1 (C.markData.dat X ix.val).2)) :=
          congrArg j.mapOcc (hea ix).2.symm
        _ = j.mapOcc (a.mapOcc (C.markData.dat X ix.val)) := rfl
        _ = (a.comp j).mapOcc (C.markData.dat X ix.val) :=
          (SystemArrow.mapOcc_comp a j (C.markData.dat X ix.val)).symm
        _ = i.mapOcc (C.markData.dat X ix.val) := by rw [haj]
    let ProperOcc :=
      {o : Occurrence K (cubeShape n) (C.W.asSystem hμ J) // IsProper o.1.down}
    let toBoundary (o : ProperOcc) : BoundaryElt (C.faces hμ J) :=
      ⟨⟨o.val.1.down, o.property⟩, o.val.2⟩
    let yOcc : ProperOcc :=
      ⟨j.mapOcc (C.markData.dat Y iy.val), by
        simpa only [SystemArrow.mapOcc_fst] using iy.property⟩
    let xOcc : ProperOcc :=
      ⟨i.mapOcc (C.markData.dat X ix.val), by
        simpa only [SystemArrow.mapOcc_fst] using ix.property⟩
    have hOccEq : yOcc = xOcc := Subtype.ext hcomp
    let markX : BoundaryElt (C.faces hν X) :=
        ⟨⟨(C.markData.dat X ix.val).1.down, ix.property⟩, (C.markData.dat X ix.val).2⟩
    let markY : BoundaryElt (C.faces hν Y) :=
        ⟨⟨(C.markData.dat Y iy.val).1.down, iy.property⟩, (C.markData.dat Y iy.val).2⟩
    have hJmark :
          (C.boundaryMap j).mapBoundary markY =
            (C.boundaryMap i).mapBoundary markX := by
        change toBoundary yOcc = toBoundary xOcc
        exact congrArg toBoundary hOccEq
    have hfixed :
          h.mapBoundary ((C.boundaryMap i).mapBoundary markX) =
            (C.boundaryMap i).mapBoundary markX := by
        dsimp [BoundaryMap.mapBoundary, CubeScheme.boundaryMap]
        apply Sigma.ext
        · rfl
        · exact eq_to_heq (hfix markX)
    have hcommB :
          (C.boundaryMap k).mapBoundary (d.mapBoundary markY) =
            h.mapBoundary ((C.boundaryMap j).mapBoundary markY) := by
        rcases markY with ⟨⟨s, hs⟩, x⟩
        dsimp [BoundaryMap.mapBoundary, CubeScheme.boundaryMap]
        apply Sigma.ext
        · rfl
        · exact eq_to_heq (hcomm s hs x)
    have hbkB :
          (C.boundaryMap k).mapBoundary ((C.boundaryMap b).mapBoundary markX) =
            (C.boundaryMap i).mapBoundary markX := by
        rcases markX with ⟨⟨s, hs⟩, x⟩
        dsimp [BoundaryMap.mapBoundary, CubeScheme.boundaryMap]
        apply Sigma.ext
        · rfl
        · exact eq_to_heq (SystemArrow.comp_apply_of_eq hbk ⟨s⟩ x)
    have hsameB :
          (C.boundaryMap k).mapBoundary (d.mapBoundary markY) =
            (C.boundaryMap k).mapBoundary ((C.boundaryMap b).mapBoundary markX) :=
        hcommB.trans ((congrArg h.mapBoundary hJmark).trans
          (hfixed.trans hbkB.symm))
    have hdataB := boundaryMap_mapBoundary_injective (C.boundaryMap k) hsameB
    have hdata :
          C.boundaryOcc Z markY.1.val
              ((d.mapBoundary markY).2) =
            C.markData.dat Z (eb ix).val := by
        calc
          C.boundaryOcc Z markY.1.val ((d.mapBoundary markY).2) =
              C.boundaryOcc Z ((C.markData.dat X ix.val).1.down)
                (b.onVertex (C.markData.dat X ix.val).1 (C.markData.dat X ix.val).2) := by
            exact congrArg
              (fun v : BoundaryElt (C.faces hν Z) => C.boundaryOcc Z v.1.val v.2)
              hdataB
          _ = C.markData.dat Z (eb ix).val := (heb ix).2
    simpa [ix, Equiv.trans_apply, markY, BoundaryMap.mapBoundary] using hdata

private theorem alignedSelfJoint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} (p : TupleOver K S W hμ X)
    {α : Type u} (z : α → Occurrence K S (W.asSystem hμ X)) :
    alignJoint (Equiv.refl _) (typeJoint (p := p) z) = Sum.elim p.val (p.incl.mapOcc ∘ z) := by
  funext q
  cases q <;> rfl

theorem infra_9_7_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n)
    (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : EligibleSubclass C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : C.W.Object μ (EligibleSubclass.mem_source hT hμ)) {α : Type u}
        (z : α → Occurrence K (cubeShape.{u} n) (C.W.asSystem _ J)) (σ : Cardinal.{u}),
        #α < μ → aleph0 ≤ σ → σ < μ →
        ∃ (β : Type u) (a : β → BoundaryElt (C.faces _ J)), #β < μ ∧
          ∀ (h : BoundaryMap K (C.faces _ J) (C.faces _ J)), IsBoundaryIso h →
            (∀ i, h.onFace (a i).1.property (a i).2 = (a i).2) →
            ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces _ J)), #ι ≤ σ →
              C.W.DiagramEq (X := J) (Y := J)
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.val (t k).2))
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.val
                  (h.onFace (t k).1.property (t k).2))) := by
  classical
  obtain ⟨T₁, hT₁, hJointCompletion⟩ :=
    infra_9_5_9_6_paired K hIter hC
  obtain ⟨T₂, hT₂, hType⟩ := C.boundary_type_of_completion hC
  let R := T₁ ∩ T₂
  have hR : EligibleSubclass C.W.eligible R := hT₁.inter hT₂
  let T := R ∩ Lim R
  have hTeligible : EligibleSubclass C.W.eligible T := hR.lim
  refine ⟨T, hTeligible, ?_⟩
  intro μ hμ J α z σ hα hAleph hσ
  have hμeligible := EligibleSubclass.mem_source hTeligible hμ; change μ ∈ R ∩ Lim R at hμ
  have hlim : sSup (R ∩ Set.Iio μ) = μ ∧ 0 < μ := hμ.2
  let χ := max #α σ
  have hχμ : χ < μ := max_lt hα hσ
  have hne : (R ∩ Set.Iio μ).Nonempty := by
    by_contra hn
    have hEq : R ∩ Set.Iio μ = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hsSup : sSup (R ∩ Set.Iio μ) = 0 := by simp [hEq]
    have hzero : μ = 0 := hlim.1.symm.trans hsSup
    exact (ne_of_gt hlim.2) hzero
  obtain ⟨ν, hνRlim, hχν⟩ :=
    exists_lt_of_lt_csSup hne (hlim.1.symm ▸ hχμ)
  have hνμ : ν < μ := hνRlim.2; have hν : ν ∈ C.W.eligible := hR.1 hνRlim.1
  have hαν : #α < ν := (le_max_left _ _).trans_lt hχν
  have hσν : σ < ν := (le_max_right _ _).trans_lt hχν
  obtain ⟨X, i, hi, hcover⟩ :=
    hC.package.2.1.downward hμeligible hν J α z (le_of_lt hνμ) (le_of_lt hαν)
  choose zX hzX using hcover
  have hβlt := (boundaryElt_card_le C X).trans_lt hνμ
  let fixing : BoundaryElt (C.faces hν X) → BoundaryElt (C.faces hμeligible J) :=
    fun y => (C.boundaryMap i).mapBoundary y
  refine ⟨BoundaryElt (C.faces hν X), fixing, hβlt, ?_⟩
  intro h hhiso hhfix ι t hι
  have hιν : #ι < ν := lt_of_le_of_lt hι hσν
  have hfix : ∀ y : BoundaryElt (C.faces hν X),
      h.onFace y.1.property (i.onVertex ⟨y.1.val⟩ y.2) = i.onVertex ⟨y.1.val⟩ y.2 := by
    intro y; change h.onFace (fixing y).1.property (fixing y).2 = (fixing y).2; exact hhfix y
  let tJ : ι → Occurrence K (cubeShape n) (C.W.asSystem hμeligible J) :=
    fun q => C.boundaryOcc J (t q).1.val (t q).2
  obtain ⟨Y, j, f, tY, hj, hf, hfj, htY⟩ :=
    infra_79s_tuple_section hC.package J i hi tJ (le_of_lt hνμ)
      (le_trans hι (le_of_lt hσν))
  let request : BoundaryElt (C.faces hν Y) →
      Occurrence K (cubeShape n) (C.W.asSystem hμeligible J) :=
    fun y => C.boundaryOcc J
      (h.mapBoundary ((C.boundaryMap j).mapBoundary y)).1.val
      (h.mapBoundary ((C.boundaryMap j).mapBoundary y)).2
  have hrequestCard := boundaryElt_card_le C Y
  obtain ⟨Z, k, g, tZ, hk, hg, hgk, hrequest⟩ :=
    infra_79s_tuple_section hC.package J i hi request (le_of_lt hνμ) hrequestCard
  obtain ⟨d, hcomm⟩ :=
    boundary_factor_of_lifts C j hj k hk h tZ (by
      intro y
      exact hrequest y)
  have hbase : ∀ s (hs : IsProper s) x,
      d.onFace hs (f.onVertex ⟨s⟩ x) = g.onVertex ⟨s⟩ x := by
    intro s hs x
    apply (k.onVertex ⟨s⟩).injective
    have h1 := hcomm s hs (f.onVertex ⟨s⟩ x)
    have h2 :
        h.onFace hs (j.onVertex ⟨s⟩ (f.onVertex ⟨s⟩ x)) =
          h.onFace hs (i.onVertex ⟨s⟩ x) :=
      congrArg (h.onFace hs) (SystemArrow.comp_apply_of_eq hfj ⟨s⟩ x)
    have h3 :
        h.onFace hs (i.onVertex ⟨s⟩ x) = i.onVertex ⟨s⟩ x :=
      hfix ⟨⟨s, hs⟩, x⟩
    have h4 :
        i.onVertex ⟨s⟩ x = k.onVertex ⟨s⟩ (g.onVertex ⟨s⟩ x) :=
      (SystemArrow.comp_apply_of_eq hgk ⟨s⟩ x).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hdMarks := boundary_factor_preserves_marks C hC f hf g hg i j hj k hk h d
    hcomm hfj hgk hfix
  have htYproper : ∀ q, IsProper (tY q).1.down := by
    intro q
    have htag : (tY q).1.down = (t q).1.val := by
      have he := congrArg
        (fun o : Occurrence K (cubeShape n) (C.W.asSystem hμeligible J) => o.1.down)
        (htY q)
      simpa [tJ, CubeScheme.boundaryOcc, SystemArrow.mapOcc_fst] using he
    exact htag ▸ (t q).1.property
  have hcomplete := (hJointCompletion ν hν hνRlim.1.1).2
  have htype := hType ν hν hνRlim.1.2 hcomplete X Y Z f g hf hg d hdMarks hbase tY
    htYproper hιν
  let tD : ι → Occurrence K (cubeShape n) (C.W.asSystem hν Z) :=
    fun q => C.boundaryOcc Z (tY q).1.down (d.onFace (htYproper q) (tY q).2)
  let paramY : α → Occurrence K (cubeShape n) (C.W.asSystem hν Y) :=
    fun q => f.mapOcc (zX q)
  let paramZ : α → Occurrence K (cubeShape n) (C.W.asSystem hν Z) :=
    fun q => g.mapOcc (zX q)
  have hsumν : #(ι ⊕ α) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id];
    exact Cardinal.add_lt_of_lt (C.W.eligible_infinite ν hν) hιν hαν
  have hsumμ : #(ι ⊕ α) < μ := lt_trans hsumν hνμ
  have hsumParamν : #(α ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id];
    exact Cardinal.add_lt_of_lt (C.W.eligible_infinite ν hν) hαν hιν
  have hsumParamμ : #(α ⊕ ι) < μ := lt_trans hsumParamν hνμ
  have hsmall := infra_79s_diagramEq_of_sameGalois htype zX hsumν hsumν
  have hsmallSums : C.W.DiagramEq (X := Y) (Y := Z)
      (Sum.elim tY paramY) (Sum.elim tD paramZ) :=
    (congrArg₂ (fun xs ys => C.W.DiagramEq (X := Y) (Y := Z) xs ys)
      (alignedSelfJoint (asTuple f hf tY) zX) (alignedSelfJoint (asTuple g hg tD) zX)).mp hsmall
  have hsmallParam := (General.diagEq_sumComm tY paramY tD paramZ).mp hsmallSums
  have hleftMap :
      (fun q => j.mapOcc (Sum.elim paramY tY q)) = Sum.elim z tJ := by
    funext q
    cases q with
    | inl a =>
      change j.mapOcc (f.mapOcc (zX a)) = z a
      calc
        j.mapOcc (f.mapOcc (zX a)) =
            (f.comp j).mapOcc (zX a) :=
          (SystemArrow.mapOcc_comp f j (zX a)).symm
        _ = i.mapOcc (zX a) := by rw [hfj]
        _ = z a := (hzX a).symm
    | inr q =>
      exact htY q
  have htYtag : ∀ q, (tY q).1.down = (t q).1.val := by
    intro q
    have he := congrArg
      (fun o : Occurrence K (cubeShape n) (C.W.asSystem hμeligible J) => o.1)
      (htY q)
    simpa [tJ, CubeScheme.boundaryOcc, SystemArrow.mapOcc_fst] using
      congrArg ULift.down he
  let ProperOccJ :=
    {o : Occurrence K (cubeShape n) (C.W.asSystem hμeligible J) // IsProper o.1.down}
  let hAction (o : ProperOccJ) : Occurrence K (cubeShape n) (C.W.asSystem hμeligible J) :=
    C.boundaryOcc J o.val.1.down (h.onFace o.property o.val.2)
  have htestMap : ∀ q, k.mapOcc (tD q) =
      C.boundaryOcc J (t q).1.val (h.onFace (t q).1.property (t q).2) := by
    intro q
    have hface := hcomm (tY q).1.down (htYproper q) (tY q).2
    let source : ProperOccJ :=
      ⟨j.mapOcc (tY q), by simpa only [SystemArrow.mapOcc_fst] using htYproper q⟩
    let target : ProperOccJ :=
      ⟨tJ q, by simpa [tJ, CubeScheme.boundaryOcc] using (t q).1.property⟩
    have hcommOcc : k.mapOcc (tD q) = hAction source := by
      dsimp [source, hAction, tD, CubeScheme.boundaryOcc, SystemArrow.mapOcc]
      apply Sigma.ext
      · rfl
      · exact eq_to_heq hface
    have hsourceTarget : source = target := Subtype.ext (htY q)
    have hact : hAction source = hAction target := congrArg hAction hsourceTarget
    simpa [target, hAction, tJ, CubeScheme.boundaryOcc] using hcommOcc.trans hact
  have hrightMap :
      (fun q => k.mapOcc (Sum.elim paramZ tD q)) =
        Sum.elim z (fun q => C.boundaryOcc J (t q).1.val
          (h.onFace (t q).1.property (t q).2)) := by
    funext q
    cases q with
    | inl a =>
      change k.mapOcc (g.mapOcc (zX a)) = z a
      calc
        k.mapOcc (g.mapOcc (zX a)) =
            (g.comp k).mapOcc (zX a) :=
          (SystemArrow.mapOcc_comp g k (zX a)).symm
        _ = i.mapOcc (zX a) := by rw [hgk]
        _ = z a := (hzX a).symm
    | inr q => exact htestMap q
  have hleftRaw := C.W.diagram_preserved Y J j hj (Sum.elim paramY tY)
    hsumParamν hsumParamμ
  have hleft : C.W.DiagramEq (X := Y) (Y := J)
      (Sum.elim paramY tY) (Sum.elim z tJ) := by
    change C.W.DiagramEq (X := Y) (Y := J)
      (Sum.elim paramY tY) (fun q => j.mapOcc (Sum.elim paramY tY q)) at hleftRaw
    rw [hleftMap] at hleftRaw
    exact hleftRaw
  have hrightRaw := C.W.diagram_preserved Z J k hk (Sum.elim paramZ tD)
    hsumParamν hsumParamμ
  have hright : C.W.DiagramEq (X := Z) (Y := J)
      (Sum.elim paramZ tD)
      (Sum.elim z (fun q => C.boundaryOcc J (t q).1.val
        (h.onFace (t q).1.property (t q).2))) := by
    change C.W.DiagramEq (X := Z) (Y := J)
      (Sum.elim paramZ tD) (fun q => k.mapOcc (Sum.elim paramZ tD q)) at hrightRaw
    rw [hrightMap] at hrightRaw
    exact hrightRaw
  have hleftBack := C.W.diagram_symm Y J (Sum.elim paramY tY) (Sum.elim z tJ) hleft
  have hthrough := C.W.diagram_trans J Y Z (Sum.elim z tJ)
    (Sum.elim paramY tY) (Sum.elim paramZ tD) hleftBack hsmallParam
  have hfinal := C.W.diagram_trans J Z J (Sum.elim z tJ) (Sum.elim paramZ tD)
    (Sum.elim z (fun q => C.boundaryOcc J (t q).1.val
      (h.onFace (t q).1.property (t q).2))) hthrough hright
  exact hfinal

end
end AEC
