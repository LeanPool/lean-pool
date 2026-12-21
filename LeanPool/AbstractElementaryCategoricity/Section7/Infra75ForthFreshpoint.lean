/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Walk

/-!
Extend a matched list by a nonempty list containing a point that lies neither on the base arrow
nor on any finite chain of specified arrows from the current match.

`Y` is all-dominated over `X + b`, so the joint of `b` with the new points is isolated relative
to `b`. The current match gives the same diagram for the old points over the isolating
parameters. Saturation realizes that extended diagram inside `Y₂`, and isolation supplies the
Galois type.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- `SameGaloisType` gives equality of the aligned type-joints over any bounded parameter list.
A vertex supplies the comparison of host levels with the amalgam (`vertex_card`). -/
theorem diagramEq_typeJoint_of_sameGalois
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ base} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (v : S.Vertex) (h : SameGaloisType t1 t2 e1 e2)
    {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ base))
    (h1 : #(ι ⊕ β) < t1.ν) (h2 : #(ι ⊕ β) < t2.ν) :
    W.DiagramEq (X := t1.host) (Y := t2.host)
      (alignJoint e1 (typeJoint (p := t1) Z))
      (alignJoint e2 (typeJoint (p := t2) Z)) := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  have hρ1 : t1.ν ≤ ρ := by
    have a := W.vertex_card t1.hν t1.host v
    have b := W.vertex_card hρ top v
    rw [← a, ← b]
    exact Cardinal.mk_le_of_injective (f1.onVertex v).injective
  have hρ2 : t2.ν ≤ ρ := by
    have a := W.vertex_card t2.hν t2.host v
    have b := W.vertex_card hρ top v
    rw [← a, ← b]
    exact Cardinal.mk_le_of_injective (f2.onVertex v).injective
  let xs1 := alignJoint e1 (typeJoint (p := t1) Z)
  let xs2 := alignJoint e2 (typeJoint (p := t2) Z)
  have d1 := W.diagram_preserved t1.host top f1 hf1 xs1 h1 (h1.trans_le hρ1)
  have d2 := W.diagram_preserved t2.host top f2 hf2 xs2 h2 (h2.trans_le hρ2)
  have himg : ∀ s,
      (⟨(xs1 s).1, f1.onVertex (xs1 s).1 (xs1 s).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(xs2 s).1, f2.onVertex (xs2 s).1 (xs2 s).2⟩ := by
    intro s
    cases s with
    | inl i =>
      dsimp [xs1, xs2, alignJoint, typeJoint]
      exact hval i
    | inr b =>
      have hc := DFunLike.congr_fun (hcomm (Z b).1) (Z b).2
      simp only [Language.Embedding.comp_apply] at hc
      dsimp [xs1, xs2, alignJoint, typeJoint]
      apply Sigma.ext
      · rfl
      · exact heq_of_eq hc
  have d2' : W.DiagramEq (X := t2.host) (Y := top) xs2
      (fun s => ⟨(xs1 s).1, f1.onVertex (xs1 s).1 (xs1 s).2⟩) := by
    have hfun :
        (fun s => (⟨(xs2 s).1, f2.onVertex (xs2 s).1 (xs2 s).2⟩ :
          Occurrence K S (W.asSystem hρ top))) =
        fun s => (⟨(xs1 s).1, f1.onVertex (xs1 s).1 (xs1 s).2⟩ :
          Occurrence K S (W.asSystem hρ top)) :=
      funext fun s => (himg s).symm
    rw [hfun] at d2
    exact d2
  exact W.diagram_trans t1.host top t2.host xs1 _ xs2 d1 (W.diagram_symm t2.host top xs2 _ d2')

/-- A diagram realized in any object, extending a bounded list, is realized inside the object
that carries the list. Saturation produces an extension; homogeneity pulls the new points back. -/
theorem realize_extension_in_object
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {α β : Type u} (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X))
    (base : α → Occurrence K S (W.asSystem hν Y))
    (ext : α ⊕ β → Occurrence K S (W.asSystem hν Y))
    (hα : #α < μ) (hβ : #β < μ)
    (hext : ∀ i, ext (Sum.inl i) = base i)
    (hdiag : W.DiagramEq (X := X) (Y := Y) xs base) :
    ∃ zs : α ⊕ β → Occurrence K S (W.asSystem hμ X),
      (∀ i, zs (Sum.inl i) = xs i) ∧ W.DiagramEq (X := X) (Y := Y) zs ext := by
  classical
  have hsum : #(α ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hα hβ
  obtain ⟨Z, f, zs, hf, hzs1, hzs2⟩ :=
    hW.2.2.1.saturated X Y xs base ext hα hβ hext hdiag
  have hd1 := W.diagram_preserved X Z f hf xs hα hα
  obtain ⟨θ, hθ, hθx⟩ := (W.diagram_iso X Z xs _ hα).1 hd1
  have hbij := W.isStructIso_bijective X Z θ hθ
  choose x hx using fun j : α ⊕ β => (hbij (zs j).1).2 (zs j).2
  let zs' : α ⊕ β → Occurrence K S (W.asSystem hμ X) := fun j => ⟨(zs j).1, x j⟩
  refine ⟨zs', fun i => ?_, ?_⟩
  · have key : ∀ (a : Occurrence K S (W.asSystem hμ Z))
        (y : ((W.asSystem hμ X).obj a.1).carrier) (b : Occurrence K S (W.asSystem hμ X)),
        a = ⟨b.1, θ.onVertex b.1 b.2⟩ → θ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem hμ X)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ h hy
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      subst h'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    exact key (zs (Sum.inl i)) (x (Sum.inl i)) (xs i) ((hzs1 i).trans (hθx i)) (hx _)
  · have h6 : W.DiagramEq (X := X) (Y := Z) zs' zs :=
      (W.diagram_iso X Z zs' zs hsum).2
        ⟨θ, hθ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
    exact W.diagram_trans X Z Y zs' zs ext h6 hzs2

/-- Reassociate `(b ⊕ (ι ⊕ κ)) ⊕ ζ` as `((b ⊕ ι) ⊕ ζ) ⊕ κ`, so the new points are the last summand.
-/
def forthFreshAssoc {bIdx ι κ ζ : Type u} :
    (bIdx ⊕ (ι ⊕ κ)) ⊕ ζ ≃ ((bIdx ⊕ ι) ⊕ ζ) ⊕ κ where
  toFun
    | Sum.inl (Sum.inl b) => Sum.inl (Sum.inl (Sum.inl b))
    | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inr i))
    | Sum.inl (Sum.inr (Sum.inr k)) => Sum.inr k
    | Sum.inr z => Sum.inl (Sum.inr z)
  invFun
    | Sum.inl (Sum.inl (Sum.inl b)) => Sum.inl (Sum.inl b)
    | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inr (Sum.inl i))
    | Sum.inl (Sum.inr z) => Sum.inr z
    | Sum.inr k => Sum.inl (Sum.inr (Sum.inr k))
  left_inv := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr y =>
        cases y with
        | inl _ => rfl
        | inr _ => rfl
    | inr _ => rfl
  right_inv := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl y =>
        cases y with
        | inl _ => rfl
        | inr _ => rfl
      | inr _ => rfl
    | inr _ => rfl

theorem infra_75_forth_freshpoint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
        (_hb : #bIdx < μ)
        (_hAll : AllDominated incl hincl bIdx b)
        (_hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
        (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
        (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
        #ι < μ → #κ < μ → Nonempty κ →
        (¬ ∀ i, InBaseImage incl (d i) ∨
          IsWalkOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)) →
        SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
        ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
            (Equiv.refl _) (Equiv.refl _) := by
  classical
  let hE : EligibleSubclass R R := ⟨fun _ h => h, hR.2.1, hR.2.2⟩
  refine ⟨R, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll _hAll₂ hGal ι c c₂ κ d
    hι hκ hne _hfresh hmatch
  have hμW : μ ∈ W.eligible := (EligibleSubclass.trans hE hR).1 hμ
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμW
  have hικ : #(ι ⊕ κ) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hι hκ
  have hiso : IsRelativelyIsolated
      (asTuple incl hincl (seqJoint b (seqJoint c d))) (Equiv.refl (bIdx ⊕ (ι ⊕ κ))) :=
    hAll (ι ⊕ κ) (seqJoint c d) hικ
  obtain ⟨ζ, Z, hζ, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
  have hvtx : S.Vertex := (d (Classical.choice hne)).1
  have hold : #((bIdx ⊕ ι) ⊕ ζ) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have hbi : #(bIdx ⊕ ι) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hb hι
    exact Cardinal.add_lt_of_lt hinf hbi hζ
  let old := asTuple incl hincl (seqJoint b c)
  let old₂ := asTuple incl₂ hincl₂ (seqJoint b₂ c₂)
  have hDeq : W.DiagramEq (X := Y) (Y := Y₂)
      (alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old) Z))
      (alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old₂) Z)) :=
    diagramEq_typeJoint_of_sameGalois W hvtx hmatch Z
      (by
        change #((bIdx ⊕ ι) ⊕ ζ) < μ
        exact hold)
      (by
        change #((bIdx ⊕ ι) ⊕ ζ) < μ
        exact hold)
  let pushY : ζ → Occurrence K S (W.asSystem hμW Y) :=
    fun j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩
  let push₂ : ζ → Occurrence K S (W.asSystem hμW Y₂) :=
    fun j => ⟨(Z j).1, incl₂.onVertex (Z j).1 (Z j).2⟩
  let baseY : (bIdx ⊕ ι) ⊕ ζ → Occurrence K S (W.asSystem hμW Y) :=
    seqJoint (seqJoint b c) pushY
  let base₂ : (bIdx ⊕ ι) ⊕ ζ → Occurrence K S (W.asSystem hμW Y₂) :=
    seqJoint (seqJoint b₂ c₂) push₂
  have hBY : alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old) Z) = baseY := by
    funext t
    cases t with
    | inl i =>
      cases i with
      | inl _ => rfl
      | inr _ => rfl
    | inr _ => rfl
  have hB₂ : alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old₂) Z) = base₂ := by
    funext t
    cases t with
    | inl i =>
      cases i with
      | inl _ => rfl
      | inr _ => rfl
    | inr _ => rfl
  have hbaseEq : W.DiagramEq (X := Y₂) (Y := Y) base₂ baseY := by
    rw [← hBY, ← hB₂]
    exact W.diagram_symm Y Y₂ _ _ hDeq
  let ext : ((bIdx ⊕ ι) ⊕ ζ) ⊕ κ → Occurrence K S (W.asSystem hμW Y) :=
    seqJoint baseY d
  have hext : ∀ i, ext (Sum.inl i) = baseY i := fun _ => rfl
  obtain ⟨zs, hzs, hDz⟩ :=
    realize_extension_in_object W hW Y₂ Y base₂ baseY ext hold hκ hext hbaseEq
  let e : κ → Occurrence K S (W.asSystem hμW Y₂) := fun k => zs (Sum.inr k)
  let q := asTuple incl hincl (seqJoint b (seqJoint c d))
  let q₂ := asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e))
  let eA := forthFreshAssoc (bIdx := bIdx) (ι := ι) (κ := κ) (ζ := ζ)
  have hlistY : ∀ t, (typeJoint (p := q) Z) t = ext (eA t) := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr y =>
        cases y with
        | inl _ => rfl
        | inr _ => rfl
    | inr _ => rfl
  have hlist₂ : ∀ t, (typeJoint (p := q₂) Z) t = zs (eA t) := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl b0 =>
        dsimp [q₂, typeJoint, asTuple, seqJoint, eA, forthFreshAssoc]
        exact (hzs (Sum.inl (Sum.inl b0))).symm
      | inr y =>
        cases y with
        | inl i0 =>
          dsimp [q₂, typeJoint, asTuple, seqJoint, eA, forthFreshAssoc]
          exact (hzs (Sum.inl (Sum.inr i0))).symm
        | inr _ => rfl
    | inr j =>
      dsimp [q₂, typeJoint, asTuple, seqJoint, eA, forthFreshAssoc, base₂, push₂]
      exact (hzs (Sum.inr j)).symm
  have hDjoint : W.DiagramEq (X := Y) (Y := Y₂)
      (typeJoint (p := q) Z) (typeJoint (p := q₂) Z) := by
    have hre := (W.diagram_reindex Y Y₂ eA.symm ext zs).mp (W.diagram_symm Y₂ Y zs ext hDz)
    have hL : typeJoint (p := q) Z = fun t => ext (eA t) := funext hlistY
    have hR : typeJoint (p := q₂) Z = fun t => zs (eA t) := funext hlist₂
    exact hL.symm ▸ hR.symm ▸ hre
  have hmarg : SameGaloisType (q.marginal (Equiv.refl _)) (q₂.marginal (Equiv.refl _))
      (Equiv.refl bIdx) (Equiv.refl bIdx) := by
    rcases hGal with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    intro i
    have hv := hval i
    simp only [asTuple, seqJoint, TupleOver.marginal, q, q₂, Equiv.refl_symm,
      Equiv.refl_apply] at hv ⊢
    exact hv
  have hAQ : alignJoint (Equiv.refl q.idx) (typeJoint (p := q) Z) =
      typeJoint (p := q) Z := by
    funext t
    cases t <;> simp [alignJoint, Equiv.refl_symm]
  have hAQ₂ : alignJoint (Equiv.refl q₂.idx) (typeJoint (p := q₂) Z) =
      typeJoint (p := q₂) Z := by
    funext t
    cases t <;> simp [alignJoint, Equiv.refl_symm]
  have hDalg : W.DiagramEq (X := q.host) (Y := q₂.host)
      (alignJoint (Equiv.refl q.idx) (typeJoint (p := q) Z))
      (alignJoint (Equiv.refl q₂.idx) (typeJoint (p := q₂) Z)) :=
    hAQ.symm ▸ hAQ₂.symm ▸ hDjoint
  exact ⟨e, hfrag q₂ (Equiv.refl _) rfl hmarg hDalg⟩

end
end AEC
