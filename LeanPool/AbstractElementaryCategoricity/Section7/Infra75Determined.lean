/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Walk

/-!
A forth or back step whose new points are each either on the base arrow or on a finite chain of
specified arrows from the current match is copied by the other side.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

open Classical in
theorem infra_75_forth_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
    (hdet : ∀ i, InBaseImage incl (d i) ∨
      IsWalkOfMatch (W.asSystem hμ Y) (seqJoint b c) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
  let Ys := W.asSystem hμ Y
  let Y₂s := W.asSystem hμ Y₂
  let dR : κ → Occurrence K S Ys := fun i =>
    if h : InBaseImage incl (d i) then
      ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩
    else
      let hw := Or.resolve_left (hdet i) h
      let k := Classical.choose hw
      let w := Classical.choose (Classical.choose_spec hw)
      let p := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
      ⟨w, walkImage Ys p (full k).2⟩
  let e : κ → Occurrence K S Y₂s := fun i =>
    if h : InBaseImage incl (d i) then
      ⟨(d i).1, incl₂.onVertex (d i).1 (Classical.choose h)⟩
    else
      let hw := Or.resolve_left (hdet i) h
      let k := Classical.choose hw
      let w := Classical.choose (Classical.choose_spec hw)
      let p := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
      let y := cast (congrArg (fun u => (Y₂s.obj u).carrier) (hvtx k).symm) (full₂ k).2
      ⟨w, walkImage Y₂s p y⟩
  have hd : d = dR := by
    funext i
    by_cases h : InBaseImage incl (d i)
    · have hdi : d i = ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩ := by
        apply Sigma.ext
        · rfl
        · simpa using (Classical.choose_spec h)
      have hdR : dR i = ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩ :=
        dite_eq_left h
      exact hdi.trans hdR.symm
    · let hw := Or.resolve_left (hdet i) h
      have hdi := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hw))
      have hdR : dR i =
          ⟨Classical.choose (Classical.choose_spec hw),
            walkImage Ys
              (Classical.choose (Classical.choose_spec (Classical.choose_spec hw)))
              (full (Classical.choose hw)).2⟩ :=
        dite_eq_right h
      exact hdi.trans hdR.symm
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  let Tops := W.asSystem hρ top
  refine ⟨e, ?_⟩
  rw [hd]
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro t
  cases t with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr s =>
    cases s with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      unfold asTuple
      simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      let push (o : Occurrence K S Ys) : Occurrence K S Tops :=
        ⟨o.1, f1.onVertex o.1 o.2⟩
      let push₂ (o : Occurrence K S Y₂s) : Occurrence K S Tops :=
        ⟨o.1, f2.onVertex o.1 o.2⟩
      by_cases h : InBaseImage incl (d i)
      · have hdR : dR i = ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩ :=
          dite_eq_left h
        have he : e i = ⟨(d i).1, incl₂.onVertex (d i).1 (Classical.choose h)⟩ :=
          dite_eq_left h
        have hface :=
          congrFun (congrArg DFunLike.coe (hcomm (d i).1)) (Classical.choose h)
        have hpush := congrArg
          (fun z : (Tops.obj (d i).1).carrier =>
            (⟨(d i).1, z⟩ : Occurrence K S Tops)) hface
        exact (congrArg push hdR).trans (hpush.trans (congrArg push₂ he).symm)
      · let hw := Or.resolve_left (hdet i) h
        let k := Classical.choose hw
        let w := Classical.choose (Classical.choose_spec hw)
        let p := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
        let y := cast (congrArg (fun u => (Y₂s.obj u).carrier) (hvtx k).symm) (full₂ k).2
        have hdR : dR i = ⟨w, walkImage Ys p (full k).2⟩ := dite_eq_right h
        have he : e i = ⟨w, walkImage Y₂s p y⟩ := dite_eq_right h
        have hpt := hval k
        dsimp [asTuple] at hpt
        have hv := hvtx k
        have hcast : (Tops.obj (full₂ k).1).carrier = (Tops.obj (full k).1).carrier :=
          congrArg (fun u => (Tops.obj u).carrier) hv.symm
        have hstart :
            f1.onVertex (full k).1 (full k).2 =
              cast hcast (f2.onVertex (full₂ k).1 (full₂ k).2) := by
          apply eq_of_heq
          exact (Sigma.ext_iff.mp hpt).2.trans (cast_heq hcast _).symm
        have hY := walkImage_arrow (Y := Ys) (Z := Tops) f1 p (full k).2
        have hY₂ := walkImage_arrow (Y := Y₂s) (Z := Tops) f2 p y
        have hy :
            f2.onVertex (full k).1 y =
              cast hcast (f2.onVertex (full₂ k).1 (full₂ k).2) :=
          onVertex_cast f2 hv (full₂ k).2
        have htop :
            walkImage Tops p (f1.onVertex (full k).1 (full k).2) =
              walkImage Tops p (f2.onVertex (full k).1 y) := by
          rw [hstart, hy]
        have hpush := congrArg
          (fun z : (Tops.obj w).carrier => (⟨w, z⟩ : Occurrence K S Tops))
          (hY.trans (htop.trans hY₂.symm))
        exact (congrArg push hdR).trans (hpush.trans (congrArg push₂ he).symm)

open Classical in
theorem infra_75_back_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
    (hdet : ∀ i, InBaseImage incl₂ (d i) ∨
      IsWalkOfMatch (W.asSystem hμ Y₂) (seqJoint b₂ c₂) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hsym : SameGaloisType (asTuple incl₂ hincl₂ (seqJoint b₂ c₂))
      (asTuple incl hincl (seqJoint b c)) (Equiv.refl _) (Equiv.refl _) := by
    rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩
  obtain ⟨e, he⟩ :=
    infra_75_forth_det W incl₂ hincl₂ incl hincl b₂ b c₂ c d hdet hsym
  rcases he with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨e, ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩

end
end AEC
