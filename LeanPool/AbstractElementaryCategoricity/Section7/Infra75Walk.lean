/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75BaseMatch

/-!
Images of a matched list under a finite chain of specified arrows stay matched. Each arrow of
the chain commutes with the amalgam, so the whole chain does.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

open Classical in
/-- A finite chain of specified arrows from `v` to `w`. -/
inductive ArrowWalk (S : SystemShape.{u}) : S.Vertex → S.Vertex → Type u where
  | nil {v : S.Vertex} : ArrowWalk S v v
  | cons {v w u : S.Vertex} (h : S.specified v w) (rest : ArrowWalk S w u) : ArrowWalk S v u

open Classical in
/-- The image of a row of occurrences after advancing through the prescribed chain of arrows. -/
def walkImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (Y : SystemObject K S) {v w : S.Vertex} :
    ArrowWalk S v w → (Y.obj v).carrier → (Y.obj w).carrier
  | .nil, x => x
  | .cons h rest, x => walkImage Y rest (Y.edge h x)

open Classical in
theorem walkImage_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {Y Z : SystemObject K S} (f : SystemArrow K S Y Z)
    {v w : S.Vertex} (p : ArrowWalk S v w) (x : (Y.obj v).carrier) :
    f.onVertex w (walkImage Y p x) = walkImage Z p (f.onVertex v x) := by
  induction p with
  | nil => rfl
  | cons h rest ih =>
    have hcomm := DFunLike.congr_fun (f.comm h) x
    simp only [Language.Embedding.comp_apply, walkImage] at hcomm ih ⊢
    rw [ih]
    exact congrArg (walkImage Z rest) hcomm

open Classical in
/-- `o` is the image of a current entry under a finite chain of specified arrows. -/
def IsWalkOfMatch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (Y : SystemObject K S) {idx : Type u}
    (full : idx → Occurrence K S Y) (o : Occurrence K S Y) : Prop :=
  ∃ k : idx, ∃ w : S.Vertex, ∃ p : ArrowWalk S (full k).1 w,
    o = ⟨w, walkImage Y p (full k).2⟩

open Classical in
theorem onVertex_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {Y Z : SystemObject K S} (f : SystemArrow K S Y Z)
    {v v₂ : S.Vertex} (hv : v = v₂) (z : (Y.obj v₂).carrier) :
    f.onVertex v (cast (congrArg (fun u => (Y.obj u).carrier) hv.symm) z) =
      cast (congrArg (fun u => (Z.obj u).carrier) hv.symm) (f.onVertex v₂ z) := by
  cases hv
  rfl

open Classical in
theorem infra_75_forth_walk {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
    (hwalk : ∀ i, IsWalkOfMatch (W.asSystem hμ Y) (seqJoint b c) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let pack := (⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ :
    SameGaloisType (asTuple incl hincl full) (asTuple incl₂ hincl₂ full₂)
      (Equiv.refl _) (Equiv.refl _))
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ pack
  let Ys := W.asSystem hμ Y
  let Y₂s := W.asSystem hμ Y₂
  let Tops := W.asSystem hρ top
  let kOf := fun i => Classical.choose (hwalk i)
  let wOf := fun i => Classical.choose (Classical.choose_spec (hwalk i))
  let pOf := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hwalk i)))
  let dR : κ → Occurrence K S Ys :=
    fun i => ⟨wOf i, walkImage Ys (pOf i) (full (kOf i)).2⟩
  let yOf : ∀ i, (Y₂s.obj (full (kOf i)).1).carrier :=
    fun i => cast (congrArg (fun u => (Y₂s.obj u).carrier) (hvtx (kOf i)).symm)
      (full₂ (kOf i)).2
  let e : κ → Occurrence K S Y₂s :=
    fun i => ⟨wOf i, walkImage Y₂s (pOf i) (yOf i)⟩
  have hd : d = dR := by
    funext i
    simpa [dR, kOf, wOf, pOf] using
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwalk i)))
  have hgoal :
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c dR)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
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
        simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply, dR, e]
        have hpt := hval (kOf i)
        dsimp [asTuple] at hpt
        have hv := hvtx (kOf i)
        have hcast : (Tops.obj (full₂ (kOf i)).1).carrier =
            (Tops.obj (full (kOf i)).1).carrier :=
          congrArg (fun u => (Tops.obj u).carrier) hv.symm
        have hstart :
            f1.onVertex (full (kOf i)).1 (full (kOf i)).2 =
              cast hcast (f2.onVertex (full₂ (kOf i)).1 (full₂ (kOf i)).2) := by
          apply eq_of_heq
          exact (Sigma.ext_iff.mp hpt).2.trans (cast_heq hcast _).symm
        have hY :=
          walkImage_arrow (Y := Ys) (Z := Tops) f1 (pOf i) (full (kOf i)).2
        have hY₂ :=
          walkImage_arrow (Y := Y₂s) (Z := Tops) f2 (pOf i) (yOf i)
        have hy :
            f2.onVertex (full (kOf i)).1 (yOf i) =
              cast hcast (f2.onVertex (full₂ (kOf i)).1 (full₂ (kOf i)).2) :=
          onVertex_cast f2 hv (full₂ (kOf i)).2
        have htop :
            walkImage Tops (pOf i) (f1.onVertex (full (kOf i)).1 (full (kOf i)).2) =
              walkImage Tops (pOf i) (f2.onVertex (full (kOf i)).1 (yOf i)) := by
          rw [hstart, hy]
        exact congrArg
          (fun z : (Tops.obj (wOf i)).carrier =>
            (⟨wOf i, z⟩ : Occurrence K S Tops))
          (hY.trans (htop.trans hY₂.symm))
  refine ⟨e, ?_⟩
  rw [hd]
  exact hgoal

open Classical in
theorem infra_75_back_walk {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
    (hwalk : ∀ i, IsWalkOfMatch (W.asSystem hμ Y₂) (seqJoint b₂ c₂) (d i))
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
    infra_75_forth_walk W incl₂ hincl₂ incl hincl b₂ b c₂ c d hwalk hsym
  rcases he with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨e, ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩

end
end AEC
