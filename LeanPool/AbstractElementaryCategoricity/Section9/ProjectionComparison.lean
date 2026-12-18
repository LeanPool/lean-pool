/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Projection
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftBase

/-! # Projection comparison -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

private def carry {μ ν} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν}
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    {α : Type u} (xs : P.Retained X α) : P.Retained Y α :=
  fun i => ⟨(xs i).1, f.onVertex _ (xs i).2⟩

private theorem proj_carry {μ ν} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν}
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y)) (hf : C.permitted X Y f)
    {α : Type u} (xs : P.Retained X α) (i : α) :
    P.proj (P.carry f xs) i = (P.arr X Y f hf).mapOcc (P.proj xs i) :=
  congrArg (Sigma.mk (xs i).1) (P.arr_comm X Y f hf _ _).symm

private theorem full_injective (hinj : Function.Injective P.vmap)
    {μ} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ} {α : Type u} :
    Function.Injective (P.full (X := X) (α := α)) := by
  intro xs ys h
  funext i
  have he := congrFun h i
  rw [full, full] at he
  cases hx : xs i with
  | mk v x =>
    cases hy : ys i with
    | mk w y =>
      rw [hx, hy] at he
      obtain rfl := hinj (congrArg Sigma.fst he)
      exact congrArg (Sigma.mk v) (eq_of_heq (Sigma.mk.inj he).2)

/-- To compare bounded lists at different levels, send both whole objects to one larger
level. Only same-level reflection on the indicated tuple is needed there. -/
theorem comparison_of_sameLevel (hC : IsWorkingPackage C) (hinj : Function.Injective P.vmap)
    (reflects : ∀ {μ} {hμ : μ ∈ C.eligible} (X Y : C.Object μ hμ) {α : Type u}
      (xs : P.Retained X α) (ys : P.Retained Y α), #α < μ →
      D.DiagramEq (P.obj X) (P.obj Y) (P.proj xs) (P.proj ys) →
        C.DiagramEq X Y (P.full xs) (P.full ys)) :
    P.Comparison := by
  have same {μ} {hμ : μ ∈ C.eligible} (X Y : C.Object μ hμ) {α : Type u}
      (xs : P.Retained X α) (ys : P.Retained Y α) (hb : #α < μ) :
      C.DiagramEq X Y (P.full xs) (P.full ys) ↔
        D.DiagramEq (P.obj X) (P.obj Y) (P.proj xs) (P.proj ys) := by
    constructor
    · intro hd
      obtain ⟨f, hi, hm⟩ := (C.diagram_iso X Y _ _ hb).mp hd
      have hf := C.structural_iso X Y f hi
      have eq : ys = P.carry f xs := P.full_injective hinj (funext hm)
      subst ys
      have d := D.diagram_preserved (P.obj X) (P.obj Y) _ (P.arr_permitted X Y f hf)
        (P.proj xs) hb hb
      rw [show P.proj (P.carry f xs) = _ from funext (P.proj_carry f hf xs)]
      exact d
    · exact reflects X Y xs ys hb
  intro μ ν hμ hν X Y α xs ys hx hy
  obtain ⟨κ, hκ, hk⟩ := C.eligible_unbounded (Order.succ (max μ ν))
  have hlt := (Order.lt_succ (max μ ν)).trans_le hκ
  have hμκ := (le_max_left μ ν).trans_lt hlt
  have hνκ := (le_max_right μ ν).trans_lt hlt
  obtain ⟨X', f, hf⟩ := C.liftBase hC hμ hk hμκ X
  obtain ⟨Y', g, hg⟩ := C.liftBase hC hν hk hνκ Y
  have transfer {θ} {hθ : θ ∈ C.eligible} {A : C.Object θ hθ} {B : C.Object κ hk}
      (a : SystemArrow K S (C.asSystem hθ A) (C.asSystem hk B)) (ha : C.permitted A B a)
      (zs : P.Retained A α) (hb : #α < θ) (hk' : #α < κ) :
      C.DiagramEq A B (P.full zs) (P.full (P.carry a zs)) ∧
        D.DiagramEq (P.obj A) (P.obj B) (P.proj zs) (P.proj (P.carry a zs)) := by
    refine ⟨C.diagram_preserved A B a ha (P.full zs) hb hk', ?_⟩
    rw [show P.proj (P.carry a zs) = _ from funext (P.proj_carry a ha zs)]
    exact D.diagram_preserved _ _ _ (P.arr_permitted A B a ha) _ hb hk'
  obtain ⟨dx, px⟩ := transfer f hf xs hx (hx.trans hμκ)
  obtain ⟨dy, py⟩ := transfer g hg ys hy (hy.trans hνκ)
  have hs := same X' Y' (P.carry f xs) (P.carry g ys) (hx.trans hμκ)
  constructor
  · intro d
    have d' := C.diagram_trans _ _ _ _ _ _ (C.diagram_symm _ _ _ _ dx)
      (C.diagram_trans _ _ _ _ _ _ d dy)
    exact D.diagram_trans _ _ _ _ _ _ px
      (D.diagram_trans _ _ _ _ _ _ (hs.mp d') (D.diagram_symm _ _ _ _ py))
  · intro d
    have d' := D.diagram_trans _ _ _ _ _ _ (D.diagram_symm _ _ _ _ px)
      (D.diagram_trans _ _ _ _ _ _ d py)
    exact C.diagram_trans _ _ _ _ _ _ dx
      (C.diagram_trans _ _ _ _ _ _ (hs.mpr d') (C.diagram_symm _ _ _ _ dy))

/-- In particular, lifting whole same-level projected isomorphisms suffices. -/
theorem comparison_of_iso_lifting (hC : IsWorkingPackage C) (hinj : Function.Injective P.vmap)
    (lift : ∀ {μ} {hμ : μ ∈ C.eligible} (X Y : C.Object μ hμ)
      (e : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ (P.obj Y))),
      D.IsStructIso (P.obj X) (P.obj Y) e →
      ∃ (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ Y))
        (hi : C.IsStructIso X Y f), P.arr X Y f (C.structural_iso X Y f hi) = e) :
    P.Comparison := by
  apply P.comparison_of_sameLevel hC hinj
  intro μ hμ X Y α xs ys hb hd
  obtain ⟨e, he, hm⟩ := (D.diagram_iso (P.obj X) (P.obj Y) _ _ hb).mp hd
  obtain ⟨f, hi, rfl⟩ := lift X Y e he
  have hf := C.structural_iso X Y f hi
  have eq : ys = P.carry f xs := by
    have h := funext (fun i => (hm i).trans (P.proj_carry f hf xs i).symm)
    have back (zs : P.Retained Y α) : P.unproj (P.proj zs) = zs := by
      funext i
      exact congrArg (Sigma.mk (zs i).1) ((P.iso Y _).symm_apply_apply _)
    exact (back ys).symm.trans ((congrArg (P.unproj (X := Y)) h).trans (back _))
  subst ys
  exact (C.diagram_iso X Y _ _ hb).mpr ⟨f, hi, fun _ => rfl⟩

end AEC.SchemeProjection
