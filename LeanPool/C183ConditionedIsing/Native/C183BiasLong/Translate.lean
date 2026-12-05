/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Growth
import Mathlib.Tactic.Abel

/-! Exact covariance of the literal selected short partition under simultaneous
translations of marks and spins. The chosen anchor need not be covariant. -/

@[expose] public section

noncomputable section
open Finset C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color

namespace C183BiasLong
variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- Translate a curried mark configuration by `g` on the torus. -/
def tmark (g : Point L) (a : Mark L) : Mark L := fun x y => a (x-g.1) (y-g.2)

open scoped Classical in
/-- Translate a spin grid by `g` on the torus. -/
def tgrid (g : Point L) (a : Grid L) : Grid L := fun x y => a (x-g.1) (y-g.2)

open scoped Classical in
/-- Translate each bond's base point by `g` while retaining its direction. -/
def tbond (g : Point L) : Bond L ≃ Bond L where
  toFun e := (e.1,e.2+g)
  invFun e := (e.1,e.2-g)
  left_inv e := by simp
  right_inv e := by simp

open scoped Classical in
omit [NeZero L] in
theorem tmark_inv (g : Point L) (a : Mark L) : tmark (-g) (tmark g a)=a := by
  funext x y
  simp [tmark]

open scoped Classical in
/-- The permutation of mark configurations given by translation by `g`. -/
def tmarkEquiv (g : Point L) : Mark L ≃ Mark L where
  toFun := tmark g
  invFun := tmark (-g)
  left_inv := tmark_inv g
  right_inv a := by simpa only [neg_neg] using tmark_inv (-g) a

open scoped Classical in
omit [NeZero L] in
private theorem tgradient (g : Point L) (u : Grid L) (e : Bond L) :
    gradient (tgrid g u) (tbond g e)=gradient u e := by
  obtain ⟨d,x,y⟩ := e
  have hx : x+g.1+1-g.1=x+1 := by abel
  have hy : y+g.2+1-g.2=y+1 := by abel
  cases d <;> simp [gradient,tbond,tgrid,horizontal,vertical,hx,hy]

open scoped Classical in
omit [NeZero L] in
private theorem tflux (g : Point L) (s : Mark L) (e : Bond L) :
    flux (tmark g s) (tbond g e)=flux s e := tgradient g (bits s) e

open scoped Classical in
omit [NeZero L] in
private theorem tincident (g : Point L) (e : Bond L) (p : Point L) :
    incident (tbond g e) (p+g) ↔ incident e p := by
  obtain ⟨d,x,y⟩ := e
  obtain ⟨u,v⟩ := p
  have hx : x+g.1-1=(x-1)+g.1 := by abel
  have hy : y+g.2-1=(y-1)+g.2 := by abel
  cases d
  · change ((u,v)+g=(x,y)+g ∨ (u,v)+g=(x+g.1,y+g.2-1)) ↔ _
    rw [hy]
    change ((u,v)+g=(x,y)+g ∨ (u,v)+g=(x,y-1)+g) ↔ _
    simp [incident]
  · change ((u,v)+g=(x,y)+g ∨ (u,v)+g=(x+g.1-1,y+g.2)) ↔ _
    rw [hx]
    change ((u,v)+g=(x,y)+g ∨ (u,v)+g=(x-1,y)+g) ↔ _
    simp [incident]

open scoped Classical in
omit [NeZero L] in
private theorem tmeet (g : Point L) (e f : Bond L) :
    meet (tbond g e) (tbond g f) ↔ meet e f := by
  constructor
  · rintro ⟨p,he,hf⟩
    exact ⟨p-g,(tincident g e (p-g)).1 (by simpa using he),
      (tincident g f (p-g)).1 (by simpa using hf)⟩
  · rintro ⟨p,he,hf⟩
    exact ⟨p+g,(tincident g e p).2 he,(tincident g f p).2 hf⟩

open scoped Classical in
private def tactive (g : Point L) (s : Mark L) : Active s ≃ Active (tmark g s) where
  toFun e := ⟨tbond g e.val, by rw [tflux]; exact e.property⟩
  invFun e := ⟨(tbond g).symm e.val, by
    rw [←tflux g s,Equiv.apply_symm_apply]
    exact e.property⟩
  left_inv e := Subtype.ext ((tbond g).symm_apply_apply e.val)
  right_inv e := Subtype.ext ((tbond g).apply_symm_apply e.val)

open scoped Classical in
omit [NeZero L] in
private theorem act_meet (g : Point L) (s : Mark L) (e f : Active s) :
    meet (tactive g s e).val (tactive g s f).val ↔ meet e.val f.val := tmeet g e.val f.val

open scoped Classical in
private theorem eqvgen_image {A B : Type*} {P : A → A → Prop} {Q : B → B → Prop}
    (f : A → B) (h : ∀ a b, P a b → Q (f a) (f b)) {a b : A}
    (p : Relation.EqvGen P a b) : Relation.EqvGen Q (f a) (f b) := by
  induction p with
  | rel a b h' => exact .rel _ _ (h a b h')
  | refl _ => exact .refl _
  | symm a b _ hh => exact .symm _ _ hh
  | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

open scoped Classical in
private def twall (g : Point L) (s : Mark L) : Wall s ≃ Wall (tmark g s) :=
  Quotient.congr (tactive g s) (fun a b=>by
    constructor
    · exact eqvgen_image (tactive g s) (fun a b q=>(act_meet g s a b).2 q)
    · intro q
      have h (u v : Active (tmark g s)) (p : meet u.val v.val) :
          meet ((tactive g s).symm u).val ((tactive g s).symm v).val := by
        apply (act_meet g s _ _).1
        simpa only [Equiv.apply_symm_apply] using p
      change Relation.EqvGen (fun a b : Active s=>meet a.val b.val) a b
      simpa only [Equiv.symm_apply_apply] using eqvgen_image (tactive g s).symm h q)

open scoped Classical in
omit [NeZero L] in
private theorem twall_of (g : Point L) (s : Mark L) (e : Active s) :
    twall g s (wallOf s e)=wallOf (tmark g s) (tactive g s e) := rfl

open scoped Classical in
private theorem twall_mem (g : Point L) (s : Mark L) (w : Wall s) (e : Bond L) :
    tbond g e ∈ wallBonds (tmark g s) (twall g s w) ↔ e ∈ wallBonds s w := by
  rw [mem_wall,mem_wall]
  constructor
  · rintro ⟨he,h⟩
    have f : flux s e≠0 := by rwa [tflux] at he
    refine ⟨f,(twall g s).injective ?_⟩
    rw [twall_of]
    exact h
  · rintro ⟨he,rfl⟩
    exact ⟨(tactive g s ⟨e,he⟩).property,(twall_of g s ⟨e,he⟩).symm⟩

open scoped Classical in
private theorem twall_map (g : Point L) (s : Mark L) (w : Wall s) :
    wallBonds (tmark g s) (twall g s w)=(wallBonds s w).map (tbond g).toEmbedding := by
  ext e
  obtain ⟨u,rfl⟩ := (tbond g).surjective e
  simp only [twall_mem,mem_map,Equiv.toEmbedding_apply,(tbond g).injective.eq_iff,
    exists_eq_right]

open scoped Classical in
private theorem twall_card (g : Point L) (s : Mark L) (w : Wall s) :
    (wallBonds (tmark g s) (twall g s w)).card=(wallBonds s w).card := by
  rw [twall_map,card_map]

open scoped Classical in
private theorem trestrict (g : Point L) (s : Mark L) (w : Wall s) (e : Bond L) :
    C183Walls.restrict (tmark g s) (twall g s w) (tbond g e)=C183Walls.restrict s w e := by
  unfold C183Walls.restrict
  rw [tflux]
  exact if_congr (twall_mem g s w e) rfl rfl

open scoped Classical in
private theorem tpocket (g : Point L) (s : Mark L) (w : Wall s)
    (h : (wallBonds s w).card < L) (h' : (wallBonds (tmark g s) (twall g s w)).card < L) :
    pocket (tmark g s) (twall g s w) h'=tgrid g (pocket s w h) := by
  let S := tmark g s
  let W := twall g s w
  let u := pocket s w h
  have ug (e : Bond L) : gradient u e=C183Walls.restrict s w e := by
    obtain ⟨d,x,y⟩ := e
    cases d
    · exact congrFun (congrFun (pocket_spec s w h).1 x) y
    · exact congrFun (congrFun (pocket_spec s w h).2.1 x) y
  have gg (e : Bond L) : gradient (tgrid g u) e=C183Walls.restrict S W e := by
    obtain ⟨q,rfl⟩ := (tbond g).surjective e
    rw [tgradient,ug,trestrict]
  have p := pocket_spec S W h'
  apply pocket_unique S W h' _ _ p
  refine ⟨?_,?_,?_⟩
  · funext x y
    exact gg (false,(x,y))
  · funext x y
    exact gg (true,(x,y))
  · intro x y hx
    apply (pocket_spec s w h).2.2
    rcases hx with hx | hy
    · left
      intro old
      obtain ⟨e,he,ee⟩ := mem_image.mp old
      apply hx
      exact mem_image.mpr ⟨tbond g e,(twall_mem g s w e).2 he,by
        change e.2.1+g.1=x
        rw [ee,sub_add_cancel]⟩
    · right
      intro old
      obtain ⟨e,he,ee⟩ := mem_image.mp old
      apply hy
      exact mem_image.mpr ⟨tbond g e,(twall_mem g s w e).2 he,by
        change e.2.2+g.2=y
        rw [ee,sub_add_cancel]⟩

open scoped Classical in
private theorem tfilling (g : Point L) (s : Mark L) {R : ℕ} (r : R ≤ L) :
    shortFilling (tmark g s) r=tgrid g (shortFilling s r) := by
  funext x y
  unfold shortFilling tgrid
  simp only [Finset.sum_apply]
  apply Fintype.sum_equiv (twall g s).symm
  intro w
  obtain ⟨v,rfl⟩ := (twall g s).surjective w
  rw [Equiv.symm_apply_apply]
  by_cases h : (wallBonds s v).card<R
  · have h' : (wallBonds (tmark g s) (twall g s v)).card<R := by rwa [twall_card]
    rw [dite_eq_left h,dite_eq_left h']
    exact congrFun (congrFun (tpocket g s v _ _) x) y
  · have h' : ¬(wallBonds (tmark g s) (twall g s v)).card<R := by rwa [twall_card]
    rw [dite_eq_right h,dite_eq_right h']
    rfl

open scoped Classical in
private theorem tbackground (g : Point L) (s : Mark L) {R : ℕ} (r : R ≤ L) :
    longBackground (tmark g s) r=tmark g (longBackground s r) := by
  funext x y
  unfold longBackground
  rw [tfilling]
  rfl

open scoped Classical in
private theorem tcut_mem (g : Point L) (s : Mark L) (e : Bond L) :
    tbond g e ∈ cutBonds (tmark g s) ↔ e ∈ cutBonds s := by
  rw [mem_cut,mem_cut,tflux]

open scoped Classical in
theorem actual_cut_card_translate (g : Point L) (s : Mark L) :
    (cutBonds (tmark g s)).card=(cutBonds s).card := by
  have eq : cutBonds (tmark g s)=(cutBonds s).map (tbond g).toEmbedding := by
    ext e
    obtain ⟨u,rfl⟩ := (tbond g).surjective e
    simp only [tcut_mem,mem_map,Equiv.toEmbedding_apply,(tbond g).injective.eq_iff,
      exists_eq_right]
  rw [eq,card_map]

open scoped Classical in
theorem actual_long_only_translate (g : Point L) (s : Mark L) {R : ℕ}
    (h : longOnly R s) : longOnly R (tmark g s) := by
  intro w
  obtain ⟨u,rfl⟩ := (twall g s).surjective w
  rw [twall_card]
  exact h u

open scoped Classical in
private theorem tshortcuts (g : Point L) (s : Mark L) {R : ℕ} (r : R ≤ L) :
    shortCuts (tmark g s) R=(shortCuts s R).map (tbond g).toEmbedding := by
  ext e
  obtain ⟨u,rfl⟩ := (tbond g).surjective e
  simp only [mem_map,Equiv.toEmbedding_apply,(tbond g).injective.eq_iff,exists_eq_right]
  simp only [shortCuts,←long_background_cuts _ r,tbackground,mem_sdiff,tcut_mem]

open scoped Classical in
omit [NeZero L] in
private theorem tbond_read (g : Point L) (a s : Mark L) (e : Bond L) :
    bondRead (tmark g a) (tmark g s) (tbond g e)=bondRead a s e := by
  obtain ⟨d,x,y⟩ := e
  have hx : x+g.1+1-g.1=x+1 := by abel
  cases d <;> simp [bondRead,tbond,tmark,hx]

open scoped Classical in
omit [NeZero L] in
private theorem tpiece (g : Point L) (β J t : ℝ) (a s : Mark L) (E : Finset (Bond L)) :
    pieceEnergy β J t (tmark g a) (tmark g s) (E.map (tbond g).toEmbedding)=
      pieceEnergy β J t a s E := by
  unfold pieceEnergy
  simp_rw [card_map,sum_map,Equiv.toEmbedding_apply,tbond_read]

open scoped Classical in
/-- Translation acts on the actual short partition through the literal
spin sum; this does not assert covariance of a chosen anchor. -/
theorem actual_short_pressure_translate (g : Point L) (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) : shortPressure β J t (tmark g a) (tmark g B) r=
      shortPressure β J t a B r := by
  unfold shortPressure
  congr 1
  rw [positive_unsplit_mixed_partition,positive_unsplit_mixed_partition]
  apply Fintype.sum_equiv (tmarkEquiv g).symm
  intro s
  obtain ⟨u,rfl⟩ := (tmarkEquiv g).surjective s
  rw [Equiv.symm_apply_apply]
  change (if longBackground (tmark g u) r=tmark g B then
    Real.exp (pieceEnergy β J t (tmark g a) (tmark g u) (shortCuts (tmark g u) R)) else 0) = _
  rw [tbackground,tshortcuts g u r,tpiece]
  have he : tmark g (longBackground u r)=tmark g B ↔ longBackground u r=B :=
    (tmarkEquiv g).injective.eq_iff (a := longBackground u r) (b := B)
  exact if_congr he rfl rfl

end C183BiasLong
