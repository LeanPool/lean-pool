/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Connection
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Dress
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Pool

/-! # Velvet dresses for the marquee operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger
open Flux

open Pool

open scoped Classical in
/-- Dresses of homomorphisms between objects of `z.H.C`, over the high-fuel mill and the pool
`z.pool`. -/
abbrev DressH {X Y : z.H.C.Obj} := @Dress _ (z.fuel .high).toMill X Y z.pool

open scoped Classical in
/-- Canvas for a section. -/
def velvet {x} (w : z.H.Width x) :
    Canvas (m := (z.fuel .high).toMill) z.pool (z.H.V x) :=
  ⟨⟨(z.paint (z.t.cube x)).map (Knobs.fst ..), by
      rw [Paint.read_map,z.toPlayhouse.read_paint]; exact (z.signed.solo .high w).symm⟩,
    ⟨Paint.blank _ _, Paint.read_blank ..⟩⟩

open scoped Classical in
@[legal] theorem legal_velvet : Legal (@velvet z) := by unfold velvet; legal

open scoped Classical in
/-- Paint the evaluation diagram from `Signed`. -/
def velvetEv (hs : z.H.Extra s) (w : z.H.Width x) : z.DressH (z.H.ev s x) :=
  ⟨z.velvet w,z.velvet (z.upper.matinee hs),
    ⟨z.paint (z.t.card s x 1),
      (z.toPlayhouse.read_paint _).trans (z.signed.ev .high (Or.inr hs) w).solo.symm⟩⟩

open scoped Classical in
/-- The dress of `z.H.br s A` built from a velvet canvas and a paint of the card of `A`. -/
def velvetBr {A} (hs : z.H.Live s) (ha : z.H.CheapB A) : z.DressH (z.H.br s A) :=
  ⟨z.velvet hs.mu,z.velvet hs.mu,
    ⟨z.paint (z.t.card s s.mu A),
      (z.toPlayhouse.read_paint _).trans (z.signed.br .high hs ha).solo.symm⟩⟩

open scoped Classical in
/-- The dress of the vertex map `z.H.vx x y A` given by the spell of `z.H.track A` between velvet
canvases. -/
def velvetVx {A} (p : z.H.Pass x y A) : z.DressH (z.H.vx x y A) :=
  Dress.spell (z.velvet p.left) (z.velvet p.right) ⟨z.H.track A, by
    obtain ⟨h,e⟩ := z.H.vx_desc p
    exact ⟨h,e.symm⟩⟩

open scoped Classical in
/-- The dress of `z.upper.ad i` given by the spell of `z.upper.paddle_desc i`. -/
def velvetAd (i) : z.DressH (z.upper.ad i) :=
  Dress.spell (z.velvet z.one) (z.velvet z.upper.stage) (Spell.ofDesc (z.upper.paddle_desc i))

open scoped Classical in
@[legal] theorem legal_velvetEv : Legal (@velvetEv z) := by unfold velvetEv; legal

open scoped Classical in
@[legal] theorem legal_velvetBr : Legal (@velvetBr z) := by unfold velvetBr; legal

open scoped Classical in
@[legal] theorem legal_velvetVx : Legal (@velvetVx z) := by unfold velvetVx; legal

open scoped Classical in
@[legal] theorem legal_velvetAd : Legal (@velvetAd z) := by unfold velvetAd; legal

open scoped Classical in
/-- The dress of `Marquee.branchChoice` at slot `s`, tag `tag` and index `j`. -/
def velvetChoice (hs : z.H.Extra s) (tag : Hy (Fin 4)) (j : ℕˢ) :
    z.DressH (Marquee.branchChoice (z := z.H) z.ribbon s tag j) :=
  let a := z.velvetEv hs z.upper.stage
  if p : tag = std 3 ∧ z.H.Live s then
    ((z.velvetBr p.2 ((show z.H.Ribbon from z.ribbon).gate_cheap j)).comp a).move
      (by rw [Marquee.branchChoice, ite_eq_left p])
  else a.move (by rw [Marquee.branchChoice, ite_eq_right p])

open scoped Classical in
/-- The dress of `z.H.jingle i`, from `velvetVx` of the parcel pass. -/
def velvetJingle (i : z.H.Ports) : z.DressH (z.H.jingle i) :=
  z.velvetVx (z.H.parcel_pass z.upper.stage i)

open scoped Classical in
@[legal] theorem legal_velvetChoice : Legal (@velvetChoice z) := by unfold velvetChoice; legal

open scoped Classical in
@[legal] theorem legal_velvetJingle : Legal (@velvetJingle z) := by unfold velvetJingle; legal

open scoped Classical in
/-- The dress of the pick of `z.upper` at tag, paddle, index, slot and port. -/
def velvetPick (tag : Hy (Fin 4)) (pad : z.H.paddles) (j : ℕˢ) (s : Slot) (i : z.H.Ports) :
    z.DressH (z.upper.pick z.ribbon tag pad j s i) :=
  if h : tag = std 0 then (z.velvetAd pad).move (by rw [Marquee.pick, ite_eq_left h])
  else if p : tag ≠ std 1 ∧ z.H.Extra s then
    ((z.velvetVx (z.upper.session p.2)).comp
      ((z.velvetChoice p.2 tag j).comp (z.velvetJingle i))).move
      (by rw [Marquee.pick, ite_eq_right h, ite_eq_left p]; rfl)
  else (z.velvetVx (z.H.notch_pass z.upper.stage (by trop [z.H.toParams.ports_bounds]) j)).move
    (by rw [Marquee.pick, ite_eq_right h, ite_eq_right p])

open scoped Classical in
/-- The dress of `z.upper.select` at the selector `a`, from `velvetPick` on its components. -/
def velvetSelect (a : z.H.Selector notches rowCount) :
    z.DressH (z.upper.select z.ribbon notches rowCount a) :=
  z.velvetPick (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
    (Bench.chair (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))

open scoped Classical in
@[legal] theorem legal_velvetPick : Legal (@velvetPick z) := by unfold velvetPick; legal

open scoped Classical in
@[legal] theorem legal_velvetSelect : Legal (@velvetSelect z) := by unfold velvetSelect; legal

open scoped Classical in
attribute [local implicit_reducible] Plates.jingle

open scoped Classical in
/-- The dress of `z.H.parcel z.H.ports`, the copairing of the `velvetJingle` dresses. -/
def velvetParcel : z.DressH (z.H.parcel z.H.ports) := by
  unfold Plates.parcel
  haveI : (z.input .high).G.Small z.H.Ports := inferInstanceAs (z.H.G.Small z.H.Ports)
  exact Dress.copi (g := fun i => z.H.jingle i) (z.velvet z.upper.stage) z.velvetJingle

open scoped Classical in
/-- The dress of `z.upper.unsay`, the inverse of `velvetParcel`. -/
def velvetUnsay : z.DressH z.upper.unsay :=
  z.velvetParcel.inverse (z.upper.parcel_fill z.upper.stage)

open scoped Classical in
/-- Composed paint evidence for the guards. -/
def velvetAlarm (a : z.Guards) : z.DressH (z.guard a) :=
  Dress.move ((Dress.spell z.velvetUnsay.dst (z.velvet z.one)
    (Spell.eval (fun _ => z.H.V 1) (isnd a))).comp (z.velvetUnsay.comp (z.velvetSelect (ifst a))))
        rfl

open scoped Classical in
@[legal] theorem legal_velvetAlarm : Legal z.velvetAlarm := by unfold velvetAlarm; legal

end Roost
end OAI.NumberTheory.EllipticRank.Desk
