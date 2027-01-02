/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Arrows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Cat

/-!
# Separation of plates and boards

Disjointness of anchors, plates, trays, panels and boards.
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet Sheet.Ob

/-- Close separation goals between the windows and boards of a kit. -/
macro (name := kitApart) "kit_apart" : tactic => `(tactic|
  focus
    try dsimp only [board, panel, boardRest, panelRest, restInd, restSpr,
      anc, plate, tray, trayWindows, pinWindows, ancOn, plateOn, trayOn, plateErase, trayErase,
      passiveWindow, window, full]
    with_reducible
      repeat'
        first
        | apply Apart.mul_left
        | apply Apart.mul_right
        | apply ten_apart; intro _ _
        | apply apart_ten; intro _ _
        | apply one_apart
        | apply apart_one
        | apply plug_apart
        | apply plug_apart_extra
        | apply Apart.symm; apply plug_apart_extra
    all_goals try simp only [ne_eq, Hue.anc.injEq, Hue.spr.injEq, Hue.ind.injEq,
      Hue.extra.injEq, reduceCtorEq, not_false_eq_true])

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
end

/-! ## Common lemmas -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit

variable (s : Kit) [s.PlugLaw] {I I' : Type} [Fintype I] [Fintype I']

lemma anc_apart_plate (t : I ↪ ℕ) (P : Pins I') (c) :
    (s.anc t).Apart (s.plate P c) := by kit_apart

lemma anc_apart_tray (t : I ↪ ℕ) (A : Atom I') :
    (s.anc t).Apart (s.tray A) := by kit_apart

lemma anc_apart_panel (t : I ↪ ℕ) (A : Atom I') :
    (s.anc t).Apart (s.panel A) :=
  (s.anc_apart_plate ..).mul_right (s.anc_apart_tray ..)

lemma plate_apart_tray (P : Pins I) (c) (A : Atom I') :
    (s.plate P c).Apart (s.tray A) := by kit_apart

lemma anc_apart {t : I ↪ ℕ} {t' : I' ↪ ℕ} (h : Sep t t') :
    (s.anc t).Apart (s.anc t') := by
  kit_apart
  exact h _ _

lemma plate_apart {P : Pins I} {Q : Pins I'} {c : P.J ↪ Shade} {c' : Q.J ↪ Shade}
    (h : Sep c c') :
    (s.plate P c).Apart (s.plate Q c') := by
  kit_apart
  exact h _ _

lemma tray_apart {A : Atom I} {B : Atom I'} (h : Sep A.ink B.ink) :
    (s.tray A).Apart (s.tray B) := by
  kit_apart
  exact h _ _

lemma panel_apart {A : Atom I} {B : Atom I'} (hp : Sep A.tint B.tint) (ht : Sep A.ink B.ink) :
    (s.panel A).Apart (s.panel B) :=
  ((s.plate_apart hp).mul_right (s.plate_apart_tray ..)).mul_left
    ((s.plate_apart_tray ..).symm.mul_right (s.tray_apart ht))

lemma board_apart {A : Atom I} {B : Atom I'} {t : I ↪ ℕ} {t' : I' ↪ ℕ}
    (ha : Sep t t') (hp : Sep A.tint B.tint) (ht : Sep A.ink B.ink) :
    (s.board t A).Apart (s.board t' B) :=
  ((s.anc_apart ha).mul_right (s.anc_apart_panel ..)).mul_left
    ((s.anc_apart_panel ..).symm.mul_right (s.panel_apart hp ht))

lemma board_apart_extra (t : I ↪ ℕ) (A : Atom I) (Y : s.N.Ob) (k) :
    (s.board t A).Apart (Y.tag (s.extra k)) := by kit_apart

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
