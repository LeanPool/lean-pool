/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Unit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Turntable
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Notice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # The high slot seat -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

open Assembly VF
open scoped Square.CastFees
namespace Hi
variable {z : Archive} (C : Course z)

/-- The stage on `z.main` with level `z.vf`, slot `hiSlot`, unit `hiSlot.nu / hiSlot.mu` and rate
`QS 5000`. -/
abbrev seat (z : Archive) : Stage z.main where
  k := z.vf
  s := hiSlot
  u := hiSlot.nu / hiSlot.mu
  r := QS 5000
  gaps := by trop
  good := by trop
  unit := by trop
  thin := by trop

theorem fee (z : Archive) (F : (z.main.X hiSlot).Flag) :
    (seat z).invoice F = highCost z F := invoice_mu (S:=seat z) rfl F

/-- The rotor on the booth of the radio over `seat z`, with bound `QS 2200` and `η := C.eta`. -/
abbrev rod : Rotor (booth C.radio) (seat z) where
  b := QS 2200
  η := C.eta
  below := by trop
  price := by trop
  grid := by trop

theorem cap : (rod C).Cap amplitude := by unfold Rotor.Cap; trop

/-- The kiwi on `rod C` with `c := C.base`, `j := 1` and `ρ := 1`. -/
abbrev album : Kiwi (rod C) where
  c := C.base
  j := 1
  ρ := 1
  dvd := C.admits_base.1
  nn := zero_le_one
  peg := by
    have e : C.eta * labelCost z.E C.level C.base = hiSlot.a := by
      rw [Course.eta,Course.base,labelCost_hor, Slot.a, hiSlot_eq.1]
      field_simp [(levelPrice_pos z.E C.level hor).ne']
    change HasSt (C.eta * labelCost z.E C.level C.base * _ * _) _
    rw [e,show ((1 : ℤˢ) : ℝˢ) = 1 by standardize; norm_cast,one_pow,mul_one]
    exact slot_ratio (seat z)

/-- The palette (fruit) of the album of `C`. -/
abbrev chart := (album C).fruit

theorem mark_play :
    (booth C.radio).play hiSlot (chart C).mark =
      z.main.pilot hiSlot (z.main.vert (C.beltMat C.base)) := by
  have e : (album C).j • C.radio.y = C.y := by
    change (1 : ℤˢ) • C.y = C.y
    standardize; exact one_smul ..
  refine (album C).mark_play.trans ?_
  rw [e,Torch.cold,plain,C.radio.branch_uniform,C.belt_radio]
  rfl

theorem project_mark {F x} (p : z.High.Projects F x) :
    z.High.Projects (((booth C.radio).play hiSlot (chart C).mark).move F) (C.brand x) := by
  rw [mark_play]
  exact p.act _

end Hi
end OAI.NumberTheory.RankCircuits.MW.Breeze
