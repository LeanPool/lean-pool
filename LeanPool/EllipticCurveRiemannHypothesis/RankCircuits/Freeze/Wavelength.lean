/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Badge
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Sensor
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Popcorn
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Fizz and singing losses of a cruise -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth St

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

namespace Cruise
variable (R : Cruise z)

/-- The lane of the cruise on the `false` side. -/
abbrev vt := R.lane false
/-- The torch of the cruise's course. -/
abbrev burner := R.C.torch

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem floor_rate : floorRate z.E R.vt = R.burner.baseHeat := by
  unfold floorRate
  rw [show rowLevel R.vt = _ from duetRow_level _ _,
    show rowBit R.vt = _ from duetRow_false _]
  rfl
omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem gilt : Gilt z.E R.vt R.burner.c R.burner.eta := by
  have e := Gilt.level (E:=z.E) (r:=duetRow R.C.duet 1)
  rw [duetRow_level,duetRow_false] at e; exact e

/-- The pickup of the pounded pole `v` for the pick `T` on the lane. -/
def tone (v : Pole) (T : Pick z.E) := pickup R.vt (pound R.burner.c v) T

/-- The loss `Loss.owe (z.poolAct s (pickup R.vt v T)) 0`. -/
def fizz (s) (v) (T) :=
  Loss.owe (z.poolAct s (pickup R.vt v T)) 0

/-- The fizz loss of the pounded pole, scaled by `(2 * R.burner.eta)⁻¹`. -/
def singing (s) (v) (T) :=
  gS.res ((2*R.burner.eta)⁻¹) • R.fizz s (pound R.burner.c v) T

variable (l : Low s) (v : Pole) {T : Pick z.E} (j : Blue T)
include l j

omit [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem sim :
    z.Simulcast l (rawLeak z R.vt v T) (R.fizz s v T) :=
  z.simulcast_actor l (pickup_varnish _ _ j) (by rtrop only)

omit [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem sim_singing :
    z.Simulcast l (z.rowQuery R.vt (pound R.burner.c v) T R.burner.eta)
      (R.singing s v T) := by
  rw [R.gilt.cost]
  exact (R.sim l _ j).smul (tracks_res (by trop) (by trop))

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem fizz_insert (F) :
    R.fizz s v T (R.C.insert s F) = R.fizz s v T F := by
  have k : Commute (R.C.insert s) (z.poolAct s (pickup R.vt v T)) :=
    R.C.commute_pluck l (Ne.symm (duet_ne _)) (pickup_varnish R.vt v j)
  rw [fizz,Loss.owe_apply,Loss.owe_apply,
    ← Arena.Obj.Iso.mul_apply,← k.eq,Arena.Obj.Iso.mul_apply,Arena.Obj.Iso.owe]

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem singing_insert (F) :
    R.singing s v T (R.C.insert s F) = R.singing s v T F := by
  rw [singing,Loss.smul_apply,Loss.smul_apply,R.fizz_insert l _ j]

namespace Presto
variable {R v} (h : R.Presto)
include h j

theorem sing {x} (tr : R.Rings v x) {p : Pano z} (b : NS p) :
    R.singing s v T (R.land l p) ≤ₐ[2] gS.res (p.price (std x)) := by
  have e := h.price tr R.gilt.toGlint j.priced b
  change z.rowQuery R.vt _ T R.burner.eta (R.bow p) =ₐ[2] _ at e
  rtrop only [e,h.land_passive (R.sim_singing l v j) (R.singing_insert l v j) b,
    (b.pan_price (ns_std x)).bounded]

theorem pulse {c} (t : R.Placid l c) {q : ℝ} (p : 0 < q)
    (tr : R.Rings v (Pi.single (stern z.E) q)) :
    Pop (gS.ofReal (Real.exp 3 / q^2) • R.singing s v T) (R.land l 0) := by
  refine h.pop ((R.sim_singing l v j).smul ?_) ?_ (h.snap p tr R.gilt j.priced) t
  · rtrop only
  · intro F; rw [Loss.smul_apply, Loss.smul_apply,R.singing_insert l v j]

theorem fizz_bound {x} (tr : R.Rings v x) (hx : x ≠ 0) {p : Pano z} (b : NS p)
    {d : ℕˢ} (m : R.burner.heat d ≼ 1) :
    (R.fizz s (pound d v) T (R.land l p)).val ≤ₐ[gS.v]
      10 * p.price (std x) * R.burner.heat d := by
  refine (h.land_passive (R.sim l _ j) (R.fizz_insert l _ j) b).trans ?_
  rw [Torch.heat,← R.floor_rate] at m ⊢
  exact h.cover false b tr hx j m

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
