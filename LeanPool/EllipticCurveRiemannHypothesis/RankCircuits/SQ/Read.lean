/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Act

/-! # Screens, spins and eyes of a port -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- The total object of the port of the slot `s`. -/
abbrev screen (s) := (k.port s).total

open scoped Classical in
/-- Readout on a single node. Includes the tuning. -/
def pixel (s) (U : (z.X s).Sub) (i : k.Rix) : (k.node s i).Sub :=
  (k.tuned s i .canon).image (z.paint s (k.prime i) .canon U)

open scoped Classical in
/-- Reading a cut on the full screen. -/
def read (s) (U : (z.X s).Sub) : (k.screen s).Sub :=
  Sub.pi (k.pixel s U)

open scoped Classical in
/-- The block morphism of the turns of the sample `d` at the slot `s`. -/
def spin (s : Slot) (d : k.corr.samples) : k.screen s ⟶ₕ k.screen s :=
  Hom.block (k.turn s d)

open scoped Classical in
/-- Price of a cut for the correction. -/
def cost (s) (U : (z.X s).Sub) : z.G.R :=
  penalty k.corr.c (fun d => (k.spin s d).image (k.read s U))

open scoped Classical in
@[legal] theorem legal_screen : Legal k.screen := by unfold screen; legal
open scoped Classical in
@[legal] theorem legal_pixel : Legal k.pixel := by unfold pixel; legal
open scoped Classical in
@[legal] theorem legal_read : Legal k.read := by unfold read; legal
open scoped Classical in
@[legal] theorem legal_spin : Legal k.spin := by unfold spin; legal
open scoped Classical in
@[legal] theorem legal_cost : Legal k.cost := by unfold cost; legal

open scoped Classical in
/-- The sensor of the port of `s` whose `i`-th component is the tuned map at the mode `M` of the
prime. -/
def eye (s : Slot) (M : Swatch) :
    (k.port s).Sensor (fun p => z.Y s p (M p)) :=
  fun i => k.tuned s i (M (k.prime i))

open scoped Classical in
@[legal] theorem legal_eye : Legal k.eye := by unfold eye; legal

variable {s : Slot} {M : Swatch}

open scoped Classical in
theorem peek_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.port s).peek (z.slot s x M) (k.eye s M) U = k.pixel s U := by
  funext i
  change (k.tuned s i (M (k.prime i))).image
    ((z.slot s x M).red (k.prime i) U) = _
  rw [z.slot_red hs (k.has i) x (hm.worn _ (k.has i)),hm.canon (k.distant i)]
  rfl

open scoped Classical in
theorem read_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.port s).read (z.slot s x M) (k.eye s M) U = k.read s U :=
  congrArg Sub.pi (k.peek_slot hs x hm U)

open scoped Classical in
theorem reading_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.label s x M).reading U = fun d => (k.spin s d).image (k.read s U) := by
  funext d
  rw [← k.read_slot hs x hm U]
  unfold spin Correction.Label.reading Correction.Port.read
  refine Eq.trans ?_ (Hom.image_block_pi).symm
  apply congrArg Sub.pi
  funext i
  exact Hom.image_comp ..

open scoped Classical in
theorem cost_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.label s x M).cost U = k.cost s U :=
  congrArg (penalty k.corr.c) (k.reading_slot hs x hm U)

open scoped Classical in
/-- Affordability at the roof. -/
theorem slot_mod_iff (s x M U) :
    z.r.Mod ((k.slot s x M).d U) ↔ z.r.Mod ((z.slot s x M).d U) :=
  (k.label s x M).affordable U

open scoped Classical in
/-- Correction formula at roof affordability. -/
theorem slot_degree (hs : z.Live s) {x} (hm : k.Ready M) {U}
    (h : z.r.Mod ((z.slot s x M).d U)) :
    (k.slot s x M).d U =ₐ[z.r.v] (z.slot s x M).d U - k.cost s U := by
  rw [← k.cost_slot hs x hm]
  exact (k.label s x M).degree h

open scoped Classical in
theorem slot_volume (hs : z.Live s) (x) (hm : k.Ready M) :
    (k.slot s x M).vol =ₐ[z.r.v] (z.slot s x M).vol - k.cost s ⊤ := by
  rw [← k.cost_slot hs x hm]
  exact (k.label s x M).volume

end OAI.NumberTheory.RankCircuits.SQ.Setup
