/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Reed.Seal
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Plate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Local

/-! # Coat, chip and ink films with their fields and cells -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

/-- The chip-valued pad given by the dot map `n.dot`. -/
def tips : Pad z (Chip z.E) := ⟨n.dot,by legal⟩

end Needle

namespace Needle.Cast

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {n : Needle z} (p : n.Cast)

/-- The ink-valued pad given by `p.fleck`. -/
def inkpad : Pad z (Ramp.Ink z.E) := ⟨p.fleck,by legal⟩

theorem inkpad_box (u) : (p.inkpad.dust u).Box (steps 999) :=
  (p.lump_band u).low

variable {E : EC.Env}

/-- Films over `E` with values in `Coat E`. -/
abbrev CoatFilm (E) := Film E (Coat E)
/-- Films over `E` with values in `Chip E`. -/
abbrev ChipFilm (E) := Film E (Chip E)
/-- Films over `E` with values in `Ramp.Ink E`. -/
abbrev InkFilm (E) := Film E (Ramp.Ink E)

/-- The chip film obtained by evaluating a coat film at beat `i` and pipe `j`. -/
@[internal] def noteFilm (x : CoatFilm E) (i : Beat) (j : Pipe) : ChipFilm E :=
  ★(fun a => x a i j)

/-- The coat film given by the first components of an ink film. -/
@[internal] def partOne (v : InkFilm E) : CoatFilm E :=
  opack fun a => ifst (v a)

/-- The chip film given by the second components of an ink film. -/
@[internal] def partTwo (v : InkFilm E) : ChipFilm E :=
  opack fun a => isnd (v a)

variable (x : CoatFilm z.E)

/-- The pile whose value at `a` is `p.bud (x a)` at row `r` and pipe `j`. -/
def field (r : StageRow) (j : Pipe) : Pile z :=
  ⟨fun a => p.bud (x a) r j, by legal⟩

@[legal] theorem legal_field : Legal p.field := by unfold field; legal

theorem grain (r j a) : ((p.field x r j).grain a).val = p.blob (x a) r j := rfl

/-- The `plant` of the field at row `r` and pipe `j`. -/
def cell (r j) := (p.field x r j).plant

@[legal] theorem legal_cell : Legal p.cell := by unfold cell; legal

theorem start (r j) (b : count r = 0) : p.cell x r j = 0 :=
  (p.field x r j).blank fun a => Subtype.ext ((p.band (x a) r j).blank b)

theorem box_cell (r j) : (p.cell x r j).box (topS.res (Q 999)) :=
  (p.field x r j).plant_box 999 (by decide) (fun a => (p.band (x a) r j).low)

theorem feed_cell (i j) :
    p.cell x (jobRow i full) j =
      p.cell x (row (hval i) 0) j + n.tips.showreel (noteFilm x i j) := by
  apply Pile.plus
  intro a
  apply Dust.of_add
  rw [grain,grain,Pad.grain,
    show noteFilm x i j a = x a i j by standardize; rfl]
  exact p.rise ..

theorem branch_cell (i k j) (l : k < full) :
    p.cell x (jobRow i k) j =
      (p.cell x (jobRow i (k+1)) (below j)).seg
        (p.cell x (jobRow i (k+1)) (above j)) (1/2) := by
  apply Pile.segment _ _ _ (by rtrop) (by rtrop)
  intro a
  apply Dust.of_halve (side j)
  rw [grain,grain,grain]
  exact p.step _ _ _ l _

theorem result (v : InkFilm z.E) :
    p.inkpad.showreel v = p.cell (partOne v) last lip + n.tips.showreel (partTwo v) := by
  apply Pile.plus
  intro a
  apply Dust.of_add
  rw [Pad.grain, grain, Pad.grain,
    show partOne v a = ifst (v a) by standardize; rfl,
    show partTwo v a = isnd (v a) by standardize; rfl]
  rfl

end Needle.Cast
end OAI.NumberTheory.RankCircuits.Bisque
