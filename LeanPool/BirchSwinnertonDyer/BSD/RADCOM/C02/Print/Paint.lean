/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Printer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.QRC

/-!
# Interpretation of rational boxes

The web points for rational comparison boxes are called paint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print.Printer
open OAI.NumberTheory.HeckeWeil G
open Stamp

variable {I : Type 1} {τ K : Type} [Field K] [CharZero K] [Nonempty I]
variable {S : Setup K I} {D : Decor τ} (F : Printer S D)

/-- The deck over the copy rows built from the generator of the rational box `x`. -/
def tint (L : Layout τ) (i : Slots) (x : QBox i (D.Let L)) : F.Y (Rows.copy I i) L :=
  F.deck _ (fun _ => x.toGen K)

theorem tint_hot [F.Warm] (L : Layout τ) (i : Slots) (x : QBox i (D.Let L))
    (hx : x.Good) : F.Hot (F.tint L i x) :=
  Warm.hot (QBox.seqClose_origin S hx)

/-- Points for rational comparison boxes. -/
def paint : Enlarge.Paint F.W D.alpha :=
  fun L i x => F.pt _ _ (F.tint L i x)

/-- The distance between the web points of two rational boxes. -/
def paintDist (L : Layout τ) (i : Slots) (x y : QBox i (D.Let L)) : ℝ :=
  dist (F.paint L i x) (F.paint L i y)

end OAI.NumberTheory.BSD.RADCOM.Print.Printer
