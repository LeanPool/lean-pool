/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Tour
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Test
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Solar

/-!
# Busemann readings

Analytic criterion for reading comparison right payoffs. Goal `Readout`.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR
open Filter MeasureTheory

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open Print Layout C02

variable [Nonempty I]

/-- At parameter t: left deck vs target point z, exact calibration. -/
structure Spike (F : Printer S D) {A : Rows I} {L : Layout τ}
    (x : F.X A) (z : F.W (shelf A L)) : Prop where
  align : ∃ y, (F.desk A L).Align x y ∧ F.pt A L y = z
  mgf (H : ℝ) (hH : 0 < H) :
    (∫ t, Real.exp (t / H) ∂displ z 0) =
      (F.desk A L).R x (F.Y A L).o H

namespace Ride

/-- The web space of the ride's shelf in the printer. -/
abbrev Space (r : Ride D K I) (F : Printer S D) :=
  F.W (shelf r.R r.L)

/-- The point of the deck determined by `r.y`. -/
def target (r : Ride D K I) (F : Printer S D) : r.Space F :=
  F.pt r.R r.L (F.deck _ r.y)

/-- The path `z` is a ray from `0` spiking at the near decks `r.x t`. -/
structure Along (r : Ride D K I) (F : Printer S D) (z : ℝ → r.Space F) : Prop where
  near (t) : 0 < t → Near S.u (r.x t)
  zero : z 0 = 0
  ray : IsRay z
  spike (t) : 0 < t → Spike F (F.deck r.R (r.x t)) (z t)

end Ride

/-- Given a query with common alignment/calibration data across all beats,
the transfer reads out a Busemann pairing. -/
def Readout : Prop :=
  ∀ {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {R : Rhythm ν}
    {I : Type 1} [Nonempty I] {τ : Type} {D : Decor τ}
    {V : Venue R I D} {tower : V.Towers}
    (F : ∀ p : R.outer.Beat, Printer (V.w p.i p.v).setup D)
    [∀ p, (F p).Core] [∀ p, (F p).Ink] [∀ p, (F p).Warm],
    (∀ p, (F p).Tested (tower p.i p.v p.j)) →
    ∀ {A E : Type 1} {T : Tour V A E}, T.Ready →
      ∀ (e : E) (z : ∀ p : R.outer.Beat, ℝ → (T.ride p.i p.v e).Space (F p)),
      (∀ p : R.outer.Beat, (T.ride p.i p.v e).Along (F p) (z p)) →
      (∀ p q, displ (z p 1) 0 = displ (z q 1) 0) →
      (∀ p q : R.outer.Beat,
        len ((T.ride p.i p.v e).target (F p)) = len ((T.ride q.i q.v e).target (F q))) →
      T.Reads tower e (fun p => rayPair (z p) ((T.ride p.i p.v e).target (F p)))

end OAI.NumberTheory.BSD.RADCOM.Stamp
