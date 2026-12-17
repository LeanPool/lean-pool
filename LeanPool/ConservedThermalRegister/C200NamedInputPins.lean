/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NamedFrame

/-! # All ten numerical input pins of the C200 Gaussian circuit from original parameter tapes -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter.Dyadic
open C200.Coding.Resource
/-- Choose low or high physical temperature from the already-emitted pair; exactly one
of the two is attached to any individual addressed numerical exponent. -/
def pick {X : Type} (hot : Bool) (lo hi : X) : X :=
  if hot then hi else lo
/-- All ten numerical pins for *each* sign of the addressed Gaussian endpoint. The positive
temperature numerator has a zero negative arm; all other signed arms come from computed
bit tapes. Padded output is free logical routing, already charged in the tape compiler. -/
def pinWord (U Temp : Frame) (hot : Bool) (z : ℤ) (h : ℕ) : PKey → List Bool
  | .zp => word h z.toNat
  | .zn => word h (-z).toNat
  | .lp => pad h U.lo.pos.bits
  | .ln => pad h U.lo.neg.bits
  | .up => pad h U.hi.pos.bits
  | .un => pad h U.hi.neg.bits
  | .ld => pad h U.lo.den
  | .ud => pad h U.hi.den
  | .tn => pad h (pick hot Temp.lo Temp.hi).pos.bits
  | .td => pad h (pick hot Temp.lo Temp.hi).den
/-- No rational endpoint operation is needed between the tape programs and the cold numerical
circuit: every single input word is literally a selection and wiring of the emitted tapes. -/
theorem pins_eq {u T : ℝ} (U : PolyName u) (Temp : PolyName T) (p h : ℕ) (hot : Bool) (z : ℤ)
    (pos : 0 < pick hot (bound Temp.fn p false) (bound Temp.fn p true)) :
    let B := box U.fn Temp.fn p;
    let t := pick hot B.cold B.hot
    ∀ j, pinWord (frame U p) (frame Temp p) hot z h j = word h (inputs B z t j) :=
  by
  obtain ⟨ulo, uhi, _⟩ := frame_spec U p
  obtain ⟨tlo, thi, _⟩ := frame_spec Temp p
  dsimp only
  let t := pick hot (bound Temp.fn p false) (bound Temp.fn p true)
  have ht : (pick hot (frame Temp p).lo (frame Temp p).hi).matches t := by
    cases hot <;>
      first
      | exact tlo
      | exact thi
  have tn : t.num.toNat = t.num.natAbs := by
    have hnum : 0 < t.num := Rat.num_pos.mpr pos
    omega
  intro j; cases j
  all_goals try rfl
  all_goals unfold pinWord inputs; dsimp only [box]
  all_goals rw [← rewire_any]
  exacts [congrArg (word h) ulo.1, congrArg (word h) ulo.2.1, congrArg (word h) uhi.1,
    congrArg (word h) uhi.2.1, congrArg (word h) ulo.2.2, congrArg (word h) uhi.2.2,
    congrArg (word h) (ht.1.trans tn), congrArg (word h) ht.2.2]
end C200.Coding.InnerBits.Parameter.Dyadic
