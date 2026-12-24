/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200ColdStraightLine
public import LeanPool.ConservedThermalRegister.C200DyadicNameWires
public import LeanPool.ConservedThermalRegister.C200TapeTransport
public import LeanPool.ConservedThermalRegister.C200P6CompactGaussianCoreReadback

/-! # storage and readout Name Guard Readback -/

@[expose] public section

namespace C200.P6.NameGuardReadback
open C200.Coding C200.Coding.InnerBits
open C200.P6.Public
open C200.Protected.Tape

/-- Record the guard expression's bits, charged work and output width. -/
def stamped {V : Type} (h : Nat) (f : V → Nat) (e : BExpr V) : NameGuard.GuardWord :=
  ((BExpr.tape h f e).bits, (BExpr.tape h f e).pay, BExpr.width h e)
theorem add_stamped {V : Type} (h : Nat) (f : V → Nat) (a b : BExpr V) :
    NameGuard.addWord (stamped h f a) (stamped h f b) = stamped h f (.bin .plus a b) :=
  by
  simp only [NameGuard.addWord, Gaussian.addAddress, Gaussian.combine, stamped, BExpr.tape,
    BExpr.width, C200.P6.GaussianReadback.add_eq]
  rfl
theorem sub_stamped {V : Type} (h : Nat) (f : V → Nat) (a b : BExpr V) :
    NameGuard.subWord (stamped h f a) (stamped h f b) = stamped h f (.bin .cut a b) :=
  by
  simp only [NameGuard.subWord, Gaussian.subAddress, Gaussian.combine, stamped, BExpr.tape,
    BExpr.width, C200.P6.GaussianReadback.clamp_eq]
  rfl
theorem arm_exact (z : Int) (h : Nat) (up pos : Bool) :
    NameGuard.arm z h up pos =
      stamped h (Parameter.Dyadic.magnitude z) (Parameter.Dyadic.armExpr up pos) :=
  by
  unfold NameGuard.arm
  change
    NameGuard.subWord _ _ =
      stamped h _
        (.bin .cut
          (.bin .plus (.bin .plus (.arg pos) (.arg pos))
            (if pos = up then .bin .plus (.bin .plus .one .one) .one else .zero))
          (.bin .plus (.bin .plus (.arg (!pos)) (.arg (!pos)))
            (if (!pos) = up then .bin .plus (.bin .plus .one .one) .one else .zero)))
  rw [← sub_stamped]
  cases up <;> cases pos <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false]
  all_goals simp only [← add_stamped]
  all_goals
    simp only [stamped, BExpr.tape, BExpr.width, Parameter.Dyadic.magnitude,
      C200.P6.GaussianReadback.bitsOf_eq]
  all_goals rfl

/-- Read back both signed endpoint arms and their denominator word. -/
def observedEnds (e : Parameter.Dyadic.EndWords) : NameGuard.Ends :=
  ⟨⟨e.pos.bits, e.pos.pay⟩, ⟨e.neg.bits, e.neg.pay⟩, e.den⟩
theorem guards_exact (z : Int) (h p : Nat) (up : Bool) :
    NameGuard.guards z h p up = observedEnds (Parameter.Dyadic.emitEnd z h p up) :=
  by
  simp only [NameGuard.guards, arm_exact, stamped, observedEnds, Parameter.Dyadic.emitEnd]
  rfl
theorem guardFee_exact (z : Int) (h p : Nat) (up : Bool) :
    NameGuard.guardFee (NameGuard.guards z h p up) =
      (Parameter.Dyadic.emitEnd z h p up).cost :=
  by
  rw [guards_exact]
  rfl
theorem frameFee_exact (P : Name x) (p : Nat) :
    NameGuard.frameFee P p = (Parameter.Dyadic.frame (nativeName P) p).fee :=
  by
  simp only [NameGuard.frameFee, guardFee_exact, Parameter.Dyadic.Frame.fee,
    Parameter.Dyadic.frame]
  obtain ⟨hf, hz, _⟩ := native_input_exact P p
  rw [hf, ← hz]
  rfl
end C200.P6.NameGuardReadback
