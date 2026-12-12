/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Eval

/-!
# `YuHalf.Cert.Check4Fast`: Lambda-Free Strict & Tree-Hoisted Check 4 Evaluator (Pure `Init`)

Pure Lean 4 core (`YuHalf.Cert.Check4Eval` only — zero Mathlib imports, zero lambdas in any
runtime definition, strict `Ball96` / `YCell` / `Nat` / `Bool` combinators, non-exponential
2-Newton `sqrtS`, and `YTable` degree-3 ODE lookup so every intermediate value reduces immediately
to an atomic GMP literal).
-/

@[expose] public section

namespace YuHalf.Cert.Check4Fast

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable
open YuHalf.Cert.Check4Eval

/-! ## 0. Polymorphic Zero-Lambda Strict Combinators & Strict `Ball96` Operations -/

/-- Force a Boolean value by case analysis before applying the continuation. -/
def stepBool {α : Type} (f : Bool → α) : Bool → α
  | true => f true
  | false => f false

theorem stepBool_eq {α : Type} (f : Bool → α) : ∀ b : Bool, stepBool f b = f b
  | true => rfl
  | false => rfl

/-- Force a natural number by exposing its zero or successor constructor. -/
def stepNat {α : Type} (f : Nat → α) : Nat → α
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

theorem stepNat_eq {α : Type} (f : Nat → α) : ∀ n : Nat, stepNat f n = f n
  | 0 => rfl
  | _ + 1 => rfl

/-- Force the midpoint, radius, and validity flag of a ball before calling the continuation. -/
def stepB {α : Type} (f : B → α) : B → α
  | ⟨0, 0, true⟩ => f ⟨0, 0, true⟩
  | ⟨0, r + 1, true⟩ => f ⟨0, Nat.succ r, true⟩
  | ⟨m + 1, 0, true⟩ => f ⟨Nat.succ m, 0, true⟩
  | ⟨m + 1, r + 1, true⟩ => f ⟨Nat.succ m, Nat.succ r, true⟩
  | ⟨0, 0, false⟩ => f ⟨0, 0, false⟩
  | ⟨0, r + 1, false⟩ => f ⟨0, Nat.succ r, false⟩
  | ⟨m + 1, 0, false⟩ => f ⟨Nat.succ m, 0, false⟩
  | ⟨m + 1, r + 1, false⟩ => f ⟨Nat.succ m, Nat.succ r, false⟩

theorem stepB_eq {α : Type} (f : B → α) : ∀ a : B, stepB f a = f a
  | ⟨0, 0, true⟩ => rfl
  | ⟨0, _ + 1, true⟩ => rfl
  | ⟨_ + 1, 0, true⟩ => rfl
  | ⟨_ + 1, _ + 1, true⟩ => rfl
  | ⟨0, 0, false⟩ => rfl
  | ⟨0, _ + 1, false⟩ => rfl
  | ⟨_ + 1, 0, false⟩ => rfl
  | ⟨_ + 1, _ + 1, false⟩ => rfl

/-- Unpack the fields of a profile table cell before calling the continuation. -/
def stepYCell {α : Type} (f : YCell → α) : YCell → α
  | ⟨pLo, pHi, pM, ym, dm, c2, c3Iv, d2Iv⟩ =>
    f ⟨pLo, pHi, pM, ym, dm, c2, c3Iv, d2Iv⟩

theorem stepYCell_eq {α : Type} (f : YCell → α) : ∀ c : YCell, stepYCell f c = f c
  | ⟨_, _, _, _, _, _, _, _⟩ => rfl

/-- Pass the forced natural number and Boolean to a continuation expecting a pair. -/
def stepNatBool2 {α : Type} (f : Nat × Bool → α) (n : Nat) (b : Bool) : α :=
  f (n, b)

/-- Force the Boolean component after the natural component has been evaluated. -/
def stepNatBool1 {α : Type} (f : Nat × Bool → α) (b : Bool) (n : Nat) : α :=
  stepBool (stepNatBool2 f n) b

/-- Force both components of a natural-number and Boolean pair. -/
def stepNatBool {α : Type} (f : Nat × Bool → α) : Nat × Bool → α
  | (n, b) => stepNat (stepNatBool1 f b) n

theorem stepNatBool_eq {α : Type} (f : Nat × Bool → α) : ∀ p : Nat × Bool, stepNatBool f p = f p
  | (n, b) => (stepNat_eq (stepNatBool1 f b) n).trans (stepBool_eq (stepNatBool2 f n) b)

/-- Pass the evaluated Boolean and ball to their continuation as a pair. -/
def stepBoolB2 {α : Type} (f : Bool × B → α) (k : Bool) (b : B) : α :=
  f (k, b)

/-- Force the ball component after evaluating the Boolean component. -/
def stepBoolB1 {α : Type} (f : Bool × B → α) (b : B) (k : Bool) : α :=
  stepB (stepBoolB2 f k) b

/-- Force both components of a Boolean and ball pair. -/
def stepBoolB {α : Type} (f : Bool × B → α) : Bool × B → α
  | (k, b) => stepBool (stepBoolB1 f b) k

theorem stepBoolB_eq {α : Type} (f : Bool × B → α) : ∀ p : Bool × B, stepBoolB f p = f p
  | (k, b) => (stepBool_eq (stepBoolB1 f b) k).trans (stepB_eq (stepBoolB2 f k) b)

/-- Reconstruct a ball after forcing its fields by case analysis. -/
def normB (a : B) : B :=
  stepB id a

theorem normB_eq (a : B) : normB a = a :=
  stepB_eq id a

/-- Reconstruct the natural number after forcing its outer constructor. -/
def normNat (n : Nat) : Nat :=
  stepNat id n

theorem normNat_eq (n : Nat) : normNat n = n :=
  stepNat_eq id n

/-- Pass two evaluated balls to a continuation expecting a pair. -/
def stepPairB2 {α : Type} (f : B × B → α) (a b : B) : α :=
  f (a, b)

/-- Force the second ball once the first ball has been evaluated. -/
def stepPairB1 {α : Type} (f : B × B → α) (b a : B) : α :=
  stepB (stepPairB2 f a) b

/-- Force the two balls of a pair before applying its continuation. -/
def stepPairB {α : Type} (f : B × B → α) : B × B → α
  | (a, b) => stepB (stepPairB1 f b) a

theorem stepPairB_eq {α : Type} (f : B × B → α) : ∀ p : B × B, stepPairB f p = f p
  | (a, b) => (stepB_eq (stepPairB1 f b) a).trans (stepB_eq (stepPairB2 f a) b)

/-- Reconstruct a pair after forcing both balls. -/
def normPairB (p : B × B) : B × B :=
  stepPairB id p

theorem normPairB_eq (p : B × B) : normPairB p = p :=
  stepPairB_eq id p

/-- Force the remaining argument of an already partially applied binary ball operation. -/
def bind2BAux {α : Type} (f : B → B → α) (b a : B) : α :=
  stepB (f a) b

/-- Force both arguments before applying a binary ball operation. -/
def bind2B {α : Type} (f : B → B → α) (a b : B) : α :=
  stepB (bind2BAux f b) a

theorem bind2B_eq {α : Type} (f : B → B → α) (a b : B) : bind2B f a b = f a b :=
  (stepB_eq (bind2BAux f b) a).trans (stepB_eq (f a) b)

/-- Force the final two arguments after evaluating the first pair. -/
def bind4BAux {α : Type} (f : B → B → B → B → α) (c d a b : B) : α :=
  bind2B (f a b) c d

/-- Force four ball arguments, in two successive pairs, before applying the continuation. -/
def bind4B {α : Type} (f : B → B → B → B → α) (a b c d : B) : α :=
  bind2B (bind4BAux f c d) a b

theorem bind4B_eq {α : Type} (f : B → B → B → B → α) (a b c d : B) :
    bind4B f a b c d = f a b c d :=
  (bind2B_eq (bind4BAux f c d) a b).trans (bind2B_eq (f a b) c d)

/-- Force the fifth ball argument once the first four arguments are available. -/
def bind5BAux {α : Type} (f : B → B → B → B → B → α) (e a b c d : B) : α :=
  stepB (f a b c d) e

/-- Force five ball arguments before applying the continuation. -/
def bind5B {α : Type} (f : B → B → B → B → B → α) (a b c d e : B) : α :=
  bind4B (bind5BAux f e) a b c d

theorem bind5B_eq {α : Type} (f : B → B → B → B → B → α) (a b c d e : B) :
    bind5B f a b c d e = f a b c d e :=
  (bind4B_eq (bind5BAux f e) a b c d).trans (stepB_eq (f a b c d) e)

/-- Strict unary ball operation, forcing the input and output balls. -/
def unopS (op : B → B) (a : B) : B :=
  normB (stepB op a)

theorem unopS_eq (op : B → B) (a : B) : unopS op a = op a :=
  (normB_eq _).trans (stepB_eq op a)

/-- Force the second input and the result of a partially applied ball operation. -/
def binopSAux (op : B → B → B) (b a : B) : B :=
  normB (stepB (op a) b)

/-- Strict binary ball operation, forcing both inputs and the output. -/
def binopS (op : B → B → B) (a b : B) : B :=
  stepB (binopSAux op b) a

theorem binopS_eq (op : B → B → B) (a b : B) : binopS op a b = op a b :=
  (stepB_eq (binopSAux op b) a).trans ((normB_eq _).trans (stepB_eq (op a) b))

/-- Force the second input of a binary ball predicate. -/
def pred2SAux (p : B → B → Bool) (b a : B) : Bool :=
  stepB (p a) b

/-- Strict binary ball predicate, forcing both interval arguments. -/
def pred2S (p : B → B → Bool) (a b : B) : Bool :=
  stepB (pred2SAux p b) a

theorem pred2S_eq (p : B → B → Bool) (a b : B) : pred2S p a b = p a b :=
  (stepB_eq (pred2SAux p b) a).trans (stepB_eq (p a) b)

/-- Strict outward-rounded ball sum. -/
def addS (a b : B) : B := binopS B.add a b
/-- Strict outward-rounded ball subtraction. -/
def subS (a b : B) : B := binopS B.sub a b
/-- Strict outward-rounded ball product. -/
def mulS (a b : B) : B := binopS B.mul a b
/-- Strict guarded ball inverse. -/
def invS (a : B) : B := unopS B.inv a
/-- Strict quotient obtained by multiplying by the guarded inverse. -/
def divS (a b : B) : B := mulS a (invS b)
/-- Strict outward-rounded ball square. -/
def sqS (a : B) : B := unopS B.sq a
/-- Strict ball negation. -/
def negS (a : B) : B := unopS B.neg a
/-- Strict hull of two balls. -/
def hullS (a b : B) : B := binopS B.hull a b
/-- Strict enclosure of the pointwise minimum of two balls. -/
def minS (a b : B) : B := binopS B.min a b
/-- Strict enclosure of the pointwise maximum of two balls. -/
def maxS (a b : B) : B := binopS B.max a b
/-- Strict midpoint operation for two balls. -/
def midPtS (a b : B) : B := binopS B.midPt a b
/-- Strict extraction of a ball’s lower endpoint. -/
def lowerBallS (a : B) : B := unopS B.lowerBall a
/-- Strict extraction of a ball’s upper endpoint. -/
def upperBallS (a : B) : B := unopS B.upperBall a
/-- Strict lower endpoint clipped to the unit interval. -/
def lower01S (a : B) : B := unopS B.lower01 a
/-- Strict upper endpoint clipped to the unit interval. -/
def upper01S (a : B) : B := unopS B.upper01 a

/-- Strict test that a ball lies in the positive half-line. -/
def posS (a : B) : Bool := stepB B.pos a
/-- Strict test that a ball lies in the closed nonnegative half-line. -/
def nonnegS (a : B) : Bool := stepB B.nonneg a
/-- Strict test that a ball lies in the closed nonpositive half-line. -/
def nonposS (a : B) : Bool := stepB B.nonpos a
/-- Strict test for certified weak order of two balls. -/
def leS (a b : B) : Bool := pred2S B.le a b
/-- Strict test for certified strict order of two balls. -/
def ltS (a b : B) : Bool := pred2S B.lt a b
/-- Strict test for equal exact dyadic balls. -/
def exactEqS (a b : B) : Bool := pred2S B.exactEq a b

theorem addS_eq (a b : B) : addS a b = B.add a b := binopS_eq B.add a b
theorem subS_eq (a b : B) : subS a b = B.sub a b := binopS_eq B.sub a b
theorem mulS_eq (a b : B) : mulS a b = B.mul a b := binopS_eq B.mul a b
theorem invS_eq (a : B) : invS a = B.inv a := unopS_eq B.inv a
theorem divS_eq (a b : B) : divS a b = B.div a b :=
  (mulS_eq a (invS b)).trans (congrArg (B.mul a) (invS_eq b))
theorem sqS_eq (a : B) : sqS a = B.sq a := unopS_eq B.sq a
theorem negS_eq (a : B) : negS a = B.neg a := unopS_eq B.neg a
theorem hullS_eq (a b : B) : hullS a b = B.hull a b := binopS_eq B.hull a b
theorem minS_eq (a b : B) : minS a b = B.min a b := binopS_eq B.min a b
theorem maxS_eq (a b : B) : maxS a b = B.max a b := binopS_eq B.max a b
theorem midPtS_eq (a b : B) : midPtS a b = B.midPt a b := binopS_eq B.midPt a b
theorem lowerBallS_eq (a : B) : lowerBallS a = a.lowerBall := unopS_eq B.lowerBall a
theorem upperBallS_eq (a : B) : upperBallS a = a.upperBall := unopS_eq B.upperBall a
theorem lower01S_eq (a : B) : lower01S a = a.lower01 := unopS_eq B.lower01 a
theorem upper01S_eq (a : B) : upper01S a = a.upper01 := unopS_eq B.upper01 a

theorem posS_eq (a : B) : posS a = B.pos a := stepB_eq B.pos a
theorem nonnegS_eq (a : B) : nonnegS a = B.nonneg a := stepB_eq B.nonneg a
theorem nonposS_eq (a : B) : nonposS a = B.nonpos a := stepB_eq B.nonpos a
theorem leS_eq (a b : B) : leS a b = B.le a b := pred2S_eq B.le a b
theorem ltS_eq (a b : B) : ltS a b = B.lt a b := pred2S_eq B.lt a b
theorem exactEqS_eq (a b : B) : exactEqS a b = B.exactEq a b := pred2S_eq B.exactEq a b

/-- The normalized dyadic ball for zero. -/
def zeroS : B := normB B.zero
/-- The normalized dyadic ball for one. -/
def oneS : B := normB B.one
/-- The normalized dyadic ball for two. -/
def twoS : B := normB B.two
/-- The normalized dyadic ball for four. -/
def fourS : B := normB B.four
/-- The normalized dyadic ball for one half. -/
def halfS : B := normB B.half
/-- Normalized ball for the kernel’s coefficient `fourL`. -/
def fourLS : B := normB fourL
/-- Normalized value of the first collared-profile join. -/
def cA1S : B := normB cA1
/-- Normalized value of the second collared-profile join. -/
def cA2S : B := normB cA2
/-- Normalized dyadic enclosure of the second table breakpoint. -/
def c9256S : B := normB c9At256
/-- Normalized dyadic enclosure of the upper table endpoint. -/
def c41256S : B := normB c41At256
/-- Normalized precomputed ball for the central profile parameter. -/
def fastKap0IsoS : B := normB fastKap0Iso
/-- Normalized precomputed ball for the profile scale. -/
def fastRhoIsoS : B := normB fastRhoIso
/-- Normalized precomputed ball for the profile at the first join. -/
def fastCY1S : B := normB fastCY1
/-- Normalized precomputed ball for the profile derivative at the first join. -/
def fastCY1pS : B := normB fastCY1p

theorem zeroS_eq : zeroS = B.zero := normB_eq _
theorem oneS_eq : oneS = B.one := normB_eq _
theorem twoS_eq : twoS = B.two := normB_eq _
theorem fourS_eq : fourS = B.four := normB_eq _
theorem halfS_eq : halfS = B.half := normB_eq _
theorem fourLS_eq : fourLS = fourL := normB_eq _
theorem cA1S_eq : cA1S = cA1 := normB_eq _
theorem cA2S_eq : cA2S = cA2 := normB_eq _
theorem c9_256S_eq : c9256S = c9At256 := normB_eq _
theorem c41_256S_eq : c41256S = c41At256 := normB_eq _
theorem fastKap0IsoS_eq : fastKap0IsoS = fastKap0Iso := normB_eq _
theorem fastRhoIsoS_eq : fastRhoIsoS = fastRhoIso := normB_eq _
theorem fastCY1S_eq : fastCY1S = fastCY1 := normB_eq _
theorem fastCY1pS_eq : fastCY1pS = fastCY1p := normB_eq _

/-- Force the second input of the partially applied natural-number minimum. -/
def natMinSAux (b a : Nat) : Nat := stepNat (B.natMin a) b
/-- Minimum of two natural numbers with both arguments forced. -/
def natMinS (a b : Nat) : Nat := stepNat (natMinSAux b) a
theorem natMinS_eq (a b : Nat) : natMinS a b = B.natMin a b :=
  (stepNat_eq (natMinSAux b) a).trans (stepNat_eq (B.natMin a) b)

/-- Force the second input of the partially applied natural-number maximum. -/
def natMaxSAux (b a : Nat) : Nat := stepNat (B.natMax a) b
/-- Maximum of two natural numbers with both arguments forced. -/
def natMaxS (a b : Nat) : Nat := stepNat (natMaxSAux b) a
theorem natMaxS_eq (a b : Nat) : natMaxS a b = B.natMax a b :=
  (stepNat_eq (natMaxSAux b) a).trans (stepNat_eq (B.natMax a) b)

/-! ## 1. Non-Exponential Strict 2-Newton `sqrtS` & `fastSArb` -/

/-- Shift-accumulation stage 0 in the integer square-root initialization. -/
def isq0 (acc n : Nat) : Nat :=
  Nat.shiftLeft 1 (Nat.add acc (bsel (Nat.blt (Nat.shiftRight n 2) 1) 0 1))
/-- Shift-accumulation stage 1 in the integer square-root initialization. -/
def isq1 (acc n : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight n 4) 1) (isq0 acc n) (stepNat (isq0 (Nat.add acc 2)) (Nat.shiftRight n 4))
/-- Shift-accumulation stage 2 in the integer square-root initialization. -/
def isq2 (acc n : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight n 8) 1) (isq1 acc n) (stepNat (isq1 (Nat.add acc 4)) (Nat.shiftRight n 8))
/-- Shift-accumulation stage 3 in the integer square-root initialization. -/
def isq3 (acc n : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight n 16) 1) (isq2 acc n) (stepNat (isq2 (Nat.add acc 8)) (Nat.shiftRight n 16))
/-- Shift-accumulation stage 4 in the integer square-root initialization. -/
def isq4 (acc n : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight n 32) 1) (isq3 acc n) (stepNat (isq3 (Nat.add acc 16)) (Nat.shiftRight n 32))
/-- Shift-accumulation stage 5 in the integer square-root initialization. -/
def isq5 (acc n : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight n 64) 1) (isq4 acc n) (stepNat (isq4 (Nat.add acc 32)) (Nat.shiftRight n 64))
/-- Shift-accumulation stage 6 in the integer square-root initialization. -/
def isq6 (acc n : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight n 128) 1) (isq5 acc n) (stepNat (isq5 (Nat.add acc 64)) (Nat.shiftRight n 128))
/-- Construct the initial natural-number square-root estimate from the binary size. -/
def initSqrtF (N : Nat) : Nat :=
  bsel (Nat.blt (Nat.shiftRight N 192) 1) (isq6 0 N) (stepNat (isq6 96) (Nat.shiftRight N 192))

private theorem isq_step_eq (f : Nat → Nat → Nat) (sh half : Nat) (hsh : Nat.shiftLeft half 1 = sh)
    (acc n : Nat) :
    bsel (Nat.blt (Nat.shiftRight n sh) 1) (f acc n)
      (stepNat (f (Nat.add acc half)) (Nat.shiftRight n sh)) =
    (let s := bsel (Nat.blt (Nat.shiftRight n sh) 1) 0 half
     f (Nat.add acc s) (Nat.shiftRight n (Nat.shiftLeft s 1))) := by
  dsimp only []
  cases Nat.blt (Nat.shiftRight n sh) 1 with
  | false => dsimp only [bsel]; rw [stepNat_eq, hsh]
  | true => rfl

theorem initSqrtF_eq (N : Nat) : initSqrtF N = B.initSqrt N := by
  have h7 : initSqrtF N =
      (let s7 := bsel (Nat.blt (Nat.shiftRight N 192) 1) 0 96
       isq6 (Nat.add 0 s7) (Nat.shiftRight N (Nat.shiftLeft s7 1))) :=
    isq_step_eq isq6 192 96 rfl 0 N
  have h6 : ∀ a n, isq6 a n =
      (let s := bsel (Nat.blt (Nat.shiftRight n 128) 1) 0 64
       isq5 (Nat.add a s) (Nat.shiftRight n (Nat.shiftLeft s 1))) :=
    isq_step_eq isq5 128 64 rfl
  have h5 : ∀ a n, isq5 a n =
      (let s := bsel (Nat.blt (Nat.shiftRight n 64) 1) 0 32
       isq4 (Nat.add a s) (Nat.shiftRight n (Nat.shiftLeft s 1))) :=
    isq_step_eq isq4 64 32 rfl
  have h4 : ∀ a n, isq4 a n =
      (let s := bsel (Nat.blt (Nat.shiftRight n 32) 1) 0 16
       isq3 (Nat.add a s) (Nat.shiftRight n (Nat.shiftLeft s 1))) :=
    isq_step_eq isq3 32 16 rfl
  have h3 : ∀ a n, isq3 a n =
      (let s := bsel (Nat.blt (Nat.shiftRight n 16) 1) 0 8
       isq2 (Nat.add a s) (Nat.shiftRight n (Nat.shiftLeft s 1))) :=
    isq_step_eq isq2 16 8 rfl
  have h2 : ∀ a n, isq2 a n =
      (let s := bsel (Nat.blt (Nat.shiftRight n 8) 1) 0 4
       isq1 (Nat.add a s) (Nat.shiftRight n (Nat.shiftLeft s 1))) :=
    isq_step_eq isq1 8 4 rfl
  have h1 : ∀ a n, isq1 a n =
      (let s := bsel (Nat.blt (Nat.shiftRight n 4) 1) 0 2
       isq0 (Nat.add a s) (Nat.shiftRight n (Nat.shiftLeft s 1))) :=
    isq_step_eq isq0 4 2 rfl
  rw [h7]; dsimp only []
  rw [h6]; dsimp only []
  rw [h5]; dsimp only []
  rw [h4]; dsimp only []
  rw [h3]; dsimp only []
  rw [h2]; dsimp only []
  rw [h1]; dsimp only [isq0]
  delta B.initSqrt
  dsimp only []
  simp only [Nat.add_eq, Nat.zero_add, Nat.add_assoc]

/-- One strict natural-number Newton step for a square root. -/
def nstepS (N x : Nat) : Nat :=
  stepNat (B.nstep N) x

theorem nstepS_eq (N x : Nat) : nstepS N x = B.nstep N x :=
  stepNat_eq (B.nstep N) x

/-- Refine the initial integer square-root estimate with two Newton steps. -/
def newtonSCore (N : Nat) : Nat :=
  nstepS N (nstepS N (nstepS N (nstepS N (nstepS N (nstepS N (nstepS N (initSqrtF N)))))))

/-- Force the input before running the integer square-root approximation. -/
def newtonS (N : Nat) : Nat :=
  stepNat newtonSCore N

theorem newtonS_eq (N : Nat) : newtonS N = B.newton N := by
  delta newtonS
  rw [stepNat_eq]
  delta newtonSCore B.newton
  simp (config := { zeta := false }) only [nstepS_eq, initSqrtF_eq]

/-- Turn a candidate integer root into the tested lower endpoint. -/
def sqrtEndLoFromS (N s : Nat) : Nat × Bool :=
  (Nat.sub s (B.sqrtE s N), Nat.blt 0 s)

/-- Select a candidate integer root and test it as a lower endpoint. -/
def sqrtEndLoFromN (N : Nat) : Nat × Bool :=
  stepNat (sqrtEndLoFromS N) (newtonS N)

/-- Produce the lower square-root endpoint and its verification flag. -/
def sqrtEndLo (X : Nat) : Nat × Bool :=
  bsel (Nat.beq X 0) (0, true) (stepNat sqrtEndLoFromN (Nat.shiftLeft X 96))

private theorem sqrtEndLo_eq (X : Nat) :
    sqrtEndLo X = (B.sqrtLoNat X, B.sqrtPtV X) := by
  delta sqrtEndLo sqrtEndLoFromN sqrtEndLoFromS B.sqrtLoNat B.sqrtPtV
  dsimp only []
  cases Nat.beq X 0 with
  | false => dsimp only [bsel]; simp only [stepNat_eq, newtonS_eq]
  | true => rfl

/-- Turn a candidate integer root into the tested upper endpoint. -/
def sqrtEndHiFromS (N s : Nat) : Nat × Bool :=
  (Nat.add s (B.sqrtE s N), Nat.blt 0 s)

/-- Select a candidate integer root and test it as an upper endpoint. -/
def sqrtEndHiFromN (N : Nat) : Nat × Bool :=
  stepNat (sqrtEndHiFromS N) (newtonS N)

/-- Produce the upper square-root endpoint and its verification flag. -/
def sqrtEndHi (X : Nat) : Nat × Bool :=
  bsel (Nat.beq X 0) (0, true) (stepNat sqrtEndHiFromN (Nat.shiftLeft X 96))

private theorem sqrtEndHi_eq (X : Nat) :
    sqrtEndHi X = (B.sqrtHiNat X, B.sqrtPtV X) := by
  delta sqrtEndHi sqrtEndHiFromN sqrtEndHiFromS B.sqrtHiNat B.sqrtPtV
  dsimp only []
  cases Nat.beq X 0 with
  | false => dsimp only [bsel]; simp only [stepNat_eq, newtonS_eq]
  | true => rfl

/-- Assemble the clipped square-root ball from two checked endpoints. -/
def sqrtNonnegFinish (aOk : Bool) (loP hiP : Nat × Bool) : B :=
  normB (B.fromNonnegBounds loP.1 hiP.1 (band aOk (band loP.2 hiP.2)))

/-- Compute the upper endpoint after checking the clipped lower one. -/
def sqrtNonnegWithLo (aOk : Bool) (hiX : Nat) (loP : Nat × Bool) : B :=
  stepNatBool (sqrtNonnegFinish aOk loP) (sqrtEndHi hiX)

/-- Clip the input endpoints and enclose the square root. -/
def sqrtNonnegCore (a : B) : B :=
  stepNatBool (sqrtNonnegWithLo a.ok (B.hiNat a)) (sqrtEndLo (B.loNat a))

/-- Strict square-root enclosure for the nonnegative part of the input. -/
def sqrtNonnegS (a : B) : B :=
  stepB sqrtNonnegCore a

theorem sqrtNonnegS_eq (a : B) : sqrtNonnegS a = B.sqrtNonneg a := by
  delta sqrtNonnegS
  rw [stepB_eq]
  delta sqrtNonnegCore sqrtNonnegWithLo sqrtNonnegFinish B.sqrtNonneg B.sqrtNonnegR B.sqrtNonnegV
  simp only [stepNatBool_eq, sqrtEndLo_eq, sqrtEndHi_eq, normB_eq]

/-- Assemble the square-root ball and combine the endpoint and positivity flags. -/
def sqrtStrictFinish (aOk okPos : Bool) (loP hiP : Nat × Bool) : B :=
  normB (B.fromNonnegBounds loP.1 hiP.1 (band aOk (band okPos (band loP.2 hiP.2))))

/-- Compute the upper endpoint after checking the positive lower endpoint. -/
def sqrtStrictWithLo (aOk okPos : Bool) (hiX : Nat) (loP : Nat × Bool) : B :=
  stepNatBool (sqrtStrictFinish aOk okPos loP) (sqrtEndHi hiX)

/-- Enclose the square root of a ball using a positivity guard. -/
def sqrtCore (a : B) : B :=
  stepNatBool (sqrtStrictWithLo a.ok (Nat.blt a.R (Nat.sub a.M B.cO)) (B.hiNat a))
    (sqrtEndLo (B.loNat a))

/-- Strict square-root enclosure with the positivity guard of the ordinary checker. -/
def sqrtS (a : B) : B :=
  stepB sqrtCore a

theorem sqrtS_eq (a : B) : sqrtS a = B.sqrt a := by
  delta sqrtS
  rw [stepB_eq]
  delta sqrtCore sqrtStrictWithLo sqrtStrictFinish B.sqrt B.sqrtR B.sqrtNonnegR B.sqrtV B.sqrtNonnegV
  simp only [stepNatBool_eq, sqrtEndLo_eq, sqrtEndHi_eq, normB_eq]

/-- Strict enclosure of the kernel’s `η₀` noise coefficient. -/
def fastEta0Arb (d : B) : B :=
  if exactEqS d zeroS then zeroS
  else subS (sqrtNonnegS d) (divS d (addS oneS (sqrtNonnegS (subS oneS d))))

/-- Strict enclosure of the transformed noise coordinate. -/
def fastSArb (d : B) : B :=
  mulS twoS (stepB fastEta0Arb d)

theorem fastSArb_eq (d : B) : sArb d = fastSArb d := by
  delta sArb fastSArb eta0Arb fastEta0Arb
  simp (config := { zeta := false }) only [
    stepB_eq, mulS_eq, subS_eq, divS_eq, addS_eq, exactEqS_eq,
    zeroS_eq, oneS_eq, twoS_eq, sqrtNonnegS_eq]

/-! ## 2A. Strict `SValPt` (Used Only in Strip Header `xBot` & `c4_*_bot_*`) -/

private def brecLoop {α : Type} (step : Nat → α → α) : Nat → α → α
  | 0, acc => acc
  | k + 1, acc => brecLoop step k (step k acc)

private theorem brecLoop_succ {α : Type} (step : Nat → α → α) (k : Nat) (acc : α) :
    brecLoop step (k + 1) acc = brecLoop step k (step k acc) := rfl

/-- Evaluate the truncated negative exponential series by strict interval Horner steps. -/
def expNegHornerS (u : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    stepB (expNegHornerS u k) (B.sub B.one (B.mul (B.mul u (invIntB k)) acc))

theorem expNegHornerS_eq (u : B) (k : Nat) (acc : B) :
    expNegHornerS u k acc = expNegHorner u k acc := by
  let s : Nat → B → B := fun j a => B.sub B.one (B.mul (B.mul u (invIntB j)) a)
  have hf : expNegHorner._f u = brecLoop._f s := by funext x f a; cases x <;> rfl
  have h1 : expNegHorner u k acc = brecLoop s k acc := by delta expNegHorner brecLoop; rw [hf]
  have h2 : ∀ t a, expNegHornerS u t a = brecLoop s t a := by
    intro t; induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      exact ((stepB_eq (expNegHornerS u t) (s t a)).trans (ih (s t a))).trans (brecLoop_succ s t a).symm
  exact (h2 k acc).trans h1.symm

/-- Attach the domain guard and remainder bound to the exponential polynomial. -/
def expNeg32Finish (okDom : Bool) (poly : B) : B :=
  normB ⟨poly.M, Nat.add poly.R (Nat.shiftLeft 1 46), band okDom poly.ok⟩

/-- Compute the exponential polynomial and its checked enclosure. -/
def expNeg32Core (u : B) : B :=
  stepB (expNeg32Finish (band (nonnegS u) (leS u fourS))) (expNegHornerS u 31 oneS)

/-- Strict ball evaluator for the negative exponential on the certified domain. -/
def expNeg32S (u : B) : B :=
  stepB expNeg32Core u

theorem expNeg32S_eq (u : B) : expNeg32S u = expNeg32 u := by
  delta expNeg32S
  rw [stepB_eq]
  delta expNeg32Core
  rw [stepB_eq]
  delta expNeg32Finish expNeg32
  simp (config := { zeta := false }) only [
    normB_eq, nonnegS_eq, leS_eq, fourS_eq, oneS_eq, expNegHornerS_eq]
  rfl

/-- Evaluate the Gaussian integral polynomial by strict interval Horner steps. -/
def erfIntHornerS (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    stepB (erfIntHornerS w k) (B.sub B.one (B.mul (B.mul w (erfRatioB k)) acc))

theorem erfIntHornerS_eq (w : B) (k : Nat) (acc : B) :
    erfIntHornerS w k acc = erfIntHorner w k acc := by
  let s : Nat → B → B := fun j a => B.sub B.one (B.mul (B.mul w (erfRatioB j)) a)
  have hf : erfIntHorner._f w = brecLoop._f s := by funext x f a; cases x <;> rfl
  have h1 : erfIntHorner w k acc = brecLoop s k acc := by delta erfIntHorner brecLoop; rw [hf]
  have h2 : ∀ t a, erfIntHornerS w t a = brecLoop s t a := by
    intro t; induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      exact ((stepB_eq (erfIntHornerS w t) (s t a)).trans (ih (s t a))).trans (brecLoop_succ s t a).symm
  exact (h2 k acc).trans h1.symm

/-- Scale the Gaussian integral polynomial and incorporate its remainder bound. -/
def erfInt32Mul (okDom : Bool) (e w : B) : B :=
  stepB (expNeg32Finish okDom) (mulS e (erfIntHornerS w 31 oneS))

/-- Compute the Gaussian integral enclosure with the domain guard. -/
def erfInt32Core (e : B) : B :=
  bsel (exactEqS e zeroS) zeroS
    (stepB (erfInt32Mul (band (nonnegS e) (leS e twoS)) e) (sqS e))

/-- Strict ball evaluator for the Gaussian integral on the certified domain. -/
def erfInt32S (e : B) : B :=
  stepB erfInt32Core e

theorem erfInt32S_eq (e : B) : erfInt32S e = erfInt32 e := by
  delta erfInt32S
  rw [stepB_eq]
  delta erfInt32Core erfInt32Mul expNeg32Finish erfInt32
  simp only [
    stepB_eq, normB_eq, exactEqS_eq, zeroS_eq, nonnegS_eq, leS_eq,
    twoS_eq, sqS_eq, mulS_eq, oneS_eq, erfIntHornerS_eq]

/-- Iterate the negative-exponential approximation in 60-bit fixed-point arithmetic. -/
def expNeg60LoopS (u60 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    stepNat (expNeg60LoopS u60 k)
      (Nat.sub (Nat.shiftLeft 1 60)
        (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60)))

theorem expNeg60LoopS_eq (u60 k acc : Nat) :
    expNeg60LoopS u60 k acc = expNeg60Loop u60 k acc := by
  let s : Nat → Nat → Nat := fun j a =>
    Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul u60 a) (Nat.shiftLeft (j + 1) 60))
  have hf : expNeg60Loop._f u60 = brecLoop._f s := by funext x f a; cases x <;> rfl
  have h1 : expNeg60Loop u60 k acc = brecLoop s k acc := by delta expNeg60Loop brecLoop; rw [hf]
  have h2 : ∀ t a, expNeg60LoopS u60 t a = brecLoop s t a := by
    intro t; induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      exact ((stepNat_eq (expNeg60LoopS u60 t) (s t a)).trans (ih (s t a))).trans (brecLoop_succ s t a).symm
  exact (h2 k acc).trans h1.symm

/-- Iterate the Gaussian integral series in 60-bit fixed-point arithmetic. -/
def erfQ60LoopS (w60 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let m := k + 1
    let num := 2 * m - 1
    let den := (2 * m + 1) * m
    stepNat (erfQ60LoopS w60 k)
      (Nat.sub (Nat.shiftLeft 1 60)
        (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60)))

private def erfQ60StepAux (w60 j a : Nat) : Nat :=
  let m := j + 1
  let num := 2 * m - 1
  let den := (2 * m + 1) * m
  Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul (Nat.mul w60 num) a) (Nat.shiftLeft den 60))

theorem erfQ60LoopS_eq (w60 k acc : Nat) :
    erfQ60LoopS w60 k acc = erfQ60Loop w60 k acc := by
  have hf : erfQ60Loop._f w60 = brecLoop._f (erfQ60StepAux w60) := by funext x f a; cases x <;> rfl
  have h1 : erfQ60Loop w60 k acc = brecLoop (erfQ60StepAux w60) k acc := by delta erfQ60Loop brecLoop; rw [hf]
  have h2 : ∀ t a, erfQ60LoopS w60 t a = brecLoop (erfQ60StepAux w60) t a := by
    intro t; induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      exact ((stepNat_eq (erfQ60LoopS w60 t) (erfQ60StepAux w60 t a)).trans
        (ih (erfQ60StepAux w60 t a))).trans (brecLoop_succ (erfQ60StepAux w60) t a).symm
  exact (h2 k acc).trans h1.symm

/-- Combine the residual and derivative into the next fixed-point Newton iterate. -/
def newtonStep60Finish (t60 x60 dfx60 fx60 : Nat) : Nat :=
  natMinS (Nat.shiftLeft 2 60)
    (bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60)))

/-- Evaluate the residual after the derivative estimate has been computed. -/
def newtonStep60WithDF (t60 nTerms x60 w60 dfx60 : Nat) : Nat :=
  stepNat (newtonStep60Finish t60 x60 dfx60)
    (Nat.shiftRight (Nat.mul x60 (erfQ60LoopS w60 nTerms (Nat.shiftLeft 1 60))) 60)

/-- Obtain the derivative estimate at the squared fixed-point iterate. -/
def newtonStep60WithW (t60 nTerms x60 w60 : Nat) : Nat :=
  stepNat (newtonStep60WithDF t60 nTerms x60 w60)
    (natMaxS 1 (expNeg60LoopS w60 nTerms (Nat.shiftLeft 1 60)))

/-- Compute the squared iterate and run one Gaussian inversion Newton step. -/
def newtonStep60Core (t60 nTerms x60 : Nat) : Nat :=
  stepNat (newtonStep60WithW t60 nTerms x60) (Nat.shiftRight (Nat.mul x60 x60) 60)

/-- Strict fixed-point Newton step for the Gaussian integral equation. -/
def newtonStep60S (t60 nTerms x60 : Nat) : Nat :=
  stepNat (newtonStep60Core t60 nTerms) x60

theorem newtonStep60S_eq (t60 nTerms x60 : Nat) :
    newtonStep60S t60 nTerms x60 = newtonStep60 t60 x60 nTerms := by
  delta newtonStep60S newtonStep60Core newtonStep60WithW newtonStep60WithDF newtonStep60Finish newtonStep60
  simp only [stepNat_eq, natMinS_eq, natMaxS_eq, erfQ60LoopS_eq, expNeg60LoopS_eq]

/-- Initial Gaussian inverse approximation refined at 60-bit precision. -/
def newtonErfGuessFromT60 (t60 : Nat) : Nat :=
  Nat.shiftLeft
    (newtonStep60S t60 31
      (newtonStep60S t60 30
        (newtonStep60S t60 28
          (newtonStep60S t60 24
            (newtonStep60S t60 20
              (newtonStep60S t60 16
                (newtonStep60S t60 12
                  (newtonStep60S t60 12 t60))))))))
    36

/-- Convert the Gaussian inverse estimate back to the 96-bit encoding. -/
def newtonErfGuess96Core (T : B) : Nat :=
  stepNat newtonErfGuessFromT60 (natMinS (Nat.shiftLeft 2 60) (Nat.shiftRight (B.loNat T) 36))

/-- Strict 96-bit fixed-point candidate for inverse Gaussian certification. -/
def newtonErfGuess96S (T : B) : Nat :=
  stepB newtonErfGuess96Core T

theorem newtonErfGuess96S_eq (T : B) : newtonErfGuess96S T = newtonErfGuess96 T := by
  delta newtonErfGuess96S newtonErfGuess96Core newtonErfGuessFromT60 newtonErfGuess96
  simp only [stepB_eq, stepNat_eq, natMinS_eq, newtonStep60S_eq]

/-- Normalized ball enclosing one half of the square root of π. -/
def sqrtPiHalfS : B := divS B.fastSqrtPi twoS
/-- Normalized ball enclosing twice the square root of π. -/
def twoSqrtPiS : B := mulS twoS B.fastSqrtPi
/-- Normalized ball enclosing twice π. -/
def twoPiS : B := mulS twoS B.fastPi
/-- Normalized enclosure of twice π times the profile scale. -/
def twoPiRhoS : B := mulS twoPiS fastRhoIsoS

theorem sqrtPiHalfS_eq : sqrtPiHalfS = B.div B.fastSqrtPi B.two := by
  delta sqrtPiHalfS; simp (config := { zeta := false }) only [divS_eq, twoS_eq]
theorem twoSqrtPiS_eq : twoSqrtPiS = B.mul B.two B.fastSqrtPi := by
  delta twoSqrtPiS; simp (config := { zeta := false }) only [mulS_eq, twoS_eq]
theorem twoPiS_eq : twoPiS = B.mul B.two B.fastPi := by
  delta twoPiS; simp (config := { zeta := false }) only [mulS_eq, twoS_eq]
theorem twoPiRhoS_eq : twoPiRhoS = B.mul (B.mul B.two B.fastPi) fastRhoIso := by
  delta twoPiRhoS; simp (config := { zeta := false }) only [mulS_eq, twoPiS_eq, fastRhoIsoS_eq]

/-- Build the proposed inverse enclosure from endpoint mantissas and a bracket check. -/
def erfcinvHull (eLoM eHiM : Nat) (okBracket : Bool) : B :=
  hullS ⟨eLoM, 0, okBracket⟩ ⟨eHiM, 0, okBracket⟩

/-- Verify the inverse bracket against the endpoints of the target ball. -/
def erfcinvBracket (tLo tHi eLo eHi : B) : B :=
  stepBool (erfcinvHull eLo.M eHi.M)
    (band (band (nonnegS eLo) (leS eLo eHi))
      (band (leS eHi twoS)
        (band (leS (erfInt32S eLo) tLo) (leS tHi (erfInt32S eHi)))))

/-- Construct and check the inverse enclosure from candidate mantissas. -/
def erfcinvWithBounds (tLo tHi : B) (tOk : Bool) (loM hiM : Nat) : B :=
  erfcinvBracket tLo tHi ⟨loM, 0, tOk⟩ ⟨hiM, 0, tOk⟩

/-- Choose the upper inverse mantissa after the lower one is fixed. -/
def erfcinvWithGHi (tLo tHi : B) (tOk : Bool) (loM gHi : Nat) : B :=
  stepNat (erfcinvWithBounds tLo tHi tOk loM)
    (natMinS (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add gHi (Nat.shiftLeft 1 54)))

/-- Evaluate the upper candidate for the chosen lower inverse mantissa. -/
def erfcinvWithGLo2 (tLo tHi : B) (tOk narrow : Bool) (gLo loM : Nat) : B :=
  stepNat (erfcinvWithGHi tLo tHi tOk loM)
    (bsel narrow gLo (Nat.add B.cO (newtonErfGuess96S tHi)))

/-- Select a lower inverse mantissa from the Gaussian approximation. -/
def erfcinvWithGLo (tLo tHi : B) (tOk narrow : Bool) (gLo : Nat) : B :=
  stepNat (erfcinvWithGLo2 tLo tHi tOk narrow gLo)
    (natMaxS B.cO (Nat.sub gLo (Nat.shiftLeft 1 54)))

/-- Start inverse enclosure from the lower endpoint of the target interval. -/
def erfcinvWithTHi (tOk narrow : Bool) (tLo tHi : B) : B :=
  stepNat (erfcinvWithGLo tLo tHi tOk narrow) (Nat.add B.cO (newtonErfGuess96S tLo))

/-- Extract target endpoints and select the inverse-bracketing case. -/
def erfcinvWithT (T : B) : B :=
  bind2B (erfcinvWithTHi T.ok (bsel (Nat.blt (Nat.shiftLeft 1 50) T.R) false true))
    (lowerBallS T) (upperBallS T)

/-- Enclose the inverse complementary Gaussian coordinate at twice the probability. -/
def erfcinv2cCore (c : B) : B :=
  bsel (exactEqS c halfS) zeroS
    (stepB erfcinvWithT (mulS sqrtPiHalfS (subS oneS (mulS twoS c))))

/-- Strict evaluator of the checked inverse complementary Gaussian enclosure. -/
def erfcinv2cS (c : B) : B :=
  stepB erfcinv2cCore c

private theorem erfcinvWithT_eq (T : B) :
    erfcinvWithT T =
      (let tLo := T.lowerBall
       let tHi := T.upperBall
       let pad : Nat := Nat.shiftLeft 1 54
       let narrow := bsel (Nat.blt (Nat.shiftLeft 1 50) T.R) false true
       let gLo := Nat.add B.cO (newtonErfGuess96 tLo)
       let gHi := bsel narrow gLo (Nat.add B.cO (newtonErfGuess96 tHi))
       let eLo : B := ⟨B.natMax B.cO (Nat.sub gLo pad), 0, T.ok⟩
       let eHi : B := ⟨B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add gHi pad), 0, T.ok⟩
       let okBracket :=
         band (band (B.nonneg eLo) (B.le eLo eHi))
           (band (B.le eHi B.two)
             (band (B.le (erfInt32 eLo) tLo) (B.le tHi (erfInt32 eHi))))
       B.hull ⟨eLo.M, 0, okBracket⟩ ⟨eHi.M, 0, okBracket⟩) := by
  delta erfcinvWithT erfcinvWithTHi erfcinvWithGLo erfcinvWithGLo2
    erfcinvWithGHi erfcinvWithBounds erfcinvBracket erfcinvHull
  simp only [
    bind2B_eq, stepNat_eq, stepBool_eq, lowerBallS_eq, upperBallS_eq,
    natMaxS_eq, natMinS_eq, hullS_eq, nonnegS_eq, leS_eq, twoS_eq,
    newtonErfGuess96S_eq, erfInt32S_eq]

theorem erfcinv2cS_eq (c : B) : erfcinv2cS c = erfcinv2c c := by
  delta erfcinv2cS
  rw [stepB_eq]
  delta erfcinv2cCore erfcinv2c
  simp (config := { zeta := false }) only [
    stepB_eq, erfcinvWithT_eq, exactEqS_eq, halfS_eq, zeroS_eq,
    mulS_eq, subS_eq, oneS_eq, twoS_eq, sqrtPiHalfS_eq]
  rfl

/-- Compute the profile value and derivative from the inverse Gaussian coordinate. -/
def YValDerivFromE (e : B) : B × B :=
  normPairB (expNeg32S (sqS e), mulS twoSqrtPiS e)

/-- Invert the lower-half probability coordinate and evaluate the profile and slope. -/
def YValDerivLeftCore (c : B) : B × B :=
  bsel (exactEqS c halfS) (oneS, zeroS) (stepB YValDerivFromE (erfcinv2cS c))

/-- Strict evaluation of the lower-half profile value and derivative. -/
def YValDerivLeftS (c : B) : B × B :=
  stepB YValDerivLeftCore c

theorem YValDerivLeftS_eq (c : B) : YValDerivLeftS c = YValDerivLeft c := by
  delta YValDerivLeftS YValDerivLeftCore YValDerivFromE YValDerivLeft
  simp only [
    stepB_eq, normPairB_eq, exactEqS_eq, halfS_eq, oneS_eq, zeroS_eq,
    sqS_eq, mulS_eq, twoSqrtPiS_eq, erfcinv2cS_eq, expNeg32S_eq]

/-- Apply the middle-piece profile scaling to an already evaluated value and slope. -/
def sValMidFromYP (p : B) (yp : B × B) : B × B :=
  bsel (leS cA2S p) yp
    (subS (mulS fastKap0IsoS p) (mulS fastRhoIsoS (subS (addS fastCY1S (mulS fastCY1pS (subS p cA1S))) yp.1)),
     subS fastKap0IsoS (mulS fastRhoIsoS (subS fastCY1pS yp.2)))

/-- Finish the collared profile computation with its validity and reflection flags. -/
def sValFinish (okPt isRight : Bool) (resLeft : B × B) : B × B :=
  let sv := resLeft.1
  let sdv := bsel isRight (negS resLeft.2) resLeft.2
  normPairB (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩)

/-- Select the collared profile formula for the folded probability coordinate. -/
def sValWithP (okPt isRight : Bool) (p : B) : B × B :=
  stepPairB (sValFinish okPt isRight)
    (bsel (exactEqS p zeroS) (zeroS, fastKap0IsoS)
      (bsel (exactEqS p halfS) (oneS, zeroS)
        (bsel (leS p cA1S) (mulS fastKap0IsoS p, fastKap0IsoS)
          (stepPairB (sValMidFromYP p) (YValDerivLeftS p)))))

/-- Fold the point to the lower half and evaluate the collared profile. -/
def SValDerivExactPtCore (p0 : B) : B × B :=
  let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (nonnegS p0) (leS p0 oneS)))
  let isRight := ltS halfS p0
  stepB (sValWithP okPt isRight) (bsel isRight (subS oneS p0) p0)

/-- Strict evaluation of the profile value and slope at an exact point. -/
def SValDerivExactPtS (p0 : B) : B × B :=
  stepB SValDerivExactPtCore p0

theorem SValDerivExactPtS_eq (p0 : B) : SValDerivExactPtS p0 = SValDerivExactPt p0 := by
  delta SValDerivExactPtS SValDerivExactPtCore sValWithP sValFinish sValMidFromYP SValDerivExactPt
  simp only [
    stepB_eq, stepPairB_eq, normPairB_eq, nonnegS_eq, leS_eq, ltS_eq, exactEqS_eq,
    addS_eq, subS_eq, mulS_eq, negS_eq, zeroS_eq, oneS_eq, halfS_eq, cA1S_eq, cA2S_eq,
    fastKap0IsoS_eq, fastRhoIsoS_eq, fastCY1S_eq, fastCY1pS_eq, YValDerivLeftS_eq]

/-- Combine the profile enclosures at the lower and upper endpoints. -/
def svdCombinePH (cl ch : B) (pl ph : B × B) : B × B :=
  let lo := minS pl.1 ph.1
  let hi := bsel (band (ltS cl halfS) (ltS halfS ch)) oneS (maxS pl.1 ph.1)
  normPairB (hullS lo hi, hullS ph.2 pl.2)

/-- Evaluate the upper endpoint after evaluating the lower endpoint. -/
def svdCombinePL (cl ch : B) (pl : B × B) : B × B :=
  stepPairB (svdCombinePH cl ch pl) (SValDerivExactPtS ch)

/-- Evaluate the profile enclosures at the endpoints of a given coordinate ball. -/
def svdWithClCh (cl ch : B) : B × B :=
  bsel (exactEqS cl ch) (SValDerivExactPtS cl)
    (stepPairB (svdCombinePL cl ch) (SValDerivExactPtS cl))

/-- Extract the endpoints for strict evaluation of the profile and derivative. -/
def fastSValDerivPtCore (c : B) : B × B :=
  bind2B svdWithClCh (lower01S c) (upper01S c)

/-- Strict interval enclosure of the collared profile and its derivative. -/
def fastSValDerivPt (c : B) : B × B :=
  stepB fastSValDerivPtCore c

theorem fastSValDerivPt_eq (c : B) : fastSValDerivPt c = SValDerivPt c := by
  delta fastSValDerivPt fastSValDerivPtCore svdWithClCh svdCombinePL svdCombinePH SValDerivPt
  simp only [
    stepB_eq, bind2B_eq, stepPairB_eq, normPairB_eq, lower01S_eq, upper01S_eq,
    exactEqS_eq, ltS_eq, minS_eq, maxS_eq, hullS_eq, halfS_eq, oneS_eq, SValDerivExactPtS_eq]

/-- Strict interval enclosure of the collared profile value. -/
def fastSValPt (c : B) : B :=
  (fastSValDerivPt c).1

theorem fastSValPt_eq (c : B) : SValPt c = fastSValPt c := by
  delta SValPt fastSValPt
  simp (config := { zeta := false }) only [fastSValDerivPt_eq]

/-! ## 2B. Zero-Lambda Strict `YTable` Evaluators (`fastSValDerivPtTab` & `fastSD2EnclTab`) -/

/-- Look up the dyadic profile table cell for the given folded coordinate. -/
def lookupYCellCore (p : B) : YCell :=
  let off96 := Nat.sub p.M B.cO
  bsel (ltS p c9256S)
    (stepNat lookupTier0 (natMinS 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))
    (bsel (ltS p c41256S)
      (stepNat lookupTier1 (natMinS 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))
      (stepNat lookupTier2 (natMinS 695 (Nat.sub (Nat.shiftRight off96 85) 328))))

private theorem lookupYCellCore_eq (p : B) : lookupYCellCore p = lookupYCell p := by
  delta lookupYCellCore lookupYCell
  simp (config := { zeta := false }) only [ltS_eq, c9_256S_eq, c41_256S_eq, stepNat_eq, natMinS_eq]

/-- Apply the cell domain check to the Taylor bounds for value and slope. -/
def evalYCellFinish (okDom : Bool) (yRaw ypRaw : B) : B × B :=
  normPairB (⟨yRaw.M, yRaw.R, band okDom yRaw.ok⟩, ⟨ypRaw.M, ypRaw.R, band okDom ypRaw.ok⟩)

/-- Evaluate the cell Taylor bounds at the given displacement from its center. -/
def evalYCellWithD (okDom : Bool) (cell : YCell) (d : B) : B × B :=
  bind2B (evalYCellFinish okDom)
    (addS cell.ym (mulS d (addS cell.dm (mulS d (addS cell.c2 (mulS d cell.c3Iv))))))
    (addS cell.dm (mulS d (addS (mulS twoS cell.c2) (mulS d cell.d2Iv))))

/-- Calculate the displacement and evaluate the selected profile table cell. -/
def evalYCellCore (p : B) (cell : YCell) : B × B :=
  stepB (evalYCellWithD (band (leS cell.pLo p) (leS p cell.pHi)) cell) (subS p cell.pM)

private theorem evalYCellCore_eq (p : B) (cell : YCell) : evalYCellCore p cell = evalYCell p cell := by
  delta evalYCellCore evalYCellWithD evalYCellFinish evalYCell
  simp only [stepB_eq, bind2B_eq, normPairB_eq, leS_eq, subS_eq, addS_eq, mulS_eq, twoS_eq]

/-- Select and evaluate the profile table cell enclosing the probability coordinate. -/
def YValDerivTabCore (p : B) : B × B :=
  bsel (exactEqS p halfS) (oneS, zeroS)
    (stepYCell (evalYCellCore p) (lookupYCellCore p))

/-- Strict table-based enclosure of the profile and its derivative. -/
def YValDerivTabS (p : B) : B × B :=
  stepB YValDerivTabCore p

theorem YValDerivTabS_eq (p : B) : YValDerivTabS p = YValDerivTab p := by
  delta YValDerivTabS
  rw [stepB_eq]
  delta YValDerivTabCore YValDerivTab
  simp (config := { zeta := false }) only [
    exactEqS_eq, halfS_eq, oneS_eq, zeroS_eq, stepYCell_eq, evalYCellCore_eq, lookupYCellCore_eq]

/-- Strict table-based enclosure of the lower-half profile value. -/
def YValLeftTabS (p : B) : B :=
  (YValDerivTabS p).1

theorem YValLeftTabS_eq (p : B) : YValLeftTabS p = YValLeftTab p := by
  delta YValLeftTabS YValLeftTab
  simp (config := { zeta := false }) only [YValDerivTabS_eq]

/-- Select the collared profile piece and use the table for the middle piece. -/
def sValWithPTab (okPt isRight : Bool) (p : B) : B × B :=
  stepPairB (sValFinish okPt isRight)
    (bsel (exactEqS p zeroS) (zeroS, fastKap0IsoS)
      (bsel (exactEqS p halfS) (oneS, zeroS)
        (bsel (leS p cA1S) (mulS fastKap0IsoS p, fastKap0IsoS)
          (stepPairB (sValMidFromYP p) (YValDerivTabS p)))))

/-- Fold the exact coordinate before selecting its collared-profile formula. -/
def SValDerivExactPtTabCore (p0 : B) : B × B :=
  let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (nonnegS p0) (leS p0 oneS)))
  let isRight := ltS halfS p0
  stepB (sValWithPTab okPt isRight) (bsel isRight (subS oneS p0) p0)

/-- Strict table-based evaluation of the profile and slope at an exact point. -/
def SValDerivExactPtTabS (p0 : B) : B × B :=
  stepB SValDerivExactPtTabCore p0

theorem SValDerivExactPtTabS_eq (p0 : B) : SValDerivExactPtTabS p0 = SValDerivExactPtTab p0 := by
  delta SValDerivExactPtTabS SValDerivExactPtTabCore sValWithPTab sValFinish sValMidFromYP SValDerivExactPtTab
  simp only [
    stepB_eq, stepPairB_eq, normPairB_eq, nonnegS_eq, leS_eq, ltS_eq, exactEqS_eq,
    addS_eq, subS_eq, mulS_eq, negS_eq, zeroS_eq, oneS_eq, halfS_eq, cA1S_eq, cA2S_eq,
    fastKap0IsoS_eq, fastRhoIsoS_eq, fastCY1S_eq, fastCY1pS_eq, YValDerivTabS_eq]

/-- Reflect the derivative sign of a profile value-and-slope pair when needed. -/
def sDirectFinish (isRight : Bool) (resLeft : B × B) : B × B :=
  normPairB (resLeft.1, bsel isRight (negS resLeft.2) resLeft.2)

/-- Evaluate the appropriate collared profile piece in the folded coordinates. -/
def sDirectLeftTabCore (isRight : Bool) (p : B) : B × B :=
  stepPairB (sDirectFinish isRight)
    (bsel (leS p cA1S) (mulS fastKap0IsoS p, fastKap0IsoS)
      (stepPairB (sValMidFromYP p) (YValDerivTabS p)))

/-- Strict evaluation of the profile function using the folded table coordinates. -/
def sDirectLeftTabS (isRight : Bool) (p : B) : B × B :=
  stepB (sDirectLeftTabCore isRight) p

theorem sDirectLeftTabS_eq (isRight : Bool) (p : B) :
    sDirectLeftTabS isRight p = sDirectLeftTab isRight p := by
  delta sDirectLeftTabS sDirectLeftTabCore sDirectFinish sValMidFromYP sDirectLeftTab
  simp only [
    stepB_eq, stepPairB_eq, normPairB_eq, leS_eq, addS_eq, subS_eq, mulS_eq, negS_eq,
    cA1S_eq, cA2S_eq, fastKap0IsoS_eq, fastRhoIsoS_eq, fastCY1S_eq, fastCY1pS_eq, YValDerivTabS_eq]

/-- Combine the lower endpoint enclosure with the table result at the upper endpoint. -/
def svdCombinePLTab (cl ch : B) (pl : B × B) : B × B :=
  stepPairB (svdCombinePH cl ch pl) (SValDerivExactPtTabS ch)

/-- Use table enclosures at both ends of a coordinate ball. -/
def svdWithClChTab (cl ch : B) : B × B :=
  bsel (exactEqS cl ch) (SValDerivExactPtTabS cl)
    (stepPairB (svdCombinePLTab cl ch) (SValDerivExactPtTabS cl))

/-- Enclose the profile by endpoint evaluation when a single cell is insufficient. -/
def svdFallbackTabS (c : B) : B × B :=
  bind2B svdWithClChTab (lower01S c) (upper01S c)

/-- Strict test for a folded coordinate lying inside the table profile piece. -/
def pieceGuardS (p : B) : Bool :=
  bor (leS p cA1S) (bor (band (leS cA1S p) (leS p cA2S)) (band (leS cA2S p) (leS p halfS)))

/-- Choose direct table evaluation or endpoint evaluation after reflection. -/
def svdRightWithP (c p : B) : B × B :=
  bsel (band (nonnegS p) (pieceGuardS p))
    (sDirectLeftTabS true p)
    (svdFallbackTabS c)

/-- Choose the strict table evaluation path for the coordinate ball. -/
def fastSValDerivPtTabCore (c : B) : B × B :=
  bsel (band (nonnegS c) (leS c halfS))
    (bsel (pieceGuardS c) (sDirectLeftTabS false c) (svdFallbackTabS c))
    (bsel (band (leS halfS c) (leS c oneS))
      (stepB (svdRightWithP c) (subS oneS c))
      (svdFallbackTabS c))

/-- Strict table enclosure of the collared profile and its derivative. -/
def fastSValDerivPtTab (c : B) : B × B :=
  stepB fastSValDerivPtTabCore c

theorem fastSValDerivPtTab_eq (c : B) : fastSValDerivPtTab c = SValDerivPtTab c := by
  delta fastSValDerivPtTab fastSValDerivPtTabCore svdRightWithP pieceGuardS
    svdFallbackTabS svdWithClChTab svdCombinePLTab svdCombinePH SValDerivPtTab
  simp only [
    stepB_eq, bind2B_eq, stepPairB_eq, normPairB_eq,
    nonnegS_eq, leS_eq, ltS_eq, exactEqS_eq, subS_eq, minS_eq, maxS_eq, hullS_eq,
    lower01S_eq, upper01S_eq, halfS_eq, oneS_eq, cA1S_eq, cA2S_eq,
    sDirectLeftTabS_eq, SValDerivExactPtTabS_eq]

/-- Strict update of an accumulator for the hull of derivative bounds. -/
def mergeInitS (acc : Bool × B) (nxt : B) : Bool × B :=
  (true, bsel acc.1 (hullS acc.2 nxt) (normB nxt))

theorem mergeInitS_eq (acc : Bool × B) (nxt : B) : mergeInitS acc nxt = mergeInit acc nxt := by
  delta mergeInitS mergeInit
  simp only [hullS_eq, normB_eq]

/-- Update the derivative bound with the second collar’s profile enclosures. -/
def sd2TabCollar2Y (acc1 : Bool × B) (yLo yHi : B) : Bool × B :=
  mergeInitS acc1 (hullS (negS (divS twoPiRhoS yLo)) (negS (divS twoPiRhoS yHi)))

/-- Evaluate the second collar at its upper endpoint after its lower endpoint. -/
def sd2TabCollar2YLo (acc1 : Bool × B) (pLo pHi yLo : B) : Bool × B :=
  stepB (sd2TabCollar2Y acc1 yLo) (bsel (exactEqS pLo pHi) yLo (YValLeftTabS pHi))

/-- Run the second collar enclosure on the intersected probability interval. -/
def sd2TabCollar2PLoHi (acc1 : Bool × B) (pLo pHi : B) : Bool × B :=
  stepB (sd2TabCollar2YLo acc1 pLo pHi) (YValLeftTabS pLo)

/-- Update the derivative bound with the third collar’s profile enclosures. -/
def sd2TabCollar3Y (acc2 : Bool × B) (yLo yHi : B) : Bool × B :=
  mergeInitS acc2 (hullS (negS (divS twoPiS yLo)) (negS (divS twoPiS yHi)))

/-- Evaluate the third collar at its upper endpoint after its lower endpoint. -/
def sd2TabCollar3YLo (acc2 : Bool × B) (pLo pHi yLo : B) : Bool × B :=
  stepB (sd2TabCollar3Y acc2 yLo)
    (bsel (exactEqS pHi halfS) oneS (bsel (exactEqS pLo pHi) yLo (YValLeftTabS pHi)))

/-- Run the third collar enclosure on the intersected probability interval. -/
def sd2TabCollar3PLoHi (acc2 : Bool × B) (pLo pHi : B) : Bool × B :=
  stepB (sd2TabCollar3YLo acc2 pLo pHi) (YValLeftTabS pLo)

/-- Return the second derivative enclosure after confirming the interval ordering. -/
def sd2TabFinish (okOrd : Bool) (acc3 : Bool × B) : B :=
  normB ⟨acc3.2.M, acc3.2.R, band acc3.1 (band okOrd acc3.2.ok)⟩

/-- Check the third collar when the folded interval intersects it. -/
def sd2TabAfterAcc2 (okOrd isPt : Bool) (wLo wHi : B) (acc2 : Bool × B) : B :=
  stepBoolB (sd2TabFinish okOrd)
    (bsel (bor (ltS cA2S wHi) (band isPt (exactEqS wHi cA2S)))
      (bind2B (sd2TabCollar3PLoHi acc2) (lower01S (maxS wLo cA2S)) (upper01S wHi))
      acc2)

/-- Check the second and third collars after processing the first piece. -/
def sd2TabAfterAcc1 (okOrd isPt : Bool) (wLo wHi : B) (acc1 : Bool × B) : B :=
  stepBoolB (sd2TabAfterAcc2 okOrd isPt wLo wHi)
    (bsel (bor (band (ltS wLo cA2S) (ltS cA1S wHi))
               (band isPt (bor (exactEqS wLo cA1S) (exactEqS wLo cA2S))))
      (bind2B (sd2TabCollar2PLoHi acc1) (lower01S (maxS wLo cA1S)) (upper01S (minS wHi cA2S)))
      acc1)

/-- Begin the collar-by-collar enclosure on the folded coordinate interval. -/
def sd2TabWithW (okOrd : Bool) (wPair : B × B) : B :=
  let wLo := wPair.1
  let wHi := wPair.2
  let isPt := exactEqS wLo wHi
  let acc0 : Bool × B := (false, ⟨0, 0, false⟩)
  stepBoolB (sd2TabAfterAcc1 okOrd isPt wLo wHi)
    (bsel (bor (ltS wLo cA1S) (band isPt (exactEqS wLo cA1S)))
      (mergeInitS acc0 zeroS)
      acc0)

/-- Fold the endpoints and test their order before bounding the second derivative. -/
def sd2TabWithUlUh (ul uh : B) : B :=
  stepPairB (sd2TabWithW (leS ul uh))
    (bsel (leS uh halfS) (ul, uh)
      (bsel (leS halfS ul) (lower01S (subS oneS uh), upper01S (subS oneS ul))
        (lower01S (minS ul (lower01S (subS oneS uh))), halfS)))

/-- Strict table-based enclosure of the second derivative of the collared profile. -/
def fastSD2EnclTab (uLo uHi : B) : B :=
  bind2B sd2TabWithUlUh (lower01S uLo) (upper01S uHi)

theorem fastSD2EnclTab_eq (uLo uHi : B) : fastSD2EnclTab uLo uHi = SD2EnclTab uLo uHi := by
  delta fastSD2EnclTab sd2TabWithUlUh sd2TabWithW sd2TabAfterAcc1 sd2TabAfterAcc2 sd2TabFinish
    sd2TabCollar2PLoHi sd2TabCollar2YLo sd2TabCollar2Y
    sd2TabCollar3PLoHi sd2TabCollar3YLo sd2TabCollar3Y SD2EnclTab
  simp only [
    bind2B_eq, stepPairB_eq, stepBoolB_eq, stepB_eq, normB_eq, lower01S_eq, upper01S_eq,
    leS_eq, ltS_eq, exactEqS_eq, subS_eq, minS_eq, maxS_eq, mergeInitS_eq,
    hullS_eq, negS_eq, divS_eq, zeroS_eq, oneS_eq, halfS_eq, cA1S_eq, cA2S_eq,
    twoPiS_eq, twoPiRhoS_eq, YValLeftTabS_eq]

/-! ## 3. Lambda-Free Strict `quadMinSymFast`, `evalHLinePairPosFast`, & `evalC4TreeFast` -/

/-- Evaluate the positive-curvature quadratic at its candidate interior vertex. -/
def quadMinPosTV (h0 h1 l2 h best tv : B) : B :=
  bsel (bor (ltS tv (negS h)) (ltS h tv)) best
    (minS best (subS h0 (divS (sqS h1) (mulS twoS l2))))

/-- Bound the quadratic when the enclosure does not decide the curvature sign. -/
def quadMinIndet (h0 h1 q2 best tIv : B) : B :=
  minS best (addS h0 (mulS tIv (addS h1 (mulS q2 tIv))))

/-- Compare the endpoint bound with the relevant interior quadratic bound. -/
def quadMinWithBest (h0 h1 l2 h q2 best : B) : B :=
  bsel (posS q2)
    (stepB (quadMinPosTV h0 h1 l2 h best) (divS (negS h1) l2))
    (bsel (nonposS q2) best
      (stepB (quadMinIndet h0 h1 q2 best) (hullS (negS h) h)))

/-- Assemble the boundary evaluations using precomputed quadratic terms. -/
def quadMinWithQ2 (h0 h1 l2 h q2 q2h2 h1h : B) : B :=
  stepB (quadMinWithBest h0 h1 l2 h q2)
    (minS (addS (subS h0 h1h) q2h2) (addS (addS h0 h1h) q2h2))

/-- Form the scaled linear and quadratic terms from the curvature coefficient. -/
def quadMinWithQ2a (h0 h1 l2 h q2 : B) : B :=
  bind2B (quadMinWithQ2 h0 h1 l2 h q2) (mulS q2 (sqS h)) (mulS h1 h)

/-- Strict lower bound of a quadratic over the symmetric interval. -/
def quadMinSymFast (h0 h1 l2 h : B) : B :=
  stepB (quadMinWithQ2a h0 h1 l2 h) (divS l2 twoS)

theorem quadMinSymFast_eq (h0 h1 l2 h : B) : quadMinSymFast h0 h1 l2 h = quadMinSym h0 h1 l2 h := by
  delta quadMinSymFast quadMinWithQ2a quadMinWithQ2 quadMinWithBest quadMinPosTV quadMinIndet quadMinSym
  simp only [
    stepB_eq, bind2B_eq, posS_eq, nonposS_eq, ltS_eq,
    addS_eq, subS_eq, mulS_eq, divS_eq, sqS_eq, negS_eq, minS_eq, hullS_eq, twoS_eq]

/-- Check both quadratic lower bounds against the horizontal line. -/
def hlineQuadFinish (hC hMLo hMHi hpMLo hpMHi l2Lo l2Hi : B) : Bool :=
  band (posS (quadMinSymFast hMLo hpMLo l2Lo hC))
       (posS (quadMinSymFast hMHi hpMHi l2Hi hC))

/-- Derive quadratic bounds from the two second-derivative enclosures. -/
def hlineD2Stage (hC d2C aLo bLo aHi bHi hMLo hMHi sp2 sm2 hpMLo hpMHi d2P d2M : B) : Bool :=
  bind2B (hlineQuadFinish hC hMLo hMHi hpMLo hpMHi)
    (lowerBallS (subS (addS (mulS aLo (mulS sp2 d2P)) (mulS bLo (mulS sm2 d2M))) d2C))
    (lowerBallS (subS (addS (mulS aHi (mulS sp2 d2P)) (mulS bHi (mulS sm2 d2M))) d2C))

/-- Pass the endpoint slope and curvature enclosures to the quadratic test. -/
def hlineDerivStage (cA cB hC sdcM d2C aLo bLo aHi bHi hMLo hMHi
    xCA xCB umLo umHi sp2 sm2 spSdup smSdum c0Al : B) : Bool :=
  bind4B (hlineD2Stage hC d2C aLo bLo aHi bHi hMLo hMHi sp2 sm2)
    (subS (addS (addS (mulS aLo spSdup) (mulS bLo smSdum)) c0Al) sdcM)
    (subS (addS (addS (mulS aHi spSdup) (mulS bHi smSdum)) c0Al) sdcM)
    (fastSD2EnclTab (addS cA xCA) (addS cB xCB))
    (fastSD2EnclTab (minS umLo umHi) (maxS umLo umHi))

/-- Combine the two profile evaluations before deriving the endpoint slopes. -/
def hlineSpSmStage (cA cB hC sdcM d2C alphaX aLo bLo aHi bHi c0
    sdupM sdumM hMLo hMHi xCA xCB umLo umHi sp sm : B) : Bool :=
  bind5B (hlineDerivStage cA cB hC sdcM d2C aLo bLo aHi bHi hMLo hMHi xCA xCB umLo umHi)
    (sqS sp) (sqS sm) (mulS sp sdupM) (mulS sm sdumM) (mulS c0 alphaX)

/-- Evaluate the profile on the two transformed endpoint coordinate balls. -/
def hlineXEndStage (cA cB hC sdcM d2C alphaX aLo bLo aHi bHi c0
    sdupM sdumM hMLo hMHi halfAl xCA xCB : B) : Bool :=
  bind4B (hlineSpSmStage cA cB hC sdcM d2C alphaX aLo bLo aHi bHi c0 sdupM sdumM hMLo hMHi xCA xCB)
    (subS cA xCA) (subS cB xCB) (addS oneS halfAl) (subS oneS halfAl)

/-- Construct the endpoint balls after computing the transformed center and slopes. -/
def hlineHMStage (cA cB hC sdcM d2C alphaX betaX aLo bLo aHi bHi c0
    sdupM sdumM hMLo hMHi : B) : Bool :=
  band (band (posS hMLo) (posS hMHi))
    (bind2B (stepB (hlineXEndStage cA cB hC sdcM d2C alphaX aLo bLo aHi bHi c0 sdupM sdumM hMLo hMHi)
               (divS alphaX twoS))
      (divS (addS (mulS alphaX cA) betaX) twoS)
      (divS (addS (mulS alphaX cB) betaX) twoS))

/-- Compute the central line data after forming its base and transformed midpoint. -/
def hlineC0XMStage (cA cB hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0
    supM sdupM sumM sdumM c0xM : B) : Bool :=
  bind2B (hlineHMStage cA cB hC sdcM d2C alphaX betaX aLo bLo aHi bHi c0 sdupM sdumM)
    (subS (addS (addS (mulS aLo supM) (mulS bLo sumM)) c0xM) scM)
    (subS (addS (addS (mulS aHi supM) (mulS bHi sumM)) c0xM) scM)

/-- Prepare the line’s two coefficient pairs at the transformed coordinate. -/
def hlinePairsStage (cA cB hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM : B)
    (supPair sumPair : B × B) : Bool :=
  stepB (hlineC0XMStage cA cB hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0
           supPair.1 supPair.2 sumPair.1 sumPair.2)
    (mulS c0 xM)

/-- Combine the coefficient pairs and guard the transformed center. -/
def hlineSumStage (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM halfXM : B)
    (supPair : B × B) : Bool :=
  stepPairB (hlinePairsStage cA cB hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM supPair)
    (fastSValDerivPtTab (subS cM halfXM))

/-- Form the paired line inputs using the half-transformed midpoint. -/
def hlineHalfXMStage (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM halfXM : B) : Bool :=
  stepPairB (hlineSumStage cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM halfXM)
    (fastSValDerivPtTab (addS cM halfXM))

/-- Compute the half-transformed midpoint before evaluating the line bound. -/
def hlineXMStage (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM : B) : Bool :=
  stepB (hlineHalfXMStage cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 xM)
    (divS xM twoS)

/-- Strict checker for positivity of the two horizontal-line bounds. -/
def evalHLinePairPosFast (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 : B) : Bool :=
  stepB (hlineXMStage cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0)
    (addS (mulS alphaX cM) betaX)

theorem evalHLinePairPosFast_eq
    (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 : B) :
    evalHLinePairPosFast cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 =
    evalHLinePairPos cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 := by
  delta evalHLinePairPosFast hlineXMStage hlineHalfXMStage hlineSumStage hlinePairsStage
    hlineC0XMStage hlineHMStage hlineXEndStage hlineSpSmStage hlineDerivStage
    hlineD2Stage hlineQuadFinish evalHLinePairPos
  simp only [
    stepB_eq, stepPairB_eq, bind2B_eq, bind4B_eq, bind5B_eq,
    posS_eq, addS_eq, subS_eq, mulS_eq, divS_eq, sqS_eq, minS_eq, maxS_eq, lowerBallS_eq,
    oneS_eq, twoS_eq, fastSValDerivPtTab_eq, fastSD2EnclTab_eq, quadMinSymFast_eq]

/-- Apply the line-bound checker with the coefficients computed for the leaf. -/
def leafCallLine (cA cB cM hC scM sdcM d2C aLo bLo aHi bHi c0 alX beX : B) : Bool :=
  evalHLinePairPosFast cA cB cM hC scM sdcM d2C alX beX aLo bLo aHi bHi c0

/-- Apply the line-bound test once the Check 4 leaf coefficients are available. -/
def leafCoeffsStage (atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB
    aLo bLo aHi bHi c0 : B) : Bool :=
  band
    (bind2B (leafCallLine cA cB cM hC scM sdcM d2C aLo bLo aHi bHi c0)
      (mulS thA atSlope) (addS (mulS xBot (subS oneS thA)) (mulS thA btInt)))
    (bind2B (leafCallLine cA cB cM hC scM sdcM d2C aLo bLo aHi bHi c0)
      (mulS thB atSlope) (addS (mulS xBot (subS oneS thB)) (mulS thB btInt)))

/-- Check the sign prerequisites before computing the leaf coefficients. -/
def leafPosStage (shLo shHi al omAl atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB
    c01 c02 d1 d2 c1Hi1 c1Hi2 c2Lo1 c2Lo2 : B) : Bool :=
  band (band (band (posS c1Hi1) (posS c1Hi2)) (band (posS c2Lo1) (posS c2Lo2)))
    (bind5B (leafCoeffsStage atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB)
      (sqrtS (mulS (subS (subS halfS (mulS al d1)) (mulS shLo c01)) c2Lo2))
      (sqrtS (mulS c2Lo1 (subS (subS halfS (mulS al d2)) (mulS shLo c02))))
      (sqrtS (mulS c1Hi1 (addS (subS halfS (mulS omAl d2)) (mulS shHi c02))))
      (sqrtS (mulS (addS (subS halfS (mulS omAl d1)) (mulS shHi c01)) c1Hi2))
      (sqrtS (mulS c01 c02)))

/-- Prepare the derivative and coefficient data used for the leaf sign tests. -/
def leafDCStage (shLo shHi al omAl atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB
    c01 c02 d1 d2 : B) : Bool :=
  bind4B (leafPosStage shLo shHi al omAl atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB c01 c02 d1 d2)
    (subS (subS halfS (mulS al d1)) (mulS shHi c01))
    (subS (subS halfS (mulS al d2)) (mulS shHi c02))
    (addS (subS halfS (mulS omAl d1)) (mulS shLo c01))
    (addS (subS halfS (mulS omAl d2)) (mulS shLo c02))

/-- Pass the dyadic leaf coordinates into the Check 4 coefficient and sign checks. -/
def leafUStage (rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB
    u1 u2 : B) : Bool :=
  band (band (band (posS u1) (ltS u1 oneS)) (band (posS u2) (ltS u2 oneS)))
    (bind4B (leafDCStage shLo shHi al omAl atSlope btInt xBot cA cB cM hC scM sdcM d2C thA thB)
      (mulS rml u1) (mulS rml u2)
      (divS (subS oneS (sqrtS (subS oneS (sqS u1)))) twoLam)
      (divS (subS oneS (sqrtS (subS oneS (sqS u2)))) twoLam))

/-- Strict Check 4 leaf evaluator with precomputed interval data. -/
def checkC4LeafFast
    (rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB cM hC : B)
    (scPair : B × B) (d2C thA thB : B) (u1N u2N : Nat) : Bool :=
  bind2B (leafUStage rml shLo shHi al omAl twoLam atSlope btInt xBot
            cA cB cM hC scPair.1 scPair.2 d2C thA thB)
    (normB (uOfNat32 u1N)) (normB (uOfNat32 u2N))

/-- Enclose the profile quantities at the center of the leaf’s coordinate interval. -/
def leafFastWithCM (rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB : B)
    (u1N u2N : Nat) (cM : B) : Bool :=
  bind2B
    (stepPairB
      (leafFastFinish rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB u1N u2N cM)
      (fastSValDerivPtTab cM))
    (maxS (subS cB cM) (subS cM cA))
    (fastSD2EnclTab cA cB)
where
  /-- Finish the leaf evaluation after extracting the required endpoint bounds. -/
  leafFastFinish (rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB : B)
      (u1N u2N : Nat) (cM : B) (scPair : B × B) (hC d2C : B) : Bool :=
    checkC4LeafFast rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB cM hC scPair d2C thA thB u1N u2N

/-- Evaluate a Check 4 leaf with the strict ball operations. -/
def leafFast (rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB : B) (u1N u2N : Nat) : Bool :=
  stepB (leafFastWithCM rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB u1N u2N)
    (midPtS cA cB)

theorem leafFast_eq (sLo sHi al mu lam atSlope btInt xBot : B) :
    leafFast (sqrtS (divS mu lam)) (divS sLo fourLS) (divS sHi fourLS)
      al (subS oneS al) (mulS twoS lam) atSlope btInt xBot
    = checkC4Leaf sLo sHi al mu lam atSlope btInt xBot := by
  funext cA cB thA thB u1N u2N
  delta leafFast leafFastWithCM leafFastWithCM.leafFastFinish checkC4LeafFast
    leafUStage leafDCStage leafPosStage leafCoeffsStage leafCallLine checkC4Leaf
  simp only [
    stepB_eq, stepPairB_eq, bind2B_eq, bind4B_eq, bind5B_eq, normB_eq,
    posS_eq, ltS_eq, addS_eq, subS_eq, mulS_eq, divS_eq, sqS_eq, maxS_eq, midPtS_eq,
    oneS_eq, twoS_eq, halfS_eq, fourLS_eq, sqrtS_eq,
    fastSValDerivPtTab_eq, fastSD2EnclTab_eq, evalHLinePairPosFast_eq]

/-- Leaf-checking continuation carrying the split bounds and the cached interval evaluations. -/
abbrev C4Continuation := Bool → B → B → B → B → (B × B) → B → B → B → Bool

/-- Evaluate both child continuations after splitting the first leaf coordinate. -/
def spCCont (goL goR : C4Continuation) (cA cB thA thB cMid : B) : Bool :=
  band (goL false cA cMid cA cA (cA, cA) cA thA thB)
       (goR false cMid cB cB cB (cB, cB) cB thA thB)

/-- Evaluate the two continuations across the second-coordinate split. -/
def spTWithThM (goL goR : C4Continuation) (cA cB cM hC : B) (scPair : B × B) (d2C thA thB thM : B) : Bool :=
  band (goL true cA cB cM hC scPair d2C thA thM)
       (goR true cA cB cM hC scPair d2C thM thB)

/-- Pass the hoisted center and profile quantities into the second-coordinate split. -/
def spTInitFinish (goL goR : C4Continuation) (cA cB thA thB cM : B) (scPair : B × B) (hC d2C : B) : Bool :=
  stepB (spTWithThM goL goR cA cB cM hC scPair d2C thA thB) (midPtS thA thB)

/-- Compute and hoist the center data shared by both children of the split. -/
def spTInitCM (goL goR : C4Continuation) (cA cB thA thB cM : B) : Bool :=
  bind2B
    (stepPairB (spTInitFinish goL goR cA cB thA thB cM) (fastSValDerivPtTab cM))
    (maxS (subS cB cM) (subS cM cA))
    (fastSD2EnclTab cA cB)

/-- Strict recursive certificate traversal with profile quantities hoisted across splits. -/
def evalC4Go (rml shLo shHi al omAl twoLam atSlope btInt xBot : B) :
    C4Tree → Bool → B → B → B → B → (B × B) → B → B → B → Bool
  | .spC l r, _, cA, cB, _, _, _, _, thA, thB =>
    stepB (spCCont (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot l)
                   (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot r)
                   cA cB thA thB)
      (midPtS cA cB)
  | .spT l r, false, cA, cB, _, _, _, _, thA, thB =>
    stepB (spTInitCM (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot l)
                     (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot r)
                     cA cB thA thB)
      (midPtS cA cB)
  | .spT l r, true, cA, cB, cM, hC, scPair, d2C, thA, thB =>
    stepB (spTWithThM (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot l)
                      (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot r)
                      cA cB cM hC scPair d2C thA thB)
      (midPtS thA thB)
  | .lf u1N u2N, false, cA, cB, _, _, _, _, thA, thB =>
    leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB u1N u2N
  | .lf u1N u2N, true, cA, cB, cM, hC, scPair, d2C, thA, thB =>
    checkC4LeafFast rml shLo shHi al omAl twoLam atSlope btInt xBot
      cA cB cM hC scPair d2C thA thB u1N u2N

theorem evalC4Go_leafFast (rml shLo shHi al omAl twoLam atSlope btInt xBot : B) :
    ∀ (t : C4Tree) (cA cB thA thB : B),
      (∀ (m0 h0 : B) (sp0 : B × B) (d0 : B),
        evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot
          t false cA cB m0 h0 sp0 d0 thA thB =
        evalC4Tree (leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot) cA cB thA thB t) ∧
      (evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot
          t true cA cB (B.midPt cA cB)
          (B.max (B.sub cB (B.midPt cA cB)) (B.sub (B.midPt cA cB) cA))
          (fastSValDerivPtTab (B.midPt cA cB))
          (fastSD2EnclTab cA cB) thA thB =
        evalC4Tree (leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot) cA cB thA thB t)
  | .lf _ _, _, _, _, _ =>
    ⟨fun _ _ _ _ => rfl,
     by delta evalC4Go evalC4Tree leafFast leafFastWithCM leafFastWithCM.leafFastFinish
        simp only [stepB_eq, stepPairB_eq, bind2B_eq, midPtS_eq, maxS_eq, subS_eq]⟩
  | .spC l r, cA, cB, thA, thB => by
    have ihL := (evalC4Go_leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot l cA (B.midPt cA cB) thA thB).1
    have ihR := (evalC4Go_leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot r (B.midPt cA cB) cB thA thB).1
    exact ⟨fun _ _ _ _ => by
             dsimp only [evalC4Go, evalC4Tree]
             simp only [stepB_eq, midPtS_eq]; dsimp only [spCCont]; simp only [ihL, ihR],
           by
             dsimp only [evalC4Go, evalC4Tree]
             simp only [stepB_eq, midPtS_eq]; dsimp only [spCCont]; simp only [ihL, ihR]⟩
  | .spT l r, cA, cB, thA, thB => by
    have ihL := (evalC4Go_leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot l cA cB thA (B.midPt thA thB)).2
    have ihR := (evalC4Go_leafFast rml shLo shHi al omAl twoLam atSlope btInt xBot r cA cB (B.midPt thA thB) thB).2
    exact ⟨fun _ _ _ _ => by
             dsimp only [evalC4Go, evalC4Tree]
             simp only [stepB_eq, midPtS_eq]; dsimp only [spTInitCM]
             simp only [bind2B_eq, stepPairB_eq, maxS_eq, subS_eq]; dsimp only [spTInitFinish]
             simp only [stepB_eq, midPtS_eq]; dsimp only [spTWithThM]; simp only [ihL, ihR],
           by
             dsimp only [evalC4Go, evalC4Tree]
             simp only [stepB_eq, midPtS_eq]; dsimp only [spTWithThM]; simp only [ihL, ihR]⟩

/-- Start the certificate traversal with all precomputed band and endpoint values. -/
def evalC4Root3 (t : C4Tree) (rml shLo shHi al omAl twoLam atSlope btInt xBot cA cB thA thB : B) : Bool :=
  evalC4Go rml shLo shHi al omAl twoLam atSlope btInt xBot
    t false cA cB cA cA (cA, cA) cA thA thB

/-- Prepare the scaled band parameter for the certificate traversal. -/
def evalC4Root2 (t : C4Tree) (cA cB thA thB rml shLo shHi al omAl twoLam atSlope btInt xBot : B) : Bool :=
  bind4B (evalC4Root3 t rml shLo shHi al omAl twoLam atSlope btInt xBot)
    (normB cA) (normB cB) (normB thA) (normB thB)

/-- Construct the remaining band quantities from the strict noise bounds. -/
def evalC4Root1 (t : C4Tree) (lam atSlope btInt xBot cA cB thA thB rml shLo shHi al omAl : B) : Bool :=
  bind4B (evalC4Root2 t cA cB thA thB rml shLo shHi al omAl)
    (mulS twoS lam) (normB atSlope) (normB btInt) (normB xBot)

/-- Evaluate an entire Check 4 subdivision tree using the strict checker. -/
def evalC4TreeFast (sLo sHi al mu lam atSlope btInt xBot cA cB thA thB : B) (t : C4Tree) : Bool :=
  bind5B (evalC4Root1 t lam atSlope btInt xBot cA cB thA thB)
    (sqrtS (divS mu lam)) (divS sLo fourLS) (divS sHi fourLS) (normB al) (subS oneS al)

theorem evalC4Tree_eq_fast
    (sLo sHi al mu lam atSlope btInt xBot cA cB thA thB : B) (t : C4Tree) :
    evalC4Tree (checkC4Leaf sLo sHi al mu lam atSlope btInt xBot) cA cB thA thB t =
    evalC4TreeFast sLo sHi al mu lam atSlope btInt xBot cA cB thA thB t := by
  delta evalC4TreeFast evalC4Root1 evalC4Root2 evalC4Root3
  simp only [
    bind5B_eq, bind4B_eq, normB_eq,
    (evalC4Go_leafFast _ _ _ _ _ _ _ _ _ t cA cB thA thB).1, leafFast_eq]

/-- Pre-forced 9-ball parameter record for a `(band, seg_strip)` `checkC4Leaf` instance. -/
structure Fn4Params where
  /-- Precomputed square root of the ratio `mu / lam`. -/
  rml : B
  /-- Lower bound of the transformed noise coordinate. -/
  shLo : B
  /-- Upper bound of the transformed noise coordinate. -/
  shHi : B
  /-- Band coefficient used by the leaf checker. -/
  al : B
  /-- Complement of the band coefficient. -/
  omAl : B
  /-- Twice the coefficient of the additional term in the leaf inequality. -/
  twoLam : B
  /-- Slope parameter of the line bound for this strip. -/
  atSlope : B
  /-- Intercept parameter of the line bound for this strip. -/
  btInt : B
  /-- Lower endpoint of the transformed coordinate used by the leaf bound. -/
  xBot : B
  deriving Repr, DecidableEq

/-- Precompute the interval quantities shared by all leaves of a Check 4 strip. -/
def mkFn4Params (sLo sHi al mu lam atSlope btInt xBot : B) : Fn4Params :=
  { rml := sqrtS (divS mu lam)
    shLo := divS sLo fourLS
    shHi := divS sHi fourLS
    al := normB al
    omAl := subS oneS al
    twoLam := mulS twoS lam
    atSlope := normB atSlope
    btInt := normB btInt
    xBot := normB xBot }

/-- Traverse a Check 4 certificate using precomputed strip parameters. -/
def evalC4TreePre (p : Fn4Params) (cA cB thA thB : B) (t : C4Tree) : Bool :=
  evalC4Go p.rml p.shLo p.shHi p.al p.omAl p.twoLam p.atSlope p.btInt p.xBot
    t false cA cB cA cA (cA, cA) cA thA thB

theorem evalC4Tree_of_params
    {sLo sHi al mu lam atSlope btInt xBot : B}
    {p : Fn4Params}
    (hp : mkFn4Params sLo sHi al mu lam atSlope btInt xBot = p)
    (cA cB thA thB : B) (t : C4Tree) :
    evalC4Tree (checkC4Leaf sLo sHi al mu lam atSlope btInt xBot) cA cB thA thB t =
    evalC4TreePre p cA cB thA thB t := by
  subst hp
  dsimp only [mkFn4Params, evalC4TreePre]
  rw [(evalC4Go_leafFast _ _ _ _ _ _ _ _ _ t cA cB thA thB).1]
  simp only [normB_eq, leafFast_eq]

theorem evalC4Tree_spC_of {leafFn : B → B → B → B → Nat → Nat → Bool}
    {cA cB cM thA thB : B} {l r : C4Tree}
    (hM : B.midPt cA cB = cM)
    (hL : evalC4Tree leafFn cA cM thA thB l = true)
    (hR : evalC4Tree leafFn cM cB thA thB r = true) :
    evalC4Tree leafFn cA cB thA thB (.spC l r) = true := by
  dsimp only [evalC4Tree]; rw [hM, hL, hR]; rfl

theorem evalC4Tree_spT_of {leafFn : B → B → B → B → Nat → Nat → Bool}
    {cA cB thA thB thM : B} {l r : C4Tree}
    (hM : B.midPt thA thB = thM)
    (hL : evalC4Tree leafFn cA cB thA thM l = true)
    (hR : evalC4Tree leafFn cA cB thM thB r = true) :
    evalC4Tree leafFn cA cB thA thB (.spT l r) = true := by
  dsimp only [evalC4Tree]; rw [hM, hL, hR]; rfl

end YuHalf.Cert.Check4Fast
