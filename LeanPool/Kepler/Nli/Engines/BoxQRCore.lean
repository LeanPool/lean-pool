/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.BoxQRCore — Minimal Shared Pure-`Init` Rational, Interval, Node & 6D Box Core.

STRICT ZERO-MATHLIB, ZERO-IMPORT MODULE:
Consolidates the minimal foundational types and operations shared by `FlatCoreV2Spec`,
`FermatPoly.Core`, `OxCompact.PackedFastDefs`, and `OxCompact.Core` so zero-Mathlib engines
need NOT import the full 96-bit `PackedFastDefs` (1,108L) or `OxCompact.Core` (915L).

Preserves exact original namespaces (`OxI` and `Kepler.Nli.Engines.OxCompact`) and verbatim
definitions for 100% backwards compatibility with zero duplicate declarations.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

@[expose] public section

namespace OxI

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:38
/-- Exact rational number with integer numerator and denominator stored minus one. -/
structure QR where
  /-- Integer numerator stored by the rational encoding. -/
  n : Int
  /-- Natural denominator parameter stored by the rational encoding. -/
  d : Nat
  deriving DecidableEq, Repr

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:46
/-- Add rationals by a common denominator. -/
def QR.add (a b : QR) : QR :=
  ⟨a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:49
/-- Subtract rationals by a common denominator. -/
def QR.sub (a b : QR) : QR :=
  ⟨a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:52
/-- Exact interval or rational coefficient for neg. -/
def QR.neg (a : QR) : QR := ⟨-a.n, a.d⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:54
/-- Multiply the rational numerators and denominators. -/
def QR.mul (a b : QR) : QR := ⟨a.n * b.n, (a.d + 1) * (b.d + 1) - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:57
/-- Reciprocal of the encoded rational, with zero sent to zero. -/
def QR.inv (a : QR) : QR :=
  if a.n = 0 then ⟨0, 0⟩
  else if a.n < 0 then ⟨-((a.d : Int) + 1), a.n.natAbs - 1⟩
  else ⟨(a.d : Int) + 1, a.n.natAbs - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:63
/-- Compare rationals by cross-multiplying their positive denominators. -/
def QR.le (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:67
/-- Test strict order by cross-multiplying the positive denominators. -/
def QR.lt (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) < b.n * ((a.d : Int) + 1))

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:70
/-- Larger of the two encoded rational numbers. -/
def QR.max (a b : QR) : QR := if a.le b then b else a

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:72
/-- Smaller of the two encoded rational numbers. -/
def QR.min (a b : QR) : QR := if a.le b then a else b

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:75
/-- Greatest integer at most the encoded rational. -/
def QR.floor (a : QR) : Int := Int.ediv a.n ((a.d : Int) + 1)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:78
/-- Least integer at least the encoded rational. -/
def QR.ceil (a : QR) : Int := -Int.ediv (-a.n) ((a.d : Int) + 1)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:264
/-- Closed interval whose endpoints are encoded rational numbers. -/
structure QI where
  /-- Lower endpoint of the interval. -/
  lo : QR
  /-- Upper endpoint of the interval. -/
  hi : QR
  deriving DecidableEq, Repr

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:272
/-- Exact interval or rational coefficient for const. -/
def QI.const (q : QR) : QI := ⟨q, q⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:274
/-- Exact interval or rational coefficient for add. -/
def QI.add (I J : QI) : QI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:276
/-- Exact interval or rational coefficient for neg. -/
def QI.neg (I : QI) : QI := ⟨I.hi.neg, I.lo.neg⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:278
/-- Enclose the difference using the sum with the negated interval. -/
def QI.sub (I J : QI) : QI := I.add J.neg

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:280
/-- Enclose the interval product by taking the extreme endpoint products. -/
def QI.mul (I J : QI) : QI :=
  ⟨QR.min (QR.min (I.lo.mul J.lo) (I.lo.mul J.hi))
     (QR.min (I.hi.mul J.lo) (I.hi.mul J.hi)),
   QR.max (QR.max (I.lo.mul J.lo) (I.lo.mul J.hi))
     (QR.max (I.hi.mul J.lo) (I.hi.mul J.hi))⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:286
/-- Exact interval or rational coefficient for inv. -/
def QI.inv (I : QI) : QI := ⟨QR.min I.lo.inv I.hi.inv, QR.max I.lo.inv I.hi.inv⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:288
/-- Scale the interval by an exact rational constant. -/
def QI.scale (q : QR) (I : QI) : QI := (QI.const q).mul I

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:291
/-- Upper bound for the magnitude of any element of the interval. -/
def QI.iabs (I : QI) : QR := QR.max I.hi I.lo.neg

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:472
/-- Exact rational parameter for certificate replay for upstream entry `dTwo`. -/
def dTwo : QR := ⟨2, 0⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:473
/-- Exact rational parameter for certificate replay for upstream entry `dHalf`. -/
def dHalf : QR := ⟨1, 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:474
/-- Exact rational parameter for certificate replay for upstream entry `dZero`. -/
def dZero : QR := ⟨0, 0⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:475
/-- Exact rational parameter for certificate replay for upstream entry `dOne`. -/
def dOne : QR := ⟨1, 0⟩

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:40
/-- Midpoint value, gradient and quadratic remainder for the interval evaluator. -/
structure Jet (n : Nat) where
  /-- Value enclosure at the midpoint. -/
  v : QI
  /-- Coordinate gradient enclosures at the midpoint. -/
  g : Fin n → QI
  /-- Quadratic remainder enclosure in matrix form. -/
  e : Fin n → Fin n → QI

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:47
/-- Lower-triangular quadratic remainder entries in evaluation order. -/
def Jet.eL {n : Nat} (X : Jet n) (i j : Fin n) : QI :=
  if _ : j ≤ i then X.e i j else X.e j i

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:50
/-- An instruction in the arithmetic expression evaluated on an interval box. -/
structure NNode (n : Nat) where
  /-- Operation code selecting the arithmetic instruction. -/
  op : Nat
  /-- Index of operand `a` in the preceding evaluator values. -/
  a : Nat
  /-- Index of operand `b` in the preceding evaluator values. -/
  b : Nat
  /-- Integer payload component 0 used by the selected operation. -/
  p0 : QR
  /-- Integer payload component 1 used by the selected operation. -/
  p1 : QR
  /-- Integer payload component 2 used by the selected operation. -/
  p2 : QR
  /-- Integer payload component 3 used by the selected operation. -/
  p3 : QR
  /-- Integer payload component 0 used by the selected operation. -/
  n0 : Nat
  /-- Integer payload component 1 used by the selected operation. -/
  n1 : Nat
  /-- Rational literal carried by constant instructions. -/
  lit : Jet n

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:90
/-- Read a list entry with an optional result for an out-of-range index. -/
def nthOptG {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOptG xs n

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:95
/-- Read an evaluator operand using a reverse index into the accumulated values. -/
def idxGetG {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOptG prev (prev.length - 1 - i)

-- Kepler/Text/TaylorCert/PackedRule.lean:91
/-- Test that the polynomial child indices are earlier in evaluation order. -/
def pKidsOK {n : Nat} (bound : Nat) (nd : NNode n) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => true
  | 7 => true
  | 5 => decide (nd.a < bound)
  | 6 => decide (nd.a < bound)
  | 8 => decide (nd.a < bound)
  | 10 => decide (nd.a < bound)
  | _ => decide (nd.a < bound) && decide (nd.b < bound)

end OxI

namespace Kepler.Nli.Engines.OxCompact

open OxI


/-- Pure-`Init` 6-element vector constructor (zero Mathlib `VecNotation` dependency). -/
def vec6 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

/-- Pure-`Init` 6D rational box (`OxI.QR` endpoints). -/
structure CBox6 where
  /-- Lower endpoint of the interval. -/
  lo : Fin 6 → QR
  /-- Upper endpoint of the interval. -/
  hi : Fin 6 → QR

/-- Exact midpoint of `[a, b]` in `OxI.QR`. -/
def qrMid (a b : QR) : QR :=
  if a.d == b.d then ⟨a.n + b.n, 2 * a.d + 1⟩ else (a.add b).mul dHalf

/-- Exact half-width (radius) of `[a, b]` in `OxI.QR`. -/
def qrRad (a b : QR) : QR :=
  if a.d == b.d then ⟨b.n - a.n, 2 * a.d + 1⟩ else (b.sub a).mul dHalf

/-- Check coordinatewise that the first box lies inside the second. -/
def boxSubB (bSub bSup : CBox6) : Bool :=
  (List.finRange 6).all fun i =>
    (bSup.lo i).le (bSub.lo i) && (bSub.hi i).le (bSup.hi i)

/-- Check that each box lower endpoint is at most its upper endpoint. -/
def boxValidB (lo hi : Fin 6 → QR) : Bool :=
  (List.finRange 6).all fun i => (lo i).le (hi i)

/-- Restrict the upper endpoint of the chosen coordinate at a split. -/
def boxSplitLeft (b : CBox6) (d : Fin 6) (c : QR) : CBox6 :=
  ⟨b.lo, fun i => if i = d then c else b.hi i⟩

/-- Restrict the lower endpoint of the chosen coordinate at a split. -/
def boxSplitRight (b : CBox6) (d : Fin 6) (c : QR) : CBox6 :=
  ⟨fun i => if i = d then c else b.lo i, b.hi⟩

end Kepler.Nli.Engines.OxCompact
