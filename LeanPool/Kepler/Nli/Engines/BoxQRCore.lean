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
structure QR where
  n : Int
  d : Nat
  deriving DecidableEq, Repr

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:46
def QR.add (a b : QR) : QR :=
  ⟨a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:49
def QR.sub (a b : QR) : QR :=
  ⟨a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:52
def QR.neg (a : QR) : QR := ⟨-a.n, a.d⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:54
def QR.mul (a b : QR) : QR := ⟨a.n * b.n, (a.d + 1) * (b.d + 1) - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:57
def QR.inv (a : QR) : QR :=
  if a.n = 0 then ⟨0, 0⟩
  else if a.n < 0 then ⟨-((a.d : Int) + 1), a.n.natAbs - 1⟩
  else ⟨(a.d : Int) + 1, a.n.natAbs - 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:63
def QR.le (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:67
def QR.lt (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) < b.n * ((a.d : Int) + 1))

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:70
def QR.max (a b : QR) : QR := if a.le b then b else a

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:72
def QR.min (a b : QR) : QR := if a.le b then a else b

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:75
def QR.floor (a : QR) : Int := Int.ediv a.n ((a.d : Int) + 1)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:78
def QR.ceil (a : QR) : Int := -Int.ediv (-a.n) ((a.d : Int) + 1)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:264
structure QI where
  lo : QR
  hi : QR
  deriving DecidableEq, Repr

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:272
def QI.const (q : QR) : QI := ⟨q, q⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:274
def QI.add (I J : QI) : QI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:276
def QI.neg (I : QI) : QI := ⟨I.hi.neg, I.lo.neg⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:278
def QI.sub (I J : QI) : QI := I.add J.neg

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:280
def QI.mul (I J : QI) : QI :=
  ⟨QR.min (QR.min (I.lo.mul J.lo) (I.lo.mul J.hi))
     (QR.min (I.hi.mul J.lo) (I.hi.mul J.hi)),
   QR.max (QR.max (I.lo.mul J.lo) (I.lo.mul J.hi))
     (QR.max (I.hi.mul J.lo) (I.hi.mul J.hi))⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:286
def QI.inv (I : QI) : QI := ⟨QR.min I.lo.inv I.hi.inv, QR.max I.lo.inv I.hi.inv⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:288
def QI.scale (q : QR) (I : QI) : QI := (QI.const q).mul I

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:291
def QI.iabs (I : QI) : QR := QR.max I.hi I.lo.neg

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:472
def dTwo : QR := ⟨2, 0⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:473
def dHalf : QR := ⟨1, 1⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:474
def dZero : QR := ⟨0, 0⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:475
def dOne : QR := ⟨1, 0⟩

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:40
structure Jet (n : Nat) where
  v : QI
  g : Fin n → QI
  e : Fin n → Fin n → QI

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:47
def Jet.eL {n : Nat} (X : Jet n) (i j : Fin n) : QI :=
  if _ : j ≤ i then X.e i j else X.e j i

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:50
structure NNode (n : Nat) where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  p1 : QR
  p2 : QR
  p3 : QR
  n0 : Nat
  n1 : Nat
  lit : Jet n

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:90
def nthOptG {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOptG xs n

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:95
def idxGetG {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOptG prev (prev.length - 1 - i)

-- Kepler/Text/TaylorCert/PackedRule.lean:91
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
  lo : Fin 6 → QR
  hi : Fin 6 → QR

/-- Exact midpoint of `[a, b]` in `OxI.QR`. -/
def qrMid (a b : QR) : QR :=
  if a.d == b.d then ⟨a.n + b.n, 2 * a.d + 1⟩ else (a.add b).mul dHalf

/-- Exact half-width (radius) of `[a, b]` in `OxI.QR`. -/
def qrRad (a b : QR) : QR :=
  if a.d == b.d then ⟨b.n - a.n, 2 * a.d + 1⟩ else (b.sub a).mul dHalf

def boxSubB (bSub bSup : CBox6) : Bool :=
  (List.finRange 6).all fun i =>
    (bSup.lo i).le (bSub.lo i) && (bSub.hi i).le (bSup.hi i)

def boxValidB (lo hi : Fin 6 → QR) : Bool :=
  (List.finRange 6).all fun i => (lo i).le (hi i)

def boxSplitLeft (b : CBox6) (d : Fin 6) (c : QR) : CBox6 :=
  ⟨b.lo, fun i => if i = d then c else b.hi i⟩

def boxSplitRight (b : CBox6) (d : Fin 6) (c : QR) : CBox6 :=
  ⟨fun i => if i = d then c else b.lo i, b.hi⟩

end Kepler.Nli.Engines.OxCompact
