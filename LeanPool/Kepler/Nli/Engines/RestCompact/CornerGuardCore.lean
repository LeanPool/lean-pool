/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.RestCompact.CornerGuardCore — Zero-Mathlib Exact Single-Corner
& Ordering Guard Evaluator for `RestCompact`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus`
(pure `Init`, zero Mathlib, zero SphereKit).

Provides:
1. GCD-normalized exact rational arithmetic `QNorm` (`n / (d + 1)`) so degree-4
   polynomials (`rhoX - 8 * deltaX`, `x1*x2*x3 - c^2 * upsX`) never blow up
   denominators inside Lean's kernel `decide +kernel`.
2. `CornerGuardKind` covering ALL 6 single-corner monotone guards used across
   all 36 open `Rest + Tsk` debts (`rad2>2`, `rad2<2`, `eta126>1.34`,
   `eta126<1.34`, `eta126>sqrt2`, `eta135>1.34`).
3. `checkCornerGuardB` and `checkOrdGuardB` (`y_a < y_b`).

Soundness (`CornerGuardSound.lean`) connects `checkCornerGuardB` to landed
`Kepler.NliBanks5.HW_1..HW_6`, `nliRestFWGKMBZ`, and `eta_y^2` monotonicity.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6)


/-! ## 1. GCD-normalized pure-`Init` exact rationals `QNorm` -/

/-- Pure-`Init` rational `n / (d + 1)` kept reduced via `Nat.gcd`. -/
structure QNorm where
  /-- Signed numerator of the normalized rational. -/
  n : Int
  /-- Denominator minus one of the normalized rational. -/
  d : Nat
  deriving DecidableEq

namespace QNorm

/-- Normalize `num / den` (`den > 0`) by dividing by `Nat.gcd num.natAbs den`. -/
def mkRed (num : Int) (den : Nat) : QNorm :=
  let g := Nat.gcd num.natAbs den
  if g ≤ 1 then
    ⟨num, den - 1⟩
  else
    ⟨num / (g : Int), (den / g) - 1⟩

/-- Normalize a certificate rational by removing the common numerator and denominator factor. -/
def ofQR (q : QR) : QNorm :=
  mkRed q.n (q.d + 1)

/-- Embed an integer with denominator one. -/
def ofInt (k : Int) : QNorm :=
  ⟨k, 0⟩

/-- Add rationals and reduce the resulting numerator and denominator. -/
def add (a b : QNorm) : QNorm :=
  let da := a.d + 1
  let db := b.d + 1
  mkRed (a.n * (db : Int) + b.n * (da : Int)) (da * db)

/-- Subtract rationals and reduce the resulting numerator and denominator. -/
def sub (a b : QNorm) : QNorm :=
  let da := a.d + 1
  let db := b.d + 1
  mkRed (a.n * (db : Int) - b.n * (da : Int)) (da * db)

/-- Multiply rationals and reduce the resulting numerator and denominator. -/
def mul (a b : QNorm) : QNorm :=
  mkRed (a.n * b.n) ((a.d + 1) * (b.d + 1))

/-- Square the normalized rational. -/
def sq (a : QNorm) : QNorm :=
  mul a a

/-- `min 8 (q^2)` in exact rational arithmetic (matches `exact_x_hi` on `[2, sqrt 8]`). -/
def sqMin8 (q : QNorm) : QNorm :=
  let s := sq q
  if decide (8 * ((s.d + 1 : Nat) : Int) < s.n) then ⟨8, 0⟩ else s

/-- Test strict positivity from the signed numerator. -/
def isPos (a : QNorm) : Bool := decide (0 < a.n)
/-- Test strict negativity from the signed numerator. -/
def isNeg (a : QNorm) : Bool := decide (a.n < 0)

end QNorm

/-! ## 2. Exact Single-Corner Evaluators (`rhoX - 8 * deltaX` & `eta_y^2`) -/

/-- Exact rational evaluation of `H(x) = rhoX x1..x6 - 8 * deltaX x1..x6`. -/
def evalRhoSub8DeltaQ (x1 x2 x3 x4 x5 x6 : QNorm) : QNorm :=
  let p14 := x1.mul x4
  let p25 := x2.mul x5
  let p36 := x3.mul x6
  let c2 := QNorm.ofInt 2
  let c8 := QNorm.ofInt 8
  let s123 := (x1.add x2).add x3
  let s456 := (x4.add x5).add x6
  let sAll := s123.add s456
  let d1 := p14.mul ((sAll.sub (c2.mul x1)).sub (c2.mul x4))
  let d2 := p25.mul ((sAll.sub (c2.mul x2)).sub (c2.mul x5))
  let d3 := p36.mul ((sAll.sub (c2.mul x3)).sub (c2.mul x6))
  let t1 := (x2.mul x3).mul x4
  let t2 := (x1.mul x3).mul x5
  let t3 := (x1.mul x2).mul x6
  let t4 := (x4.mul x5).mul x6
  let delta := (((((d1.add d2).add d3).sub t1).sub t2).sub t3).sub t4
  let cross := ((p14.mul p25).add (p14.mul p36)).add (p25.mul p36)
  let sqs := ((p14.sq).add (p25.sq)).add (p36.sq)
  let rho := (c2.mul cross).sub sqs
  rho.sub (c8.mul delta)

/-- Exact rational evaluation of `xa*xb*xc - threshSq * upsX(xa, xb, xc)`. -/
def evalEta2DiffQ (xa xb xc threshSq : QNorm) : QNorm :=
  let c2 := QNorm.ofInt 2
  let pairSum := ((xa.mul xb).add (xa.mul xc)).add (xb.mul xc)
  let sqSum := ((xa.sq).add (xb.sq)).add (xc.sq)
  let ups := (c2.mul pairSum).sub sqSum
  ((xa.mul xb).mul xc).sub (threshSq.mul ups)

/-- Exact rational `1.34^2 = 4489 / 2500`. -/
def qEta134Sq : QNorm := ⟨4489, 2499⟩

/-- Exact rational `2 = 2 / 1`. -/
def qTwo : QNorm := ⟨2, 0⟩

/-! ## 3. Corner Guard & Ordering Guard Enumerations and Checkers -/

/-- All 6 single-corner monotone guards used across `Rest + Tsk`. -/
inductive CornerGuardKind where
  | rad2Gt2    -- `yOfX rad2X y > 2` (checked at `lo` corner via `HW_1..6`)
  | rad2Lt2    -- `yOfX rad2X y < 2` (checked at `hi` corner clamped to `8` via `HW_1..6`)
  | eta126Gt   -- `eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2` (checked at `lo` corner)
  | eta126Lt   -- `eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2` (checked at `hi` corner clamped to `8`)
  | eta126Gt2  -- `eta_y y1 y2 y6 ^ 2 > 2` (checked at `lo` corner)
  | eta135Gt   -- `eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2` (checked at `lo` corner)
  deriving DecidableEq

/-- Pure-`Init` single-corner guard check on box `b`. -/
def checkCornerGuardB (cg : CornerGuardKind) (b : CBox6) : Bool :=
  match cg with
  | .rad2Gt2 =>
      let x0 := (QNorm.ofQR (b.lo 0)).sq
      let x1 := (QNorm.ofQR (b.lo 1)).sq
      let x2 := (QNorm.ofQR (b.lo 2)).sq
      let x3 := (QNorm.ofQR (b.lo 3)).sq
      let x4 := (QNorm.ofQR (b.lo 4)).sq
      let x5 := (QNorm.ofQR (b.lo 5)).sq
      (evalRhoSub8DeltaQ x0 x1 x2 x3 x4 x5).isPos
  | .rad2Lt2 =>
      let x0 := (QNorm.ofQR (b.hi 0)).sqMin8
      let x1 := (QNorm.ofQR (b.hi 1)).sqMin8
      let x2 := (QNorm.ofQR (b.hi 2)).sqMin8
      let x3 := (QNorm.ofQR (b.hi 3)).sqMin8
      let x4 := (QNorm.ofQR (b.hi 4)).sqMin8
      let x5 := (QNorm.ofQR (b.hi 5)).sqMin8
      (evalRhoSub8DeltaQ x0 x1 x2 x3 x4 x5).isNeg
  | .eta126Gt =>
      let xa := (QNorm.ofQR (b.lo 0)).sq
      let xb := (QNorm.ofQR (b.lo 1)).sq
      let xc := (QNorm.ofQR (b.lo 5)).sq
      (evalEta2DiffQ xa xb xc qEta134Sq).isPos
  | .eta126Lt =>
      let xa := (QNorm.ofQR (b.hi 0)).sqMin8
      let xb := (QNorm.ofQR (b.hi 1)).sqMin8
      let xc := (QNorm.ofQR (b.hi 5)).sqMin8
      (evalEta2DiffQ xa xb xc qEta134Sq).isNeg
  | .eta126Gt2 =>
      let xa := (QNorm.ofQR (b.lo 0)).sq
      let xb := (QNorm.ofQR (b.lo 1)).sq
      let xc := (QNorm.ofQR (b.lo 5)).sq
      (evalEta2DiffQ xa xb xc qTwo).isPos
  | .eta135Gt =>
      let xa := (QNorm.ofQR (b.lo 0)).sq
      let xb := (QNorm.ofQR (b.lo 2)).sq
      let xc := (QNorm.ofQR (b.lo 4)).sq
      (evalEta2DiffQ xa xb xc qEta134Sq).isPos

/-- Pure-`Init` check that `y a < y b` holds strictly on box `b` (via `b.hi a < b.lo b`). -/
def checkOrdGuardB (a b : Fin 6) (cur : CBox6) : Bool :=
  (cur.hi a).lt (cur.lo b)

end Kepler.Nli.Engines.RestCompact
