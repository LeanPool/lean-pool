/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core — Zero-Mathlib Pure-`Nat` 1st-Order Affine
Arithmetic (`AA1`) Direct Checker for `Wing_d2` (`-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂² > 0`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore`.
Zero `Int` in hot `AA6` kernel paths (pure-`Nat` sign-magnitude `AASN` + `Nat.shiftRight`
truncation-toward-zero + `Nat.add/sub/mul/div/ble/beq` + `casesOn`).
Zero `FlatJet56`, zero `SJet56` 21-entry Hessian, zero `NNode`/`Tree8`/`Block16` interpreter!

Key design:
1. Pure-`Nat` 1st-order affine form `AA6`: represents `v * 2^56 ≈ c + ∑_{i=0}^5 a_i u_i ± e`
   for `u_i ∈ [-1, 1]` using sign-magnitude `AASN` (avoiding non-primitive `Int` kernel overhead).
2. Algebraically simplified `oxD2WingTarget` (exact real identity when `lmMask 1=2=4=5=true`),
   with exact zero-rounding `aaScale2/3/4/Neg4`, tighter 6-mul `aaSqr`, fused `aaVarAndSqr`,
   and hoisted `y1dX1`.
3. Exact `aaSqrVar` for the 6 input squares `x_i = y_i^2` (halving quadratic error via `u_i^2 ∈ [0, 1]`).
4. Midpoint-tangent rational `aaInvPos` (`alpha = -4 / (l + h)^2`, zero `sqrt`, proved by `nlinarith`).
5. Internal recursive bisection fallback (`checkD2WingBoxAA1Depth`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 OxDebtCfg qrMid qrRad boxValidB boxSubB
  boxSplitLeft boxSplitRight)


/-! ## 1. Exact `2^56` Constants & Pure-`Nat` Sign-Magnitude `AASN` Primitives -/

/-- Numerical parameter for exact certificate evaluation for upstream entry `aaPS56`. -/
def aaPS56 : Nat := 72057594037927936
/-- Numerical parameter for exact certificate evaluation for upstream entry `aaPSSq56`. -/
def aaPSSq56 : Nat := 5192296858534827628530496329220096
/-- Numerical parameter for exact certificate evaluation for upstream entry `aaFourPSSq56`. -/
def aaFourPSSq56 : Nat := 20769187434139310514121985316880384
/-- Numerical parameter for exact certificate evaluation for upstream entry `aaFourPCube56`. -/
def aaFourPCube56 : Nat := 1496577676626844588240573268701473812127674924007424

/-- Pure-`Nat` sign-magnitude integer (zero `Int` overhead in Lean 4.37 kernel). -/
inductive AASN where
  | pos (n : Nat)
  | neg (n : Nat)

/-- Magnitude of a signed affine coefficient. -/
@[inline] def aaAbs (x : AASN) : Nat :=
  AASN.casesOn x (fun m => m) (fun m => m)

/-- Negate the signed affine coefficient. -/
@[inline] def aaSNeg (x : AASN) : AASN :=
  AASN.casesOn x (fun m => .neg m) (fun m => .pos m)

/-- Add two signed-magnitude coefficients exactly. -/
@[inline] def aaSAdd (x y : AASN) : AASN :=
  AASN.casesOn x
    (fun a => AASN.casesOn y
      (fun b => .pos (Nat.add a b))
      (fun b => Bool.casesOn (Nat.ble b a) (.neg (Nat.sub b a)) (.pos (Nat.sub a b))))
    (fun a => AASN.casesOn y
      (fun b => Bool.casesOn (Nat.ble a b) (.neg (Nat.sub a b)) (.pos (Nat.sub b a)))
      (fun b => .neg (Nat.add a b)))

/-- Subtract two signed-magnitude coefficients exactly. -/
@[inline] def aaSSub (x y : AASN) : AASN :=
  AASN.casesOn x
    (fun a => AASN.casesOn y
      (fun b => Bool.casesOn (Nat.ble b a) (.neg (Nat.sub b a)) (.pos (Nat.sub a b)))
      (fun b => .pos (Nat.add a b)))
    (fun a => AASN.casesOn y
      (fun b => .neg (Nat.add a b))
      (fun b => Bool.casesOn (Nat.ble a b) (.neg (Nat.sub a b)) (.pos (Nat.sub b a))))

/-- Multiply two signed-magnitude coefficients exactly. -/
@[inline] def aaSMul (x y : AASN) : AASN :=
  AASN.casesOn x
    (fun a => AASN.casesOn y (fun b => .pos (Nat.mul a b)) (fun b => .neg (Nat.mul a b)))
    (fun a => AASN.casesOn y (fun b => .neg (Nat.mul a b)) (fun b => .pos (Nat.mul a b)))

/-- Double a signed-magnitude coefficient. -/
@[inline] def aaSAdd2 (x : AASN) : AASN :=
  AASN.casesOn x (fun a => .pos (Nat.add a a)) (fun a => .neg (Nat.add a a))

/-- Triple a signed-magnitude coefficient. -/
@[inline] def aaSAdd3 (x : AASN) : AASN :=
  AASN.casesOn x (fun a => .pos (Nat.add a (Nat.add a a))) (fun a => .neg (Nat.add a (Nat.add a a)))

/-- Multiply a signed-magnitude coefficient by four. -/
@[inline] def aaSAdd4 (x : AASN) : AASN :=
  AASN.casesOn x (fun a => .pos (Nat.shiftLeft a 2)) (fun a => .neg (Nat.shiftLeft a 2))

/-- Multiply a signed-magnitude coefficient by negative four. -/
@[inline] def aaSNeg4 (x : AASN) : AASN :=
  AASN.casesOn x (fun a => .neg (Nat.shiftLeft a 2)) (fun a => .pos (Nat.shiftLeft a 2))

/-- Truncation toward zero of `x / 2^56` (error `< 1`, single `Nat.shiftRight`, zero `Nat.land`). -/
@[inline] def aaTrunc56 (x : AASN) : AASN :=
  AASN.casesOn x (fun m => .pos (Nat.shiftRight m 56)) (fun m => .neg (Nat.shiftRight m 56))

/-- Truncation toward zero of `x / 2^57` (error `< 1`). -/
@[inline] def aaTrunc57 (x : AASN) : AASN :=
  AASN.casesOn x (fun m => .pos (Nat.shiftRight m 57)) (fun m => .neg (Nat.shiftRight m 57))

/-- Multiply the signed coefficients and truncate toward zero at the fixed-point scale. -/
@[inline] def aaMulTrunc56 (x y : AASN) : AASN :=
  AASN.casesOn x
    (fun a => AASN.casesOn y
      (fun b => .pos (Nat.shiftRight (Nat.mul a b) 56))
      (fun b => .neg (Nat.shiftRight (Nat.mul a b) 56)))
    (fun a => AASN.casesOn y
      (fun b => .neg (Nat.shiftRight (Nat.mul a b) 56))
      (fun b => .pos (Nat.shiftRight (Nat.mul a b) 56)))

/-- Multiply by the negative natural-number factor and truncate toward zero. -/
@[inline] def aaMulNegNatTrunc56 (k : Nat) (x : AASN) : AASN :=
  AASN.casesOn x
    (fun a => .neg (Nat.shiftRight (Nat.mul k a) 56))
    (fun a => .pos (Nat.shiftRight (Nat.mul k a) 56))

/-- Add two products before truncating their sum at the fixed-point scale. -/
@[inline] def aaMulAddTrunc56 (xc yk yc xk : AASN) : AASN :=
  aaTrunc56 (aaSAdd (aaSMul xc yk) (aaSMul yc xk))

/-- Double the product before truncating at the fixed-point scale. -/
@[inline] def aaMul2Trunc56 (c ak : AASN) : AASN :=
  AASN.casesOn c
    (fun a => AASN.casesOn ak
      (fun b => .pos (Nat.shiftRight (Nat.mul (Nat.add a a) b) 56))
      (fun b => .neg (Nat.shiftRight (Nat.mul (Nat.add a a) b) 56)))
    (fun a => AASN.casesOn ak
      (fun b => .neg (Nat.shiftRight (Nat.mul (Nat.add a a) b) 56))
      (fun b => .pos (Nat.shiftRight (Nat.mul (Nat.add a a) b) 56)))

/-- Unconditional upper bound on `ceil(n / 2^56)`: `floor(n / 2^56) + 1` (error `< 2^-56`). -/
@[inline] def aaCeilShift56 (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n Nat.zero) (Nat.add (Nat.shiftRight n 56) (Nat.succ Nat.zero)) Nat.zero

/-- Natural-number division rounded up. -/
@[inline] def aaCeilDiv (a b : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add a b) (Nat.succ Nat.zero)) b

/-- Positive lower endpoint of a signed center minus the error allowance, if it exists. -/
@[inline] def aaSubPosOpt (c : AASN) (r : Nat) : Option Nat :=
  AASN.casesOn c
    (fun m => Bool.casesOn (Nat.ble (Nat.succ r) m) none (some (Nat.sub m r)))
    (fun _ => none)

/-! ## 2. 1st-Order Affine Form `AA6` -/

/-- `AA6`: represents `v * 2^56 ∈ c + ∑_{i=0}^5 a_i u_i + [-e, e]` for `u_i ∈ [-1, 1]`. -/
inductive AA6 where
  | const (c : AASN) (e : Nat)
  | aff   (c a0 a1 a2 a3 a4 a5 : AASN) (e : Nat)

/-- Tag-7 constants (matching `RestCompact.Flat56SoundBase` exact enclosures!). -/
def aa4Mm1Pi  : AA6 := .const (.pos 92854955965992574) 2788628890
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaGchi0`. -/
def aaGchi0   : AA6 := .const (.pos 70255459969707257) 5163203758
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaGchi1`. -/
def aaGchi1   : AA6 := .const (.pos 8968053966779887) 942291615
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaTwo`. -/
def aaTwo     : AA6 := .const (.pos (Nat.shiftLeft 2 56)) 0
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaThree`. -/
def aaThree   : AA6 := .const (.pos (Nat.shiftLeft 3 56)) 0
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaFour`. -/
def aaFour    : AA6 := .const (.pos (Nat.shiftLeft 4 56)) 0
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaNegFour`. -/
def aaNegFour : AA6 := .const (.neg (Nat.shiftLeft 4 56)) 0
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaNegHalf`. -/
def aaNegHalf : AA6 := .const (.neg (Nat.shiftLeft 1 55)) 0
/-- Expression evaluated by the six-variable affine arithmetic checker for upstream entry
`aaNegOne`. -/
def aaNegOne  : AA6 := .const (.neg aaPS56) 0

/-- The zero signed-magnitude coefficient. -/
@[inline] def aaZeroS : AASN := .pos Nat.zero

/-- Magnitude bound on the nonconstant part of the affine form. -/
@[inline] def aaRad (X : AA6) : Nat :=
  AA6.casesOn X
    (fun _ e => e)
    (fun _ a0 a1 a2 a3 a4 a5 e =>
      Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
        (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5)))))

/-- Test positivity after allowing for all affine coefficients and the remainder. -/
@[inline] def aaPosB (X : AA6) : Bool :=
  AA6.casesOn X
    (fun c e => AASN.casesOn c (fun m => Nat.ble (Nat.succ e) m) (fun _ => false))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      let r := Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
                 (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5))))
      AASN.casesOn c (fun m => Nat.ble (Nat.succ r) m) (fun _ => false))

/-- Pack a nonnegative rational as a constant affine enclosure. -/
def aaPackNatPos (n den : Nat) : AA6 :=
  let num := Nat.mul n aaPS56
  let q0 := Nat.div num den
  let r0 := Nat.mod num den
  .const (.pos q0) (Bool.casesOn (Nat.beq r0 Nat.zero) (Nat.succ Nat.zero) Nat.zero)

/-- Pack a nonpositive rational as a constant affine enclosure. -/
def aaPackNatNeg (n den : Nat) : AA6 :=
  let num := Nat.mul n aaPS56
  let q0 := Nat.div num den
  let r0 := Nat.mod num den
  .const (.neg q0) (Bool.casesOn (Nat.beq r0 Nat.zero) (Nat.succ Nat.zero) Nat.zero)

/-- Pack an exact rational with a fixed-point rounding error allowance. -/
def aaPackQR (q : QR) : AA6 :=
  let den := Nat.add q.d (Nat.succ Nat.zero)
  Int.casesOn q.n (fun n => aaPackNatPos n den) (fun n => aaPackNatNeg (Nat.succ n) den)

/-- Round an exact nonnegative rational up to the affine fixed-point grid. -/
def aaPackQRUp (q : QR) : Nat :=
  let den := Nat.add q.d (Nat.succ Nat.zero)
  Int.casesOn q.n
    (fun n => aaCeilDiv (Nat.shiftLeft n 56) den)
    (fun _ => Nat.zero)

/-- Construct a form with only one nonzero coordinate coefficient. -/
@[inline] def aaMkAxis (i : Nat) (c v : AASN) (e : Nat) : AA6 :=
  match i with
  | 0 => .aff c v aaZeroS aaZeroS aaZeroS aaZeroS aaZeroS e
  | 1 => .aff c aaZeroS v aaZeroS aaZeroS aaZeroS aaZeroS e
  | 2 => .aff c aaZeroS aaZeroS v aaZeroS aaZeroS aaZeroS e
  | 3 => .aff c aaZeroS aaZeroS aaZeroS v aaZeroS aaZeroS e
  | 4 => .aff c aaZeroS aaZeroS aaZeroS aaZeroS v aaZeroS e
  | _ => .aff c aaZeroS aaZeroS aaZeroS aaZeroS aaZeroS v e

/-- Enclose one coordinate with its midpoint and scaled half-width. -/
def aaVar (i : Nat) (lo hi : QR) : AA6 :=
  let mid := aaPackQR (qrMid lo hi)
  let w := AASN.pos (aaPackQRUp (qrRad lo hi))
  AA6.casesOn mid
    (fun c e => aaMkAxis i c w e)
    (fun c _ _ _ _ _ _ e => .const c e)

/-- Tight square for a single-variable leaf input `y_i = c + w*u_i ± e` using `u_i^2 ∈ [0, 1]`. -/
def aaSqrVar (i : Nat) (lo hi : QR) : AA6 :=
  AA6.casesOn (aaPackQR (qrMid lo hi))
    (fun c e =>
      let w := aaPackQRUp (qrRad lo hi)
      let w2 := Nat.mul w w
      let halfW2 := Nat.shiftRight w2 1
      let c2 := aaSAdd (aaTrunc56 (aaSMul c c)) (.pos (Nat.shiftRight w2 57))
      let lin := aaMul2Trunc56 c (.pos w)
      let err := Nat.add 3 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e) (Nat.add (Nat.mul 2 (Nat.mul w e)) (Nat.mul e e))))
                   (aaCeilShift56 halfW2))
      aaMkAxis i c2 lin err)
    (fun c _ _ _ _ _ _ e => .const c e)

/-- Fused `(y_i, y_i^2)` sharing one `qrMid`, `qrRad`, `aaPackQR`, and `aaPackQRUp` computation. -/
def aaVarAndSqr (i : Nat) (lo hi : QR) : AA6 × AA6 :=
  AA6.casesOn (aaPackQR (qrMid lo hi))
    (fun c e =>
      let w := aaPackQRUp (qrRad lo hi)
      let w2 := Nat.mul w w
      let halfW2 := Nat.shiftRight w2 1
      let c2 := aaSAdd (aaTrunc56 (aaSMul c c)) (.pos (Nat.shiftRight w2 57))
      let lin := aaMul2Trunc56 c (.pos w)
      let err := Nat.add 3 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e) (Nat.add (Nat.mul 2 (Nat.mul w e)) (Nat.mul e e))))
                   (aaCeilShift56 halfW2))
      (aaMkAxis i c (.pos w) e, aaMkAxis i c2 lin err))
    (fun c _ _ _ _ _ _ e => (.const c e, .const c e))

/-- Scale the affine form and remainder bound by two. -/
@[inline] def aaScale2 (X : AA6) : AA6 :=
  AA6.casesOn X
    (fun c e => .const (aaSAdd2 c) (Nat.add e e))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      .aff (aaSAdd2 c) (aaSAdd2 a0) (aaSAdd2 a1) (aaSAdd2 a2)
           (aaSAdd2 a3) (aaSAdd2 a4) (aaSAdd2 a5) (Nat.add e e))

/-- Scale the affine form and remainder bound by three. -/
@[inline] def aaScale3 (X : AA6) : AA6 :=
  AA6.casesOn X
    (fun c e => .const (aaSAdd3 c) (Nat.add e (Nat.add e e)))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      .aff (aaSAdd3 c) (aaSAdd3 a0) (aaSAdd3 a1) (aaSAdd3 a2)
           (aaSAdd3 a3) (aaSAdd3 a4) (aaSAdd3 a5) (Nat.add e (Nat.add e e)))

/-- Scale the affine form and remainder bound by four. -/
@[inline] def aaScale4 (X : AA6) : AA6 :=
  AA6.casesOn X
    (fun c e => .const (aaSAdd4 c) (Nat.shiftLeft e 2))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      .aff (aaSAdd4 c) (aaSAdd4 a0) (aaSAdd4 a1) (aaSAdd4 a2)
           (aaSAdd4 a3) (aaSAdd4 a4) (aaSAdd4 a5) (Nat.shiftLeft e 2))

/-- Negate the affine form scaled by four, keeping a nonnegative error radius. -/
@[inline] def aaScaleNeg4 (X : AA6) : AA6 :=
  AA6.casesOn X
    (fun c e => .const (aaSNeg4 c) (Nat.shiftLeft e 2))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      .aff (aaSNeg4 c) (aaSNeg4 a0) (aaSNeg4 a1) (aaSNeg4 a2)
           (aaSNeg4 a3) (aaSNeg4 a4) (aaSNeg4 a5) (Nat.shiftLeft e 2))

/-- Add two affine forms and add their remainder bounds. -/
@[inline] def aaAdd (X Y : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      AA6.casesOn Y
        (fun yc ye => .const (aaSAdd xc yc) (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye => .aff (aaSAdd xc yc) y0 y1 y2 y3 y4 y5 (Nat.add xe ye)))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      AA6.casesOn Y
        (fun yc ye => .aff (aaSAdd xc yc) x0 x1 x2 x3 x4 x5 (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          .aff (aaSAdd xc yc)
            (aaSAdd x0 y0) (aaSAdd x1 y1) (aaSAdd x2 y2)
            (aaSAdd x3 y3) (aaSAdd x4 y4) (aaSAdd x5 y5)
            (Nat.add xe ye)))

/-- Subtract two affine forms and add their remainder bounds. -/
@[inline] def aaSub (X Y : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      AA6.casesOn Y
        (fun yc ye => .const (aaSSub xc yc) (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          .aff (aaSSub xc yc)
            (aaSNeg y0) (aaSNeg y1) (aaSNeg y2)
            (aaSNeg y3) (aaSNeg y4) (aaSNeg y5)
            (Nat.add xe ye)))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      AA6.casesOn Y
        (fun yc ye => .aff (aaSSub xc yc) x0 x1 x2 x3 x4 x5 (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          .aff (aaSSub xc yc)
            (aaSSub x0 y0) (aaSSub x1 y1) (aaSSub x2 y2)
            (aaSSub x3 y3) (aaSSub x4 y4) (aaSSub x5 y5)
            (Nat.add xe ye)))

/-- Enclose the product of two constant affine forms. -/
@[inline] def aaMulCC (xc : AASN) (xe : Nat) (yc : AASN) (ye : Nat) : AA6 :=
  let c := aaMulTrunc56 xc yc
  let nl := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe)) (Nat.mul xe ye)
  .const c (Nat.add 1 (aaCeilShift56 nl))

/-- Enclose the product of a constant and a nonconstant affine form. -/
@[inline] def aaMulCA (kc : AASN) (ke : Nat)
    (yc y0 y1 y2 y3 y4 y5 : AASN) (ye : Nat) : AA6 :=
  let c := aaMulTrunc56 kc yc
  let a0 := aaMulTrunc56 kc y0
  let a1 := aaMulTrunc56 kc y1
  let a2 := aaMulTrunc56 kc y2
  let a3 := aaMulTrunc56 kc y3
  let a4 := aaMulTrunc56 kc y4
  let a5 := aaMulTrunc56 kc y5
  let ry := Nat.add ye (Nat.add (Nat.add (aaAbs y0) (aaAbs y1))
              (Nat.add (Nat.add (aaAbs y2) (aaAbs y3)) (Nat.add (aaAbs y4) (aaAbs y5))))
  let nl := Nat.add (Nat.mul (aaAbs kc) ye) (Nat.mul ke (Nat.add (aaAbs yc) ry))
  .aff c a0 a1 a2 a3 a4 a5 (Nat.add 7 (aaCeilShift56 nl))

/-- Enclose the affine product with the nonlinear terms absorbed into the remainder. -/
def aaMul (X Y : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      AA6.casesOn Y
        (fun yc ye => aaMulCC xc xe yc ye)
        (fun yc y0 y1 y2 y3 y4 y5 ye => aaMulCA xc xe yc y0 y1 y2 y3 y4 y5 ye))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      AA6.casesOn Y
        (fun yc ye => aaMulCA yc ye xc x0 x1 x2 x3 x4 x5 xe)
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          let c := aaMulTrunc56 xc yc
          let a0 := aaMulAddTrunc56 xc y0 yc x0
          let a1 := aaMulAddTrunc56 xc y1 yc x1
          let a2 := aaMulAddTrunc56 xc y2 yc x2
          let a3 := aaMulAddTrunc56 xc y3 yc x3
          let a4 := aaMulAddTrunc56 xc y4 yc x4
          let a5 := aaMulAddTrunc56 xc y5 yc x5
          let rx := Nat.add xe (Nat.add (Nat.add (aaAbs x0) (aaAbs x1))
                      (Nat.add (Nat.add (aaAbs x2) (aaAbs x3)) (Nat.add (aaAbs x4) (aaAbs x5))))
          let ry := Nat.add ye (Nat.add (Nat.add (aaAbs y0) (aaAbs y1))
                      (Nat.add (Nat.add (aaAbs y2) (aaAbs y3)) (Nat.add (aaAbs y4) (aaAbs y5))))
          let nl := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe)) (Nat.mul rx ry)
          .aff c a0 a1 a2 a3 a4 a5 (Nat.add 7 (aaCeilShift56 nl))))

/-- Tight 6-mul square using `(∑ a_i u_i)^2 ∈ [0, (∑ |a_i|)^2]` (halves quadratic error). -/
def aaSqr (X : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      let c := aaMulTrunc56 xc xc
      let nl := Nat.add (Nat.mul (Nat.mul 2 (aaAbs xc)) xe) (Nat.mul xe xe)
      .const c (Nat.add 1 (aaCeilShift56 nl)))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      let rlin := Nat.add (Nat.add (aaAbs x0) (aaAbs x1))
                    (Nat.add (Nat.add (aaAbs x2) (aaAbs x3)) (Nat.add (aaAbs x4) (aaAbs x5)))
      let rlin2 := Nat.mul rlin rlin
      let halfRlin2 := Nat.shiftRight rlin2 1
      let c := aaSAdd (.pos (Nat.shiftRight (Nat.mul (aaAbs xc) (aaAbs xc)) 56))
                      (.pos (Nat.shiftRight rlin2 57))
      let a0 := aaMul2Trunc56 xc x0
      let a1 := aaMul2Trunc56 xc x1
      let a2 := aaMul2Trunc56 xc x2
      let a3 := aaMul2Trunc56 xc x3
      let a4 := aaMul2Trunc56 xc x4
      let a5 := aaMul2Trunc56 xc x5
      let nl := Nat.add (Nat.mul (Nat.mul 2 (aaAbs xc)) xe)
                  (Nat.add (Nat.mul (Nat.mul 2 rlin) xe) (Nat.mul xe xe))
      .aff c a0 a1 a2 a3 a4 a5 (Nat.add 8 (Nat.add (aaCeilShift56 nl) (aaCeilShift56 halfRlin2))))

/-- Midpoint-tangent rational `1/X` on `[l, h]` with `l > 0` (slope `-ceil(4*2^168 / (l+h)^2)`). -/
def aaInvPos (X : AA6) : Option AA6 :=
  AA6.casesOn X
    (fun c e =>
      Option.casesOn (aaSubPosOpt c e) none fun l =>
      let h := Nat.add l (Nat.add e e)
      let lo := Nat.div aaPSSq56 h
      let hi := aaCeilDiv aaPSSq56 l
      let mid := Nat.shiftRight (Nat.add lo hi) 1
      some (.const (.pos mid) (Nat.sub hi mid)))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      let rad := Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
                   (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5))))
      Option.casesOn (aaSubPosOpt c rad) none fun l =>
      let h := Nat.add l (Nat.add rad rad)
      let lh := Nat.add l h
      let lh2 := Nat.mul lh lh
      let aNeg := aaCeilDiv aaFourPCube56 lh2
      let gLo := Nat.div aaFourPSSq56 lh
      let glHi := Nat.add (aaCeilDiv aaPSSq56 l) (aaCeilShift56 (Nat.mul aNeg l))
      let ghHi := Nat.add (aaCeilDiv aaPSSq56 h) (aaCeilShift56 (Nat.mul aNeg h))
      let gHi := Bool.casesOn (Nat.ble glHi ghHi) glHi ghHi
      let mid := Nat.shiftRight (Nat.add gLo gHi) 1
      let eInv := Nat.sub gHi mid
      let c1 := aaSAdd (.pos mid) (aaMulNegNatTrunc56 aNeg c)
      let b0 := aaMulNegNatTrunc56 aNeg a0
      let b1 := aaMulNegNatTrunc56 aNeg a1
      let b2 := aaMulNegNatTrunc56 aNeg a2
      let b3 := aaMulNegNatTrunc56 aNeg a3
      let b4 := aaMulNegNatTrunc56 aNeg a4
      let b5 := aaMulNegNatTrunc56 aNeg a5
      let ea := Nat.add (Nat.add eInv 7) (aaCeilShift56 (Nat.mul aNeg e))
      some (.aff c1 b0 b1 b2 b3 b4 b5 ea))

/-! ## 3. Pre-Packed `WingAA1Cfg` & Direct `oxD2WingTarget` Evaluator -/

/-- Rational coefficients and cutoff choices for the Ox3q1h wing bound. -/
structure WingAA1Cfg where
  /-- Choose the low-edge weight formula on the first spine edge. -/
  lm0 : Bool
  /-- Choose the low-edge weight formula on the opposite spine edge. -/
  lm3 : Bool
  /-- All four wing edges use the low-edge weight formula. -/
  lmWingsOk : Bool
  /-- Constant coefficient of the cutoff term after scaling by the negative score weight. -/
  ng0 : AA6
  /-- Linear coefficient of the cutoff term after scaling by the negative score weight. -/
  dc1 : AA6
  /-- Twice the scaled linear cutoff coefficient. -/
  twoDc1 : AA6
  /-- Scaled four-times-mm1-over-π coefficient from the dihedral score. -/
  cm : AA6
  /-- Constant offset converted from the rational certificate configuration. -/
  cB : AA6
  /-- Scaled cutoff constant with the configured offset added. -/
  ng0B : AA6
  /-- Scaled dihedral coefficient with the configured offset added. -/
  cmB : AA6
  /-- Volume coefficient for the selected full or half score. -/
  cVol : AA6

/-- Prepare fixed-point affine coefficients from the rational wing parameters. -/
def packWingAA1Cfg (cfg : OxDebtCfg) : WingAA1Cfg :=
  let negG := Bool.casesOn cfg.gHalf aaNegOne aaNegHalf
  let ng0 := aaMul aaGchi0 negG
  let dc1 := aaMul aaGchi1 negG
  let twoDc1 := aaAdd dc1 dc1
  let cm := aaMul aa4Mm1Pi negG
  let cB := aaPackQR cfg.cB
  let ng0B := aaAdd ng0 cB
  let cmB := aaAdd cm cB
  let cVol := aaPackQR (Bool.casesOn cfg.gHalf ⟨1, 11⟩ ⟨1, 23⟩)
  let ok := cfg.lmMask 1 && cfg.lmMask 2 && cfg.lmMask 4 && cfg.lmMask 5
  ⟨cfg.lmMask 0, cfg.lmMask 3, ok, ng0, dc1, twoDc1, cm, cB, ng0B, cmB, cVol⟩

/-- Direct 0-`NNode`, 0-`Tree8`, 0-Hessian pure-`Nat` `AA1` evaluator for `oxD2WingTarget cfg`. -/
noncomputable def evalD2WingAA1 (p : WingAA1Cfg) (b : CBox6) : Option AA6 :=
  let yx0 := aaVarAndSqr 0 (b.lo 0) (b.hi 0); let y0 := yx0.1; let x0 := yx0.2
  let yx1 := aaVarAndSqr 1 (b.lo 1) (b.hi 1); let y1 := yx1.1; let x1 := yx1.2
  let yx2 := aaVarAndSqr 2 (b.lo 2) (b.hi 2); let y2 := yx2.1; let x2 := yx2.2
  let yx3 := aaVarAndSqr 3 (b.lo 3) (b.hi 3); let y3 := yx3.1; let x3 := yx3.2
  let yx4 := aaVarAndSqr 4 (b.lo 4) (b.hi 4); let y4 := yx4.1; let x4 := yx4.2
  let yx5 := aaVarAndSqr 5 (b.lo 5) (b.hi 5); let y5 := yx5.1; let x5 := yx5.2
  -- Delta
  let t18 := aaSub (aaAdd x1 x2) x3
  let t22 := aaSub (aaAdd x0 x2) x4
  let t25 := aaAdd x0 x1
  let t26 := aaSub t25 x5
  let d31 := aaMul (aaScale4 x0) (aaMul x1 x2)
  let D := aaAdd (aaSub (aaSub (aaSub d31 (aaMul x0 (aaSqr t18)))
                               (aaMul x1 (aaSqr t22)))
                        (aaMul x2 (aaSqr t26)))
                 (aaMul (aaMul t18 t22) t26)
  let S := aaAdd (aaAdd t25 x2) (aaAdd (aaAdd x3 x4) x5)
  -- dX0..dX5
  let dX0 := aaAdd (aaMul (aaSub x5 x4) (aaSub x2 x1)) (aaMul x3 (aaSub (aaSub S (aaScale2 x3)) (aaScale3 x0)))
  let dX1 := aaAdd (aaMul (aaSub x3 x5) (aaSub x0 x2)) (aaMul x4 (aaSub (aaSub S (aaScale2 x4)) (aaScale3 x1)))
  let dX2 := aaAdd (aaMul (aaSub x3 x4) (aaSub x0 x1)) (aaMul x5 (aaSub (aaSub S (aaScale2 x5)) (aaScale3 x2)))
  let dX3 := aaAdd (aaMul (aaSub x4 x2) (aaSub x1 x5)) (aaMul x0 (aaSub (aaSub S (aaScale2 x0)) (aaScale3 x3)))
  let dX5 := aaAdd (aaMul (aaSub x3 x1) (aaSub x0 x4)) (aaMul x2 (aaSub (aaSub S (aaScale2 x2)) (aaScale3 x5)))
  -- Heron Ua = upsX(x1,x0,x5), Ub = upsX(x1,x2,x3)
  let abA := aaAdd y1 y0; let acA := aaAdd y1 y5; let bcA := aaAdd y0 y5
  let Ua := aaMul (aaMul (aaAdd abA y5) (aaSub abA y5)) (aaMul (aaSub acA y0) (aaSub bcA y1))
  let abB := aaAdd y1 y2; let acB := aaAdd y1 y3; let bcB := aaAdd y2 y3
  let Ub := aaMul (aaMul (aaAdd abB y3) (aaSub abB y3)) (aaMul (aaSub acB y2) (aaSub bcB y1))
  match aaInvPos Ua, aaInvPos Ub, aaInvPos D with
  | some invUa, some invUb, some invD =>
      let c1 := aaAdd p.ng0 (aaMul y1 p.dc1)
      let cm2_0 := Bool.casesOn p.lm0 (aaSub p.cmB (aaMul y0 p.twoDc1)) (aaSub p.ng0B (aaMul y0 p.dc1))
      let cd0 := Bool.casesOn p.lm0 (aaSub (aaMul p.cmB y1) (aaMul c1 y0)) (aaAdd (aaMul p.ng0 (aaSub y1 y0)) (aaMul p.cB y1))
      let cm2_2 := aaSub p.ng0 (aaMul y2 p.dc1)
      let cd2 := aaMul p.ng0 (aaSub y1 y2)
      let cm2_3 := Bool.casesOn p.lm3 (aaSub p.cm (aaMul y3 p.twoDc1)) (aaSub p.ng0 (aaMul y3 p.dc1))
      let cd3 := Bool.casesOn p.lm3 (aaSub (aaMul p.cm y1) (aaMul c1 y3)) (aaMul p.ng0 (aaSub y1 y3))
      let cm2_4 := aaSub p.ng0 (aaMul y4 p.dc1)
      let cd4 := aaMul p.ng0 (aaSub y1 y4)
      let cm2_5 := aaSub p.ng0 (aaMul y5 p.dc1)
      let cd5 := aaMul p.ng0 (aaSub y1 y5)
      let opp := aaMul cd4 y4
      let numA := aaAdd (aaMul (aaMul cd0 y0) dX2) (aaMul (aaMul cd5 y5) dX3)
      let termA := aaMul numA invUa
      let numB := aaAdd (aaMul (aaMul cd2 y2) dX0) (aaMul (aaMul cd3 y3) dX5)
      let termB := aaMul numB invUb
      let y1dX1 := aaMul y1 dX1
      let alg1 := aaAdd (aaMul y1dX1 p.cVol) (aaScale2 (aaSub (aaSub opp termA) termB))
      let twoY1 := aaScale2 y1
      let ddX0 := aaMul twoY1 (aaSub (aaAdd x3 x4) x5)
      let ddX1 := aaScaleNeg4 (aaMul y1 x4)
      let ddX2 := aaMul twoY1 (aaSub (aaAdd x5 x4) x3)
      let ddX3 := aaMul twoY1 (aaSub (aaAdd x0 x4) x2)
      let ddX5 := aaMul twoY1 (aaSub (aaAdd x2 x4) x0)
      let fourY1 := aaScale4 y1
      let dUa := aaMul fourY1 (aaSub (aaAdd x0 x5) x1)
      let dUb := aaMul fourY1 (aaSub (aaAdd x2 x3) x1)
      let mOpp := aaMul cm2_4 y4
      let mDnA := aaAdd (aaMul y0 (aaAdd (aaMul cm2_0 dX2) (aaMul cd0 ddX2)))
                        (aaMul y5 (aaAdd (aaMul cm2_5 dX3) (aaMul cd5 ddX3)))
      let mDnB := aaAdd (aaMul y2 (aaAdd (aaMul cm2_2 dX0) (aaMul cd2 ddX0)))
                        (aaMul y3 (aaAdd (aaMul cm2_3 dX5) (aaMul cd3 ddX5)))
      let mDTermA := aaMul (aaSub mDnA (aaMul termA dUa)) invUa
      let mDTermB := aaMul (aaSub mDnB (aaMul termB dUb)) invUb
      let mAlg1 := aaAdd (aaMul (aaAdd dX1 (aaMul y1 ddX1)) p.cVol)
                         (aaScale2 (aaSub (aaSub mOpp mDTermA) mDTermB))
      some (aaSub (aaMul alg1 (aaMul y1dX1 invD)) mAlg1)
  | _, _, _ => none

/-- Choose an index of a largest entry of the six-coordinate vector. -/
def maxIdx6 (m0 m1 m2 m3 m4 m5 : Nat) : Fin 6 :=
  let d1 : Fin 6 := if Nat.ble m0 m1 then 1 else 0
  let v1 := if Nat.ble m0 m1 then m1 else m0
  let d2 : Fin 6 := if Nat.ble v1 m2 then 2 else d1
  let v2 := if Nat.ble v1 m2 then m2 else v1
  let d3 : Fin 6 := if Nat.ble v2 m3 then 3 else d2
  let v3 := if Nat.ble v2 m3 then m3 else v2
  let d4 : Fin 6 := if Nat.ble v3 m4 then 4 else d3
  let v4 := if Nat.ble v3 m4 then m4 else v3
  if Nat.ble v4 m5 then 5 else d4

/-- Choose the largest affine slope, or the widest box coordinate when an affine enclosure is
unavailable. -/
def pickSplitDimAA (rOpt : Option AA6) (b : CBox6) : Fin 6 :=
  match rOpt with
  | some (.aff _ a0 a1 a2 a3 a4 a5 _) =>
      maxIdx6 (aaAbs a0) (aaAbs a1) (aaAbs a2) (aaAbs a3) (aaAbs a4) (aaAbs a5)
  | _ =>
      maxIdx6 (aaPackQRUp (qrRad (b.lo 0) (b.hi 0))) (aaPackQRUp (qrRad (b.lo 1) (b.hi 1)))
              (aaPackQRUp (qrRad (b.lo 2) (b.hi 2))) (aaPackQRUp (qrRad (b.lo 3) (b.hi 3)))
              (aaPackQRUp (qrRad (b.lo 4) (b.hi 4))) (aaPackQRUp (qrRad (b.lo 5) (b.hi 5)))

/-- Check positivity by affine arithmetic with at most the supplied subdivision depth. -/
noncomputable def checkD2WingBoxAA1Depth (p : WingAA1Cfg) : Nat → CBox6 → Bool
  | 0, b =>
      match evalD2WingAA1 p b with
      | some r => aaPosB r
      | none => false
  | d + 1, b =>
      let ro := evalD2WingAA1 p b
      match ro with
      | some r =>
          if aaPosB r then true
          else
            let dim := pickSplitDimAA ro b
            let mid := qrMid (b.lo dim) (b.hi dim)
            checkD2WingBoxAA1Depth p d (boxSplitLeft b dim mid) &&
            checkD2WingBoxAA1Depth p d (boxSplitRight b dim mid)
      | none =>
          let dim := pickSplitDimAA none b
          let mid := qrMid (b.lo dim) (b.hi dim)
          checkD2WingBoxAA1Depth p d (boxSplitLeft b dim mid) &&
          checkD2WingBoxAA1Depth p d (boxSplitRight b dim mid)

/-- Check the wing inequality on one terminal box using affine arithmetic. -/
noncomputable def checkD2WingLeafAA1 (p : WingAA1Cfg) (root : CBox6) (lf : LeafD2) : Bool :=
  let b : CBox6 := ⟨lf.lo, lf.hi⟩
  p.lmWingsOk &&
  boxSubB b root &&
  boxValidB lf.lo lf.hi &&
  checkD2WingBoxAA1Depth p 4 b

/-- Check each affine certificate in a batch of wing boxes. -/
noncomputable def checkD2WingBatchAA1 (cfg : OxDebtCfg) (root : CBox6) (leaves : List LeafD2) : Bool :=
  let p := packWingAA1Cfg cfg
  p.lmWingsOk && leaves.all (checkD2WingLeafAA1 p root)

theorem checkD2WingBatchAA1_append {cfg : OxDebtCfg} {root : CBox6} {l1 l2 : List LeafD2}
    (h1 : checkD2WingBatchAA1 cfg root l1 = true)
    (h2 : checkD2WingBatchAA1 cfg root l2 = true) :
    checkD2WingBatchAA1 cfg root (l1 ++ l2) = true := by
  unfold checkD2WingBatchAA1 at *
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1.1, by rw [List.all_append, h1.2, h2.2]; rfl⟩

/-! ## 4. Zero-Waste Flat-Coordinate Explicit `WingSplitTree` Checker -/

/-- Explicit pre-pruned binary split tree (zero wasted internal evaluations, zero `CBox6` closures). -/
inductive WingSplitTree where
  | leaf
  | node (dim : Nat) (mid : QR) (left right : WingSplitTree)

/-- Flat-coordinate pure-`Nat` `AA1` evaluator for `oxD2WingTarget cfg` (zero `CBox6` closures). -/
noncomputable def evalD2WingAA1Flat (p : WingAA1Cfg)
    (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Option AA6 :=
  let yx0 := aaVarAndSqr 0 l0 h0; let y0 := yx0.1; let x0 := yx0.2
  let yx1 := aaVarAndSqr 1 l1 h1; let y1 := yx1.1; let x1 := yx1.2
  let yx2 := aaVarAndSqr 2 l2 h2; let y2 := yx2.1; let x2 := yx2.2
  let yx3 := aaVarAndSqr 3 l3 h3; let y3 := yx3.1; let x3 := yx3.2
  let yx4 := aaVarAndSqr 4 l4 h4; let y4 := yx4.1; let x4 := yx4.2
  let yx5 := aaVarAndSqr 5 l5 h5; let y5 := yx5.1; let x5 := yx5.2
  let t18 := aaSub (aaAdd x1 x2) x3
  let t22 := aaSub (aaAdd x0 x2) x4
  let t25 := aaAdd x0 x1
  let t26 := aaSub t25 x5
  let d31 := aaMul (aaScale4 x0) (aaMul x1 x2)
  let D := aaAdd (aaSub (aaSub (aaSub d31 (aaMul x0 (aaSqr t18)))
                               (aaMul x1 (aaSqr t22)))
                        (aaMul x2 (aaSqr t26)))
                 (aaMul (aaMul t18 t22) t26)
  let S := aaAdd (aaAdd t25 x2) (aaAdd (aaAdd x3 x4) x5)
  let dX0 := aaAdd (aaMul (aaSub x5 x4) (aaSub x2 x1)) (aaMul x3 (aaSub (aaSub S (aaScale2 x3)) (aaScale3 x0)))
  let dX1 := aaAdd (aaMul (aaSub x3 x5) (aaSub x0 x2)) (aaMul x4 (aaSub (aaSub S (aaScale2 x4)) (aaScale3 x1)))
  let dX2 := aaAdd (aaMul (aaSub x3 x4) (aaSub x0 x1)) (aaMul x5 (aaSub (aaSub S (aaScale2 x5)) (aaScale3 x2)))
  let dX3 := aaAdd (aaMul (aaSub x4 x2) (aaSub x1 x5)) (aaMul x0 (aaSub (aaSub S (aaScale2 x0)) (aaScale3 x3)))
  let dX5 := aaAdd (aaMul (aaSub x3 x1) (aaSub x0 x4)) (aaMul x2 (aaSub (aaSub S (aaScale2 x2)) (aaScale3 x5)))
  let abA := aaAdd y1 y0; let acA := aaAdd y1 y5; let bcA := aaAdd y0 y5
  let Ua := aaMul (aaMul (aaAdd abA y5) (aaSub abA y5)) (aaMul (aaSub acA y0) (aaSub bcA y1))
  let abB := aaAdd y1 y2; let acB := aaAdd y1 y3; let bcB := aaAdd y2 y3
  let Ub := aaMul (aaMul (aaAdd abB y3) (aaSub abB y3)) (aaMul (aaSub acB y2) (aaSub bcB y1))
  match aaInvPos Ua, aaInvPos Ub, aaInvPos D with
  | some invUa, some invUb, some invD =>
      let c1 := aaAdd p.ng0 (aaMul y1 p.dc1)
      let cm2_0 := Bool.casesOn p.lm0 (aaSub p.cmB (aaMul y0 p.twoDc1)) (aaSub p.ng0B (aaMul y0 p.dc1))
      let cd0 := Bool.casesOn p.lm0 (aaSub (aaMul p.cmB y1) (aaMul c1 y0)) (aaAdd (aaMul p.ng0 (aaSub y1 y0)) (aaMul p.cB y1))
      let cm2_2 := aaSub p.ng0 (aaMul y2 p.dc1)
      let cd2 := aaMul p.ng0 (aaSub y1 y2)
      let cm2_3 := Bool.casesOn p.lm3 (aaSub p.cm (aaMul y3 p.twoDc1)) (aaSub p.ng0 (aaMul y3 p.dc1))
      let cd3 := Bool.casesOn p.lm3 (aaSub (aaMul p.cm y1) (aaMul c1 y3)) (aaMul p.ng0 (aaSub y1 y3))
      let cm2_4 := aaSub p.ng0 (aaMul y4 p.dc1)
      let cd4 := aaMul p.ng0 (aaSub y1 y4)
      let cm2_5 := aaSub p.ng0 (aaMul y5 p.dc1)
      let cd5 := aaMul p.ng0 (aaSub y1 y5)
      let opp := aaMul cd4 y4
      let numA := aaAdd (aaMul (aaMul cd0 y0) dX2) (aaMul (aaMul cd5 y5) dX3)
      let termA := aaMul numA invUa
      let numB := aaAdd (aaMul (aaMul cd2 y2) dX0) (aaMul (aaMul cd3 y3) dX5)
      let termB := aaMul numB invUb
      let y1dX1 := aaMul y1 dX1
      let alg1 := aaAdd (aaMul y1dX1 p.cVol) (aaScale2 (aaSub (aaSub opp termA) termB))
      let twoY1 := aaScale2 y1
      let ddX0 := aaMul twoY1 (aaSub (aaAdd x3 x4) x5)
      let ddX1 := aaScaleNeg4 (aaMul y1 x4)
      let ddX2 := aaMul twoY1 (aaSub (aaAdd x5 x4) x3)
      let ddX3 := aaMul twoY1 (aaSub (aaAdd x0 x4) x2)
      let ddX5 := aaMul twoY1 (aaSub (aaAdd x2 x4) x0)
      let fourY1 := aaScale4 y1
      let dUa := aaMul fourY1 (aaSub (aaAdd x0 x5) x1)
      let dUb := aaMul fourY1 (aaSub (aaAdd x2 x3) x1)
      let mOpp := aaMul cm2_4 y4
      let mDnA := aaAdd (aaMul y0 (aaAdd (aaMul cm2_0 dX2) (aaMul cd0 ddX2)))
                        (aaMul y5 (aaAdd (aaMul cm2_5 dX3) (aaMul cd5 ddX3)))
      let mDnB := aaAdd (aaMul y2 (aaAdd (aaMul cm2_2 dX0) (aaMul cd2 ddX0)))
                        (aaMul y3 (aaAdd (aaMul cm2_3 dX5) (aaMul cd3 ddX5)))
      let mDTermA := aaMul (aaSub mDnA (aaMul termA dUa)) invUa
      let mDTermB := aaMul (aaSub mDnB (aaMul termB dUb)) invUb
      let mAlg1 := aaAdd (aaMul (aaAdd dX1 (aaMul y1 ddX1)) p.cVol)
                         (aaScale2 (aaSub (aaSub mOpp mDTermA) mDTermB))
      some (aaSub (aaMul alg1 (aaMul y1dX1 invD)) mAlg1)
  | _, _, _ => none

/-- Replay the wing subdivision tree from the current certificate position. -/
noncomputable def checkD2WingTreeAux (p : WingAA1Cfg) :
    WingSplitTree → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → Bool
  | .leaf, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 =>
      Option.casesOn (evalD2WingAA1Flat p l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) false aaPosB
  | .node dim mid tl tr, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 =>
      match dim with
      | 0 => checkD2WingTreeAux p tl l0 l1 l2 l3 l4 l5 mid h1 h2 h3 h4 h5 &&
             checkD2WingTreeAux p tr mid l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 1 => checkD2WingTreeAux p tl l0 l1 l2 l3 l4 l5 h0 mid h2 h3 h4 h5 &&
             checkD2WingTreeAux p tr l0 mid l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 2 => checkD2WingTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 mid h3 h4 h5 &&
             checkD2WingTreeAux p tr l0 l1 mid l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 3 => checkD2WingTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 mid h4 h5 &&
             checkD2WingTreeAux p tr l0 l1 l2 mid l4 l5 h0 h1 h2 h3 h4 h5
      | 4 => checkD2WingTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 mid h5 &&
             checkD2WingTreeAux p tr l0 l1 l2 l3 mid l5 h0 h1 h2 h3 h4 h5
      | _ => checkD2WingTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 mid &&
             checkD2WingTreeAux p tr l0 l1 l2 l3 l4 mid h0 h1 h2 h3 h4 h5

/-- Check an affine proof of the wing bound by subdivision. -/
noncomputable def checkD2WingTree (cfg : OxDebtCfg) (t : WingSplitTree) (root : CBox6) : Bool :=
  let p := packWingAA1Cfg cfg
  p.lmWingsOk &&
  checkD2WingTreeAux p t
    (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5)
    (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)

end Kepler.Nli.OxCompact.Masters
