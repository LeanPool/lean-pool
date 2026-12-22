/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf — Zero-Mathlib Pure-`Nat` Leaf Evaluators.

Pure-`Nat` sign-magnitude (`SN`) implementations of `sCheckDualChol56`, `sCheckQuadCert56`,
and `sCheckMonoDir56` operating directly on `SBox56` and `SJet56` (ZERO `sJetToFlatJet6`,
ZERO `Int`, ZERO `List.finRange 6` foldls, single-pass symmetric off-diagonal & `Nat.shiftRight`).
Kernel-specialized with direct `SN.casesOn` / `Bool.casesOn` / `SI.casesOn` / `SJet56.casesOn` /
`Option.casesOn` and `Nat.zero` / `Nat.succ Nat.zero` (zero `*.match_*` or `OfNat` overhead).

Soundness is proved in `Kepler.Nli.Engines.LpCompact.FlatCoreNatLeafEq` and wired into
`Kepler.Nli.Engines.LpCompact.FlatCoreSound` and `Kepler.Nli.Engines.RestCompact.Flat56Sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact


/-- Packed zero vector for the natural-number interval leaf. -/
def sVecZeroN : SVec6 := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩

/-! ## 1. Pure-`Nat` Sign-Magnitude Integer `SN` -/

/-- Signed magnitude used in the natural-number implementation of the leaf checker. -/
inductive SN where
  | pos (n : Nat)
  | neg (n : Nat)

/-- Zero in the signed-magnitude representation. -/
@[inline] def snZero : SN := .pos Nat.zero

/-- Add two signed magnitudes with exact cancellation. -/
def snAdd (x y : SN) : SN :=
  SN.casesOn x
    (fun a => SN.casesOn y
      (fun b => .pos (Nat.add a b))
      (fun b => Bool.casesOn (Nat.ble b a) (.neg (Nat.sub b a)) (.pos (Nat.sub a b))))
    (fun a => SN.casesOn y
      (fun b => Bool.casesOn (Nat.ble a b) (.neg (Nat.sub a b)) (.pos (Nat.sub b a)))
      (fun b => .neg (Nat.add a b)))

/-- Subtract two signed magnitudes with exact cancellation. -/
def snSub (x y : SN) : SN :=
  SN.casesOn x
    (fun a => SN.casesOn y
      (fun b => Bool.casesOn (Nat.ble b a) (.neg (Nat.sub b a)) (.pos (Nat.sub a b)))
      (fun b => .pos (Nat.add a b)))
    (fun a => SN.casesOn y
      (fun b => .neg (Nat.add a b))
      (fun b => Bool.casesOn (Nat.ble a b) (.neg (Nat.sub a b)) (.pos (Nat.sub b a))))

/-- Multiply signed magnitudes by combining their signs and magnitudes. -/
def snMul (x y : SN) : SN :=
  SN.casesOn x
    (fun a => SN.casesOn y (fun b => .pos (Nat.mul a b)) (fun b => .neg (Nat.mul a b)))
    (fun a => SN.casesOn y (fun b => .neg (Nat.mul a b)) (fun b => .pos (Nat.mul a b)))

/-- Multiply a signed magnitude by a natural scaling factor. -/
def snMulNat (x : SN) (k : Nat) : SN :=
  SN.casesOn x (fun a => .pos (Nat.mul a k)) (fun a => .neg (Nat.mul a k))

/-- Extract the magnitude of the signed value. -/
@[inline] def snAbs (x : SN) : Nat :=
  SN.casesOn x (fun a => a) (fun a => a)

/-- Floor division `floor(x / d)` for `d > 0`. -/
def snFloorDivPos (x : SN) (d : Nat) : SN :=
  SN.casesOn x
    (fun a => .pos (Nat.div a d))
    (fun a =>
      let q := Nat.div a d
      Bool.casesOn (Nat.beq (Nat.mod a d) Nat.zero) (.neg (Nat.add q (Nat.succ Nat.zero))) (.neg q))

/-- Floor division by `2^56`. -/
def snFloorShift56 (x : SN) : SN :=
  SN.casesOn x
    (fun a => .pos (Nat.shiftRight a 56))
    (fun a =>
      let q := Nat.shiftRight a 56
      Bool.casesOn (Nat.beq (Nat.land a 72057594037927935) Nat.zero) (.neg (Nat.add q (Nat.succ Nat.zero))) (.neg q))

/-- Simultaneous `(floor(x / 2^28), ceil(x / 2^28))` in ONE shift. -/
def snFloorCeil28 (x : SN) : SN × SN :=
  SN.casesOn x
    (fun a =>
      let q := Nat.shiftRight a 28
      Bool.casesOn (Nat.beq (Nat.land a 268435455) Nat.zero) (.pos q, .pos (Nat.add q (Nat.succ Nat.zero))) (.pos q, .pos q))
    (fun a =>
      let q := Nat.shiftRight a 28
      Bool.casesOn (Nat.beq (Nat.land a 268435455) Nat.zero) (.neg (Nat.add q (Nat.succ Nat.zero)), .neg q) (.neg q, .neg q))

/-- Simultaneous `(floor(x / 2^56), ceil(x / 2^56))` in ONE shift. -/
def snFloorCeil56 (x : SN) : SN × SN :=
  SN.casesOn x
    (fun a =>
      let q := Nat.shiftRight a 56
      Bool.casesOn (Nat.beq (Nat.land a 72057594037927935) Nat.zero) (.pos q, .pos (Nat.add q (Nat.succ Nat.zero))) (.pos q, .pos q))
    (fun a =>
      let q := Nat.shiftRight a 56
      Bool.casesOn (Nat.beq (Nat.land a 72057594037927935) Nat.zero) (.neg (Nat.add q (Nat.succ Nat.zero)), .neg q) (.neg q, .neg q))

/-- `max 0 (a - b)` as `Nat`. -/
@[inline] def snSubPos (a b : SN) : Nat :=
  SN.casesOn (snSub a b) (fun n => n) (fun _ => Nat.zero)

/-- `max 0 (max (target - sLo) (sHi - target))` as `Nat`. -/
def snBracketRes (target sLo sHi : SN) : Nat :=
  let d1 := snSubPos target sLo
  let d2 := snSubPos sHi target
  Bool.casesOn (Nat.ble d1 d2) d1 d2

/-- Round division of natural magnitudes upward. -/
@[inline] def snNatCeilDiv (a b : Nat) : Nat :=
  Bool.casesOn (Nat.beq a Nat.zero) (Nat.div (Nat.add (Nat.sub a (Nat.succ Nat.zero)) b) b) Nat.zero

/-- Round upward after division by two to the power 56. -/
@[inline] def snNatCeilShift56 (a : Nat) : Nat :=
  Bool.casesOn (Nat.beq a Nat.zero) (Nat.add (Nat.shiftRight (Nat.sub a (Nat.succ Nat.zero)) 56) (Nat.succ Nat.zero)) Nat.zero

/-- Round upward after division by two to the power 113. -/
@[inline] def snNatCeilShift113 (a : Nat) : Nat :=
  Bool.casesOn (Nat.beq a Nat.zero) (Nat.add (Nat.shiftRight (Nat.sub a (Nat.succ Nat.zero)) 113) (Nat.succ Nat.zero)) Nat.zero

/-- Extract the lower interval endpoint as a signed magnitude. -/
@[inline] def siLoSN (I : SI) : SN :=
  SI.casesOn I (.pos Nat.zero) (fun a _ => .pos a) (fun a _ => .neg a) (fun a _ => .neg a)

/-- Exact `(floor((lo + hi)/2), max (m - lo) (hi - m))` directly on `SI`. -/
def siMidRad (I : SI) : SN × Nat :=
  SI.casesOn I (.pos Nat.zero, Nat.zero)
    (fun a b =>
      let m := Nat.shiftRight (Nat.add a b) (Nat.succ Nat.zero)
      let r := Nat.shiftRight (Nat.add (Nat.sub b a) (Nat.succ Nat.zero)) (Nat.succ Nat.zero)
      (.pos m, r))
    (fun a b =>
      let m := Nat.shiftRight (Nat.add (Nat.add a b) (Nat.succ Nat.zero)) (Nat.succ Nat.zero)
      let r := Nat.shiftRight (Nat.add (Nat.sub a b) (Nat.succ Nat.zero)) (Nat.succ Nat.zero)
      (.neg m, r))
    (fun a b =>
      let r := Nat.shiftRight (Nat.add (Nat.add a b) (Nat.succ Nat.zero)) (Nat.succ Nat.zero)
      Bool.casesOn (Nat.ble a b)
        (.neg (Nat.shiftRight (Nat.add (Nat.sub a b) (Nat.succ Nat.zero)) (Nat.succ Nat.zero)), r)
        (.pos (Nat.shiftRight (Nat.sub b a) (Nat.succ Nat.zero)), r))

/-- Round down a scaled signed product used in the factorization residual. -/
def snSubT (a b : SN) (d : Nat) : SN :=
  snFloorShift56 (snMulNat (snMul a b) d)

/-- Read the magnitude of a strictly positive signed integer. -/
@[inline] def snToPosNat? (x : SN) : Option Nat :=
  SN.casesOn x
    (fun n => Bool.casesOn (Nat.beq n Nat.zero) (some n) none)
    (fun _ => none)

/-! ## 2. Pure-`Nat` `sCheckDualChol56` Directly on `SBox56` + `SJet56` -/

/-- Compare factorization costs on active axes with the certified center value. -/
def sCholCheckCosts
    (vLo : Nat)
    (act0 act1 act2 act3 act4 act5 : Bool)
    (w0 w1 w2 w3 w4 w5 : Nat)
    (lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 a33 a44 a55 : SN)
    (a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54 : SN)
    (g0 g1 g2 g3 g4 g5 : SN)
    (rg0 rg1 rg2 rg3 rg4 rg5 : Nat)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
    (y1 y2 y3 y4 y5 : SN)
    (p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H
     p40L p40H p41L p41H p42L p42H p43L p43H
     p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H : SN) : Bool :=
  let lin0 : Nat := Bool.casesOn act0 Nat.zero (snNatCeilShift56 (Nat.mul rg0 w0))
  let lin1 : Nat := Bool.casesOn act1 Nat.zero
    (let r := snBracketRes g1 (snAdd p10L y1) (snAdd p10H y1)
     snNatCeilShift56 (Nat.mul (Nat.add r rg1) w1))
  let lin2 : Nat := Bool.casesOn act2 Nat.zero
    (let r := snBracketRes g2 (snAdd (snAdd p20L p21L) y2) (snAdd (snAdd p20H p21H) y2)
     snNatCeilShift56 (Nat.mul (Nat.add r rg2) w2))
  let lin3 : Nat := Bool.casesOn act3 Nat.zero
    (let r := snBracketRes g3 (snAdd (snAdd (snAdd p30L p31L) p32L) y3)
       (snAdd (snAdd (snAdd p30H p31H) p32H) y3)
     snNatCeilShift56 (Nat.mul (Nat.add r rg3) w3))
  let lin4 : Nat := Bool.casesOn act4 Nat.zero
    (let r := snBracketRes g4 (snAdd (snAdd (snAdd (snAdd p40L p41L) p42L) p43L) y4)
       (snAdd (snAdd (snAdd (snAdd p40H p41H) p42H) p43H) y4)
     snNatCeilShift56 (Nat.mul (Nat.add r rg4) w4))
  let lin5 : Nat := Bool.casesOn act5 Nat.zero
    (let r := snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd p50L p51L) p52L) p53L) p54L) y5)
       (snAdd (snAdd (snAdd (snAdd (snAdd p50H p51H) p52H) p53H) p54H) y5)
     snNatCeilShift56 (Nat.mul (Nat.add r rg5) w5))
  let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) (Nat.add lin2 lin3)) (Nat.add lin4 lin5)
  let q0 : Nat := Bool.casesOn act0 Nat.zero (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
  let q1 : Nat := Bool.casesOn act1 Nat.zero (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
  let q2 : Nat := Bool.casesOn act2 Nat.zero (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
  let q3 : Nat := Bool.casesOn act3 Nat.zero (let ay := snAbs y3; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d3))
  let q4 : Nat := Bool.casesOn act4 Nat.zero (let ay := snAbs y4; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d4))
  let q5 : Nat := Bool.casesOn act5 Nat.zero (let ay := snAbs y5; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d5))
  let totQ := Nat.add (Nat.add (Nat.add q0 q1) (Nat.add q2 q3)) (Nat.add q4 q5)
  Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ))
    (let fcT (a b : SN) (d : Nat) : SN × SN := snFloorCeil56 (snMulNat (snMul a b) d)
     let fcL (a : SN) (d : Nat) : SN × SN := snFloorCeil28 (snMulNat a d)
     let r10 : Nat := Bool.casesOn act1 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l10 d0; snBracketRes a10 p.1 p.2))
     let r20 : Nat := Bool.casesOn act2 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l20 d0; snBracketRes a20 p.1 p.2))
     let r21 : Nat := Bool.casesOn act2 Nat.zero
       (Bool.casesOn act1 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l20 l10 d0)
          let p1 := fcL l21 d1
          snBracketRes a21 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
     let r30 : Nat := Bool.casesOn act3 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l30 d0; snBracketRes a30 p.1 p.2))
     let r31 : Nat := Bool.casesOn act3 Nat.zero
       (Bool.casesOn act1 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l30 l10 d0)
          let p1 := fcL l31 d1
          snBracketRes a31 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
     let r32 : Nat := Bool.casesOn act3 Nat.zero
       (Bool.casesOn act2 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l30 l20 d0)
          let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l31 l21 d1)
          let p2 := fcL l32 d2
          snBracketRes a32 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
     let r40 : Nat := Bool.casesOn act4 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l40 d0; snBracketRes a40 p.1 p.2))
     let r41 : Nat := Bool.casesOn act4 Nat.zero
       (Bool.casesOn act1 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l40 l10 d0)
          let p1 := fcL l41 d1
          snBracketRes a41 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
     let r42 : Nat := Bool.casesOn act4 Nat.zero
       (Bool.casesOn act2 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l40 l20 d0)
          let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l41 l21 d1)
          let p2 := fcL l42 d2
          snBracketRes a42 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
     let r43 : Nat := Bool.casesOn act4 Nat.zero
       (Bool.casesOn act3 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l40 l30 d0)
          let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l41 l31 d1)
          let p2 : SN × SN := Bool.casesOn act2 (snZero, snZero) (fcT l42 l32 d2)
          let p3 := fcL l43 d3
          snBracketRes a43 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2)))
     let r50 : Nat := Bool.casesOn act5 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l50 d0; snBracketRes a50 p.1 p.2))
     let r51 : Nat := Bool.casesOn act5 Nat.zero
       (Bool.casesOn act1 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l10 d0)
          let p1 := fcL l51 d1
          snBracketRes a51 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
     let r52 : Nat := Bool.casesOn act5 Nat.zero
       (Bool.casesOn act2 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l20 d0)
          let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l51 l21 d1)
          let p2 := fcL l52 d2
          snBracketRes a52 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
     let r53 : Nat := Bool.casesOn act5 Nat.zero
       (Bool.casesOn act3 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l30 d0)
          let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l51 l31 d1)
          let p2 : SN × SN := Bool.casesOn act2 (snZero, snZero) (fcT l52 l32 d2)
          let p3 := fcL l53 d3
          snBracketRes a53 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2)))
     let r54 : Nat := Bool.casesOn act5 Nat.zero
       (Bool.casesOn act4 Nat.zero
         (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l40 d0)
          let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l51 l41 d1)
          let p2 : SN × SN := Bool.casesOn act2 (snZero, snZero) (fcT l52 l42 d2)
          let p3 : SN × SN := Bool.casesOn act3 (snZero, snZero) (fcT l53 l43 d3)
          let p4 := fcL l54 d4
          snBracketRes a54 (snAdd (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) p4.1)
            (snAdd (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2) p4.2)))
     let sqC (l : SN) (d : Nat) : Nat := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
     let sh0 : Nat := Bool.casesOn act0 Nat.zero
       (let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0) (snNatCeilDiv (Nat.mul r20 w2) w0))
          (snNatCeilDiv (Nat.mul r30 w3) w0)) (snNatCeilDiv (Nat.mul r40 w4) w0)) (snNatCeilDiv (Nat.mul r50 w5) w0)
        let def0 := snSubPos (.pos (Nat.add d0 mOff)) a00
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0 def0) w0) w0))
     let sh1 : Nat := Bool.casesOn act1 Nat.zero
       (let mDiag := Nat.add (Bool.casesOn act0 Nat.zero (sqC l10 d0)) d1
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1))
          (snNatCeilDiv (Nat.mul r31 w3) w1)) (snNatCeilDiv (Nat.mul r41 w4) w1)) (snNatCeilDiv (Nat.mul r51 w5) w1)
        let def1 := snSubPos (.pos (Nat.add mDiag mOff)) a11
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 def1) w1) w1))
     let sh2 : Nat := Bool.casesOn act2 Nat.zero
       (let mDiag := Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l20 d0)) (Bool.casesOn act1 Nat.zero (sqC l21 d1))) d2
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2))
          (snNatCeilDiv (Nat.mul r32 w3) w2)) (snNatCeilDiv (Nat.mul r42 w4) w2)) (snNatCeilDiv (Nat.mul r52 w5) w2)
        let def2 := snSubPos (.pos (Nat.add mDiag mOff)) a22
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 def2) w2) w2))
     let sh3 : Nat := Bool.casesOn act3 Nat.zero
       (let mDiag := Nat.add (Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l30 d0)) (Bool.casesOn act1 Nat.zero (sqC l31 d1)))
          (Bool.casesOn act2 Nat.zero (sqC l32 d2))) d3
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 w0) w3) (snNatCeilDiv (Nat.mul r31 w1) w3))
          (snNatCeilDiv (Nat.mul r32 w2) w3)) (snNatCeilDiv (Nat.mul r43 w4) w3)) (snNatCeilDiv (Nat.mul r53 w5) w3)
        let def3 := snSubPos (.pos (Nat.add mDiag mOff)) a33
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam3 def3) w3) w3))
     let sh4 : Nat := Bool.casesOn act4 Nat.zero
       (let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l40 d0)) (Bool.casesOn act1 Nat.zero (sqC l41 d1)))
          (Bool.casesOn act2 Nat.zero (sqC l42 d2))) (Bool.casesOn act3 Nat.zero (sqC l43 d3))) d4
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 w0) w4) (snNatCeilDiv (Nat.mul r41 w1) w4))
          (snNatCeilDiv (Nat.mul r42 w2) w4)) (snNatCeilDiv (Nat.mul r43 w3) w4)) (snNatCeilDiv (Nat.mul r54 w5) w4)
        let def4 := snSubPos (.pos (Nat.add mDiag mOff)) a44
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam4 def4) w4) w4))
     let sh5 : Nat := Bool.casesOn act5 Nat.zero
       (let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l50 d0)) (Bool.casesOn act1 Nat.zero (sqC l51 d1)))
          (Bool.casesOn act2 Nat.zero (sqC l52 d2))) (Bool.casesOn act3 Nat.zero (sqC l53 d3))) (Bool.casesOn act4 Nat.zero (sqC l54 d4))) d5
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 w0) w5) (snNatCeilDiv (Nat.mul r51 w1) w5))
          (snNatCeilDiv (Nat.mul r52 w2) w5)) (snNatCeilDiv (Nat.mul r53 w3) w5)) (snNatCeilDiv (Nat.mul r54 w4) w5)
        let def5 := snSubPos (.pos (Nat.add mDiag mOff)) a55
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam5 def5) w5) w5))
     let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) (Nat.add sh2 sh3)) (Nat.add sh4 sh5)
     Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
    false

/-- Verify strict positivity using the natural-number factorization checker. -/
def sCheckDualChol56 (box : SBox56) (root : SJet56) (lam1024 : Fin 6 → Nat) : Bool :=
  SI.casesOn root.val false
    (fun vLo _ =>
      let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2
      let act3 := box.a.a3; let act4 := box.a.a4; let act5 := box.a.a5
      let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
      let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
      let g : SVec6 := SJet56.casesOn root (fun _ => sVecZeroN) (fun _ g => g) (fun _ g _ => g)
      let e : SHess6 := SJet56.casesOn root (fun _ => sHessZero) (fun _ _ => sHessZero) (fun _ _ e => e)
      let r012 := e.r012
      let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero (fun r => r)
      let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero (fun r => r)
      let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero (fun r => r)
      let p10 : SN × Nat := Bool.casesOn act1 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r012.e10))
      let p20 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r012.e20))
      let p21 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r012.e21))
      let p30 : SN × Nat := Bool.casesOn act3 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r3.e30))
      let p31 : SN × Nat := Bool.casesOn act3 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r3.e31))
      let p32 : SN × Nat := Bool.casesOn act3 (snZero, Nat.zero) (Bool.casesOn act2 (snZero, Nat.zero) (siMidRad r3.e32))
      let p40 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r4.e40))
      let p41 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r4.e41))
      let p42 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act2 (snZero, Nat.zero) (siMidRad r4.e42))
      let p43 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act3 (snZero, Nat.zero) (siMidRad r4.e43))
      let p50 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r5.e50))
      let p51 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r5.e51))
      let p52 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act2 (snZero, Nat.zero) (siMidRad r5.e52))
      let p53 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act3 (snZero, Nat.zero) (siMidRad r5.e53))
      let p54 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act4 (snZero, Nat.zero) (siMidRad r5.e54))
      let a10 := p10.1; let hr10 := p10.2
      let a20 := p20.1; let hr20 := p20.2
      let a21 := p21.1; let hr21 := p21.2
      let a30 := p30.1; let hr30 := p30.2
      let a31 := p31.1; let hr31 := p31.2
      let a32 := p32.1; let hr32 := p32.2
      let a40 := p40.1; let hr40 := p40.2
      let a41 := p41.1; let hr41 := p41.2
      let a42 := p42.1; let hr42 := p42.2
      let a43 := p43.1; let hr43 := p43.2
      let a50 := p50.1; let hr50 := p50.2
      let a51 := p51.1; let hr51 := p51.2
      let a52 := p52.1; let hr52 := p52.2
      let a53 := p53.1; let hr53 := p53.2
      let a54 := p54.1; let hr54 := p54.2
      let off0 : Nat := Bool.casesOn act0 Nat.zero
        (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr10 w1) w0) (snNatCeilDiv (Nat.mul hr20 w2) w0))
          (snNatCeilDiv (Nat.mul hr30 w3) w0)) (snNatCeilDiv (Nat.mul hr40 w4) w0)) (snNatCeilDiv (Nat.mul hr50 w5) w0))
      let off1 : Nat := Bool.casesOn act1 Nat.zero
        (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr10 w0) w1) (snNatCeilDiv (Nat.mul hr21 w2) w1))
          (snNatCeilDiv (Nat.mul hr31 w3) w1)) (snNatCeilDiv (Nat.mul hr41 w4) w1)) (snNatCeilDiv (Nat.mul hr51 w5) w1))
      let off2 : Nat := Bool.casesOn act2 Nat.zero
        (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr20 w0) w2) (snNatCeilDiv (Nat.mul hr21 w1) w2))
          (snNatCeilDiv (Nat.mul hr32 w3) w2)) (snNatCeilDiv (Nat.mul hr42 w4) w2)) (snNatCeilDiv (Nat.mul hr52 w5) w2))
      let off3 : Nat := Bool.casesOn act3 Nat.zero
        (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr30 w0) w3) (snNatCeilDiv (Nat.mul hr31 w1) w3))
          (snNatCeilDiv (Nat.mul hr32 w2) w3)) (snNatCeilDiv (Nat.mul hr43 w4) w3)) (snNatCeilDiv (Nat.mul hr53 w5) w3))
      let off4 : Nat := Bool.casesOn act4 Nat.zero
        (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr40 w0) w4) (snNatCeilDiv (Nat.mul hr41 w1) w4))
          (snNatCeilDiv (Nat.mul hr42 w2) w4)) (snNatCeilDiv (Nat.mul hr43 w3) w4)) (snNatCeilDiv (Nat.mul hr54 w5) w4))
      let off5 : Nat := Bool.casesOn act5 Nat.zero
        (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr50 w0) w5) (snNatCeilDiv (Nat.mul hr51 w1) w5))
          (snNatCeilDiv (Nat.mul hr52 w2) w5)) (snNatCeilDiv (Nat.mul hr53 w3) w5)) (snNatCeilDiv (Nat.mul hr54 w4) w5))
      let lam0 := Nat.mul (lam1024 0) 70368744177664
      let lam1 := Nat.mul (lam1024 1) 70368744177664
      let lam2 := Nat.mul (lam1024 2) 70368744177664
      let lam3 := Nat.mul (lam1024 3) 70368744177664
      let lam4 := Nat.mul (lam1024 4) 70368744177664
      let lam5 := Nat.mul (lam1024 5) 70368744177664
      let a00 : SN := Bool.casesOn act0 snZero (snAdd (snSub (siLoSN r012.e00) (.pos off0)) (.pos lam0))
      let a11 : SN := Bool.casesOn act1 snZero (snAdd (snSub (siLoSN r012.e11) (.pos off1)) (.pos lam1))
      let a22 : SN := Bool.casesOn act2 snZero (snAdd (snSub (siLoSN r012.e22) (.pos off2)) (.pos lam2))
      let a33 : SN := Bool.casesOn act3 snZero (snAdd (snSub (siLoSN r3.e33) (.pos off3)) (.pos lam3))
      let a44 : SN := Bool.casesOn act4 snZero (snAdd (snSub (siLoSN r4.e44) (.pos off4)) (.pos lam4))
      let a55 : SN := Bool.casesOn act5 snZero (snAdd (snSub (siLoSN r5.e55) (.pos off5)) (.pos lam5))
      Option.casesOn (Bool.casesOn act0 (some (Nat.succ Nat.zero)) (snToPosNat? a00) : Option Nat) false fun d0 =>
        let l10 : SN := Bool.casesOn act0 snZero (Bool.casesOn act1 snZero (snFloorDivPos (snMulNat a10 268435456) d0))
        let l20 : SN := Bool.casesOn act0 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat a20 268435456) d0))
        let l30 : SN := Bool.casesOn act0 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat a30 268435456) d0))
        let l40 : SN := Bool.casesOn act0 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat a40 268435456) d0))
        let l50 : SN := Bool.casesOn act0 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat a50 268435456) d0))
        let d1s : SN := Bool.casesOn act1 (.pos (Nat.succ Nat.zero)) (snSub a11 (Bool.casesOn act0 snZero (snSubT l10 l10 d0)))
        Option.casesOn (Bool.casesOn act1 (some (Nat.succ Nat.zero)) (snToPosNat? d1s) : Option Nat) false fun d1 =>
          let l21 : SN := Bool.casesOn act1 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat (snSub a21 (Bool.casesOn act0 snZero (snSubT l20 l10 d0))) 268435456) d1))
          let l31 : SN := Bool.casesOn act1 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat (snSub a31 (Bool.casesOn act0 snZero (snSubT l30 l10 d0))) 268435456) d1))
          let l41 : SN := Bool.casesOn act1 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub a41 (Bool.casesOn act0 snZero (snSubT l40 l10 d0))) 268435456) d1))
          let l51 : SN := Bool.casesOn act1 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub a51 (Bool.casesOn act0 snZero (snSubT l50 l10 d0))) 268435456) d1))
          let d2s : SN := Bool.casesOn act2 (.pos (Nat.succ Nat.zero)) (snSub (snSub a22 (Bool.casesOn act0 snZero (snSubT l20 l20 d0))) (Bool.casesOn act1 snZero (snSubT l21 l21 d1)))
          Option.casesOn (Bool.casesOn act2 (some (Nat.succ Nat.zero)) (snToPosNat? d2s) : Option Nat) false fun d2 =>
            let l32 : SN := Bool.casesOn act2 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat (snSub (snSub a32 (Bool.casesOn act0 snZero (snSubT l30 l20 d0))) (Bool.casesOn act1 snZero (snSubT l31 l21 d1))) 268435456) d2))
            let l42 : SN := Bool.casesOn act2 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub a42 (Bool.casesOn act0 snZero (snSubT l40 l20 d0))) (Bool.casesOn act1 snZero (snSubT l41 l21 d1))) 268435456) d2))
            let l52 : SN := Bool.casesOn act2 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub a52 (Bool.casesOn act0 snZero (snSubT l50 l20 d0))) (Bool.casesOn act1 snZero (snSubT l51 l21 d1))) 268435456) d2))
            let d3s : SN := Bool.casesOn act3 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub a33 (Bool.casesOn act0 snZero (snSubT l30 l30 d0))) (Bool.casesOn act1 snZero (snSubT l31 l31 d1))) (Bool.casesOn act2 snZero (snSubT l32 l32 d2)))
            Option.casesOn (Bool.casesOn act3 (some (Nat.succ Nat.zero)) (snToPosNat? d3s) : Option Nat) false fun d3 =>
              let l43 : SN := Bool.casesOn act3 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a43 (Bool.casesOn act0 snZero (snSubT l40 l30 d0))) (Bool.casesOn act1 snZero (snSubT l41 l31 d1))) (Bool.casesOn act2 snZero (snSubT l42 l32 d2))) 268435456) d3))
              let l53 : SN := Bool.casesOn act3 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a53 (Bool.casesOn act0 snZero (snSubT l50 l30 d0))) (Bool.casesOn act1 snZero (snSubT l51 l31 d1))) (Bool.casesOn act2 snZero (snSubT l52 l32 d2))) 268435456) d3))
              let d4s : SN := Bool.casesOn act4 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub (snSub a44 (Bool.casesOn act0 snZero (snSubT l40 l40 d0))) (Bool.casesOn act1 snZero (snSubT l41 l41 d1))) (Bool.casesOn act2 snZero (snSubT l42 l42 d2))) (Bool.casesOn act3 snZero (snSubT l43 l43 d3)))
              Option.casesOn (Bool.casesOn act4 (some (Nat.succ Nat.zero)) (snToPosNat? d4s) : Option Nat) false fun d4 =>
                let l54 : SN := Bool.casesOn act4 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub (snSub a54 (Bool.casesOn act0 snZero (snSubT l50 l40 d0))) (Bool.casesOn act1 snZero (snSubT l51 l41 d1))) (Bool.casesOn act2 snZero (snSubT l52 l42 d2))) (Bool.casesOn act3 snZero (snSubT l53 l43 d3))) 268435456) d4))
                let d5s : SN := Bool.casesOn act5 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub (snSub (snSub a55 (Bool.casesOn act0 snZero (snSubT l50 l50 d0))) (Bool.casesOn act1 snZero (snSubT l51 l51 d1))) (Bool.casesOn act2 snZero (snSubT l52 l52 d2))) (Bool.casesOn act3 snZero (snSubT l53 l53 d3))) (Bool.casesOn act4 snZero (snSubT l54 l54 d4)))
                Option.casesOn (Bool.casesOn act5 (some (Nat.succ Nat.zero)) (snToPosNat? d5s) : Option Nat) false fun d5 =>
                  let gp0 : SN × Nat := Bool.casesOn act0 (snZero, Nat.zero) (siMidRad g.p0)
                  let gp1 : SN × Nat := Bool.casesOn act1 (snZero, Nat.zero) (siMidRad g.p1)
                  let gp2 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (siMidRad g.p2)
                  let gp3 : SN × Nat := Bool.casesOn act3 (snZero, Nat.zero) (siMidRad g.p3)
                  let gp4 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (siMidRad g.p4)
                  let gp5 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (siMidRad g.p5)
                  let g0 := gp0.1; let rg0 := gp0.2
                  let g1 := gp1.1; let rg1 := gp1.2
                  let g2 := gp2.1; let rg2 := gp2.2
                  let g3 := gp3.1; let rg3 := gp3.2
                  let g4 := gp4.1; let rg4 := gp4.2
                  let g5 := gp5.1; let rg5 := gp5.2
                  let q10 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act1 (snZero, snZero) (snFloorCeil28 (snMul l10 g0)))
                  let p10L := q10.1; let p10H := q10.2
                  let y1 : SN := Bool.casesOn act1 snZero (snSub g1 p10L)
                  let q20 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l20 g0)))
                  let p20L := q20.1; let p20H := q20.2
                  let q21 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l21 y1)))
                  let p21L := q21.1; let p21H := q21.2
                  let y2 : SN := Bool.casesOn act2 snZero (snSub (snSub g2 p20L) p21L)
                  let q30 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l30 g0)))
                  let p30L := q30.1; let p30H := q30.2
                  let q31 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l31 y1)))
                  let p31L := q31.1; let p31H := q31.2
                  let q32 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l32 y2)))
                  let p32L := q32.1; let p32H := q32.2
                  let y3 : SN := Bool.casesOn act3 snZero (snSub (snSub (snSub g3 p30L) p31L) p32L)
                  let q40 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l40 g0)))
                  let p40L := q40.1; let p40H := q40.2
                  let q41 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l41 y1)))
                  let p41L := q41.1; let p41H := q41.2
                  let q42 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l42 y2)))
                  let p42L := q42.1; let p42H := q42.2
                  let q43 : SN × SN := Bool.casesOn act3 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l43 y3)))
                  let p43L := q43.1; let p43H := q43.2
                  let y4 : SN := Bool.casesOn act4 snZero (snSub (snSub (snSub (snSub g4 p40L) p41L) p42L) p43L)
                  let q50 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l50 g0)))
                  let p50L := q50.1; let p50H := q50.2
                  let q51 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l51 y1)))
                  let p51L := q51.1; let p51H := q51.2
                  let q52 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l52 y2)))
                  let p52L := q52.1; let p52H := q52.2
                  let q53 : SN × SN := Bool.casesOn act3 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l53 y3)))
                  let p53L := q53.1; let p53H := q53.2
                  let q54 : SN × SN := Bool.casesOn act4 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l54 y4)))
                  let p54L := q54.1; let p54H := q54.2
                  let y5 : SN := Bool.casesOn act5 snZero (snSub (snSub (snSub (snSub (snSub g5 p50L) p51L) p52L) p53L) p54L)
                  sCholCheckCosts vLo act0 act1 act2 act3 act4 act5 w0 w1 w2 w3 w4 w5
                    lam0 lam1 lam2 lam3 lam4 lam5
                    a00 a11 a22 a33 a44 a55
                    a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54
                    g0 g1 g2 g3 g4 g5 rg0 rg1 rg2 rg3 rg4 rg5
                    d0 d1 d2 d3 d4 d5
                    l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
                    y1 y2 y3 y4 y5
                    p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H
                    p40L p40H p41L p41H p42L p42H p43L p43H
                    p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H)
    (fun _ _ => false)
    (fun _ _ => false)

/-! ## 3. Pure-`Nat` `sCheckQuadCert56` & `sCheckMonoDir56` -/

/-- Bound the one-axis quadratic loss from the gradient and diagonal curvature. -/
def sQuadCostOne (act : Bool) (wi : Nat) (gi eii : SI) (off : Nat) : SN :=
  Bool.casesOn act snZero
    (let Gi := siAbsK gi
     let di := snSub (siLoSN eii) (.pos off)
     SN.casesOn di
       (fun d =>
         Bool.casesOn (Nat.beq d Nat.zero)
           (Bool.casesOn (Nat.ble (Nat.mul Gi 72057594037927936) (Nat.mul d wi))
             (snSub (.pos (snNatCeilShift56 (Nat.mul Gi wi))) (.pos (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113)))
             (.pos (snNatCeilDiv (Nat.mul Gi Gi) (Nat.mul 2 d))))
           (.pos (snNatCeilShift56 (Nat.mul Gi wi))))
       (fun d =>
         .pos (Nat.add (snNatCeilShift56 (Nat.mul Gi wi)) (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi)))))

/-- Verify positivity by summing the separable quadratic loss bounds. -/
def sCheckQuadCert56 (box : SBox56) (root : SJet56) : Bool :=
  SI.casesOn root.val false
    (fun vLo _ =>
      let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2
      let act3 := box.a.a3; let act4 := box.a.a4; let act5 := box.a.a5
      let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
      let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
      let g : SVec6 := SJet56.casesOn root (fun _ => sVecZeroN) (fun _ g => g) (fun _ g _ => g)
      let e : SHess6 := SJet56.casesOn root (fun _ => sHessZero) (fun _ _ => sHessZero) (fun _ _ e => e)
      let r012 := e.r012
      let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero (fun r => r)
      let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero (fun r => r)
      let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero (fun r => r)
      let h10 : Nat := Bool.casesOn act1 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r012.e10))
      let h20 : Nat := Bool.casesOn act2 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r012.e20))
      let h21 : Nat := Bool.casesOn act2 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r012.e21))
      let h30 : Nat := Bool.casesOn act3 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r3.e30))
      let h31 : Nat := Bool.casesOn act3 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r3.e31))
      let h32 : Nat := Bool.casesOn act3 Nat.zero (Bool.casesOn act2 Nat.zero (siAbsK r3.e32))
      let h40 : Nat := Bool.casesOn act4 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r4.e40))
      let h41 : Nat := Bool.casesOn act4 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r4.e41))
      let h42 : Nat := Bool.casesOn act4 Nat.zero (Bool.casesOn act2 Nat.zero (siAbsK r4.e42))
      let h43 : Nat := Bool.casesOn act4 Nat.zero (Bool.casesOn act3 Nat.zero (siAbsK r4.e43))
      let h50 : Nat := Bool.casesOn act5 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r5.e50))
      let h51 : Nat := Bool.casesOn act5 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r5.e51))
      let h52 : Nat := Bool.casesOn act5 Nat.zero (Bool.casesOn act2 Nat.zero (siAbsK r5.e52))
      let h53 : Nat := Bool.casesOn act5 Nat.zero (Bool.casesOn act3 Nat.zero (siAbsK r5.e53))
      let h54 : Nat := Bool.casesOn act5 Nat.zero (Bool.casesOn act4 Nat.zero (siAbsK r5.e54))
      let off0 : Nat := Bool.casesOn act0 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w1) w0) (snNatCeilDiv (Nat.mul h20 w2) w0)) (snNatCeilDiv (Nat.mul h30 w3) w0)) (snNatCeilDiv (Nat.mul h40 w4) w0)) (snNatCeilDiv (Nat.mul h50 w5) w0))
      let off1 : Nat := Bool.casesOn act1 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w0) w1) (snNatCeilDiv (Nat.mul h21 w2) w1)) (snNatCeilDiv (Nat.mul h31 w3) w1)) (snNatCeilDiv (Nat.mul h41 w4) w1)) (snNatCeilDiv (Nat.mul h51 w5) w1))
      let off2 : Nat := Bool.casesOn act2 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h20 w0) w2) (snNatCeilDiv (Nat.mul h21 w1) w2)) (snNatCeilDiv (Nat.mul h32 w3) w2)) (snNatCeilDiv (Nat.mul h42 w4) w2)) (snNatCeilDiv (Nat.mul h52 w5) w2))
      let off3 : Nat := Bool.casesOn act3 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h30 w0) w3) (snNatCeilDiv (Nat.mul h31 w1) w3)) (snNatCeilDiv (Nat.mul h32 w2) w3)) (snNatCeilDiv (Nat.mul h43 w4) w3)) (snNatCeilDiv (Nat.mul h53 w5) w3))
      let off4 : Nat := Bool.casesOn act4 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h40 w0) w4) (snNatCeilDiv (Nat.mul h41 w1) w4)) (snNatCeilDiv (Nat.mul h42 w2) w4)) (snNatCeilDiv (Nat.mul h43 w3) w4)) (snNatCeilDiv (Nat.mul h54 w5) w4))
      let off5 : Nat := Bool.casesOn act5 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h50 w0) w5) (snNatCeilDiv (Nat.mul h51 w1) w5)) (snNatCeilDiv (Nat.mul h52 w2) w5)) (snNatCeilDiv (Nat.mul h53 w3) w5)) (snNatCeilDiv (Nat.mul h54 w4) w5))
      let c0 := sQuadCostOne act0 w0 g.p0 r012.e00 off0
      let c1 := sQuadCostOne act1 w1 g.p1 r012.e11 off1
      let c2 := sQuadCostOne act2 w2 g.p2 r012.e22 off2
      let c3 := sQuadCostOne act3 w3 g.p3 r3.e33 off3
      let c4 := sQuadCostOne act4 w4 g.p4 r4.e44 off4
      let c5 := sQuadCostOne act5 w5 g.p5 r5.e55 off5
      SN.casesOn (snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5))
        (fun tot => Nat.ble (Nat.add tot (Nat.succ Nat.zero)) vLo)
        (fun tot => Bool.casesOn (Nat.beq tot Nat.zero) true (Nat.ble (Nat.succ Nat.zero) vLo)))
    (fun _ _ => false)
    (fun _ _ => false)

/-- Check that the derivative sign permits restriction to the selected box face. -/
def sCheckMonoDir56 (box : SBox56) (root : SJet56) (dim : Fin 6) (toHi : Bool) : Bool :=
  let d := dim.val
  let act : Bool :=
    Bool.casesOn (Nat.ble d 2)
      (Bool.casesOn (Nat.beq d 3)
        (Bool.casesOn (Nat.beq d 4) box.a.a5 box.a.a4)
        box.a.a3)
      (Bool.casesOn (Nat.beq d Nat.zero)
        (Bool.casesOn (Nat.beq d (Nat.succ Nat.zero)) box.a.a2 box.a.a1)
        box.a.a0)
  Bool.casesOn act false
    (let pb := sPB56 box root
     let p : SI :=
       Bool.casesOn (Nat.ble d 2)
         (Bool.casesOn (Nat.beq d 3)
           (Bool.casesOn (Nat.beq d 4) pb.p5 pb.p4)
           pb.p3)
         (Bool.casesOn (Nat.beq d Nat.zero)
           (Bool.casesOn (Nat.beq d (Nat.succ Nat.zero)) pb.p2 pb.p1)
           pb.p0)
     Bool.casesOn toHi
       (SI.casesOn p true (fun _ _ => true) (fun a _ => Nat.beq a Nat.zero) (fun a _ => Nat.beq a Nat.zero))
       (SI.casesOn p true (fun _ b => Nat.beq b Nat.zero) (fun _ _ => true) (fun _ b => Nat.beq b Nat.zero)))

end Kepler.Nli.Engines.LpCompact
