/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.OxCompact.Masters.PJet2Flat56Core — Zero-Mathlib Direct 2D `SJet2` Engine (`FlatCoreV2` `SI`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `PJet2Core` and `LpCompact.FlatCoreV2` (pure `Init`).
Dedicated direct-AST 2-variable (`y0 = var 0`, `y3 = var 1`) flat Taylor-2 evaluator riding
`FlatCoreV2Kernel`'s pure-`Nat` kernel-specialized `SI`, `siSqrtBr56K`, `siInvPos56K`, and
half-range `siAtan*56K` with `Bool.casesOn` / `SI.casesOn` / `SJet2.casesOn` / `Option.casesOn`
and `noncomputable def` (zero C codegen, zero `*.match_*` overhead).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.PJet2Core
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (qrMid qrRad sigBit)
open Kepler.Nli.Engines.LpCompact (SI siNeg siDbl wAbs siInflate siAdd siSub siMul56
  siPackQR56 siInvPos56 packQRUpNat56 siSqrtBr56 siAtanValue56 siAtanFirst56 siCapTight56
  siOne56 pSNat56 natCeilShift56 natCeilShift57
  siNegK siDblK wAbsK siInflateK siAddK siSubK siMul56K siPackQR56K siInvPos56K
  packQRUpNat56K siSqrtBr56K siAtanValue56K siAtanFirst56K siCapTight56K
  natCeilShift56K natCeilShift57K)


/-! ## 1. Exact `2^-56` `SI` Constants -/

/-- Fixed-point enclosure of half of π. -/
def siPi2 : SI := .pos 113187804032455044 113187804032455045
/-- Fixed-point enclosure of a quarter of π. -/
def siPi4 : SI := .pos 56593902016227522 56593902016227523
/-- Fixed-point enclosure of eight times the packing constant mm1. -/
def si8Mm1 : SI := .pos 583424877518364384 583424912509532049
/-- Fixed-point enclosure of four times mm1 divided by π. -/
def si4Mm1Pi : SI := .pos 92854953177363685 92854958754621464
/-- Fixed-point enclosure of the constant coefficient in the cutoff function. -/
def siGchi0 : SI := .pos 70255454806503499 70255465132911015
/-- Fixed-point enclosure of the linear coefficient in the cutoff function. -/
def siGchi1 : SI := .pos 8968053024488273 8968054909071502
/-- Fixed-point interval enclosing 2. -/
def siTwo56 : SI := .pos (Nat.shiftLeft 2 56) (Nat.shiftLeft 2 56)
/-- Fixed-point interval enclosing 3. -/
def siThree56 : SI := .pos (Nat.shiftLeft 3 56) (Nat.shiftLeft 3 56)
/-- Fixed-point interval enclosing 4. -/
def siFour56 : SI := .pos (Nat.shiftLeft 4 56) (Nat.shiftLeft 4 56)
/-- Fixed-point interval enclosing one half. -/
def siHalf56 : SI := .pos (Nat.shiftLeft 1 55) (Nat.shiftLeft 1 55)
/-- Fixed-point interval enclosing negative one half. -/
def siNegHalf56 : SI := .neg (Nat.shiftLeft 1 55) (Nat.shiftLeft 1 55)
/-- Fixed-point interval enclosing negative one. -/
def siNegOne56 : SI := .neg pSNat56 pSNat56
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `siOne12`. -/
noncomputable def siOne12 : SI := siPackQR56 ⟨1, 11⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `siOne24`. -/
noncomputable def siOne24 : SI := siPackQR56 ⟨1, 23⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `siOne12K`. -/
noncomputable def siOne12K : SI := siPackQR56K ⟨1, 11⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `siOne24K`. -/
noncomputable def siOne24K : SI := siPackQR56K ⟨1, 23⟩

/-! ## 2. Flat 2D Box (`SBox2`) & 6-Field Flat 2D Taylor Jet (`SJet2`) -/

/-- Flat 4-field 2D box (`c0, c1` midpoints, `w0, w1` radii at `2^-56`). -/
structure SBox2 where
  /-- Midpoint enclosure for coordinate 0. -/
  c0 : SI
  /-- Midpoint enclosure for coordinate 1. -/
  c1 : SI
  /-- Half-width bound for coordinate 0. -/
  w0 : Nat
  /-- Half-width bound for coordinate 1. -/
  w1 : Nat

/-- Prepare the midpoint and half-width data for the two-coordinate box. -/
@[inline] noncomputable def mkSBox2 (b : CBox2) : SBox2 :=
  ⟨siPackQR56 (qrMid (b.lo 0) (b.hi 0)),
   siPackQR56 (qrMid (b.lo 1) (b.hi 1)),
   packQRUpNat56 (qrRad (b.lo 0) (b.hi 0)),
   packQRUpNat56 (qrRad (b.lo 1) (b.hi 1))⟩

/-- Flat 3-constructor 2D Taylor-2 jet (`≤ 6` fields total, ZERO nested structs). -/
inductive SJet2 where
  | const (v : SI)
  | lin   (v g0 g1 : SI)
  | full  (v g0 g1 e00 e10 e11 : SI)

/-- Value enclosure at the midpoint. -/
@[inline] def SJet2.val (A : SJet2) : SI :=
  SJet2.casesOn A (fun v => v) (fun v _ _ => v) (fun v _ _ _ _ _ => v)

/-! ## 3. Spec Evaluator (`noncomputable`, used by `PJet2Flat56Sound`) -/

/-- Half-width-weighted bound on the first second-derivative row. -/
@[inline] noncomputable def s2Row0 (w0 w1 : Nat) (e00 e10 : SI) : Nat :=
  natCeilShift56 (wAbs w0 e00 + wAbs w1 e10)

/-- Half-width-weighted bound on the second second-derivative row. -/
@[inline] noncomputable def s2Row1 (w0 w1 : Nat) (e10 e11 : SI) : Nat :=
  natCeilShift56 (wAbs w0 e10 + wAbs w1 e11)

/-- Enlarge the enclosure by an outward error allowance. -/
@[inline] noncomputable def s2Infl (box : SBox2) : SJet2 → Nat
  | .const _ => 0
  | .lin _ g0 g1 => natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1)
  | .full _ g0 g1 e00 e10 e11 =>
      natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1) +
      natCeilShift57 (box.w0 * s2Row0 box.w0 box.w1 e00 e10 +
                      box.w1 * s2Row1 box.w0 box.w1 e10 e11)

/-- Add the constant to the midpoint enclosure. -/
@[inline] noncomputable def s2AddC (A : SJet2) (c : SI) : SJet2 :=
  match A with
  | .const v => .const (siAdd v c)
  | .lin v g0 g1 => .lin (siAdd v c) g0 g1
  | .full v g0 g1 e00 e10 e11 => .full (siAdd v c) g0 g1 e00 e10 e11

/-- Negate each value and derivative enclosure. -/
@[inline] noncomputable def s2Neg (A : SJet2) : SJet2 :=
  match A with
  | .const v => .const (siNeg v)
  | .lin v g0 g1 => .lin (siNeg v) (siNeg g0) (siNeg g1)
  | .full v g0 g1 e00 e10 e11 => .full (siNeg v) (siNeg g0) (siNeg g1) (siNeg e00) (siNeg e10) (siNeg e11)

/-- Add the value and derivative enclosures componentwise. -/
noncomputable def s2Add : SJet2 → SJet2 → SJet2
  | .const av, .const bv => .const (siAdd av bv)
  | .const av, .lin bv bg0 bg1 => .lin (siAdd av bv) bg0 bg1
  | .const av, .full bv bg0 bg1 b00 b10 b11 => .full (siAdd av bv) bg0 bg1 b00 b10 b11
  | .lin av ag0 ag1, .const bv => .lin (siAdd av bv) ag0 ag1
  | .lin av ag0 ag1, .lin bv bg0 bg1 => .lin (siAdd av bv) (siAdd ag0 bg0) (siAdd ag1 bg1)
  | .lin av ag0 ag1, .full bv bg0 bg1 b00 b10 b11 =>
      .full (siAdd av bv) (siAdd ag0 bg0) (siAdd ag1 bg1) b00 b10 b11
  | .full av ag0 ag1 a00 a10 a11, .const bv => .full (siAdd av bv) ag0 ag1 a00 a10 a11
  | .full av ag0 ag1 a00 a10 a11, .lin bv bg0 bg1 =>
      .full (siAdd av bv) (siAdd ag0 bg0) (siAdd ag1 bg1) a00 a10 a11
  | .full av ag0 ag1 a00 a10 a11, .full bv bg0 bg1 b00 b10 b11 =>
      .full (siAdd av bv) (siAdd ag0 bg0) (siAdd ag1 bg1)
        (siAdd a00 b00) (siAdd a10 b10) (siAdd a11 b11)

/-- Subtract the value and derivative enclosures componentwise. -/
noncomputable def s2Sub : SJet2 → SJet2 → SJet2
  | .const av, .const bv => .const (siSub av bv)
  | .const av, .lin bv bg0 bg1 => .lin (siSub av bv) (siNeg bg0) (siNeg bg1)
  | .const av, .full bv bg0 bg1 b00 b10 b11 =>
      .full (siSub av bv) (siNeg bg0) (siNeg bg1) (siNeg b00) (siNeg b10) (siNeg b11)
  | .lin av ag0 ag1, .const bv => .lin (siSub av bv) ag0 ag1
  | .lin av ag0 ag1, .lin bv bg0 bg1 => .lin (siSub av bv) (siSub ag0 bg0) (siSub ag1 bg1)
  | .lin av ag0 ag1, .full bv bg0 bg1 b00 b10 b11 =>
      .full (siSub av bv) (siSub ag0 bg0) (siSub ag1 bg1) (siNeg b00) (siNeg b10) (siNeg b11)
  | .full av ag0 ag1 a00 a10 a11, .const bv => .full (siSub av bv) ag0 ag1 a00 a10 a11
  | .full av ag0 ag1 a00 a10 a11, .lin bv bg0 bg1 =>
      .full (siSub av bv) (siSub ag0 bg0) (siSub ag1 bg1) a00 a10 a11
  | .full av ag0 ag1 a00 a10 a11, .full bv bg0 bg1 b00 b10 b11 =>
      .full (siSub av bv) (siSub ag0 bg0) (siSub ag1 bg1)
        (siSub a00 b00) (siSub a10 b10) (siSub a11 b11)

/-- Scale the jet by the constant interval factor. -/
noncomputable def s2MulK (A : SJet2) (c : SI) : SJet2 :=
  match c with
  | .zero => .const .zero
  | _ =>
    match A with
    | .const av => .const (siMul56 av c)
    | .lin av g0 g1 => .lin (siMul56 av c) (siMul56 g0 c) (siMul56 g1 c)
    | .full av g0 g1 e00 e10 e11 =>
        .full (siMul56 av c) (siMul56 g0 c) (siMul56 g1 c)
          (siMul56 e00 c) (siMul56 e10 c) (siMul56 e11 c)

/-- Square a two-variable Taylor jet and enclose its Hessian terms. -/
@[inline] noncomputable def s2SqE (VA ae pai paj : SI) : SI :=
  siDbl (siAdd (siMul56 ae VA) (siMul56 pai paj))

/-- Compute a square with the differentiated square rule. -/
noncomputable def s2Sqr (box : SBox2) : SJet2 → SJet2
  | .const v => .const (siMul56 v v)
  | .lin v g0 g1 =>
      .full (siMul56 v v) (siDbl (siMul56 g0 v)) (siDbl (siMul56 g1 v))
        (siDbl (siMul56 g0 g0)) (siDbl (siMul56 g1 g0)) (siDbl (siMul56 g1 g1))
  | .full v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0 box.w0 box.w1 e00 e10
      let r1 := s2Row1 box.w0 box.w1 e10 e11
      let VA := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1) +
                             natCeilShift57 (box.w0 * r0 + box.w1 * r1))
      let p0 := siInflate g0 r0
      let p1 := siInflate g1 r1
      .full (siMul56 v v) (siDbl (siMul56 g0 v)) (siDbl (siMul56 g1 v))
        (s2SqE VA e00 p0 p0) (s2SqE VA e10 p1 p0) (s2SqE VA e11 p1 p1)

/-- Multiply two Taylor jets and bound the product-rule Hessian terms. -/
@[inline] noncomputable def s2MulE (VA VB ae be pai paj pbi pbj : SI) : SI :=
  siAdd (siAdd (siMul56 be VA) (siMul56 pbi paj))
        (siAdd (siMul56 ae VB) (siMul56 pai pbj))

/-- Multiply a Taylor jet by an affine jet using its zero Hessian. -/
@[inline] noncomputable def s2MulELin (pai paj pbi pbj : SI) : SI :=
  siAdd (siMul56 pbi paj) (siMul56 pai pbj)

/-- Multiply jets using interval enclosures of the product derivatives. -/
noncomputable def s2Mul (box : SBox2) : SJet2 → SJet2 → SJet2
  | .const av, B => s2MulK B av
  | A, .const bv => s2MulK A bv
  | .lin av ag0 ag1, .lin bv bg0 bg1 =>
      .full (siMul56 av bv)
        (siAdd (siMul56 bg0 av) (siMul56 ag0 bv))
        (siAdd (siMul56 bg1 av) (siMul56 ag1 bv))
        (s2MulELin ag0 ag0 bg0 bg0) (s2MulELin ag1 ag0 bg1 bg0) (s2MulELin ag1 ag1 bg1 bg1)
  | .lin av ag0 ag1, .full bv bg0 bg1 b00 b10 b11 =>
      let VA := siInflate av (natCeilShift56 (wAbs box.w0 ag0 + wAbs box.w1 ag1))
      let r0 := s2Row0 box.w0 box.w1 b00 b10
      let r1 := s2Row1 box.w0 box.w1 b10 b11
      let pb0 := siInflate bg0 r0
      let pb1 := siInflate bg1 r1
      .full (siMul56 av bv)
        (siAdd (siMul56 bg0 av) (siMul56 ag0 bv))
        (siAdd (siMul56 bg1 av) (siMul56 ag1 bv))
        (siAdd (siAdd (siMul56 b00 VA) (siMul56 pb0 ag0)) (siMul56 ag0 pb0))
        (siAdd (siAdd (siMul56 b10 VA) (siMul56 pb1 ag0)) (siMul56 ag1 pb0))
        (siAdd (siAdd (siMul56 b11 VA) (siMul56 pb1 ag1)) (siMul56 ag1 pb1))
  | .full av ag0 ag1 a00 a10 a11, .lin bv bg0 bg1 =>
      let VB := siInflate bv (natCeilShift56 (wAbs box.w0 bg0 + wAbs box.w1 bg1))
      let r0 := s2Row0 box.w0 box.w1 a00 a10
      let r1 := s2Row1 box.w0 box.w1 a10 a11
      let pa0 := siInflate ag0 r0
      let pa1 := siInflate ag1 r1
      .full (siMul56 av bv)
        (siAdd (siMul56 bg0 av) (siMul56 ag0 bv))
        (siAdd (siMul56 bg1 av) (siMul56 ag1 bv))
        (siAdd (siMul56 bg0 pa0) (siAdd (siMul56 a00 VB) (siMul56 pa0 bg0)))
        (siAdd (siMul56 bg1 pa0) (siAdd (siMul56 a10 VB) (siMul56 pa1 bg0)))
        (siAdd (siMul56 bg1 pa1) (siAdd (siMul56 a11 VB) (siMul56 pa1 bg1)))
  | .full av ag0 ag1 a00 a10 a11, .full bv bg0 bg1 b00 b10 b11 =>
      let ar0 := s2Row0 box.w0 box.w1 a00 a10
      let ar1 := s2Row1 box.w0 box.w1 a10 a11
      let VA := siInflate av (natCeilShift56 (wAbs box.w0 ag0 + wAbs box.w1 ag1) +
                              natCeilShift57 (box.w0 * ar0 + box.w1 * ar1))
      let pa0 := siInflate ag0 ar0; let pa1 := siInflate ag1 ar1
      let br0 := s2Row0 box.w0 box.w1 b00 b10
      let br1 := s2Row1 box.w0 box.w1 b10 b11
      let VB := siInflate bv (natCeilShift56 (wAbs box.w0 bg0 + wAbs box.w1 bg1) +
                              natCeilShift57 (box.w0 * br0 + box.w1 * br1))
      let pb0 := siInflate bg0 br0; let pb1 := siInflate bg1 br1
      .full (siMul56 av bv)
        (siAdd (siMul56 bg0 av) (siMul56 ag0 bv))
        (siAdd (siMul56 bg1 av) (siMul56 ag1 bv))
        (s2MulE VA VB a00 b00 pa0 pa0 pb0 pb0)
        (s2MulE VA VB a10 b10 pa1 pa0 pb1 pb0)
        (s2MulE VA VB a11 b11 pa1 pa1 pb1 pb1)

/-- Single-pass `s2Unary`: reuses precomputed `(r0, r1)` so `s2Row0`/`s2Row1` are NEVER computed twice! -/
@[inline] noncomputable def s2UnaryFull (g0 g1 e00 e10 e11 : SI) (r0 r1 : Nat) (uV uFv uFb uSb : SI) : SJet2 :=
  let p0 := siInflate g0 r0
  let p1 := siInflate g1 r1
  let s0 := siMul56 p0 uSb
  let s1 := siMul56 p1 uSb
  .full uV (siMul56 g0 uFv) (siMul56 g1 uFv)
    (siAdd (siMul56 s0 p0) (siMul56 e00 uFb))
    (siAdd (siMul56 s0 p1) (siMul56 e10 uFb))
    (siAdd (siMul56 s1 p1) (siMul56 e11 uFb))

/-- Compose a jet with a scalar function when the input jet is affine. -/
@[inline] noncomputable def s2UnaryLin (g0 g1 : SI) (uV uFv uSb : SI) : SJet2 :=
  let s0 := siMul56 g0 uSb
  let s1 := siMul56 g1 uSb
  .full uV (siMul56 g0 uFv) (siMul56 g1 uFv)
    (siMul56 s0 g0) (siMul56 s0 g1) (siMul56 s1 g1)

/-- Enclose the reciprocal jet on the positive input domain. -/
noncomputable def s2InvPos (box : SBox2) : SJet2 → Option SJet2
  | .const v => match siInvPos56 v with | some r => some (.const r) | none => none
  | .lin v g0 g1 =>
      let VB := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1))
      match siInvPos56 v, siInvPos56 VB with
      | some invV, some invB =>
          let invB2 := siMul56 invB invB
          some (s2UnaryLin g0 g1 invV (siNeg (siMul56 invV invV)) (siDbl (siMul56 invB2 invB)))
      | _, _ => none
  | .full v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0 box.w0 box.w1 e00 e10
      let r1 := s2Row1 box.w0 box.w1 e10 e11
      let VB := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1) +
                             natCeilShift57 (box.w0 * r0 + box.w1 * r1))
      match siInvPos56 v, siInvPos56 VB with
      | some invV, some invB =>
          let invB2 := siMul56 invB invB
          some (s2UnaryFull g0 g1 e00 e10 e11 r0 r1 invV
            (siNeg (siMul56 invV invV)) (siNeg invB2) (siDbl (siMul56 invB2 invB)))
      | _, _ => none

/-- Enclose the square-root jet using the supplied root bounds. -/
noncomputable def s2Sqrt (box : SBox2) (p0 p1 p2 p3 : QR) : SJet2 → Option SJet2
  | .const v =>
      match siSqrtBr56 v p0 p1, siSqrtBr56 v p2 p3 with
      | some uV, some uB =>
          match siInvPos56 (siDbl uV), siInvPos56 (siDbl uB), siInvPos56 (siDbl v) with
          | some _, some _, some _ => some (.const uV)
          | _, _, _ => none
      | _, _ => none
  | .lin v g0 g1 =>
      let VB := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1))
      match siSqrtBr56 v p0 p1, siSqrtBr56 VB p2 p3 with
      | some uV, some uB =>
          match siInvPos56 (siDbl uV), siInvPos56 (siDbl uB), siInvPos56 (siDbl VB) with
          | some uFv, some uFb, some inv2VB =>
              some (s2UnaryLin g0 g1 uV uFv (siNeg (siMul56 uFb inv2VB)))
          | _, _, _ => none
      | _, _ => none
  | .full v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0 box.w0 box.w1 e00 e10
      let r1 := s2Row1 box.w0 box.w1 e10 e11
      let VB := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1) +
                             natCeilShift57 (box.w0 * r0 + box.w1 * r1))
      match siSqrtBr56 v p0 p1, siSqrtBr56 VB p2 p3 with
      | some uV, some uB =>
          match siInvPos56 (siDbl uV), siInvPos56 (siDbl uB), siInvPos56 (siDbl VB) with
          | some uFv, some uFb, some inv2VB =>
              some (s2UnaryFull g0 g1 e00 e10 e11 r0 r1 uV uFv uFb (siNeg (siMul56 uFb inv2VB)))
          | _, _, _ => none
      | _, _ => none

/-- Enclose the arctangent jet using interval derivative bounds. -/
noncomputable def s2Atan (box : SBox2) : SJet2 → SJet2
  | .const v => .const (siAtanValue56 v)
  | .lin v g0 g1 =>
      let VB := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1))
      s2UnaryLin g0 g1 (siAtanValue56 v) (siAtanFirst56 v) (siCapTight56 VB)
  | .full v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0 box.w0 box.w1 e00 e10
      let r1 := s2Row1 box.w0 box.w1 e10 e11
      let VB := siInflate v (natCeilShift56 (wAbs box.w0 g0 + wAbs box.w1 g1) +
                             natCeilShift57 (box.w0 * r0 + box.w1 * r1))
      s2UnaryFull g0 g1 e00 e10 e11 r0 r1
        (siAtanValue56 v) (siAtanFirst56 v) (siAtanFirst56 VB) (siCapTight56 VB)

/-- Check the slack requirement for the two-coordinate interval jet. -/
@[inline] noncomputable def s2SlackOk (box : SBox2) (root : SJet2) : Bool :=
  match root.val with
  | .pos lo _ => decide (s2Infl box root < lo)
  | _ => false

/-! ## 4. Batch-Prepacked `Poly2DCfg` & Direct 2D Ox Corner Evaluator -/

/-- Batch-prepacked `Poly2D` coefficients at `2^-56` (split into `≤ 6`-field structs). -/
structure PackedPoly2D_01 where
  /-- Expansion center for the polynomial in the first variable edge length. -/
  m1 : SI
  /-- Expansion center for the polynomial in the second variable edge length. -/
  m4 : SI
  /-- Coefficient or derivative enclosure at bidegree (0, 0). -/
  c00 : SI
  /-- Coefficient or derivative enclosure at bidegree (1, 0). -/
  c10 : SI
  /-- Coefficient or derivative enclosure at bidegree (0, 1). -/
  c01 : SI

/-- Packed quadratic and cubic coefficient fields used by the polynomial evaluator. -/
structure PackedPoly2D_23 where
  /-- Coefficient or derivative enclosure at bidegree (2, 0). -/
  c20 : SI
  /-- Coefficient or derivative enclosure at bidegree (1, 1). -/
  c11 : SI
  /-- Coefficient or derivative enclosure at bidegree (0, 2). -/
  c02 : SI
  /-- Coefficient or derivative enclosure at bidegree (3, 0). -/
  c30 : SI
  /-- Coefficient or derivative enclosure at bidegree (2, 1). -/
  c21 : SI
  /-- Coefficient or derivative enclosure at bidegree (1, 2). -/
  c12 : SI

/-- Packed cubic and quartic coefficient fields used by the polynomial evaluator. -/
structure PackedPoly2D_34 where
  /-- Coefficient or derivative enclosure at bidegree (0, 3). -/
  c03 : SI
  /-- Coefficient or derivative enclosure at bidegree (4, 0). -/
  c40 : SI
  /-- Coefficient or derivative enclosure at bidegree (3, 1). -/
  c31 : SI
  /-- Coefficient or derivative enclosure at bidegree (2, 2). -/
  c22 : SI
  /-- Coefficient or derivative enclosure at bidegree (1, 3). -/
  c13 : SI
  /-- Coefficient or derivative enclosure at bidegree (0, 4). -/
  c04 : SI

/-- Packed coefficients of total degree five. -/
structure PackedPoly2D_5 where
  /-- Coefficient or derivative enclosure at bidegree (5, 0). -/
  c50 : SI
  /-- Coefficient or derivative enclosure at bidegree (4, 1). -/
  c41 : SI
  /-- Coefficient or derivative enclosure at bidegree (3, 2). -/
  c32 : SI
  /-- Coefficient or derivative enclosure at bidegree (2, 3). -/
  c23 : SI
  /-- Coefficient or derivative enclosure at bidegree (1, 4). -/
  c14 : SI
  /-- Coefficient or derivative enclosure at bidegree (0, 5). -/
  c05 : SI

/-- Packed expansion centers and coefficient blocks grouped by degree. -/
structure PackedPoly2D where
  /-- Expansion centers and constant and linear polynomial coefficients. -/
  p01 : PackedPoly2D_01
  /-- Quadratic and leading cubic polynomial coefficients. -/
  p23 : PackedPoly2D_23
  /-- Remaining cubic and quartic polynomial coefficients. -/
  p34 : PackedPoly2D_34
  /-- Quintic polynomial coefficients. -/
  p5  : PackedPoly2D_5

/-- Convert rational polynomial coefficients to packed fixed-scale intervals. -/
noncomputable def packPoly2D (p : Poly2D) : PackedPoly2D :=
  ⟨⟨siPackQR56 p.m1, siPackQR56 p.m4, siPackQR56 p.c00, siPackQR56 p.c10, siPackQR56 p.c01⟩,
   ⟨siPackQR56 p.c20, siPackQR56 p.c11, siPackQR56 p.c02, siPackQR56 p.c30, siPackQR56 p.c21,
       siPackQR56 p.c12⟩,
   ⟨siPackQR56 p.c03, siPackQR56 p.c40, siPackQR56 p.c31, siPackQR56 p.c22, siPackQR56 p.c13,
       siPackQR56 p.c04⟩,
   ⟨siPackQR56 p.c50, siPackQR56 p.c41, siPackQR56 p.c32, siPackQR56 p.c23, siPackQR56 p.c14, siPackQR56 p.c05⟩⟩

/-- Enclosures of the four edge lengths held fixed over the two-coordinate box. -/
structure PackedWings where
  /-- y-coordinate component at index 1. -/
  y1 : SI
  /-- y-coordinate component at index 2. -/
  y2 : SI
  /-- y-coordinate component at index 4. -/
  y4 : SI
  /-- y-coordinate component at index 5. -/
  y5 : SI

/-- Enclosures of the squared values of the four fixed side edges. -/
structure PackedWingsSq where
  /-- x-coordinate component at index 1. -/
  x1 : SI
  /-- x-coordinate component at index 2. -/
  x2 : SI
  /-- x-coordinate component at index 4. -/
  x4 : SI
  /-- x-coordinate component at index 5. -/
  x5 : SI

/-- Dihedral coefficients for the four fixed side edges. -/
structure PackedDihW where
  /-- Scaled dihedral weight for fixed edge at wing index 1. -/
  w1 : SI
  /-- Scaled dihedral weight for fixed edge at wing index 2. -/
  w2 : SI
  /-- Scaled dihedral weight for fixed edge at wing index 4. -/
  w4 : SI
  /-- Scaled dihedral weight for fixed edge at wing index 5. -/
  w5 : SI

/-- Weight factors and dihedral branch flags common to the entire box. -/
structure PackedOxScalars where
  /-- Whether the edge at axis zero uses the affine dihedral weighting branch. -/
  lm0 : Bool
  /-- Whether the edge at axis three uses the affine dihedral weighting branch. -/
  lm3 : Bool
  /-- Scaled multiplier of the tetrahedron's volume term. -/
  cVol : SI
  /-- Scaled constant term of the gamma-four expression. -/
  cBase : SI
  /-- Negative scale of the gamma-four expression. -/
  negG : SI
  /-- Additive coefficient of the selected dihedral angle. -/
  cB : SI

/-- Batch-prepacked `Poly2DCfg` (ALL nested structs `≤ 6` fields!). -/
structure PackedPoly2DCfg where
  /-- Scalar factors and branch flags for the fixed configuration. -/
  sc   : PackedOxScalars
  /-- Packed fixed wing edge lengths. -/
  wy   : PackedWings
  /-- Packed squares of the fixed wing edge lengths. -/
  wx   : PackedWingsSq
  /-- Dihedral weights for the fixed wing edges. -/
  wd   : PackedDihW
  /-- Packed polynomial to subtract from the target formula. -/
  poly : PackedPoly2D

/-- Pack the rational checker configuration and fixed wing data once per batch. -/
noncomputable def packPoly2DCfg (cfg : Poly2DCfg) : PackedPoly2DCfg :=
  let cVol := if cfg.gHalf then siOne24 else siOne12
  let cG := if cfg.gHalf then siHalf56 else siOne56
  let negG := if cfg.gHalf then siNegHalf56 else siNegOne56
  let y1 := siPackQR56 cfg.w2; let y2 := siPackQR56 cfg.w3
  let y4 := siPackQR56 cfg.w5; let y5 := siPackQR56 cfg.w6
  let mkW := fun yk => siMul56 (siAdd (siMul56 yk siGchi1) siGchi0) negG
  ⟨⟨cfg.lm0, cfg.lm3, cVol, siMul56 si8Mm1 cG, negG, siPackQR56 cfg.cB⟩,
   ⟨y1, y2, y4, y5⟩,
   ⟨siMul56 y1 y1, siMul56 y2 y2, siMul56 y4 y4, siMul56 y5 y5⟩,
   ⟨mkW y1, mkW y2, mkW y4, mkW y5⟩,
   packPoly2D cfg.poly⟩

/-- Evaluate the dihedral angle as a two-coordinate interval jet. -/
@[inline] noncomputable def evalDih2D (sb : SBox2) (S twoSqD : SJet2)
    (y1 x1 x2 x3 x4 x5 x6 : SJet2) (shifted : Bool) : Option SJet2 :=
  let d4 := s2Add (s2Mul sb (s2Sub x5 x3) (s2Sub x2 x6))
                  (s2Mul sb x1 (s2Sub (s2Sub S (s2MulK x1 siTwo56)) (s2MulK x4 siThree56)))
  match s2InvPos sb (s2Mul sb y1 twoSqD) with
  | none => none
  | some invDen =>
      let t := s2Mul sb (s2Neg d4) invDen
      if !shifted then
        some (s2AddC (s2Atan sb t) siPi2)
      else
        match s2InvPos sb (s2Sub (.const siOne56) t) with
        | none => none
        | some inv1mt =>
            some (s2AddC (s2Atan sb (s2Mul sb (s2AddC t siOne56) inv1mt)) siPi4)

/-- Add a scaled monomial to the interval Taylor model. -/
@[inline] noncomputable def addMonSI (acc mon : SJet2) (c : SI) : SJet2 :=
  match c with
  | .zero => acc
  | _ => s2Add acc (s2MulK mon c)

/-- Direct Horner evaluation of `P(u1, u4)` in `u4` then `u1` (15 multiplies vs 40!). -/
noncomputable def evalPoly2DS2 (sb : SBox2) (p : PackedPoly2D) (y0 y3 : SJet2) : SJet2 :=
  let p01 := p.p01; let p23 := p.p23; let p34 := p.p34; let p5 := p.p5
  let u1 := s2Sub y0 (.const p01.m1)
  let u4 := s2Sub y3 (.const p01.m4)
  let q5 : SJet2 := .const p5.c50
  let q4 : SJet2 := addMonSI (.const p34.c40) u4 p5.c41
  let q3 : SJet2 := s2AddC (s2Mul sb u4 (addMonSI (.const p34.c31) u4 p5.c32)) p23.c30
  let q2 : SJet2 := s2AddC (s2Mul sb u4 (s2AddC (s2Mul sb u4 (addMonSI (.const p34.c22) u4 p5.c23)) p23.c21)) p23.c20
  let q1 : SJet2 := s2AddC (s2Mul sb u4 (s2AddC (s2Mul sb u4 (s2AddC (s2Mul sb u4 (addMonSI (.const p34.c13) u4 p5.c14)) p23.c12)) p23.c11)) p01.c10
  let q0 : SJet2 := s2AddC (s2Mul sb u4 (s2AddC (s2Mul sb u4 (s2AddC (s2Mul sb u4 (s2AddC (s2Mul sb u4 (addMonSI (.const p34.c04) u4 p5.c05)) p34.c03)) p23.c02)) p01.c01)) p01.c00
  s2Add q0 (s2Mul sb u1 (s2Add q1 (s2Mul sb u1 (s2Add q2 (s2Mul sb u1 (s2Add q3 (s2Mul sb u1 (s2Add q4 (s2Mul sb u1 q5)))))))))

/-- Evaluate the Ox3q1h corner expression with packed interval parameters. -/
noncomputable def evalOxCorner2DPacked (pk : PackedPoly2DCfg) (sb : SBox2) (lf : Leaf2D) : Option SJet2 :=
  let sc := pk.sc; let wy := pk.wy; let wx := pk.wx; let wd := pk.wd
  let y0 : SJet2 := if 0 < sb.w0 then .lin sb.c0 siOne56 .zero else .const sb.c0
  let y1 : SJet2 := .const wy.y1; let y2 : SJet2 := .const wy.y2
  let y3 : SJet2 := if 0 < sb.w1 then .lin sb.c1 .zero siOne56 else .const sb.c1
  let y4 : SJet2 := .const wy.y4; let y5 : SJet2 := .const wy.y5
  let x0 := s2Sqr sb y0; let x1 : SJet2 := .const wx.x1; let x2 : SJet2 := .const wx.x2
  let x3 := s2Sqr sb y3; let x4 : SJet2 := .const wx.x4; let x5 : SJet2 := .const wx.x5
  let a1 := s2Sub (.const (siAdd wx.x1 wx.x2)) x3
  let a2 := s2Sub (s2AddC x0 wx.x2) x4
  let a3 := s2Sub (s2AddC x0 wx.x1) x5
  let x12 := siMul56 wx.x1 wx.x2
  let delta := s2Add
    (s2Sub (s2Sub (s2Sub (s2MulK (s2MulK x0 siFour56) x12)
      (s2Mul sb x0 (s2Sqr sb a1)))
      (s2MulK (s2Sqr sb a2) wx.x1))
      (s2MulK (s2Sqr sb a3) wx.x2))
    (s2Mul sb (s2Mul sb a1 a2) a3)
  match s2Sqrt sb lf.s0 lf.s1 lf.s2 lf.s3 delta with
  | none => none
  | some sqD =>
    let S := s2AddC (s2Add x0 x3) (siAdd (siAdd wx.x1 wx.x2) (siAdd wx.x4 wx.x5))
    let twoSqD := s2MulK sqD siTwo56
    match evalDih2D sb S twoSqD y0 x0 x1 x2 x3 x4 x5 (sigBit lf.sig 0),
          evalDih2D sb S twoSqD y1 x1 x2 x0 x4 x5 x3 (sigBit lf.sig 1),
          evalDih2D sb S twoSqD y2 x2 x0 x1 x5 x3 x4 (sigBit lf.sig 2),
          evalDih2D sb S twoSqD y3 x3 x2 x4 x0 x5 x1 (sigBit lf.sig 3),
          evalDih2D sb S twoSqD y4 x4 x0 x5 x1 x3 x2 (sigBit lf.sig 4),
          evalDih2D sb S twoSqD y5 x5 x0 x4 x2 x3 x1 (sigBit lf.sig 5) with
    | some d0, some d1, some d2, some d3, some d4, some d5 =>
        let w0 : SJet2 :=
          if !sc.lm0 then .const (siAdd (siMul56 si4Mm1Pi sc.negG) sc.cB)
          else s2AddC (s2MulK (s2AddC (s2MulK y0 siGchi1) siGchi0) sc.negG) sc.cB
        let w3 : SJet2 :=
          if !sc.lm3 then .const (siMul56 si4Mm1Pi sc.negG)
          else s2MulK (s2AddC (s2MulK y3 siGchi1) siGchi0) sc.negG
        let acc := s2AddC (s2MulK sqD sc.cVol) sc.cBase
        let acc := s2Add acc (s2Mul sb d0 w0)
        let acc := s2Add acc (s2MulK d1 wd.w1)
        let acc := s2Add acc (s2MulK d2 wd.w2)
        let acc := s2Add acc (s2Mul sb d3 w3)
        let acc := s2Add acc (s2MulK d4 wd.w4)
        let acc := s2Add acc (s2MulK d5 wd.w5)
        some (s2Sub acc (evalPoly2DS2 sb pk.poly y0 y3))
    | _, _, _, _, _, _ => none

/-- Check the interval inequality on a terminal two-coordinate box. -/
noncomputable def checkLeaf2DPackedSpec (pk : PackedPoly2DCfg) (root : CBox2) (lf : Leaf2D) : Bool :=
  let b := leaf2DBox lf
  box2SubB b root &&
  box2ValidB b &&
  let sb := mkSBox2 b
  match evalOxCorner2DPacked pk sb lf with
  | some r => s2SlackOk sb r
  | none => false

/-! ## 5. Kernel-Specialized 2D Evaluator (`FlatCoreV2Kernel`, Zero `match` / `if`) -/

/-- Prepare the midpoint and half-width data for the two-coordinate box. -/
@[inline] noncomputable def mkSBox2K (b : CBox2) : SBox2 :=
  ⟨siPackQR56K (qrMid (b.lo 0) (b.hi 0)),
   siPackQR56K (qrMid (b.lo 1) (b.hi 1)),
   packQRUpNat56K (qrRad (b.lo 0) (b.hi 0)),
   packQRUpNat56K (qrRad (b.lo 1) (b.hi 1))⟩

/-- Half-width-weighted bound on the first second-derivative row. -/
@[inline] noncomputable def s2Row0K (w0 w1 : Nat) (e00 e10 : SI) : Nat :=
  natCeilShift56K (Nat.add (wAbsK w0 e00) (wAbsK w1 e10))

/-- Half-width-weighted bound on the second second-derivative row. -/
@[inline] noncomputable def s2Row1K (w0 w1 : Nat) (e10 e11 : SI) : Nat :=
  natCeilShift56K (Nat.add (wAbsK w0 e10) (wAbsK w1 e11))

/-- Enlarge the enclosure by an outward error allowance. -/
@[inline] noncomputable def s2InflK (box : SBox2) (A : SJet2) : Nat :=
  SJet2.casesOn A
    (fun _ => Nat.zero)
    (fun _ g0 g1 => natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
    (fun _ g0 g1 e00 e10 e11 =>
      Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
        (natCeilShift57K (Nat.add (Nat.mul box.w0 (s2Row0K box.w0 box.w1 e00 e10))
                                  (Nat.mul box.w1 (s2Row1K box.w0 box.w1 e10 e11)))))

/-- Add the constant to the midpoint enclosure. -/
@[inline] noncomputable def s2AddCK (A : SJet2) (c : SI) : SJet2 :=
  SJet2.casesOn A
    (fun v => .const (siAddK v c))
    (fun v g0 g1 => .lin (siAddK v c) g0 g1)
    (fun v g0 g1 e00 e10 e11 => .full (siAddK v c) g0 g1 e00 e10 e11)

/-- Negate each value and derivative enclosure. -/
@[inline] noncomputable def s2NegK (A : SJet2) : SJet2 :=
  SJet2.casesOn A
    (fun v => .const (siNegK v))
    (fun v g0 g1 => .lin (siNegK v) (siNegK g0) (siNegK g1))
    (fun v g0 g1 e00 e10 e11 => .full (siNegK v) (siNegK g0) (siNegK g1) (siNegK e00) (siNegK e10) (siNegK e11))

/-- Add the value and derivative enclosures componentwise. -/
noncomputable def s2AddK (A B : SJet2) : SJet2 :=
  SJet2.casesOn A
    (fun av => SJet2.casesOn B
      (fun bv => .const (siAddK av bv))
      (fun bv bg0 bg1 => .lin (siAddK av bv) bg0 bg1)
      (fun bv bg0 bg1 b00 b10 b11 => .full (siAddK av bv) bg0 bg1 b00 b10 b11))
    (fun av ag0 ag1 => SJet2.casesOn B
      (fun bv => .lin (siAddK av bv) ag0 ag1)
      (fun bv bg0 bg1 => .lin (siAddK av bv) (siAddK ag0 bg0) (siAddK ag1 bg1))
      (fun bv bg0 bg1 b00 b10 b11 => .full (siAddK av bv) (siAddK ag0 bg0) (siAddK ag1 bg1) b00 b10 b11))
    (fun av ag0 ag1 a00 a10 a11 => SJet2.casesOn B
      (fun bv => .full (siAddK av bv) ag0 ag1 a00 a10 a11)
      (fun bv bg0 bg1 => .full (siAddK av bv) (siAddK ag0 bg0) (siAddK ag1 bg1) a00 a10 a11)
      (fun bv bg0 bg1 b00 b10 b11 =>
        .full (siAddK av bv) (siAddK ag0 bg0) (siAddK ag1 bg1)
          (siAddK a00 b00) (siAddK a10 b10) (siAddK a11 b11)))

/-- Subtract the value and derivative enclosures componentwise. -/
noncomputable def s2SubK (A B : SJet2) : SJet2 :=
  SJet2.casesOn A
    (fun av => SJet2.casesOn B
      (fun bv => .const (siSubK av bv))
      (fun bv bg0 bg1 => .lin (siSubK av bv) (siNegK bg0) (siNegK bg1))
      (fun bv bg0 bg1 b00 b10 b11 => .full (siSubK av bv) (siNegK bg0) (siNegK bg1) (siNegK b00) (siNegK b10) (siNegK b11)))
    (fun av ag0 ag1 => SJet2.casesOn B
      (fun bv => .lin (siSubK av bv) ag0 ag1)
      (fun bv bg0 bg1 => .lin (siSubK av bv) (siSubK ag0 bg0) (siSubK ag1 bg1))
      (fun bv bg0 bg1 b00 b10 b11 =>
        .full (siSubK av bv) (siSubK ag0 bg0) (siSubK ag1 bg1) (siNegK b00) (siNegK b10) (siNegK b11)))
    (fun av ag0 ag1 a00 a10 a11 => SJet2.casesOn B
      (fun bv => .full (siSubK av bv) ag0 ag1 a00 a10 a11)
      (fun bv bg0 bg1 => .full (siSubK av bv) (siSubK ag0 bg0) (siSubK ag1 bg1) a00 a10 a11)
      (fun bv bg0 bg1 b00 b10 b11 =>
        .full (siSubK av bv) (siSubK ag0 bg0) (siSubK ag1 bg1)
          (siSubK a00 b00) (siSubK a10 b10) (siSubK a11 b11)))

/-- Scale the jet by the constant interval factor. -/
noncomputable def s2MulKK (A : SJet2) (c : SI) : SJet2 :=
  SI.casesOn c (.const .zero)
    (fun _ _ => SJet2.casesOn A
      (fun av => .const (siMul56K av c))
      (fun av g0 g1 => .lin (siMul56K av c) (siMul56K g0 c) (siMul56K g1 c))
      (fun av g0 g1 e00 e10 e11 =>
        .full (siMul56K av c) (siMul56K g0 c) (siMul56K g1 c)
          (siMul56K e00 c) (siMul56K e10 c) (siMul56K e11 c)))
    (fun _ _ => SJet2.casesOn A
      (fun av => .const (siMul56K av c))
      (fun av g0 g1 => .lin (siMul56K av c) (siMul56K g0 c) (siMul56K g1 c))
      (fun av g0 g1 e00 e10 e11 =>
        .full (siMul56K av c) (siMul56K g0 c) (siMul56K g1 c)
          (siMul56K e00 c) (siMul56K e10 c) (siMul56K e11 c)))
    (fun _ _ => SJet2.casesOn A
      (fun av => .const (siMul56K av c))
      (fun av g0 g1 => .lin (siMul56K av c) (siMul56K g0 c) (siMul56K g1 c))
      (fun av g0 g1 e00 e10 e11 =>
        .full (siMul56K av c) (siMul56K g0 c) (siMul56K g1 c)
          (siMul56K e00 c) (siMul56K e10 c) (siMul56K e11 c)))

/-- Square a two-variable Taylor jet and enclose its Hessian terms. -/
@[inline] noncomputable def s2SqEK (VA ae pai paj : SI) : SI :=
  siDblK (siAddK (siMul56K ae VA) (siMul56K pai paj))

/-- Compute a square with the differentiated square rule. -/
noncomputable def s2SqrK (box : SBox2) (A : SJet2) : SJet2 :=
  SJet2.casesOn A
    (fun v => .const (siMul56K v v))
    (fun v g0 g1 =>
      .full (siMul56K v v) (siDblK (siMul56K g0 v)) (siDblK (siMul56K g1 v))
        (siDblK (siMul56K g0 g0)) (siDblK (siMul56K g1 g0)) (siDblK (siMul56K g1 g1)))
    (fun v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0K box.w0 box.w1 e00 e10
      let r1 := s2Row1K box.w0 box.w1 e10 e11
      let VA := siInflateK v (Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
                               (natCeilShift57K (Nat.add (Nat.mul box.w0 r0) (Nat.mul box.w1 r1))))
      let p0 := siInflateK g0 r0
      let p1 := siInflateK g1 r1
      .full (siMul56K v v) (siDblK (siMul56K g0 v)) (siDblK (siMul56K g1 v))
        (s2SqEK VA e00 p0 p0) (s2SqEK VA e10 p1 p0) (s2SqEK VA e11 p1 p1))

/-- Multiply two Taylor jets and bound the product-rule Hessian terms. -/
@[inline] noncomputable def s2MulEK (VA VB ae be pai paj pbi pbj : SI) : SI :=
  siAddK (siAddK (siMul56K be VA) (siMul56K pbi paj))
         (siAddK (siMul56K ae VB) (siMul56K pai pbj))

/-- Multiply a Taylor jet by an affine jet using its zero Hessian. -/
@[inline] noncomputable def s2MulELinK (pai paj pbi pbj : SI) : SI :=
  siAddK (siMul56K pbi paj) (siMul56K pai pbj)

/-- Multiply jets using interval enclosures of the product derivatives. -/
noncomputable def s2MulJetK (box : SBox2) (A B : SJet2) : SJet2 :=
  SJet2.casesOn A
    (fun av => s2MulKK B av)
    (fun av ag0 ag1 => SJet2.casesOn B
      (fun bv => s2MulKK (.lin av ag0 ag1) bv)
      (fun bv bg0 bg1 =>
        .full (siMul56K av bv)
          (siAddK (siMul56K bg0 av) (siMul56K ag0 bv))
          (siAddK (siMul56K bg1 av) (siMul56K ag1 bv))
          (s2MulELinK ag0 ag0 bg0 bg0) (s2MulELinK ag1 ag0 bg1 bg0) (s2MulELinK ag1 ag1 bg1 bg1))
      (fun bv bg0 bg1 b00 b10 b11 =>
        let VA := siInflateK av (natCeilShift56K (Nat.add (wAbsK box.w0 ag0) (wAbsK box.w1 ag1)))
        let r0 := s2Row0K box.w0 box.w1 b00 b10
        let r1 := s2Row1K box.w0 box.w1 b10 b11
        let pb0 := siInflateK bg0 r0
        let pb1 := siInflateK bg1 r1
        .full (siMul56K av bv)
          (siAddK (siMul56K bg0 av) (siMul56K ag0 bv))
          (siAddK (siMul56K bg1 av) (siMul56K ag1 bv))
          (siAddK (siAddK (siMul56K b00 VA) (siMul56K pb0 ag0)) (siMul56K ag0 pb0))
          (siAddK (siAddK (siMul56K b10 VA) (siMul56K pb1 ag0)) (siMul56K ag1 pb0))
          (siAddK (siAddK (siMul56K b11 VA) (siMul56K pb1 ag1)) (siMul56K ag1 pb1))))
    (fun av ag0 ag1 a00 a10 a11 => SJet2.casesOn B
      (fun bv => s2MulKK (.full av ag0 ag1 a00 a10 a11) bv)
      (fun bv bg0 bg1 =>
        let VB := siInflateK bv (natCeilShift56K (Nat.add (wAbsK box.w0 bg0) (wAbsK box.w1 bg1)))
        let r0 := s2Row0K box.w0 box.w1 a00 a10
        let r1 := s2Row1K box.w0 box.w1 a10 a11
        let pa0 := siInflateK ag0 r0
        let pa1 := siInflateK ag1 r1
        .full (siMul56K av bv)
          (siAddK (siMul56K bg0 av) (siMul56K ag0 bv))
          (siAddK (siMul56K bg1 av) (siMul56K ag1 bv))
          (siAddK (siMul56K bg0 pa0) (siAddK (siMul56K a00 VB) (siMul56K pa0 bg0)))
          (siAddK (siMul56K bg1 pa0) (siAddK (siMul56K a10 VB) (siMul56K pa1 bg0)))
          (siAddK (siMul56K bg1 pa1) (siAddK (siMul56K a11 VB) (siMul56K pa1 bg1))))
      (fun bv bg0 bg1 b00 b10 b11 =>
        let ar0 := s2Row0K box.w0 box.w1 a00 a10
        let ar1 := s2Row1K box.w0 box.w1 a10 a11
        let VA := siInflateK av (Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 ag0) (wAbsK box.w1 ag1)))
                                  (natCeilShift57K (Nat.add (Nat.mul box.w0 ar0) (Nat.mul box.w1 ar1))))
        let pa0 := siInflateK ag0 ar0; let pa1 := siInflateK ag1 ar1
        let br0 := s2Row0K box.w0 box.w1 b00 b10
        let br1 := s2Row1K box.w0 box.w1 b10 b11
        let VB := siInflateK bv (Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 bg0) (wAbsK box.w1 bg1)))
                                  (natCeilShift57K (Nat.add (Nat.mul box.w0 br0) (Nat.mul box.w1 br1))))
        let pb0 := siInflateK bg0 br0; let pb1 := siInflateK bg1 br1
        .full (siMul56K av bv)
          (siAddK (siMul56K bg0 av) (siMul56K ag0 bv))
          (siAddK (siMul56K bg1 av) (siMul56K ag1 bv))
          (s2MulEK VA VB a00 b00 pa0 pa0 pb0 pb0)
          (s2MulEK VA VB a10 b10 pa1 pa0 pb1 pb0)
          (s2MulEK VA VB a11 b11 pa1 pa1 pb1 pb1)))

/-- Use the full second-order chain rule to compose the jet with a scalar function. -/
@[inline] noncomputable def s2UnaryFullK (g0 g1 e00 e10 e11 : SI) (r0 r1 : Nat) (uV uFv uFb uSb : SI) : SJet2 :=
  let p0 := siInflateK g0 r0
  let p1 := siInflateK g1 r1
  let s0 := siMul56K p0 uSb
  let s1 := siMul56K p1 uSb
  .full uV (siMul56K g0 uFv) (siMul56K g1 uFv)
    (siAddK (siMul56K s0 p0) (siMul56K e00 uFb))
    (siAddK (siMul56K s0 p1) (siMul56K e10 uFb))
    (siAddK (siMul56K s1 p1) (siMul56K e11 uFb))

/-- Compose a jet with a scalar function when the input jet is affine. -/
@[inline] noncomputable def s2UnaryLinK (g0 g1 : SI) (uV uFv uSb : SI) : SJet2 :=
  let s0 := siMul56K g0 uSb
  let s1 := siMul56K g1 uSb
  .full uV (siMul56K g0 uFv) (siMul56K g1 uFv)
    (siMul56K s0 g0) (siMul56K s0 g1) (siMul56K s1 g1)

/-- Enclose the reciprocal jet on the positive input domain. -/
noncomputable def s2InvPosK (box : SBox2) (A : SJet2) : Option SJet2 :=
  SJet2.casesOn A
    (fun v => Option.casesOn (siInvPos56K v) none (fun r => some (.const r)))
    (fun v g0 g1 =>
      let VB := siInflateK v (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
      Option.casesOn (siInvPos56K v) none fun invV =>
        Option.casesOn (siInvPos56K VB) none fun invB =>
          let invB2 := siMul56K invB invB
          some (s2UnaryLinK g0 g1 invV (siNegK (siMul56K invV invV)) (siDblK (siMul56K invB2 invB))))
    (fun v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0K box.w0 box.w1 e00 e10
      let r1 := s2Row1K box.w0 box.w1 e10 e11
      let VB := siInflateK v (Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
                               (natCeilShift57K (Nat.add (Nat.mul box.w0 r0) (Nat.mul box.w1 r1))))
      Option.casesOn (siInvPos56K v) none fun invV =>
        Option.casesOn (siInvPos56K VB) none fun invB =>
          let invB2 := siMul56K invB invB
          some (s2UnaryFullK g0 g1 e00 e10 e11 r0 r1 invV
            (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB))))

/-- Enclose the square-root jet using the supplied root bounds. -/
noncomputable def s2SqrtK (box : SBox2) (p0 p1 p2 p3 : QR) (A : SJet2) : Option SJet2 :=
  SJet2.casesOn A
    (fun v =>
      Option.casesOn (siSqrtBr56K v p0 p1) none fun uV =>
        Option.casesOn (siSqrtBr56K v p2 p3) none fun uB =>
          Option.casesOn (siInvPos56K (siDblK uV)) none fun _ =>
            Option.casesOn (siInvPos56K (siDblK uB)) none fun _ =>
              Option.casesOn (siInvPos56K (siDblK v)) none fun _ =>
                some (.const uV))
    (fun v g0 g1 =>
      let VB := siInflateK v (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
      Option.casesOn (siSqrtBr56K v p0 p1) none fun uV =>
        Option.casesOn (siSqrtBr56K VB p2 p3) none fun uB =>
          Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
            Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
              Option.casesOn (siInvPos56K (siDblK VB)) none fun inv2VB =>
                some (s2UnaryLinK g0 g1 uV uFv (siNegK (siMul56K uFb inv2VB))))
    (fun v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0K box.w0 box.w1 e00 e10
      let r1 := s2Row1K box.w0 box.w1 e10 e11
      let VB := siInflateK v (Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
                               (natCeilShift57K (Nat.add (Nat.mul box.w0 r0) (Nat.mul box.w1 r1))))
      Option.casesOn (siSqrtBr56K v p0 p1) none fun uV =>
        Option.casesOn (siSqrtBr56K VB p2 p3) none fun uB =>
          Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
            Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
              Option.casesOn (siInvPos56K (siDblK VB)) none fun inv2VB =>
                some (s2UnaryFullK g0 g1 e00 e10 e11 r0 r1 uV uFv uFb (siNegK (siMul56K uFb inv2VB))))

/-- Enclose the arctangent jet using interval derivative bounds. -/
noncomputable def s2AtanK (box : SBox2) (A : SJet2) : SJet2 :=
  SJet2.casesOn A
    (fun v => .const (siAtanValue56K v))
    (fun v g0 g1 =>
      let VB := siInflateK v (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
      s2UnaryLinK g0 g1 (siAtanValue56K v) (siAtanFirst56K v) (siCapTight56K VB))
    (fun v g0 g1 e00 e10 e11 =>
      let r0 := s2Row0K box.w0 box.w1 e00 e10
      let r1 := s2Row1K box.w0 box.w1 e10 e11
      let VB := siInflateK v (Nat.add (natCeilShift56K (Nat.add (wAbsK box.w0 g0) (wAbsK box.w1 g1)))
                               (natCeilShift57K (Nat.add (Nat.mul box.w0 r0) (Nat.mul box.w1 r1))))
      s2UnaryFullK g0 g1 e00 e10 e11 r0 r1
        (siAtanValue56K v) (siAtanFirst56K v) (siAtanFirst56K VB) (siCapTight56K VB))

/-- Check the slack requirement for the two-coordinate interval jet. -/
@[inline] noncomputable def s2SlackOkK (box : SBox2) (root : SJet2) : Bool :=
  SI.casesOn root.val false
    (fun lo _ => Nat.ble (Nat.add (s2InflK box root) (Nat.succ Nat.zero)) lo)
    (fun _ _ => false)
    (fun _ _ => false)

/-- Convert rational polynomial coefficients to packed fixed-scale intervals. -/
noncomputable def packPoly2DK (p : Poly2D) : PackedPoly2D :=
  ⟨⟨siPackQR56K p.m1, siPackQR56K p.m4, siPackQR56K p.c00, siPackQR56K p.c10, siPackQR56K p.c01⟩,
   ⟨siPackQR56K p.c20, siPackQR56K p.c11, siPackQR56K p.c02, siPackQR56K p.c30, siPackQR56K p.c21,
       siPackQR56K p.c12⟩,
   ⟨siPackQR56K p.c03, siPackQR56K p.c40, siPackQR56K p.c31, siPackQR56K p.c22, siPackQR56K p.c13,
       siPackQR56K p.c04⟩,
   ⟨siPackQR56K p.c50, siPackQR56K p.c41, siPackQR56K p.c32, siPackQR56K p.c23, siPackQR56K p.c14, siPackQR56K p.c05⟩⟩

/-- Compute the checker-ready packed configuration for a leaf batch. -/
noncomputable def packPoly2DCfgK (cfg : Poly2DCfg) : PackedPoly2DCfg :=
  let cVol := Bool.casesOn cfg.gHalf siOne12K siOne24K
  let cG := Bool.casesOn cfg.gHalf siOne56 siHalf56
  let negG := Bool.casesOn cfg.gHalf siNegOne56 siNegHalf56
  let y1 := siPackQR56K cfg.w2; let y2 := siPackQR56K cfg.w3
  let y4 := siPackQR56K cfg.w5; let y5 := siPackQR56K cfg.w6
  let mkW := fun yk => siMul56K (siAddK (siMul56K yk siGchi1) siGchi0) negG
  ⟨⟨cfg.lm0, cfg.lm3, cVol, siMul56K si8Mm1 cG, negG, siPackQR56K cfg.cB⟩,
   ⟨y1, y2, y4, y5⟩,
   ⟨siMul56K y1 y1, siMul56K y2 y2, siMul56K y4 y4, siMul56K y5 y5⟩,
   ⟨mkW y1, mkW y2, mkW y4, mkW y5⟩,
   packPoly2DK cfg.poly⟩

/-- Evaluate the dihedral angle as a two-coordinate interval jet. -/
@[inline] noncomputable def evalDih2DK (sb : SBox2) (S twoSqD : SJet2)
    (y1 x1 x2 x3 x4 x5 x6 : SJet2) (shifted : Bool) : Option SJet2 :=
  let d4 := s2AddK (s2MulJetK sb (s2SubK x5 x3) (s2SubK x2 x6))
                   (s2MulJetK sb x1 (s2SubK (s2SubK S (s2MulKK x1 siTwo56)) (s2MulKK x4 siThree56)))
  Option.casesOn (s2InvPosK sb (s2MulJetK sb y1 twoSqD)) none fun invDen =>
    let t := s2MulJetK sb (s2NegK d4) invDen
    Bool.casesOn shifted
      (some (s2AddCK (s2AtanK sb t) siPi2))
      (Option.casesOn (s2InvPosK sb (s2SubK (.const siOne56) t)) none fun inv1mt =>
        some (s2AddCK (s2AtanK sb (s2MulJetK sb (s2AddCK t siOne56) inv1mt)) siPi4))

/-- Add a scaled monomial to the interval Taylor model. -/
@[inline] noncomputable def addMonSIK (acc mon : SJet2) (c : SI) : SJet2 :=
  SI.casesOn c acc
    (fun _ _ => s2AddK acc (s2MulKK mon c))
    (fun _ _ => s2AddK acc (s2MulKK mon c))
    (fun _ _ => s2AddK acc (s2MulKK mon c))

/-- Evaluate the packed polynomial as a second-order two-variable Taylor jet. -/
noncomputable def evalPoly2DS2K (sb : SBox2) (p : PackedPoly2D) (y0 y3 : SJet2) : SJet2 :=
  let p01 := p.p01; let p23 := p.p23; let p34 := p.p34; let p5 := p.p5
  let u1 := s2SubK y0 (.const p01.m1)
  let u4 := s2SubK y3 (.const p01.m4)
  let q5 : SJet2 := .const p5.c50
  let q4 : SJet2 := addMonSIK (.const p34.c40) u4 p5.c41
  let q3 : SJet2 := s2AddCK (s2MulJetK sb u4 (addMonSIK (.const p34.c31) u4 p5.c32)) p23.c30
  let q2 : SJet2 := s2AddCK (s2MulJetK sb u4 (s2AddCK (s2MulJetK sb u4 (addMonSIK (.const p34.c22) u4 p5.c23)) p23.c21)) p23.c20
  let q1 : SJet2 := s2AddCK (s2MulJetK sb u4 (s2AddCK (s2MulJetK sb u4 (s2AddCK (s2MulJetK sb u4 (addMonSIK (.const p34.c13) u4 p5.c14)) p23.c12)) p23.c11)) p01.c10
  let q0 : SJet2 := s2AddCK (s2MulJetK sb u4 (s2AddCK (s2MulJetK sb u4 (s2AddCK (s2MulJetK sb u4 (s2AddCK (s2MulJetK sb u4 (addMonSIK (.const p34.c04) u4 p5.c05)) p34.c03)) p23.c02)) p01.c01)) p01.c00
  s2AddK q0 (s2MulJetK sb u1 (s2AddK q1 (s2MulJetK sb u1 (s2AddK q2 (s2MulJetK sb u1 (s2AddK q3 (s2MulJetK sb u1 (s2AddK q4 (s2MulJetK sb u1 q5)))))))))

/-- Evaluate the Ox3q1h corner expression with packed interval parameters. -/
noncomputable def evalOxCorner2DPackedK (pk : PackedPoly2DCfg) (sb : SBox2) (lf : Leaf2D) : Option SJet2 :=
  let sc := pk.sc; let wy := pk.wy; let wx := pk.wx; let wd := pk.wd
  let y0 : SJet2 := Bool.casesOn (Nat.ble (Nat.succ Nat.zero) sb.w0) (.const sb.c0) (.lin sb.c0 siOne56 .zero)
  let y1 : SJet2 := .const wy.y1; let y2 : SJet2 := .const wy.y2
  let y3 : SJet2 := Bool.casesOn (Nat.ble (Nat.succ Nat.zero) sb.w1) (.const sb.c1) (.lin sb.c1 .zero siOne56)
  let y4 : SJet2 := .const wy.y4; let y5 : SJet2 := .const wy.y5
  let x0 := s2SqrK sb y0; let x1 : SJet2 := .const wx.x1; let x2 : SJet2 := .const wx.x2
  let x3 := s2SqrK sb y3; let x4 : SJet2 := .const wx.x4; let x5 : SJet2 := .const wx.x5
  let a1 := s2SubK (.const (siAddK wx.x1 wx.x2)) x3
  let a2 := s2SubK (s2AddCK x0 wx.x2) x4
  let a3 := s2SubK (s2AddCK x0 wx.x1) x5
  let x12 := siMul56K wx.x1 wx.x2
  let delta := s2AddK
    (s2SubK (s2SubK (s2SubK (s2MulKK (s2MulKK x0 siFour56) x12)
      (s2MulJetK sb x0 (s2SqrK sb a1)))
      (s2MulKK (s2SqrK sb a2) wx.x1))
      (s2MulKK (s2SqrK sb a3) wx.x2))
    (s2MulJetK sb (s2MulJetK sb a1 a2) a3)
  Option.casesOn (s2SqrtK sb lf.s0 lf.s1 lf.s2 lf.s3 delta) none fun sqD =>
    let S := s2AddCK (s2AddK x0 x3) (siAddK (siAddK wx.x1 wx.x2) (siAddK wx.x4 wx.x5))
    let twoSqD := s2MulKK sqD siTwo56
    Option.casesOn (evalDih2DK sb S twoSqD y0 x0 x1 x2 x3 x4 x5 (sigBit lf.sig 0)) none fun d0 =>
      Option.casesOn (evalDih2DK sb S twoSqD y1 x1 x2 x0 x4 x5 x3 (sigBit lf.sig 1)) none fun d1 =>
        Option.casesOn (evalDih2DK sb S twoSqD y2 x2 x0 x1 x5 x3 x4 (sigBit lf.sig 2)) none fun d2 =>
          Option.casesOn (evalDih2DK sb S twoSqD y3 x3 x2 x4 x0 x5 x1 (sigBit lf.sig 3)) none fun d3 =>
            Option.casesOn (evalDih2DK sb S twoSqD y4 x4 x0 x5 x1 x3 x2 (sigBit lf.sig 4)) none fun d4 =>
              Option.casesOn (evalDih2DK sb S twoSqD y5 x5 x0 x4 x2 x3 x1 (sigBit lf.sig 5)) none fun d5 =>
                let w0 : SJet2 :=
                  Bool.casesOn sc.lm0
                    (.const (siAddK (siMul56K si4Mm1Pi sc.negG) sc.cB))
                    (s2AddCK (s2MulKK (s2AddCK (s2MulKK y0 siGchi1) siGchi0) sc.negG) sc.cB)
                let w3 : SJet2 :=
                  Bool.casesOn sc.lm3
                    (.const (siMul56K si4Mm1Pi sc.negG))
                    (s2MulKK (s2AddCK (s2MulKK y3 siGchi1) siGchi0) sc.negG)
                let acc := s2AddCK (s2MulKK sqD sc.cVol) sc.cBase
                let acc := s2AddK acc (s2MulJetK sb d0 w0)
                let acc := s2AddK acc (s2MulKK d1 wd.w1)
                let acc := s2AddK acc (s2MulKK d2 wd.w2)
                let acc := s2AddK acc (s2MulJetK sb d3 w3)
                let acc := s2AddK acc (s2MulKK d4 wd.w4)
                let acc := s2AddK acc (s2MulKK d5 wd.w5)
                some (s2SubK acc (evalPoly2DS2K sb pk.poly y0 y3))

/-- Check the interval inequality on a terminal two-coordinate box. -/
noncomputable def checkLeaf2DPackedK (pk : PackedPoly2DCfg) (root : CBox2) (lf : Leaf2D) : Bool :=
  let b := leaf2DBox lf
  Bool.casesOn (box2SubB b root) false
    (Bool.casesOn (box2ValidB b) false
      (let sb := mkSBox2K b
       Option.casesOn (evalOxCorner2DPackedK pk sb lf) false (fun r => s2SlackOkK sb r)))

/-- Check each terminal interval certificate in the supplied batch. -/
noncomputable def checkLeaf2DBatchListK (pk : PackedPoly2DCfg) (root : CBox2) : List Leaf2D → Bool
  | [] => true
  | lf :: rest => Bool.casesOn (checkLeaf2DPackedK pk root lf) false (checkLeaf2DBatchListK pk root rest)

/-! ## 6. Public 2D Leaf & Batch Checkers (Routed to Kernel Twins) -/

/-- Check the interval inequality on a terminal two-coordinate box. -/
noncomputable def checkLeaf2DPacked (pk : PackedPoly2DCfg) (root : CBox2) (lf : Leaf2D) : Bool :=
  checkLeaf2DPackedK pk root lf

/-- Validate a two-dimensional leaf with the 56-bit fixed-scale Taylor evaluator. -/
noncomputable def checkLeaf2DFlat56 (cfg : Poly2DCfg) (root : CBox2) (lf : Leaf2D) : Bool :=
  checkLeaf2DPackedK (packPoly2DCfgK cfg) root lf

/-- Validate every leaf of the fixed-box batch with the packed Taylor evaluator. -/
noncomputable def checkLeaf2DBatchFlat56 (cfg : Poly2DCfg) (root : CBox2) (leaves : List Leaf2D) : Bool :=
  checkLeaf2DBatchListK (packPoly2DCfgK cfg) root leaves

theorem checkLeaf2DBatchListK_eq_all (pk : PackedPoly2DCfg) (root : CBox2) :
    ∀ leaves : List Leaf2D, checkLeaf2DBatchListK pk root leaves = leaves.all (checkLeaf2DPackedK pk root)
  | [] => rfl
  | lf :: rest => by
    simp only [checkLeaf2DBatchListK, List.all_cons]
    cases checkLeaf2DPackedK pk root lf <;> simp [checkLeaf2DBatchListK_eq_all pk root rest]

theorem checkLeaf2DBatchFlat56_append {cfg : Poly2DCfg} {root : CBox2} {l1 l2 : List Leaf2D}
    (h1 : checkLeaf2DBatchFlat56 cfg root l1 = true)
    (h2 : checkLeaf2DBatchFlat56 cfg root l2 = true) :
    checkLeaf2DBatchFlat56 cfg root (l1 ++ l2) = true := by
  unfold checkLeaf2DBatchFlat56 at *
  rw [checkLeaf2DBatchListK_eq_all] at h1 h2 ⊢
  rw [List.all_append, h1, h2]; rfl

end Kepler.Nli.OxCompact.Masters
