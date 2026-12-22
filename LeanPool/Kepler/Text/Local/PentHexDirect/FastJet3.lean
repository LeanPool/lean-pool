/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Text.Local.PentHexDirect.FastJet3 — Zero-Mathlib Flat 3D `J3` Engine & Evaluators.

Eliminates ALL `Option SRow3/4/5`, `SJet56` tag dispatch, `Bool.casesOn` active-flag checks,
and unused rows 3..5 from 3D transcendental shards (`5T1_Ear`, `6T1_Ear`, `6T1_Mid`, `1BQCutPP_pin`).
Reuses `FlatCoreV2Kernel` scalar `si*K` / `siInvPos56K` / `siSqrtBr56K` / `siAtan*56K` /
`siCapTight56K` and `FlatCoreNatLeaf` pure-`Nat` `SN` primitives.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertCore56

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact


/-- Flat zero-`Option` 3D second-order jet (`dims 0, 1, 2`). -/
structure J3 where
  /-- Midpoint value enclosure. -/
  v : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 0. -/
  g0 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 1. -/
  g1 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 2. -/
  g2 : SI
  /-- Second-derivative interval used in the remainder for coordinates (0, 0). -/
  e00 : SI
  /-- Second-derivative interval used in the remainder for coordinates (1, 0). -/
  e10 : SI
  /-- Second-derivative interval used in the remainder for coordinates (1, 1). -/
  e11 : SI
  /-- Second-derivative interval used in the remainder for coordinates (2, 0). -/
  e20 : SI
  /-- Second-derivative interval used in the remainder for coordinates (2, 1). -/
  e21 : SI
  /-- Second-derivative interval used in the remainder for coordinates (2, 2). -/
  e22 : SI

/-- Constant jet with zero derivatives. -/
@[inline] def j3Const (v : SI) : J3 :=
  ⟨v, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Affine jet with the supplied first derivatives and zero second derivatives. -/
@[inline] def j3Lin (v g0 g1 g2 : SI) : J3 :=
  ⟨v, g0, g1, g2, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Componentwise addition of value and derivative enclosures. -/
@[inline] def j3Add (a b : J3) : J3 :=
  ⟨siAddK a.v b.v,
   siAddK a.g0 b.g0, siAddK a.g1 b.g1, siAddK a.g2 b.g2,
   siAddK a.e00 b.e00, siAddK a.e10 b.e10, siAddK a.e11 b.e11,
   siAddK a.e20 b.e20, siAddK a.e21 b.e21, siAddK a.e22 b.e22⟩

/-- Componentwise subtraction of value and derivative enclosures. -/
@[inline] def j3Sub (a b : J3) : J3 :=
  ⟨siSubK a.v b.v,
   siSubK a.g0 b.g0, siSubK a.g1 b.g1, siSubK a.g2 b.g2,
   siSubK a.e00 b.e00, siSubK a.e10 b.e10, siSubK a.e11 b.e11,
   siSubK a.e20 b.e20, siSubK a.e21 b.e21, siSubK a.e22 b.e22⟩

/-- Negate the value and derivative enclosures. -/
@[inline] def j3Neg (a : J3) : J3 :=
  ⟨siNegK a.v,
   siNegK a.g0, siNegK a.g1, siNegK a.g2,
   siNegK a.e00, siNegK a.e10, siNegK a.e11,
   siNegK a.e20, siNegK a.e21, siNegK a.e22⟩

/-- Kernel-oriented product of two jets. -/
@[inline] def j3MulK (a : J3) (c : SI) : J3 :=
  SI.casesOn c (j3Const .zero)
    (fun _ _ => ⟨siMul56K a.v c,
      siMul56K a.g0 c, siMul56K a.g1 c, siMul56K a.g2 c,
      siMul56K a.e00 c, siMul56K a.e10 c, siMul56K a.e11 c,
      siMul56K a.e20 c, siMul56K a.e21 c, siMul56K a.e22 c⟩)
    (fun _ _ => ⟨siMul56K a.v c,
      siMul56K a.g0 c, siMul56K a.g1 c, siMul56K a.g2 c,
      siMul56K a.e00 c, siMul56K a.e10 c, siMul56K a.e11 c,
      siMul56K a.e20 c, siMul56K a.e21 c, siMul56K a.e22 c⟩)
    (fun _ _ => ⟨siMul56K a.v c,
      siMul56K a.g0 c, siMul56K a.g1 c, siMul56K a.g2 c,
      siMul56K a.e00 c, siMul56K a.e10 c, siMul56K a.e11 c,
      siMul56K a.e20 c, siMul56K a.e21 c, siMul56K a.e22 c⟩)

/-- Kernel-oriented addition of two jets. -/
@[inline] def j3AddK (a : J3) (c : SI) : J3 :=
  ⟨siAddK a.v c, a.g0, a.g1, a.g2, a.e00, a.e10, a.e11, a.e20, a.e21, a.e22⟩

/-- Add an affine function using its midpoint value and constant gradient. -/
@[inline] def j3AddLin (a : J3) (c0 g0 g1 g2 : SI) : J3 :=
  ⟨siAddK a.v c0, siAddK a.g0 g0, siAddK a.g1 g1, siAddK a.g2 g2,
   a.e00, a.e10, a.e11, a.e20, a.e21, a.e22⟩

/-- Build the jet of the square of coordinate 0 directly from its center. -/
@[inline] def j3SqrY0 (c : SI) : J3 :=
  ⟨siMul56K c c, siDblK c, .zero, .zero, phSiTwo, .zero, .zero, .zero, .zero, .zero⟩

/-- Build the jet of the square of coordinate 1 directly from its center. -/
@[inline] def j3SqrY1 (c : SI) : J3 :=
  ⟨siMul56K c c, .zero, siDblK c, .zero, .zero, .zero, phSiTwo, .zero, .zero, .zero⟩

/-- Build the jet of the square of coordinate 2 directly from its center. -/
@[inline] def j3SqrY2 (c : SI) : J3 :=
  ⟨siMul56K c c, .zero, .zero, siDblK c, .zero, .zero, .zero, .zero, .zero, phSiTwo⟩

/-- Build the value, gradient and Hessian of the square of an affine form in three variables. -/
@[inline] def j3SqrLin (v g0 g1 g2 : SI) : J3 :=
  ⟨siMul56K v v,
   siDblK (siMul56K g0 v), siDblK (siMul56K g1 v), siDblK (siMul56K g2 v),
   siDblK (siMul56K g0 g0), siDblK (siMul56K g1 g0), siDblK (siMul56K g1 g1),
   siDblK (siMul56K g2 g0), siDblK (siMul56K g2 g1), siDblK (siMul56K g2 g2)⟩

/-- Value and first-derivative interval bounds over a box with 3 active coordinates. -/
structure J3VBPB where
  /-- Value enclosure across the entire input box. -/
  vb : SI
  /-- First derivative enclosure across the box in coordinate 0. -/
  p0 : SI
  /-- First derivative enclosure across the box in coordinate 1. -/
  p1 : SI
  /-- First derivative enclosure across the box in coordinate 2. -/
  p2 : SI

/-- Enclose the value and first derivatives over the whole box using the midpoint jet. -/
@[inline] def j3VBPB (w : SBoxW) (x : J3) : J3VBPB :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e00) (wAbsK w.w1 x.e10)) (wAbsK w.w2 x.e20))
  let r1 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e10) (wAbsK w.w1 x.e11)) (wAbsK w.w2 x.e21))
  let r2 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e20) (wAbsK w.w1 x.e21)) (wAbsK w.w2 x.e22))
  let herr := natCeilShift57K (Nat.add (Nat.add (Nat.mul w.w0 r0) (Nat.mul w.w1 r1)) (Nat.mul w.w2 r2))
  let gsum := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.g0) (wAbsK w.w1 x.g1)) (wAbsK w.w2 x.g2))
  ⟨siInflateK x.v (Nat.add gsum herr), siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2⟩

/-- First derivative enclosure over the full box. -/
@[inline] def j3PB (w : SBoxW) (x : J3) : SI × SI × SI :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e00) (wAbsK w.w1 x.e10)) (wAbsK w.w2 x.e20))
  let r1 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e10) (wAbsK w.w1 x.e11)) (wAbsK w.w2 x.e21))
  let r2 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e20) (wAbsK w.w1 x.e21)) (wAbsK w.w2 x.e22))
  (siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2)

/-- Square a three-coordinate jet using the inflated value and derivative intervals. -/
@[inline] def j3Sqr (w : SBoxW) (x : J3) : J3 :=
  let pb := j3VBPB w x
  let va := pb.vb
  ⟨siMul56K x.v x.v,
   siDblK (siMul56K x.g0 x.v), siDblK (siMul56K x.g1 x.v), siDblK (siMul56K x.g2 x.v),
   sSqE56K va x.e00 pb.p0 pb.p0,
   sSqE56K va x.e10 pb.p1 pb.p0, sSqE56K va x.e11 pb.p1 pb.p1,
   sSqE56K va x.e20 pb.p2 pb.p0, sSqE56K va x.e21 pb.p2 pb.p1, sSqE56K va x.e22 pb.p2 pb.p2⟩

/-- Enclose a product by the first- and second-order product rules. -/
@[inline] def j3Mul (w : SBoxW) (a b : J3) : J3 :=
  let pa := j3VBPB w a
  let pb := j3VBPB w b
  let va := pa.vb; let vb := pb.vb
  ⟨siMul56K a.v b.v,
   siAddK (siMul56K b.g0 a.v) (siMul56K a.g0 b.v),
   siAddK (siMul56K b.g1 a.v) (siMul56K a.g1 b.v),
   siAddK (siMul56K b.g2 a.v) (siMul56K a.g2 b.v),
   sMulE56K va vb a.e00 b.e00 pa.p0 pa.p0 pb.p0 pb.p0,
   sMulE56K va vb a.e10 b.e10 pa.p1 pa.p0 pb.p1 pb.p0,
   sMulE56K va vb a.e11 b.e11 pa.p1 pa.p1 pb.p1 pb.p1,
   sMulE56K va vb a.e20 b.e20 pa.p2 pa.p0 pb.p2 pb.p0,
   sMulE56K va vb a.e21 b.e21 pa.p2 pa.p1 pb.p2 pb.p1,
   sMulE56K va vb a.e22 b.e22 pa.p2 pa.p2 pb.p2 pb.p2⟩

/-- Multiply `J3` by affine `av + s * (y_0 - c_0)`. -/
@[inline] def j3MulAff0 (w : SBoxW) (av s : SI) (b : J3) : J3 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w.w0 s))
  let (p0, p1, p2) := j3PB w b
  let sp0 := siMul56K s p0
  ⟨siMul56K av b.v,
   siAddK (siMul56K b.g0 av) (siMul56K s b.v), siMul56K b.g1 av, siMul56K b.g2 av,
   siAddK (siAddK (siMul56K b.e00 va) sp0) sp0,
   siAddK (siMul56K b.e10 va) (siMul56K s p1),
   siMul56K b.e11 va,
   siAddK (siMul56K b.e20 va) (siMul56K s p2),
   siMul56K b.e21 va,
   siMul56K b.e22 va⟩

/-- Multiply `J3` by affine `av + s * (y_1 - c_1)`. -/
@[inline] def j3MulAff1 (w : SBoxW) (av s : SI) (b : J3) : J3 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w.w1 s))
  let (p0, p1, p2) := j3PB w b
  let sp1 := siMul56K s p1
  ⟨siMul56K av b.v,
   siMul56K b.g0 av, siAddK (siMul56K b.g1 av) (siMul56K s b.v), siMul56K b.g2 av,
   siMul56K b.e00 va,
   siAddK (siMul56K b.e10 va) (siMul56K s p0),
   siAddK (siAddK (siMul56K b.e11 va) sp1) sp1,
   siMul56K b.e20 va,
   siAddK (siMul56K b.e21 va) (siMul56K s p2),
   siMul56K b.e22 va⟩

/-- Multiply `J3` by affine `av + s * (y_2 - c_2)`. -/
@[inline] def j3MulAff2 (w : SBoxW) (av s : SI) (b : J3) : J3 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w.w2 s))
  let (p0, p1, p2) := j3PB w b
  let sp2 := siMul56K s p2
  ⟨siMul56K av b.v,
   siMul56K b.g0 av, siMul56K b.g1 av, siAddK (siMul56K b.g2 av) (siMul56K s b.v),
   siMul56K b.e00 va,
   siMul56K b.e10 va,
   siMul56K b.e11 va,
   siAddK (siMul56K b.e20 va) (siMul56K s p0),
   siAddK (siMul56K b.e21 va) (siMul56K s p1),
   siAddK (siAddK (siMul56K b.e22 va) sp2) sp2⟩

/-- Apply the second-order chain rule using enclosures of the outer derivatives. -/
@[inline] def j3Unary (x : J3) (p0 p1 p2 uV uFv uFb uSb : SI) : J3 :=
  let s0 := siMul56K p0 uSb; let s1 := siMul56K p1 uSb; let s2 := siMul56K p2 uSb
  ⟨uV,
   siMul56K x.g0 uFv, siMul56K x.g1 uFv, siMul56K x.g2 uFv,
   sUEH56K uFb x.e00 p0 s0,
   sUEH56K uFb x.e10 p1 s0, sUEH56K uFb x.e11 p1 s1,
   sUEH56K uFb x.e20 p2 s0, sUEH56K uFb x.e21 p2 s1, sUEH56K uFb x.e22 p2 s2⟩

/-- Enclose the reciprocal jet on a strictly positive input range. -/
@[inline] def j3InvPos (w : SBoxW) (x : J3) : Option J3 :=
  let pb := j3VBPB w x
  Option.casesOn (siInvPos56K x.v) none fun invV =>
    Option.casesOn (siInvPos56K pb.vb) none fun invB =>
      let invB2 := siMul56K invB invB
      some (j3Unary x pb.p0 pb.p1 pb.p2 invV
        (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB)))

/-- Enclose the square-root jet when the input and derivative denominators are positive. -/
@[inline] def j3Sqrt (w : SBoxW) (p0 p1 p2 p3 : QR) (x : J3) : Option J3 :=
  let pb := j3VBPB w x
  Option.casesOn (siSqrtBr56K x.v p0 p1) none fun uV =>
    Option.casesOn (siSqrtBr56K pb.vb p2 p3) none fun uB =>
      Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
        Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
          Option.casesOn (siInvPos56K (siDblK pb.vb)) none fun inv2VB =>
            some (j3Unary x pb.p0 pb.p1 pb.p2 uV uFv uFb (siNegK (siMul56K uFb inv2VB)))

/-- Enclose the arctangent jet using bounded first and second derivatives. -/
@[inline] def j3Atan (w : SBoxW) (x : J3) : J3 :=
  let pb := j3VBPB w x
  j3Unary x pb.p0 pb.p1 pb.p2 (siAtanValue56K x.v) (siAtanFirst56K x.v)
    (siAtanFirst56K pb.vb) (siCapTight56K pb.vb)

/-- Flat 3D `delta` from squared edge jets `x0..x5` (returns `(delta, a1, a2, a3)`). -/
@[inline] def j3Delta (w : SBoxW) (x0 x1 x2 x3 x4 x5 : J3) : J3 × J3 × J3 × J3 :=
  let a1 := j3Sub (j3Add x1 x2) x3
  let a2 := j3Sub (j3Add x0 x2) x4
  let a3 := j3Sub (j3Add x0 x1) x5
  let xa1 := j3Mul w x0 (j3Sqr w a1)
  let xa2 := j3Mul w x1 (j3Sqr w a2)
  let xa3 := j3Mul w x2 (j3Sqr w a3)
  let t4x := j3Mul w (j3MulK x0 phSiFour) (j3Mul w x1 x2)
  let ta123 := j3Mul w (j3Mul w a1 a2) a3
  (j3Sub (j3Add t4x ta123) (j3Add (j3Add xa1 xa2) xa3), a1, a2, a3)

/-- Evaluate the solid angle jet from the three incident edge lengths and the discriminant root. -/
@[inline] def j3Sol (box : SBox56) (a1 a2 a3 sqrtD : J3) : Option J3 :=
  let y2 : J3 := j3Lin box.c.c2 .zero .zero siOne56
  let y012 := j3MulAff0 box.w box.c.c0 siOne56 (j3MulAff1 box.w box.c.c1 siOne56 y2)
  let eA2 := j3Add (j3MulK y012 phSiTwo)
    (j3Add (j3Add (j3MulAff0 box.w box.c.c0 siOne56 a1) (j3MulAff1 box.w box.c.c1 siOne56 a2))
           (j3MulAff2 box.w box.c.c2 siOne56 a3))
  Option.casesOn (j3InvPos box.w eA2) none fun invEA2 =>
    some (j3MulK (j3Atan box.w (j3Mul box.w sqrtD invEA2)) phSiTwo)

/-- Compute the dihedral angle jet with the angular branch selected by the certificate tag. -/
noncomputable def j3Dih (w : SBoxW) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf : J3) : Option J3 :=
  let d4 := j3Add (j3Mul w (j3Sub xe xc) (j3Sub xb xf))
    (j3Mul w xk (j3Sub (j3Sub S (j3MulK xk phSiTwo)) (j3MulK xd phSiThree)))
  Option.casesOn (j3InvPos w yTwoSqrtD) none fun invDen =>
    let t := j3Mul w (j3Neg d4) invDen
    Bool.casesOn (Nat.beq tag Nat.zero)
      (Bool.casesOn (Nat.beq tag (Nat.succ Nat.zero))
        (Option.casesOn (j3InvPos w (j3AddK t siOne56)) none fun invtp1 =>
          some (j3AddK (j3Atan w (j3Mul w (j3AddK t (siNegK siOne56)) invtp1)) phSiThreePi4))
        (Option.casesOn (j3InvPos w (j3Sub (j3Const siOne56) t)) none fun inv1mt =>
          some (j3AddK (j3Atan w (j3Mul w (j3AddK t siOne56) inv1mt)) phSiPi4)))
      (some (j3AddK (j3Atan w t) phSiPi2))

/-- Closed-form 3D `delta` + `d4_0..2` + `twoEulerAY` for pinned `(d3, d4, d5)` (`1BQCutPP_pin`). -/
structure J3Pre where
  /-- Interval jet of the tetrahedral Cayley–Menger polynomial. -/
  delta : J3
  /-- Midpoint enclosure of edge coordinate 0. -/
  c0 : SI
  /-- Midpoint enclosure of edge coordinate 1. -/
  c1 : SI
  /-- Midpoint enclosure of edge coordinate 2. -/
  c2 : SI
  /-- Squared edge coordinate 0 at the midpoint. -/
  cx0 : SI
  /-- Squared edge coordinate 1 at the midpoint. -/
  cx1 : SI
  /-- Squared edge coordinate 2 at the midpoint. -/
  cx2 : SI
  /-- Squared edge coordinate 3 at the midpoint. -/
  cx3 : SI
  /-- Squared edge coordinate 4 at the midpoint. -/
  cx4 : SI
  /-- Squared edge coordinate 5 at the midpoint. -/
  cx5 : SI
  /-- Enclosure of edge coordinate 0 across the box. -/
  by0 : SI
  /-- Enclosure of edge coordinate 1 across the box. -/
  by1 : SI
  /-- Enclosure of edge coordinate 2 across the box. -/
  by2 : SI
  /-- Enclosure of squared edge coordinate 0 across the box. -/
  bx0 : SI
  /-- Enclosure of squared edge coordinate 1 across the box. -/
  bx1 : SI
  /-- Enclosure of squared edge coordinate 2 across the box. -/
  bx2 : SI
  /-- Law-of-cosines numerator for face slot 1 at the midpoint. -/
  a1c : SI
  /-- Law-of-cosines numerator for face slot 2 at the midpoint. -/
  a2c : SI
  /-- Law-of-cosines numerator for face slot 3 at the midpoint. -/
  a3c : SI
  /-- Midpoint partial derivative of the determinant in squared coordinate 3. -/
  dx3c : SI
  /-- Midpoint partial derivative of the determinant in squared coordinate 4. -/
  dx4c : SI
  /-- Midpoint partial derivative of the determinant in squared coordinate 5. -/
  dx5c : SI
  /-- Edge-square combination used in the determinant derivative at slot 0. -/
  u0b : SI
  /-- Edge-square combination used in the determinant derivative at slot 1. -/
  u1b : SI
  /-- Edge-square combination used in the determinant derivative at slot 2. -/
  u2b : SI

/-- Precompute tetrahedral geometry and its jet on the box with 3 free coordinates. -/
@[inline] def mkJ3Pre (box : SBox56) (d3 d4 d5 : SI) : J3Pre :=
  let c0 := box.c.c0; let c1 := box.c.c1; let c2 := box.c.c2
  let cx0 := siMul56K c0 c0; let cx1 := siMul56K c1 c1; let cx2 := siMul56K c2 c2
  let cx3 := siMul56K d3 d3; let cx4 := siMul56K d4 d4; let cx5 := siMul56K d5 d5
  let u0c := siAddK (siSubK (siSubK (siAddK cx1 cx2) cx0) cx3) (siAddK cx4 cx5)
  let u1c := siAddK (siSubK (siSubK (siAddK cx0 cx2) cx1) cx4) (siAddK cx3 cx5)
  let u2c := siAddK (siSubK (siSubK (siAddK cx0 cx1) cx2) cx5) (siAddK cx3 cx4)
  let a1c := siSubK (siAddK cx1 cx2) cx3
  let a2c := siSubK (siAddK cx0 cx2) cx4
  let a3c := siSubK (siAddK cx0 cx1) cx5
  let dVal := siSubK
    (siAddK (siMul56K (siQuadK cx0) (siMul56K cx1 cx2)) (siMul56K (siMul56K a1c a2c) a3c))
    (siAddK (siAddK (siMul56K cx0 (siMul56K a1c a1c)) (siMul56K cx1 (siMul56K a2c a2c)))
            (siMul56K cx2 (siMul56K a3c a3c)))
  let dx3c := siAddK (siMul56K cx0 (siSubK u0c cx3)) (siMul56K (siSubK cx1 cx5) (siSubK cx4 cx2))
  let dx4c := siAddK (siMul56K cx1 (siSubK u1c cx4)) (siMul56K (siSubK cx2 cx3) (siSubK cx5 cx0))
  let dx5c := siAddK (siMul56K cx2 (siSubK u2c cx5)) (siMul56K (siSubK cx0 cx4) (siSubK cx3 cx1))
  let g0 := siDblK (siMul56K c0 (siAddK (siMul56K cx3 (siSubK u0c cx0)) (siMul56K (siSubK cx1 cx2) (siSubK cx4 cx5))))
  let g1 := siDblK (siMul56K c1 (siAddK (siMul56K cx4 (siSubK u1c cx1)) (siMul56K (siSubK cx2 cx0) (siSubK cx5 cx3))))
  let g2 := siDblK (siMul56K c2 (siAddK (siMul56K cx5 (siSubK u2c cx2)) (siMul56K (siSubK cx0 cx1) (siSubK cx3 cx4))))
  let by0 := Bool.casesOn box.a.a0 c0 (siInflateK c0 box.w.w0)
  let by1 := Bool.casesOn box.a.a1 c1 (siInflateK c1 box.w.w1)
  let by2 := Bool.casesOn box.a.a2 c2 (siInflateK c2 box.w.w2)
  let bx0 := Bool.casesOn box.a.a0 cx0 (siMul56K by0 by0)
  let bx1 := Bool.casesOn box.a.a1 cx1 (siMul56K by1 by1)
  let bx2 := Bool.casesOn box.a.a2 cx2 (siMul56K by2 by2)
  let u0b := siAddK (siSubK (siSubK (siAddK bx1 bx2) bx0) cx3) (siAddK cx4 cx5)
  let u1b := siAddK (siSubK (siSubK (siAddK bx0 bx2) bx1) cx4) (siAddK cx3 cx5)
  let u2b := siAddK (siSubK (siSubK (siAddK bx0 bx1) bx2) cx5) (siAddK cx3 cx4)
  let e00 := siSubK (siDblK (siAddK (siMul56K cx3 (siSubK u0b bx0)) (siMul56K (siSubK bx1 bx2) (siSubK cx4 cx5)))) (siDblK (siQuadK (siMul56K bx0 cx3)))
  let e10 := siQuadK (siMul56K (siMul56K by1 by0) (siSubK (siAddK cx3 cx4) cx5))
  let e11 := siSubK (siDblK (siAddK (siMul56K cx4 (siSubK u1b bx1)) (siMul56K (siSubK bx2 bx0) (siSubK cx5 cx3)))) (siDblK (siQuadK (siMul56K bx1 cx4)))
  let e20 := siQuadK (siMul56K (siMul56K by2 by0) (siAddK (siSubK cx3 cx4) cx5))
  let e21 := siQuadK (siMul56K (siMul56K by2 by1) (siAddK (siSubK cx4 cx3) cx5))
  let e22 := siSubK (siDblK (siAddK (siMul56K cx5 (siSubK u2b bx2)) (siMul56K (siSubK bx0 bx1) (siSubK cx3 cx4)))) (siDblK (siQuadK (siMul56K bx2 cx5)))
  ⟨⟨dVal, g0, g1, g2, e00, e10, e11, e20, e21, e22⟩,
   c0, c1, c2, cx0, cx1, cx2, cx3, cx4, cx5, by0, by1, by2, bx0, bx1, bx2,
   a1c, a2c, a3c, dx3c, dx4c, dx5c, u0b, u1b, u2b⟩

/-- Build the doubled Euler denominator jet from the precomputed incident-edge data. -/
@[inline] def mkJ3EulerA2 (p : J3Pre) : J3 :=
  let v := siAddK (siDblK (siMul56K (siMul56K p.c0 p.c1) p.c2))
             (siAddK (siAddK (siMul56K p.c0 p.a1c) (siMul56K p.c1 p.a2c)) (siMul56K p.c2 p.a3c))
  let g0 := siAddK (siAddK (siDblK (siMul56K p.c1 p.c2)) p.a1c) (siDblK (siMul56K p.c0 (siAddK p.c1 p.c2)))
  let g1 := siAddK (siAddK (siDblK (siMul56K p.c0 p.c2)) p.a2c) (siDblK (siMul56K p.c1 (siAddK p.c0 p.c2)))
  let g2 := siAddK (siAddK (siDblK (siMul56K p.c0 p.c1)) p.a3c) (siDblK (siMul56K p.c2 (siAddK p.c0 p.c1)))
  let s012 := siDblK (siAddK (siAddK p.by0 p.by1) p.by2)
  ⟨v, g0, g1, g2, siDblK (siAddK p.by1 p.by2), s012, siDblK (siAddK p.by0 p.by2),
   s012, s012, siDblK (siAddK p.by0 p.by1)⟩

/-- Construct the determinant partial-derivative jet for slot 0 on a 3-coordinate face. -/
@[inline] def mkJ3D4At0 (p : J3Pre) : J3 :=
  ⟨p.dx3c,
   siDblK (siMul56K p.c0 (siSubK (siSubK (siAddK (siAddK p.cx1 p.cx2) (siAddK p.cx4 p.cx5)) (siDblK p.cx0)) (siDblK p.cx3))),
   siDblK (siMul56K p.c1 (siAddK (siSubK p.cx0 p.cx2) p.cx4)),
   siDblK (siMul56K p.c2 (siAddK (siSubK p.cx0 p.cx1) p.cx5)),
   siSubK (siDblK (siSubK (siSubK p.u0b p.bx0) p.cx3)) (siQuadK (siDblK p.bx0)),
   siQuadK (siMul56K p.by1 p.by0),
   siDblK (siAddK (siSubK p.bx0 p.bx2) p.cx4),
   siQuadK (siMul56K p.by2 p.by0),
   siNegK (siQuadK (siMul56K p.by2 p.by1)),
   siDblK (siAddK (siSubK p.bx0 p.bx1) p.cx5)⟩

/-- Construct the determinant partial-derivative jet for slot 1 on a 3-coordinate face. -/
@[inline] def mkJ3D4_1 (p : J3Pre) : J3 :=
  ⟨p.dx4c,
   siDblK (siMul56K p.c0 (siAddK (siSubK p.cx1 p.cx2) p.cx3)),
   siDblK (siMul56K p.c1 (siSubK (siSubK (siAddK (siAddK p.cx0 p.cx2) (siAddK p.cx3 p.cx5)) (siDblK p.cx1)) (siDblK p.cx4))),
   siDblK (siMul56K p.c2 (siAddK (siSubK p.cx1 p.cx0) p.cx5)),
   siDblK (siAddK (siSubK p.bx1 p.bx2) p.cx3),
   siQuadK (siMul56K p.by1 p.by0),
   siSubK (siDblK (siSubK (siSubK p.u1b p.bx1) p.cx4)) (siQuadK (siDblK p.bx1)),
   siNegK (siQuadK (siMul56K p.by2 p.by0)),
   siQuadK (siMul56K p.by2 p.by1),
   siDblK (siAddK (siSubK p.bx1 p.bx0) p.cx5)⟩

/-- Construct the determinant partial-derivative jet for slot 2 on a 3-coordinate face. -/
@[inline] def mkJ3D4_2 (p : J3Pre) : J3 :=
  ⟨p.dx5c,
   siDblK (siMul56K p.c0 (siAddK (siSubK p.cx2 p.cx1) p.cx3)),
   siDblK (siMul56K p.c1 (siAddK (siSubK p.cx2 p.cx0) p.cx4)),
   siDblK (siMul56K p.c2 (siSubK (siSubK (siAddK (siAddK p.cx0 p.cx1) (siAddK p.cx3 p.cx4)) (siDblK p.cx2)) (siDblK p.cx5))),
   siDblK (siAddK (siSubK p.bx2 p.bx1) p.cx3),
   siNegK (siQuadK (siMul56K p.by1 p.by0)),
   siDblK (siAddK (siSubK p.bx2 p.bx0) p.cx4),
   siQuadK (siMul56K p.by2 p.by0),
   siQuadK (siMul56K p.by2 p.by1),
   siSubK (siDblK (siSubK (siSubK p.u2b p.bx2) p.cx5)) (siQuadK (siDblK p.bx2))⟩

/-- Evaluate the selected dihedral-angle jet from the precomputed tetrahedral data. -/
noncomputable def j3DihAnalytic (w : SBoxW) (tag : Nat) (d4 yTwoSqrtD : J3) : Option J3 :=
  Option.casesOn (j3InvPos w yTwoSqrtD) none fun invDen =>
    let t := j3Mul w (j3Neg d4) invDen
    Bool.casesOn (Nat.beq tag Nat.zero)
      (Bool.casesOn (Nat.beq tag (Nat.succ Nat.zero))
        (Option.casesOn (j3InvPos w (j3AddK t siOne56)) none fun invtp1 =>
          some (j3AddK (j3Atan w (j3Mul w (j3AddK t (siNegK siOne56)) invtp1)) phSiThreePi4))
        (Option.casesOn (j3InvPos w (j3Sub (j3Const siOne56) t)) none fun inv1mt =>
          some (j3AddK (j3Atan w (j3Mul w (j3AddK t siOne56) inv1mt)) phSiPi4)))
      (some (j3AddK (j3Atan w t) phSiPi2))

/-- Fast 3D `sol`-factored Euler ear evaluator (`5T1_Ear`, `6T1_Ear`). -/
noncomputable def evPh3EarSol (d3_0 s3_0 s3_1 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J3 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    let x0 := j3SqrY0 box.c.c0
    let x1 := j3SqrY1 box.c.c1
    let x2 := j3SqrY2 box.c.c2
    let d3v := siAddK (siAddK d3_0 (siMul56K s3_0 box.c.c0)) (siMul56K s3_1 (siAddK box.c.c1 box.c.c2))
    let x3 := j3SqrLin d3v s3_0 s3_1 s3_1
    let x4 := j3Const phSiFour
    let x5 := j3Const phSiFour
    let (delta, a1, a2, a3) := j3Delta box.w x0 x1 x2 x3 x4 x5
    Option.casesOn (j3Sqrt box.w s0 s1 s2 s3 delta) none fun sqrtD =>
      let S := j3Add (j3Add (j3Add x0 x1) x2) (j3Add x3 (j3Const phSiEight))
      let twoSqrtD := j3MulK sqrtD phSiTwo
      Option.casesOn (j3Sol box a1 a2 a3 sqrtD) none fun sol =>
        Option.casesOn (j3Dih box.w t0 S (j3MulAff0 box.w box.c.c0 siOne56 twoSqrtD) x0 x1 x2 x3 x4 x5) none fun dih0 =>
          Option.casesOn (j3Dih box.w t1 S (j3MulAff1 box.w box.c.c1 siOne56 twoSqrtD) x1 x2 x0 x4 x5 x3) none fun dih1 =>
            Option.casesOn (j3Dih box.w t2 S (j3MulAff2 box.w box.c.c2 siOne56 twoSqrtD) x2 x0 x1 x5 x3 x4) none fun dih2 =>
              let v0 := siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope
              let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope
              let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope
              let main := j3Add sol (j3Add (j3Add (j3MulAff0 box.w v0 phSiRhoSlope dih0)
                                                  (j3MulAff1 box.w v1 phSiRhoSlope dih1))
                                           (j3MulAff2 box.w v2 phSiRhoSlope dih2))
              let linC := siAddK (siAddK (siAddK c0Eff (siMul56K cy0 box.c.c0))
                                         (siAddK (siMul56K cy1 box.c.c1) (siMul56K cy2 box.c.c2)))
                                 (siMul56K c3 d3v)
              some (j3AddLin main linC
                (siAddK cy0 (siMul56K c3 s3_0))
                (siAddK cy1 (siMul56K c3 s3_1))
                (siAddK cy2 (siMul56K c3 s3_1)))
  | _ => none

/-- Fast 3D `nosol` middle-triangle evaluator (`6T1_Mid`, all 35 buckets). -/
noncomputable def evPh3Mid6 (b0 b1 b2 : Nat) (cGoal : QR)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J3 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    let (d3_0, s3_1) := bk6SpecSI b0
    let (d4_0, s4)   := bk6SpecSI b1
    let (d5_0, s5)   := bk6SpecSI b2
    let c0Eff := siSubK (siPackQR56K cGoal) phSiPiPlusSol0
    let x0 := j3SqrY0 box.c.c0
    let x1 := j3SqrY1 box.c.c1
    let x2 := j3SqrY2 box.c.c2
    let x3 := j3SqrLin (siAddK d3_0 (siMul56K s3_1 (siAddK box.c.c1 box.c.c2))) .zero s3_1 s3_1
    let x4 := j3SqrLin (siAddK d4_0 (siMul56K s4 (siAddK box.c.c0 box.c.c2))) s4 .zero s4
    let x5 := j3SqrLin (siAddK d5_0 (siMul56K s5 (siAddK box.c.c0 box.c.c1))) s5 s5 .zero
    let delta := (j3Delta box.w x0 x1 x2 x3 x4 x5).1
    Option.casesOn (j3Sqrt box.w s0 s1 s2 s3 delta) none fun sqrtD =>
      let S := j3Add (j3Add (j3Add x0 x1) x2) (j3Add (j3Add x3 x4) x5)
      let twoSqrtD := j3MulK sqrtD phSiTwo
      Option.casesOn (j3Dih box.w t0 S (j3MulAff0 box.w box.c.c0 siOne56 twoSqrtD) x0 x1 x2 x3 x4 x5) none fun dih0 =>
        Option.casesOn (j3Dih box.w t1 S (j3MulAff1 box.w box.c.c1 siOne56 twoSqrtD) x1 x2 x0 x4 x5 x3) none fun dih1 =>
          Option.casesOn (j3Dih box.w t2 S (j3MulAff2 box.w box.c.c2 siOne56 twoSqrtD) x2 x0 x1 x5 x3 x4) none fun dih2 =>
            let r0 := siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)
            let r1 := siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)
            let r2 := siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)
            let sumRD := j3Add (j3Add (j3MulAff0 box.w r0 phSiRhoSlope dih0)
                                      (j3MulAff1 box.w r1 phSiRhoSlope dih1))
                               (j3MulAff2 box.w r2 phSiRhoSlope dih2)
            some (j3AddK sumRD c0Eff)
  | _ => none

/-- Fast 3D closed-form Lagrange evaluator for pinned `(d3, d4, d5)` (`1BQCutPP_pin`). -/
noncomputable def evPh3Lagrange (d3 d4 d5 cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J3 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    let pre := mkJ3Pre box d3 d4 d5
    Option.casesOn (j3Sqrt box.w s0 s1 s2 s3 pre.delta) none fun sqrtD =>
      Option.casesOn (j3InvPos box.w (mkJ3EulerA2 pre)) none fun invEA2 =>
        let sol := j3MulK (j3Atan box.w (j3Mul box.w sqrtD invEA2)) phSiTwo
        let twoSqrtD := j3MulK sqrtD phSiTwo
        Option.casesOn (j3DihAnalytic box.w t0 (mkJ3D4At0 pre) (j3MulAff0 box.w box.c.c0 siOne56 twoSqrtD)) none fun dih0 =>
          Option.casesOn (j3DihAnalytic box.w t1 (mkJ3D4_1 pre) (j3MulAff1 box.w box.c.c1 siOne56 twoSqrtD)) none fun dih1 =>
            Option.casesOn (j3DihAnalytic box.w t2 (mkJ3D4_2 pre) (j3MulAff2 box.w box.c.c2 siOne56 twoSqrtD)) none fun dih2 =>
              let v0 := siAddK (siMul56K (siSubK box.c.c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
              let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiHalfRhoSlope
              let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiHalfRhoSlope
              let main := j3Add (j3MulK sol cHalfSub)
                (j3Add (j3Add (j3MulAff0 box.w v0 phSiHalfRhoSlope dih0)
                              (j3MulAff1 box.w v1 phSiHalfRhoSlope dih1))
                       (j3MulAff2 box.w v2 phSiHalfRhoSlope dih2))
              let linC := siAddK c0Eff (siMul56K cR1 (siSubK (siDblK box.c.c0) (siAddK box.c.c1 box.c.c2)))
              let negR1 := siNegK cR1
              some (j3AddLin main linC (siDblK cR1) negR1 negR1)
  | _ => none

/-- Fast 3D closed-form Euler evaluator for pinned `(d3, d4, d5)` (`1AMid*` 3D faces). -/
noncomputable def evPh3Euler (d3 d4 d5 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J3 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    let pre := mkJ3Pre box d3 d4 d5
    Option.casesOn (j3Sqrt box.w s0 s1 s2 s3 pre.delta) none fun sqrtD =>
      Option.casesOn (j3InvPos box.w (mkJ3EulerA2 pre)) none fun invEA2 =>
        let sol := j3MulK (j3Atan box.w (j3Mul box.w sqrtD invEA2)) phSiTwo
        let twoSqrtD := j3MulK sqrtD phSiTwo
        Option.casesOn (j3DihAnalytic box.w t0 (mkJ3D4At0 pre) (j3MulAff0 box.w box.c.c0 siOne56 twoSqrtD)) none fun dih0 =>
          Option.casesOn (j3DihAnalytic box.w t1 (mkJ3D4_1 pre) (j3MulAff1 box.w box.c.c1 siOne56 twoSqrtD)) none fun dih1 =>
            Option.casesOn (j3DihAnalytic box.w t2 (mkJ3D4_2 pre) (j3MulAff2 box.w box.c.c2 siOne56 twoSqrtD)) none fun dih2 =>
              let v0 := siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope
              let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope
              let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope
              let main := j3Add sol (j3Add (j3Add (j3MulAff0 box.w v0 phSiRhoSlope dih0)
                                                  (j3MulAff1 box.w v1 phSiRhoSlope dih1))
                                           (j3MulAff2 box.w v2 phSiRhoSlope dih2))
              some (j3AddK main c0Eff)
  | _ => none

/-- Fast O(1) 3D linear guard (`c0 + c1*y0 + c2*y1 + c3*y2`). -/
noncomputable def evPh3Linear (c0 c1 c2 c3 : SI)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option J3 :=
  let v := siAddK (siAddK c0 (siMul56K c1 box.c.c0))
                  (siAddK (siMul56K c2 box.c.c1) (siMul56K c3 box.c.c2))
  some (j3Lin v c1 c2 c3)

/-! ## Pure-`Nat` 3D Leaf Checkers & Tree Checker -/

/-- Check the slack conditions for the quadratic interval certificate. -/
def j3SlackOk (box : SBox56) (root : J3) : Bool :=
  SI.casesOn root.v false
    (fun lo _ =>
      let w := box.w
      let r0 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 root.e00) (wAbsK w.w1 root.e10)) (wAbsK w.w2 root.e20))
      let r1 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 root.e10) (wAbsK w.w1 root.e11)) (wAbsK w.w2 root.e21))
      let r2 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 root.e20) (wAbsK w.w1 root.e21)) (wAbsK w.w2 root.e22))
      let herr := natCeilShift57K (Nat.add (Nat.add (Nat.mul w.w0 r0) (Nat.mul w.w1 r1)) (Nat.mul w.w2 r2))
      let gsum := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 root.g0) (wAbsK w.w1 root.g1)) (wAbsK w.w2 root.g2))
      Nat.ble (Nat.add (Nat.add gsum herr) (Nat.succ Nat.zero)) lo)
    (fun _ _ => false) (fun _ _ => false)

/-- Check the quadratic enclosure supplied for this leaf. -/
def j3CheckQuadCert (box : SBox56) (root : J3) : Bool :=
  SI.casesOn root.v false
    (fun vLo _ =>
      let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2
      let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
      let h10 : Nat := Bool.casesOn act1 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK root.e10))
      let h20 : Nat := Bool.casesOn act2 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK root.e20))
      let h21 : Nat := Bool.casesOn act2 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK root.e21))
      let off0 := Bool.casesOn act0 Nat.zero (Nat.add (snNatCeilDiv (Nat.mul h10 w1) w0) (snNatCeilDiv (Nat.mul h20 w2) w0))
      let off1 := Bool.casesOn act1 Nat.zero (Nat.add (snNatCeilDiv (Nat.mul h10 w0) w1) (snNatCeilDiv (Nat.mul h21 w2) w1))
      let off2 := Bool.casesOn act2 Nat.zero (Nat.add (snNatCeilDiv (Nat.mul h20 w0) w2) (snNatCeilDiv (Nat.mul h21 w1) w2))
      let c0 := sQuadCostOne act0 w0 root.g0 root.e00 off0
      let c1 := sQuadCostOne act1 w1 root.g1 root.e11 off1
      let c2 := sQuadCostOne act2 w2 root.g2 root.e22 off2
      SN.casesOn (snAdd (snAdd c0 c1) c2)
        (fun tot => Nat.ble (Nat.add tot (Nat.succ Nat.zero)) vLo)
        (fun tot => Bool.casesOn (Nat.beq tot Nat.zero) true (Nat.ble (Nat.succ Nat.zero) vLo)))
    (fun _ _ => false) (fun _ _ => false)

/-- Check the dual and Cholesky data that witness the quadratic bound. -/
def j3CheckDualChol (box : SBox56) (root : J3) (lam1024 : Fin 6 → Nat) : Bool :=
  SI.casesOn root.v false
    (fun vLo _ =>
      let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2
      let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
      let p10 : SN × Nat := Bool.casesOn act1 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad root.e10))
      let p20 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad root.e20))
      let p21 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad root.e21))
      let off0 := Bool.casesOn act0 Nat.zero (Nat.add (snNatCeilDiv (Nat.mul p10.2 w1) w0) (snNatCeilDiv (Nat.mul p20.2 w2) w0))
      let off1 := Bool.casesOn act1 Nat.zero (Nat.add (snNatCeilDiv (Nat.mul p10.2 w0) w1) (snNatCeilDiv (Nat.mul p21.2 w2) w1))
      let off2 := Bool.casesOn act2 Nat.zero (Nat.add (snNatCeilDiv (Nat.mul p20.2 w0) w2) (snNatCeilDiv (Nat.mul p21.2 w1) w2))
      let lam0 := Nat.mul (lam1024 0) 70368744177664
      let lam1 := Nat.mul (lam1024 1) 70368744177664
      let lam2 := Nat.mul (lam1024 2) 70368744177664
      let a00 := Bool.casesOn act0 snZero (snAdd (snSub (siLoSN root.e00) (.pos off0)) (.pos lam0))
      let a11 := Bool.casesOn act1 snZero (snAdd (snSub (siLoSN root.e11) (.pos off1)) (.pos lam1))
      let a22 := Bool.casesOn act2 snZero (snAdd (snSub (siLoSN root.e22) (.pos off2)) (.pos lam2))
      let a10 := p10.1; let a20 := p20.1; let a21 := p21.1
      let gp0 : SN × Nat := Bool.casesOn act0 (snZero, Nat.zero) (siMidRad root.g0)
      let gp1 : SN × Nat := Bool.casesOn act1 (snZero, Nat.zero) (siMidRad root.g1)
      let gp2 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (siMidRad root.g2)
      let g0 := gp0.1; let g1 := gp1.1; let g2 := gp2.1
      let rg0 := gp0.2; let rg1 := gp1.2; let rg2 := gp2.2
      Option.casesOn (Bool.casesOn act0 (some (Nat.succ Nat.zero)) (snToPosNat? a00)) false fun d0 =>
        let l10 := Bool.casesOn act0 snZero (Bool.casesOn act1 snZero (snFloorDivPos (snMulNat a10 268435456) d0))
        let l20 := Bool.casesOn act0 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat a20 268435456) d0))
        let d1s := Bool.casesOn act1 (.pos (Nat.succ Nat.zero)) (snSub a11 (Bool.casesOn act0 snZero (snSubT l10 l10 d0)))
        Option.casesOn (Bool.casesOn act1 (some (Nat.succ Nat.zero)) (snToPosNat? d1s)) false fun d1 =>
          let l21 := Bool.casesOn act1 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat (snSub a21 (Bool.casesOn act0 snZero (snSubT l20 l10 d0))) 268435456) d1))
          let d2s := Bool.casesOn act2 (.pos (Nat.succ Nat.zero)) (snSub (snSub a22 (Bool.casesOn act0 snZero (snSubT l20 l20 d0))) (Bool.casesOn act1 snZero (snSubT l21 l21 d1)))
          Option.casesOn (Bool.casesOn act2 (some (Nat.succ Nat.zero)) (snToPosNat? d2s)) false fun d2 =>
            let q10 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act1 (snZero, snZero) (snFloorCeil28 (snMul l10 g0)))
            let y1 := Bool.casesOn act1 snZero (snSub g1 q10.1)
            let q20 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l20 g0)))
            let q21 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l21 y1)))
            let y2 := Bool.casesOn act2 snZero (snSub (snSub g2 q20.1) q21.1)
            let lin0 := Bool.casesOn act0 Nat.zero (snNatCeilShift56 (Nat.mul rg0 w0))
            let lin1 := Bool.casesOn act1 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10.1 y1) (snAdd q10.2 y1)) rg1) w1))
            let lin2 := Bool.casesOn act2 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd (snAdd q20.1 q21.1) y2) (snAdd (snAdd q20.2 q21.2) y2)) rg2) w2))
            let totLin := Nat.add (Nat.add lin0 lin1) lin2
            let q0 := Bool.casesOn act0 Nat.zero (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
            let q1 := Bool.casesOn act1 Nat.zero (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
            let q2 := Bool.casesOn act2 Nat.zero (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
            let totQ := Nat.add (Nat.add q0 q1) q2
            Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ))
              (let fcT (a b : SN) (d : Nat) := snFloorCeil56 (snMulNat (snMul a b) d)
               let fcL (a : SN) (d : Nat) := snFloorCeil28 (snMulNat a d)
               let r10 := Bool.casesOn act1 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l10 d0; snBracketRes a10 p.1 p.2))
               let r20 := Bool.casesOn act2 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l20 d0; snBracketRes a20 p.1 p.2))
               let r21 := Bool.casesOn act2 Nat.zero (Bool.casesOn act1 Nat.zero
                 (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l20 l10 d0)
                  let p1 := fcL l21 d1
                  snBracketRes a21 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
               let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
               let sh0 := Bool.casesOn act0 Nat.zero (let mo := Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0) (snNatCeilDiv (Nat.mul r20 w2) w0); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0 (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
               let sh1 := Bool.casesOn act1 Nat.zero (let md := Nat.add (Bool.casesOn act0 Nat.zero (sqC l10 d0)) d1; let mo := Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 (snSubPos (.pos (Nat.add md mo)) a11)) w1) w1))
               let sh2 := Bool.casesOn act2 Nat.zero (let md := Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l20 d0)) (Bool.casesOn act1 Nat.zero (sqC l21 d1))) d2; let mo := Nat.add (snNatCeilDiv (Nat.mul r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 (snSubPos (.pos (Nat.add md mo)) a22)) w2) w2))
               let totSh := Nat.add (Nat.add sh0 sh1) sh2
               Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
              false)
    (fun _ _ => false) (fun _ _ => false)

/-- Check the derivative sign in the proposed monotone coordinate. -/
def j3CheckMonoDir (box : SBox56) (root : J3) (dim : Fin 6) (toHi : Bool) : Bool :=
  let d := dim.val
  let act := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) (Bool.casesOn (Nat.beq d 2) false box.a.a2) box.a.a1) box.a.a0
  Bool.casesOn act false
    (let (p0, p1, p2) := j3PB box.w root
     let p := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) p2 p1) p0
     Bool.casesOn toHi
       (SI.casesOn p true (fun _ _ => true) (fun a _ => Nat.beq a Nat.zero) (fun a _ => Nat.beq a Nat.zero))
       (SI.casesOn p true (fun _ b => Nat.beq b Nat.zero) (fun _ _ => true) (fun _ b => Nat.beq b Nat.zero)))

/-- Check the coordinate concavity condition used for a boundary reduction. -/
def j3CheckConcave (box : SBox56) (root : J3) (dim : Fin 6) : Bool :=
  let d := dim.val
  let act := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) (Bool.casesOn (Nat.beq d 2) false box.a.a2) box.a.a1) box.a.a0
  Bool.casesOn act false
    (let diag := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) root.e22 root.e11) root.e00
     siNonPosK diag)

/-- Check a terminal interval certificate on its assigned box. -/
noncomputable def checkPhLeaf3 (evs : List (SBox56 → Nat → List QR → Option J3))
    (cur : CBox6) (idx : Nat) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => j3SlackOk box root
             | none => false
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => j3CheckQuadCert box root
             | none => false
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => j3CheckDualChol box root lam
             | none => false
         | none => false)
  | _ => false

/-- Recursively verify subdivisions and reductions in the proof tree. -/
noncomputable def checkPhTree3 (evs : List (SBox56 → Nat → List QR → Option J3))
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t t s => checkPhLeaf3 evs cur 0 (.k2t t s)
  | cur, .quad t s => checkPhLeaf3 evs cur 0 (.quad t s)
  | cur, .dualChol t s l => checkPhLeaf3 evs cur 0 (.dualChol t s l)
  | cur, .disj idx leaf => checkPhLeaf3 evs cur idx leaf
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkPhTree3 evs symPairs (boxSplitLeft cur dim cut) l &&
      checkPhTree3 evs symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match evs with
      | [ev] =>
          if (Bool.casesOn (boxValidB cur.lo cur.hi) false
               (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j3CheckMonoDir box root dim toHi | none => false) : Bool)
          then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkPhTree3 [ev] nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match evs with
      | [ev] =>
          if (Bool.casesOn (boxValidB cur.lo cur.hi) false
               (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j3CheckConcave box root dim | none => false) : Bool)
          then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkPhTree3 [ev] nspLo (boxPinFace cur dim false) loChild &&
            checkPhTree3 [ev] nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | _, _ => false

theorem checkPhTree3_bisect_eq
    {evs : List (SBox56 → Nat → List QR → Option J3)}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkPhTree3 evs symPairs bL l = true)
    (hr : checkPhTree3 evs symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree3 evs symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkPhTree3, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkPhTree3_monoPin_eq
    {ev : SBox56 → Nat → List QR → Option J3}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hm : (Bool.casesOn (boxValidB cur.lo cur.hi) false
      (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j3CheckMonoDir box root dim toHi | none => false) : Bool) = true)
    (hc : checkPhTree3 [ev] (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree3 [ev] symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  simp only [checkPhTree3, hm, ↓reduceIte]
  exact hc

theorem checkPhTree3_concaveSplit_eq
    {ev : SBox56 → Nat → List QR → Option J3}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hc : (Bool.casesOn (boxValidB cur.lo cur.hi) false
      (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j3CheckConcave box root dim | none => false) : Bool) = true)
    (hlo : checkPhTree3 [ev] (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkPhTree3 [ev] (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree3 [ev] symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  simp only [checkPhTree3, hc, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

/-! ## QR-Parameterized Shards Aliases -/

/-- Evaluate the three-variable ear solid-angle expression with rational coefficients and root
witnesses. -/
noncomputable def evPh3EarSolQR (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : QR) :
    SBox56 → Nat → List QR → Option J3 :=
  evPh3EarSol (siPackQR56K d3_0) (siPackQR56K s3_0) (siPackQR56K s3_1)
    (siSubK (siPackQR56K c0) phSiSol0)
    (siPackQR56K cy0) (siPackQR56K cy1) (siPackQR56K cy2) (siPackQR56K c3)

/-- Evaluate the affine three-variable target with rational coefficients. -/
noncomputable def evPh3LinearQR (c0 c1 c2 c3 : QR) :
    SBox56 → Nat → List QR → Option J3 :=
  evPh3Linear (siPackQR56K c0) (siPackQR56K c1) (siPackQR56K c2) (siPackQR56K c3)

/-- Evaluate the cut Lagrange target with the two fixed peripheral edges both at 2.52. -/
noncomputable def evPh3At1BQCutPP : SBox56 → Nat → List QR → Option J3 :=
  evPh3Lagrange (siPackQR56 (mkQ 301 100)) (siPackQR56 (mkQ 63 25)) (siPackQR56 (mkQ 63 25))
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut

/-- Evaluate the cut Lagrange target on the three-variable slice with a peripheral edge at two. -/
noncomputable def evPh3At1BQCutSP3D : SBox56 → Nat → List QR → Option J3 :=
  evPh3Lagrange (siPackQR56 (mkQ 301 100)) (siPackQR56 (mkQ 2 1)) (siPackQR56 (mkQ 301 100))
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut

/-- Evaluate the Euler midpoint target on the slice with fixed edges two, 2.52 and 2.52. -/
noncomputable def evPh3At1AMid : SBox56 → Nat → List QR → Option J3 :=
  evPh3Euler (siPackQR56 (mkQ 2 1)) (siPackQR56 (mkQ 63 25)) (siPackQR56 (mkQ 63 25)) c0EffPh1AMid

/-- Evaluate the Euler midpoint target with its two fixed edges at the diagonal threshold. -/
noncomputable def evPh3At1AMidDiag : SBox56 → Nat → List QR → Option J3 :=
  evPh3Euler (siPackQR56 (mkQ 2 1)) (siPackQR56 (mkQ 7071 2500)) (siPackQR56 (mkQ 7071 2500)) c0EffPh1AMidDiag

/-- Evaluate the Euler midpoint target with all three fixed edges at 2.52. -/
noncomputable def evPh3At1AMidPro : SBox56 → Nat → List QR → Option J3 :=
  evPh3Euler (siPackQR56 (mkQ 63 25)) (siPackQR56 (mkQ 63 25)) (siPackQR56 (mkQ 63 25)) c0EffPh1AMidPro

end Kepler.Text.Local.PentHexDirect
