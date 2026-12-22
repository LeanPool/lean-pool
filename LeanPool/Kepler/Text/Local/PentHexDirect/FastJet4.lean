/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Text.Local.PentHexDirect.FastJet4 — Zero-Mathlib Flat 4D `J4` Engine & Evaluators.

Specialized for 4 active coordinates:
- `pin5 = false`: dims `(0, 1, 2, 3)` with `y4 = y5 = 2` pinned (`1AEar`, `1AEarDiag`: 521 leaves).
- `pin5 = true`:  dims `(0, 1, 2, 5)` with `y3, y4` pinned (`1BQCutSP_lo`, `1BQCutSP_hi_hi`: 937 leaves).

Eliminates ALL `Option SRow3/4/5`, `SJet56` tag dispatch, `Bool.casesOn` active-flag checks in ops,
and both unused rows/columns from `AnalyticTetra56` and `sCheckDualChol56`/`sCheckQuadCert56`/`sSlackOk56`.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertCore56

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact


/-- Flat zero-`Option` 4D second-order jet (slots `0, 1, 2, 3`). -/
structure J4 where
  /-- Midpoint value enclosure. -/
  v : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 0. -/
  g0 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 1. -/
  g1 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 2. -/
  g2 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 3. -/
  g3 : SI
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
  /-- Second-derivative interval used in the remainder for coordinates (3, 0). -/
  e30 : SI
  /-- Second-derivative interval used in the remainder for coordinates (3, 1). -/
  e31 : SI
  /-- Second-derivative interval used in the remainder for coordinates (3, 2). -/
  e32 : SI
  /-- Second-derivative interval used in the remainder for coordinates (3, 3). -/
  e33 : SI

/-- Constant jet with zero derivatives. -/
@[inline] def j4Const (v : SI) : J4 :=
  ⟨v, .zero, .zero, .zero, .zero,
   .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Componentwise addition of value and derivative enclosures. -/
@[inline] def j4Add (a b : J4) : J4 :=
  ⟨siAddK a.v b.v,
   siAddK a.g0 b.g0, siAddK a.g1 b.g1, siAddK a.g2 b.g2, siAddK a.g3 b.g3,
   siAddK a.e00 b.e00,
   siAddK a.e10 b.e10, siAddK a.e11 b.e11,
   siAddK a.e20 b.e20, siAddK a.e21 b.e21, siAddK a.e22 b.e22,
   siAddK a.e30 b.e30, siAddK a.e31 b.e31, siAddK a.e32 b.e32, siAddK a.e33 b.e33⟩

/-- Negate the value and derivative enclosures. -/
@[inline] def j4Neg (a : J4) : J4 :=
  ⟨siNegK a.v,
   siNegK a.g0, siNegK a.g1, siNegK a.g2, siNegK a.g3,
   siNegK a.e00,
   siNegK a.e10, siNegK a.e11,
   siNegK a.e20, siNegK a.e21, siNegK a.e22,
   siNegK a.e30, siNegK a.e31, siNegK a.e32, siNegK a.e33⟩

/-- Product-rule calculation shared by the kernel-oriented jet multiplication. -/
@[inline] def j4MulKBody (a : J4) (c : SI) : J4 :=
  ⟨siMul56K a.v c,
   siMul56K a.g0 c, siMul56K a.g1 c, siMul56K a.g2 c, siMul56K a.g3 c,
   siMul56K a.e00 c,
   siMul56K a.e10 c, siMul56K a.e11 c,
   siMul56K a.e20 c, siMul56K a.e21 c, siMul56K a.e22 c,
   siMul56K a.e30 c, siMul56K a.e31 c, siMul56K a.e32 c, siMul56K a.e33 c⟩

/-- Kernel-oriented product of two jets. -/
@[inline] def j4MulK (a : J4) (c : SI) : J4 :=
  SI.casesOn c (j4Const .zero) (fun _ _ => j4MulKBody a c) (fun _ _ => j4MulKBody a c) (fun _ _ => j4MulKBody a c)

/-- Kernel-oriented addition of two jets. -/
@[inline] def j4AddK (a : J4) (c : SI) : J4 :=
  ⟨siAddK a.v c, a.g0, a.g1, a.g2, a.g3,
   a.e00, a.e10, a.e11, a.e20, a.e21, a.e22, a.e30, a.e31, a.e32, a.e33⟩

/-- Add an affine function using its midpoint value and constant gradient. -/
@[inline] def j4AddLin (a : J4) (c0 g0 g1 g2 g3 : SI) : J4 :=
  ⟨siAddK a.v c0,
   siAddK a.g0 g0, siAddK a.g1 g1, siAddK a.g2 g2, siAddK a.g3 g3,
   a.e00, a.e10, a.e11, a.e20, a.e21, a.e22, a.e30, a.e31, a.e32, a.e33⟩

/-- Value and first-derivative interval bounds over a box with 4 active coordinates. -/
structure J4VBPB where
  /-- Value enclosure across the entire input box. -/
  vb : SI
  /-- First derivative enclosure across the box in coordinate 0. -/
  p0 : SI
  /-- First derivative enclosure across the box in coordinate 1. -/
  p1 : SI
  /-- First derivative enclosure across the box in coordinate 2. -/
  p2 : SI
  /-- First derivative enclosure across the box in coordinate 3. -/
  p3 : SI

/-- Enclose the value and first derivatives over the whole box using the midpoint jet. -/
@[inline] def j4VBPB (w0 w1 w2 w3 : Nat) (x : J4) : J4VBPB :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e00) (wAbsK w1 x.e10)) (wAbsK w2 x.e20)) (wAbsK w3 x.e30))
  let r1 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e10) (wAbsK w1 x.e11)) (wAbsK w2 x.e21)) (wAbsK w3 x.e31))
  let r2 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e20) (wAbsK w1 x.e21)) (wAbsK w2 x.e22)) (wAbsK w3 x.e32))
  let r3 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e30) (wAbsK w1 x.e31)) (wAbsK w2 x.e32)) (wAbsK w3 x.e33))
  let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.mul w0 r0) (Nat.mul w1 r1)) (Nat.mul w2 r2)) (Nat.mul w3 r3))
  let gsum := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.g0) (wAbsK w1 x.g1)) (wAbsK w2 x.g2)) (wAbsK w3 x.g3))
  ⟨siInflateK x.v (Nat.add gsum herr),
   siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2, siInflateK x.g3 r3⟩

/-- First derivative enclosure over the full box. -/
@[inline] def j4PB (w0 w1 w2 w3 : Nat) (x : J4) : J4VBPB :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e00) (wAbsK w1 x.e10)) (wAbsK w2 x.e20)) (wAbsK w3 x.e30))
  let r1 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e10) (wAbsK w1 x.e11)) (wAbsK w2 x.e21)) (wAbsK w3 x.e31))
  let r2 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e20) (wAbsK w1 x.e21)) (wAbsK w2 x.e22)) (wAbsK w3 x.e32))
  let r3 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 x.e30) (wAbsK w1 x.e31)) (wAbsK w2 x.e32)) (wAbsK w3 x.e33))
  ⟨.zero, siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2, siInflateK x.g3 r3⟩

/-- Enclose a product by the first- and second-order product rules. -/
@[inline] def j4Mul (w0 w1 w2 w3 : Nat) (a b : J4) : J4 :=
  let pa := j4VBPB w0 w1 w2 w3 a
  let pb := j4VBPB w0 w1 w2 w3 b
  let va := pa.vb; let vb := pb.vb
  ⟨siMul56K a.v b.v,
   siAddK (siMul56K b.g0 a.v) (siMul56K a.g0 b.v),
   siAddK (siMul56K b.g1 a.v) (siMul56K a.g1 b.v),
   siAddK (siMul56K b.g2 a.v) (siMul56K a.g2 b.v),
   siAddK (siMul56K b.g3 a.v) (siMul56K a.g3 b.v),
   sMulE56K va vb a.e00 b.e00 pa.p0 pa.p0 pb.p0 pb.p0,
   sMulE56K va vb a.e10 b.e10 pa.p1 pa.p0 pb.p1 pb.p0,
   sMulE56K va vb a.e11 b.e11 pa.p1 pa.p1 pb.p1 pb.p1,
   sMulE56K va vb a.e20 b.e20 pa.p2 pa.p0 pb.p2 pb.p0,
   sMulE56K va vb a.e21 b.e21 pa.p2 pa.p1 pb.p2 pb.p1,
   sMulE56K va vb a.e22 b.e22 pa.p2 pa.p2 pb.p2 pb.p2,
   sMulE56K va vb a.e30 b.e30 pa.p3 pa.p0 pb.p3 pb.p0,
   sMulE56K va vb a.e31 b.e31 pa.p3 pa.p1 pb.p3 pb.p1,
   sMulE56K va vb a.e32 b.e32 pa.p3 pa.p2 pb.p3 pb.p2,
   sMulE56K va vb a.e33 b.e33 pa.p3 pa.p3 pb.p3 pb.p3⟩

/-- Multiply a jet by an affine factor whose only varying coordinate is 0. -/
@[inline] def j4MulAff0 (w0 w1 w2 w3 : Nat) (av s : SI) (b : J4) : J4 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w0 s))
  let pb := j4PB w0 w1 w2 w3 b
  let sp0 := siMul56K s pb.p0
  ⟨siMul56K av b.v,
   siAddK (siMul56K b.g0 av) (siMul56K s b.v),
   siMul56K b.g1 av, siMul56K b.g2 av, siMul56K b.g3 av,
   siAddK (siAddK (siMul56K b.e00 va) sp0) sp0,
   siAddK (siMul56K b.e10 va) (siMul56K s pb.p1), siMul56K b.e11 va,
   siAddK (siMul56K b.e20 va) (siMul56K s pb.p2), siMul56K b.e21 va, siMul56K b.e22 va,
   siAddK (siMul56K b.e30 va) (siMul56K s pb.p3), siMul56K b.e31 va, siMul56K b.e32 va, siMul56K b.e33 va⟩

/-- Multiply a jet by an affine factor whose only varying coordinate is 1. -/
@[inline] def j4MulAff1 (w0 w1 w2 w3 : Nat) (av s : SI) (b : J4) : J4 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w1 s))
  let pb := j4PB w0 w1 w2 w3 b
  let sp1 := siMul56K s pb.p1
  ⟨siMul56K av b.v,
   siMul56K b.g0 av, siAddK (siMul56K b.g1 av) (siMul56K s b.v),
   siMul56K b.g2 av, siMul56K b.g3 av,
   siMul56K b.e00 va,
   siAddK (siMul56K b.e10 va) (siMul56K s pb.p0),
   siAddK (siAddK (siMul56K b.e11 va) sp1) sp1,
   siMul56K b.e20 va, siAddK (siMul56K b.e21 va) (siMul56K s pb.p2), siMul56K b.e22 va,
   siMul56K b.e30 va, siAddK (siMul56K b.e31 va) (siMul56K s pb.p3), siMul56K b.e32 va, siMul56K b.e33 va⟩

/-- Multiply a jet by an affine factor whose only varying coordinate is 2. -/
@[inline] def j4MulAff2 (w0 w1 w2 w3 : Nat) (av s : SI) (b : J4) : J4 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w2 s))
  let pb := j4PB w0 w1 w2 w3 b
  let sp2 := siMul56K s pb.p2
  ⟨siMul56K av b.v,
   siMul56K b.g0 av, siMul56K b.g1 av,
   siAddK (siMul56K b.g2 av) (siMul56K s b.v), siMul56K b.g3 av,
   siMul56K b.e00 va, siMul56K b.e10 va, siMul56K b.e11 va,
   siAddK (siMul56K b.e20 va) (siMul56K s pb.p0),
   siAddK (siMul56K b.e21 va) (siMul56K s pb.p1),
   siAddK (siAddK (siMul56K b.e22 va) sp2) sp2,
   siMul56K b.e30 va, siMul56K b.e31 va, siAddK (siMul56K b.e32 va) (siMul56K s pb.p3), siMul56K b.e33 va⟩

/-- Apply the second-order chain rule using enclosures of the outer derivatives. -/
@[inline] def j4Unary (x : J4) (pb : J4VBPB) (uV uFv uFb uSb : SI) : J4 :=
  let s0 := siMul56K pb.p0 uSb; let s1 := siMul56K pb.p1 uSb
  let s2 := siMul56K pb.p2 uSb; let s3 := siMul56K pb.p3 uSb
  ⟨uV,
   siMul56K x.g0 uFv, siMul56K x.g1 uFv, siMul56K x.g2 uFv, siMul56K x.g3 uFv,
   sUEH56K uFb x.e00 pb.p0 s0,
   sUEH56K uFb x.e10 pb.p1 s0, sUEH56K uFb x.e11 pb.p1 s1,
   sUEH56K uFb x.e20 pb.p2 s0, sUEH56K uFb x.e21 pb.p2 s1, sUEH56K uFb x.e22 pb.p2 s2,
   sUEH56K uFb x.e30 pb.p3 s0, sUEH56K uFb x.e31 pb.p3 s1, sUEH56K uFb x.e32 pb.p3 s2,
   sUEH56K uFb x.e33 pb.p3 s3⟩

/-- Enclose the reciprocal jet on a strictly positive input range. -/
@[inline] def j4InvPos (w0 w1 w2 w3 : Nat) (x : J4) : Option J4 :=
  let pb := j4VBPB w0 w1 w2 w3 x
  Option.casesOn (siInvPos56K x.v) none fun invV =>
    Option.casesOn (siInvPos56K pb.vb) none fun invB =>
      let invB2 := siMul56K invB invB
      some (j4Unary x pb invV (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB)))

/-- Enclose the square-root jet when the input and derivative denominators are positive. -/
@[inline] def j4Sqrt (w0 w1 w2 w3 : Nat) (p0 p1 p2 p3 : QR) (x : J4) : Option J4 :=
  let pb := j4VBPB w0 w1 w2 w3 x
  Option.casesOn (siSqrtBr56K x.v p0 p1) none fun uV =>
    Option.casesOn (siSqrtBr56K pb.vb p2 p3) none fun uB =>
      Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
        Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
          Option.casesOn (siInvPos56K (siDblK pb.vb)) none fun inv2VB =>
            some (j4Unary x pb uV uFv uFb (siNegK (siMul56K uFb inv2VB)))

/-- Enclose the arctangent jet using bounded first and second derivatives. -/
@[inline] def j4Atan (w0 w1 w2 w3 : Nat) (x : J4) : J4 :=
  let pb := j4VBPB w0 w1 w2 w3 x
  j4Unary x pb (siAtanValue56K x.v) (siAtanFirst56K x.v) (siAtanFirst56K pb.vb) (siCapTight56K pb.vb)

/-- Evaluate the selected dihedral-angle jet from the precomputed tetrahedral data. -/
noncomputable def j4DihAnalytic (w0 w1 w2 w3 : Nat) (tag : Nat) (d4 yTwoSqrtD : J4) : Option J4 :=
  Option.casesOn (j4InvPos w0 w1 w2 w3 yTwoSqrtD) none fun invDen =>
    let t := j4Mul w0 w1 w2 w3 (j4Neg d4) invDen
    Bool.casesOn (Nat.beq tag Nat.zero)
      (Bool.casesOn (Nat.beq tag (Nat.succ Nat.zero))
        (Option.casesOn (j4InvPos w0 w1 w2 w3 (j4AddK t siOne56)) none fun invtp1 =>
          some (j4AddK (j4Atan w0 w1 w2 w3 (j4Mul w0 w1 w2 w3 (j4AddK t (siNegK siOne56)) invtp1)) phSiThreePi4))
        (Option.casesOn (j4InvPos w0 w1 w2 w3 (j4AddK (j4Neg t) siOne56)) none fun inv1mt =>
          some (j4AddK (j4Atan w0 w1 w2 w3 (j4Mul w0 w1 w2 w3 (j4AddK t siOne56) inv1mt)) phSiPi4)))
      (some (j4AddK (j4Atan w0 w1 w2 w3 t) phSiPi2))

/-! ## Closed-form 4D `Pre` for Ear `(0,1,2,3)` (`y4,y5` pinned) -/

/-- Value, Euler term and dihedral numerator enclosures shared by a four-coordinate evaluator. -/
structure J4TetraPre where
  /-- Jet of the tetrahedral discriminant on the four active coordinates. -/
  delta : J4
  /-- Jet of the doubled Euler denominator in the solid-angle formula. -/
  eulerA2 : J4
  /-- Polynomial term for the dihedral angle at the first incident edge. -/
  dih0 : J4
  /-- Polynomial term for the dihedral angle at the second incident edge. -/
  dih1 : J4
  /-- Polynomial term for the dihedral angle at the third incident edge. -/
  dih2 : J4

/-- Four-coordinate tetrahedral enclosures with coordinate 3 active. -/
@[inline] noncomputable def j4TetraPreAxis3 (box : SBox56) : J4TetraPre :=
  let a := box.a
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w3 := box.w.w3
  let c0 := box.c.c0; let c1 := box.c.c1; let c2 := box.c.c2
  let c3 := box.c.c3; let c4 := box.c.c4; let c5 := box.c.c5
  let cx0 := siMul56K c0 c0; let cx1 := siMul56K c1 c1; let cx2 := siMul56K c2 c2
  let cx3 := siMul56K c3 c3; let cx4 := siMul56K c4 c4; let cx5 := siMul56K c5 c5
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
  let g3 := siDblK (siMul56K c3 dx3c)
  let by0 := Bool.casesOn a.a0 c0 (siInflateK c0 w0)
  let by1 := Bool.casesOn a.a1 c1 (siInflateK c1 w1)
  let by2 := Bool.casesOn a.a2 c2 (siInflateK c2 w2)
  let by3 := Bool.casesOn a.a3 c3 (siInflateK c3 w3)
  let bx0 := Bool.casesOn a.a0 cx0 (siMul56K by0 by0)
  let bx1 := Bool.casesOn a.a1 cx1 (siMul56K by1 by1)
  let bx2 := Bool.casesOn a.a2 cx2 (siMul56K by2 by2)
  let bx3 := Bool.casesOn a.a3 cx3 (siMul56K by3 by3)
  let u0b := siAddK (siSubK (siSubK (siAddK bx1 bx2) bx0) bx3) (siAddK cx4 cx5)
  let u1b := siAddK (siSubK (siSubK (siAddK bx0 bx2) bx1) cx4) (siAddK bx3 cx5)
  let u2b := siAddK (siSubK (siSubK (siAddK bx0 bx1) bx2) cx5) (siAddK bx3 cx4)
  let _a1b := siSubK (siAddK bx1 bx2) bx3
  let a2b := siSubK (siAddK bx0 bx2) cx4
  let a3b := siSubK (siAddK bx0 bx1) cx5
  let bdx3 := siAddK (siMul56K bx0 (siSubK u0b bx3)) (siMul56K (siSubK bx1 cx5) (siSubK cx4 bx2))
  let delta : J4 := ⟨dVal, g0, g1, g2, g3,
    siSubK (siDblK (siAddK (siMul56K bx3 (siSubK u0b bx0)) (siMul56K (siSubK bx1 bx2) (siSubK cx4 cx5)))) (siDblK (siQuadK (siMul56K bx0 bx3))),
    siQuadK (siMul56K (siMul56K by1 by0) (siSubK (siAddK bx3 cx4) cx5)),
    siSubK (siDblK (siAddK (siMul56K cx4 (siSubK u1b bx1)) (siMul56K (siSubK bx2 bx0) (siSubK cx5 bx3)))) (siDblK (siQuadK (siMul56K bx1 cx4))),
    siQuadK (siMul56K (siMul56K by2 by0) (siAddK (siSubK bx3 cx4) cx5)),
    siQuadK (siMul56K (siMul56K by2 by1) (siAddK (siSubK cx4 bx3) cx5)),
    siSubK (siDblK (siAddK (siMul56K cx5 (siSubK u2b bx2)) (siMul56K (siSubK bx0 bx1) (siSubK bx3 cx4)))) (siDblK (siQuadK (siMul56K bx2 cx5))),
    siQuadK (siMul56K (siMul56K by3 by0) (siSubK (siSubK u0b bx0) bx3)),
    siQuadK (siMul56K (siMul56K by3 by1) (siAddK (siSubK bx0 bx2) cx4)),
    siQuadK (siMul56K (siMul56K by3 by2) (siAddK (siSubK bx0 bx1) cx5)),
    siSubK (siDblK bdx3) (siDblK (siQuadK (siMul56K bx3 bx0)))⟩
  let s012 := siDblK (siAddK (siAddK by0 by1) by2)
  let eA2 : J4 := ⟨
    siAddK (siDblK (siMul56K (siMul56K c0 c1) c2))
      (siAddK (siAddK (siMul56K c0 a1c) (siMul56K c1 a2c)) (siMul56K c2 a3c)),
    siAddK (siAddK (siDblK (siMul56K c1 c2)) a1c) (siDblK (siMul56K c0 (siAddK c1 c2))),
    siAddK (siAddK (siDblK (siMul56K c0 c2)) a2c) (siDblK (siMul56K c1 (siAddK c0 c2))),
    siAddK (siAddK (siDblK (siMul56K c0 c1)) a3c) (siDblK (siMul56K c2 (siAddK c0 c1))),
    siNegK (siDblK (siMul56K c0 c3)),
    siDblK (siAddK by1 by2), s012, siDblK (siAddK by0 by2), s012, s012, siDblK (siAddK by0 by1),
    siNegK (siDblK by3), .zero, .zero, siNegK (siDblK by0)⟩
  let d4_0 : J4 := ⟨dx3c,
    siDblK (siMul56K c0 (siSubK (siSubK (siAddK (siAddK cx1 cx2) (siAddK cx4 cx5)) (siDblK cx0)) (siDblK cx3))),
    siDblK (siMul56K c1 (siAddK (siSubK cx0 cx2) cx4)),
    siDblK (siMul56K c2 (siAddK (siSubK cx0 cx1) cx5)),
    siNegK (siQuadK (siMul56K c3 cx0)),
    siSubK (siDblK (siSubK (siSubK u0b bx0) bx3)) (siQuadK (siDblK bx0)),
    siQuadK (siMul56K by1 by0), siDblK (siAddK (siSubK bx0 bx2) cx4),
    siQuadK (siMul56K by2 by0), siNegK (siQuadK (siMul56K by2 by1)), siDblK (siAddK (siSubK bx0 bx1) cx5),
    siNegK (siDblK (siQuadK (siMul56K by3 by0))), .zero, .zero, siNegK (siQuadK bx0)⟩
  let d4_1 : J4 := ⟨dx4c,
    siDblK (siMul56K c0 (siAddK (siSubK cx1 cx2) cx3)),
    siDblK (siMul56K c1 (siSubK (siSubK (siAddK (siAddK cx0 cx2) (siAddK cx3 cx5)) (siDblK cx1)) (siDblK cx4))),
    siDblK (siMul56K c2 (siAddK (siSubK cx1 cx0) cx5)),
    siDblK (siMul56K c3 a3c),
    siDblK (siAddK (siSubK bx1 bx2) bx3),
    siQuadK (siMul56K by1 by0), siSubK (siDblK (siSubK (siSubK u1b bx1) cx4)) (siQuadK (siDblK bx1)),
    siNegK (siQuadK (siMul56K by2 by0)), siQuadK (siMul56K by2 by1), siDblK (siAddK (siSubK bx1 bx0) cx5),
    siQuadK (siMul56K by3 by0), siQuadK (siMul56K by3 by1), .zero, siDblK a3b⟩
  let d4_2 : J4 := ⟨dx5c,
    siDblK (siMul56K c0 (siAddK (siSubK cx2 cx1) cx3)),
    siDblK (siMul56K c1 (siAddK (siSubK cx2 cx0) cx4)),
    siDblK (siMul56K c2 (siSubK (siSubK (siAddK (siAddK cx0 cx1) (siAddK cx3 cx4)) (siDblK cx2)) (siDblK cx5))),
    siDblK (siMul56K c3 a2c),
    siDblK (siAddK (siSubK bx2 bx1) bx3),
    siNegK (siQuadK (siMul56K by1 by0)), siDblK (siAddK (siSubK bx2 bx0) cx4),
    siQuadK (siMul56K by2 by0), siQuadK (siMul56K by2 by1),
    siSubK (siDblK (siSubK (siSubK u2b bx2) cx5)) (siQuadK (siDblK bx2)),
    siQuadK (siMul56K by3 by0), .zero, siQuadK (siMul56K by3 by2), siDblK a2b⟩
  ⟨delta, eA2, d4_0, d4_1, d4_2⟩

/-- Evaluate the ear solid angle and three dihedrals, then combine their jets using the supplied
target. -/
noncomputable def mkJ4Ear (box : SBox56) (tags : Nat) (sqrts : List QR) (fn : J4 → J4 → J4 → J4 → J4) : Option J4 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w3 := box.w.w3
    let c0 := box.c.c0; let c1 := box.c.c1; let c2 := box.c.c2
    let pre := j4TetraPreAxis3 box
    let delta := pre.delta; let eA2 := pre.eulerA2
    let d4_0 := pre.dih0; let d4_1 := pre.dih1; let d4_2 := pre.dih2
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    Option.casesOn (j4Sqrt w0 w1 w2 w3 s0 s1 s2 s3 delta) none fun sqrtD =>
      Option.casesOn (j4InvPos w0 w1 w2 w3 eA2) none fun invEA2 =>
        let sol := j4MulK (j4Atan w0 w1 w2 w3 (j4Mul w0 w1 w2 w3 sqrtD invEA2)) phSiTwo
        let twoSqrtD := j4MulK sqrtD phSiTwo
        Option.casesOn (j4DihAnalytic w0 w1 w2 w3 t0 d4_0 (j4MulAff0 w0 w1 w2 w3 c0 siOne56 twoSqrtD)) none fun dih0 =>
          Option.casesOn (j4DihAnalytic w0 w1 w2 w3 t1 d4_1 (j4MulAff1 w0 w1 w2 w3 c1 siOne56 twoSqrtD)) none fun dih1 =>
            Option.casesOn (j4DihAnalytic w0 w1 w2 w3 t2 d4_2 (j4MulAff2 w0 w1 w2 w3 c2 siOne56 twoSqrtD)) none fun dih2 =>
              some (fn sol dih0 dih1 dih2)
  | _ => none

/-- Fast 4D Euler Ear evaluator (`1AEar`, `1AEarDiag`: dims `0,1,2,3`, `y4=y5=2` pinned). -/
noncomputable def evPh4Ear (c0Eff : SI) (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J4 :=
  mkJ4Ear box tags sqrts fun sol dih0 dih1 dih2 =>
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w3 := box.w.w3
    let v0 := siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope
    let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope
    let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope
    let main := j4Add sol (j4Add (j4Add (j4MulAff0 w0 w1 w2 w3 v0 phSiRhoSlope dih0)
                                        (j4MulAff1 w0 w1 w2 w3 v1 phSiRhoSlope dih1))
                                 (j4MulAff2 w0 w1 w2 w3 v2 phSiRhoSlope dih2))
    j4AddK main c0Eff

/-! ## Closed-form 4D Lagrange evaluator for Pin4 `(0,1,2,5)` (`y3,y4` pinned) -/

/-- Four-coordinate tetrahedral enclosures with coordinate 5 active. -/
@[inline] noncomputable def j4TetraPreAxis5 (box : SBox56) : J4TetraPre :=
  let a := box.a
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w3 := box.w.w5
  let c0 := box.c.c0; let c1 := box.c.c1; let c2 := box.c.c2
  let c3 := box.c.c3; let c4 := box.c.c4; let c5 := box.c.c5
  let cx0 := siMul56K c0 c0; let cx1 := siMul56K c1 c1; let cx2 := siMul56K c2 c2
  let cx3 := siMul56K c3 c3; let cx4 := siMul56K c4 c4; let cx5 := siMul56K c5 c5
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
  let g3 := siDblK (siMul56K c5 dx5c)
  let by0 := Bool.casesOn a.a0 c0 (siInflateK c0 w0)
  let by1 := Bool.casesOn a.a1 c1 (siInflateK c1 w1)
  let by2 := Bool.casesOn a.a2 c2 (siInflateK c2 w2)
  let by5 := Bool.casesOn a.a5 c5 (siInflateK c5 w3)
  let bx0 := Bool.casesOn a.a0 cx0 (siMul56K by0 by0)
  let bx1 := Bool.casesOn a.a1 cx1 (siMul56K by1 by1)
  let bx2 := Bool.casesOn a.a2 cx2 (siMul56K by2 by2)
  let bx5 := Bool.casesOn a.a5 cx5 (siMul56K by5 by5)
  let u0b := siAddK (siSubK (siSubK (siAddK bx1 bx2) bx0) cx3) (siAddK cx4 bx5)
  let u1b := siAddK (siSubK (siSubK (siAddK bx0 bx2) bx1) cx4) (siAddK cx3 bx5)
  let u2b := siAddK (siSubK (siSubK (siAddK bx0 bx1) bx2) bx5) (siAddK cx3 cx4)
  let a1b := siSubK (siAddK bx1 bx2) cx3
  let a2b := siSubK (siAddK bx0 bx2) cx4
  let bdx5 := siAddK (siMul56K bx2 (siSubK u2b bx5)) (siMul56K (siSubK bx0 cx4) (siSubK cx3 bx1))
  let delta : J4 := ⟨dVal, g0, g1, g2, g3,
    siSubK (siDblK (siAddK (siMul56K cx3 (siSubK u0b bx0)) (siMul56K (siSubK bx1 bx2) (siSubK cx4 bx5)))) (siDblK (siQuadK (siMul56K bx0 cx3))),
    siQuadK (siMul56K (siMul56K by1 by0) (siSubK (siAddK cx3 cx4) bx5)),
    siSubK (siDblK (siAddK (siMul56K cx4 (siSubK u1b bx1)) (siMul56K (siSubK bx2 bx0) (siSubK bx5 cx3)))) (siDblK (siQuadK (siMul56K bx1 cx4))),
    siQuadK (siMul56K (siMul56K by2 by0) (siAddK (siSubK cx3 cx4) bx5)),
    siQuadK (siMul56K (siMul56K by2 by1) (siAddK (siSubK cx4 cx3) bx5)),
    siSubK (siDblK (siAddK (siMul56K bx5 (siSubK u2b bx2)) (siMul56K (siSubK bx0 bx1) (siSubK cx3 cx4)))) (siDblK (siQuadK (siMul56K bx2 bx5))),
    siQuadK (siMul56K (siMul56K by5 by0) (siAddK (siSubK bx2 bx1) cx3)),
    siQuadK (siMul56K (siMul56K by5 by1) (siAddK (siSubK bx2 bx0) cx4)),
    siQuadK (siMul56K (siMul56K by5 by2) (siSubK (siSubK u2b bx2) bx5)),
    siSubK (siDblK bdx5) (siDblK (siQuadK (siMul56K bx5 bx2)))⟩
  let s012 := siDblK (siAddK (siAddK by0 by1) by2)
  let eA2 : J4 := ⟨
    siAddK (siDblK (siMul56K (siMul56K c0 c1) c2))
      (siAddK (siAddK (siMul56K c0 a1c) (siMul56K c1 a2c)) (siMul56K c2 a3c)),
    siAddK (siAddK (siDblK (siMul56K c1 c2)) a1c) (siDblK (siMul56K c0 (siAddK c1 c2))),
    siAddK (siAddK (siDblK (siMul56K c0 c2)) a2c) (siDblK (siMul56K c1 (siAddK c0 c2))),
    siAddK (siAddK (siDblK (siMul56K c0 c1)) a3c) (siDblK (siMul56K c2 (siAddK c0 c1))),
    siNegK (siDblK (siMul56K c2 c5)),
    siDblK (siAddK by1 by2), s012, siDblK (siAddK by0 by2), s012, s012, siDblK (siAddK by0 by1),
    .zero, .zero, siNegK (siDblK by5), siNegK (siDblK by2)⟩
  let d4_0 : J4 := ⟨dx3c,
    siDblK (siMul56K c0 (siSubK (siSubK (siAddK (siAddK cx1 cx2) (siAddK cx4 cx5)) (siDblK cx0)) (siDblK cx3))),
    siDblK (siMul56K c1 (siAddK (siSubK cx0 cx2) cx4)),
    siDblK (siMul56K c2 (siAddK (siSubK cx0 cx1) cx5)),
    siDblK (siMul56K c5 a2c),
    siSubK (siDblK (siSubK (siSubK u0b bx0) cx3)) (siQuadK (siDblK bx0)),
    siQuadK (siMul56K by1 by0), siDblK (siAddK (siSubK bx0 bx2) cx4),
    siQuadK (siMul56K by2 by0), siNegK (siQuadK (siMul56K by2 by1)), siDblK (siAddK (siSubK bx0 bx1) bx5),
    siQuadK (siMul56K by5 by0), .zero, siQuadK (siMul56K by5 by2), siDblK a2b⟩
  let d4_1 : J4 := ⟨dx4c,
    siDblK (siMul56K c0 (siAddK (siSubK cx1 cx2) cx3)),
    siDblK (siMul56K c1 (siSubK (siSubK (siAddK (siAddK cx0 cx2) (siAddK cx3 cx5)) (siDblK cx1)) (siDblK cx4))),
    siDblK (siMul56K c2 (siAddK (siSubK cx1 cx0) cx5)),
    siDblK (siMul56K c5 a1c),
    siDblK (siAddK (siSubK bx1 bx2) cx3),
    siQuadK (siMul56K by1 by0), siSubK (siDblK (siSubK (siSubK u1b bx1) cx4)) (siQuadK (siDblK bx1)),
    siNegK (siQuadK (siMul56K by2 by0)), siQuadK (siMul56K by2 by1), siDblK (siAddK (siSubK bx1 bx0) bx5),
    .zero, siQuadK (siMul56K by5 by1), siQuadK (siMul56K by5 by2), siDblK a1b⟩
  let d4_2 : J4 := ⟨dx5c,
    siDblK (siMul56K c0 (siAddK (siSubK cx2 cx1) cx3)),
    siDblK (siMul56K c1 (siAddK (siSubK cx2 cx0) cx4)),
    siDblK (siMul56K c2 (siSubK (siSubK (siAddK (siAddK cx0 cx1) (siAddK cx3 cx4)) (siDblK cx2)) (siDblK cx5))),
    siNegK (siQuadK (siMul56K c5 cx2)),
    siDblK (siAddK (siSubK bx2 bx1) cx3),
    siNegK (siQuadK (siMul56K by1 by0)), siDblK (siAddK (siSubK bx2 bx0) cx4),
    siQuadK (siMul56K by2 by0), siQuadK (siMul56K by2 by1),
    siSubK (siDblK (siSubK (siSubK u2b bx2) bx5)) (siQuadK (siDblK bx2)),
    .zero, .zero, siNegK (siDblK (siQuadK (siMul56K by5 by2))), siNegK (siQuadK bx2)⟩
  ⟨delta, eA2, d4_0, d4_1, d4_2⟩

/-- Fast 4D Lagrange evaluator (`1BQCutSP_lo`, `1BQCutSP_hi_hi`: dims `0,1,2,5`, `y3,y4` pinned). -/
noncomputable def evPh4LagrangePin4 (cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J4 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w3 := box.w.w5
    let c0 := box.c.c0; let c1 := box.c.c1; let c2 := box.c.c2
    let pre := j4TetraPreAxis5 box
    let delta := pre.delta; let eA2 := pre.eulerA2
    let d4_0 := pre.dih0; let d4_1 := pre.dih1; let d4_2 := pre.dih2
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    Option.casesOn (j4Sqrt w0 w1 w2 w3 s0 s1 s2 s3 delta) none fun sqrtD =>
      Option.casesOn (j4InvPos w0 w1 w2 w3 eA2) none fun invEA2 =>
        let sol := j4MulK (j4Atan w0 w1 w2 w3 (j4Mul w0 w1 w2 w3 sqrtD invEA2)) phSiTwo
        let twoSqrtD := j4MulK sqrtD phSiTwo
        Option.casesOn (j4DihAnalytic w0 w1 w2 w3 t0 d4_0 (j4MulAff0 w0 w1 w2 w3 c0 siOne56 twoSqrtD)) none fun dih0 =>
          Option.casesOn (j4DihAnalytic w0 w1 w2 w3 t1 d4_1 (j4MulAff1 w0 w1 w2 w3 c1 siOne56 twoSqrtD)) none fun dih1 =>
            Option.casesOn (j4DihAnalytic w0 w1 w2 w3 t2 d4_2 (j4MulAff2 w0 w1 w2 w3 c2 siOne56 twoSqrtD)) none fun dih2 =>
              let v0 := siAddK (siMul56K (siSubK c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
              let v1 := siMul56K (siSubK c1 phSiTwo) phSiHalfRhoSlope
              let v2 := siMul56K (siSubK c2 phSiTwo) phSiHalfRhoSlope
              let main := j4Add (j4MulK sol cHalfSub)
                (j4Add (j4Add (j4MulAff0 w0 w1 w2 w3 v0 phSiHalfRhoSlope dih0)
                              (j4MulAff1 w0 w1 w2 w3 v1 phSiHalfRhoSlope dih1))
                       (j4MulAff2 w0 w1 w2 w3 v2 phSiHalfRhoSlope dih2))
              let linC := siAddK c0Eff (siMul56K cR1 (siSubK (siDblK c0) (siAddK c1 c2)))
              let negR1 := siNegK cR1
              some (j4AddLin main linC (siDblK cR1) negR1 negR1 .zero)
  | _ => none

/-! ## Pure-`Nat` 4D Leaf Checkers & Tree Checker -/

/-- Check the slack conditions for the quadratic interval certificate. -/
def j4SlackOk (w0 w1 w2 w3 : Nat) (root : J4) : Bool :=
  SI.casesOn root.v false
    (fun lo _ =>
      let r0 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 root.e00) (wAbsK w1 root.e10)) (wAbsK w2 root.e20)) (wAbsK w3 root.e30))
      let r1 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 root.e10) (wAbsK w1 root.e11)) (wAbsK w2 root.e21)) (wAbsK w3 root.e31))
      let r2 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 root.e20) (wAbsK w1 root.e21)) (wAbsK w2 root.e22)) (wAbsK w3 root.e32))
      let r3 := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 root.e30) (wAbsK w1 root.e31)) (wAbsK w2 root.e32)) (wAbsK w3 root.e33))
      let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.mul w0 r0) (Nat.mul w1 r1)) (Nat.mul w2 r2)) (Nat.mul w3 r3))
      let gsum := natCeilShift56K (Nat.add (Nat.add (Nat.add (wAbsK w0 root.g0) (wAbsK w1 root.g1)) (wAbsK w2 root.g2)) (wAbsK w3 root.g3))
      Nat.ble (Nat.add (Nat.add gsum herr) (Nat.succ Nat.zero)) lo)
    (fun _ _ => false) (fun _ _ => false)

/-- Check the quadratic enclosure supplied for this leaf. -/
def j4CheckQuadCert (a0 a1 a2 a3 : Bool) (w0 w1 w2 w3 : Nat) (root : J4) : Bool :=
  SI.casesOn root.v false
    (fun vLo _ =>
      let h10 : Nat := Bool.casesOn a1 Nat.zero (Bool.casesOn a0 Nat.zero (siAbsK root.e10))
      let h20 : Nat := Bool.casesOn a2 Nat.zero (Bool.casesOn a0 Nat.zero (siAbsK root.e20))
      let h21 : Nat := Bool.casesOn a2 Nat.zero (Bool.casesOn a1 Nat.zero (siAbsK root.e21))
      let h30 : Nat := Bool.casesOn a3 Nat.zero (Bool.casesOn a0 Nat.zero (siAbsK root.e30))
      let h31 : Nat := Bool.casesOn a3 Nat.zero (Bool.casesOn a1 Nat.zero (siAbsK root.e31))
      let h32 : Nat := Bool.casesOn a3 Nat.zero (Bool.casesOn a2 Nat.zero (siAbsK root.e32))
      let off0 := Bool.casesOn a0 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w1) w0) (snNatCeilDiv (Nat.mul h20 w2) w0)) (snNatCeilDiv (Nat.mul h30 w3) w0))
      let off1 := Bool.casesOn a1 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w0) w1) (snNatCeilDiv (Nat.mul h21 w2) w1)) (snNatCeilDiv (Nat.mul h31 w3) w1))
      let off2 := Bool.casesOn a2 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h20 w0) w2) (snNatCeilDiv (Nat.mul h21 w1) w2)) (snNatCeilDiv (Nat.mul h32 w3) w2))
      let off3 := Bool.casesOn a3 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h30 w0) w3) (snNatCeilDiv (Nat.mul h31 w1) w3)) (snNatCeilDiv (Nat.mul h32 w2) w3))
      let c0 := sQuadCostOne a0 w0 root.g0 root.e00 off0
      let c1 := sQuadCostOne a1 w1 root.g1 root.e11 off1
      let c2 := sQuadCostOne a2 w2 root.g2 root.e22 off2
      let c3 := sQuadCostOne a3 w3 root.g3 root.e33 off3
      SN.casesOn (snAdd (snAdd (snAdd c0 c1) c2) c3)
        (fun tot => Nat.ble (Nat.add tot (Nat.succ Nat.zero)) vLo)
        (fun tot => Bool.casesOn (Nat.beq tot Nat.zero) true (Nat.ble (Nat.succ Nat.zero) vLo)))
    (fun _ _ => false) (fun _ _ => false)

/-- Check the dual and Cholesky data that witness the quadratic bound. -/
def j4CheckDualChol (a0 a1 a2 a3 : Bool) (w0 w1 w2 w3 : Nat) (root : J4) (l0 l1 l2 l3 : Nat) : Bool :=
  SI.casesOn root.v false
    (fun vLo _ =>
      let p10 : SN × Nat := Bool.casesOn a1 (snZero, Nat.zero) (Bool.casesOn a0 (snZero, Nat.zero) (siMidRad root.e10))
      let p20 : SN × Nat := Bool.casesOn a2 (snZero, Nat.zero) (Bool.casesOn a0 (snZero, Nat.zero) (siMidRad root.e20))
      let p21 : SN × Nat := Bool.casesOn a2 (snZero, Nat.zero) (Bool.casesOn a1 (snZero, Nat.zero) (siMidRad root.e21))
      let p30 : SN × Nat := Bool.casesOn a3 (snZero, Nat.zero) (Bool.casesOn a0 (snZero, Nat.zero) (siMidRad root.e30))
      let p31 : SN × Nat := Bool.casesOn a3 (snZero, Nat.zero) (Bool.casesOn a1 (snZero, Nat.zero) (siMidRad root.e31))
      let p32 : SN × Nat := Bool.casesOn a3 (snZero, Nat.zero) (Bool.casesOn a2 (snZero, Nat.zero) (siMidRad root.e32))
      let off0 := Bool.casesOn a0 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p10.2 w1) w0) (snNatCeilDiv (Nat.mul p20.2 w2) w0)) (snNatCeilDiv (Nat.mul p30.2 w3) w0))
      let off1 := Bool.casesOn a1 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p10.2 w0) w1) (snNatCeilDiv (Nat.mul p21.2 w2) w1)) (snNatCeilDiv (Nat.mul p31.2 w3) w1))
      let off2 := Bool.casesOn a2 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p20.2 w0) w2) (snNatCeilDiv (Nat.mul p21.2 w1) w2)) (snNatCeilDiv (Nat.mul p32.2 w3) w2))
      let off3 := Bool.casesOn a3 Nat.zero (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p30.2 w0) w3) (snNatCeilDiv (Nat.mul p31.2 w1) w3)) (snNatCeilDiv (Nat.mul p32.2 w2) w3))
      let lam0 := Nat.mul l0 70368744177664
      let lam1 := Nat.mul l1 70368744177664
      let lam2 := Nat.mul l2 70368744177664
      let lam3 := Nat.mul l3 70368744177664
      let a00 := Bool.casesOn a0 snZero (snAdd (snSub (siLoSN root.e00) (.pos off0)) (.pos lam0))
      let a11 := Bool.casesOn a1 snZero (snAdd (snSub (siLoSN root.e11) (.pos off1)) (.pos lam1))
      let a22 := Bool.casesOn a2 snZero (snAdd (snSub (siLoSN root.e22) (.pos off2)) (.pos lam2))
      let a33 := Bool.casesOn a3 snZero (snAdd (snSub (siLoSN root.e33) (.pos off3)) (.pos lam3))
      let a10 := p10.1; let a20 := p20.1; let a21 := p21.1
      let a30 := p30.1; let a31 := p31.1; let a32 := p32.1
      let gp0 : SN × Nat := Bool.casesOn a0 (snZero, Nat.zero) (siMidRad root.g0)
      let gp1 : SN × Nat := Bool.casesOn a1 (snZero, Nat.zero) (siMidRad root.g1)
      let gp2 : SN × Nat := Bool.casesOn a2 (snZero, Nat.zero) (siMidRad root.g2)
      let gp3 : SN × Nat := Bool.casesOn a3 (snZero, Nat.zero) (siMidRad root.g3)
      let g0 := gp0.1; let g1 := gp1.1; let g2 := gp2.1; let g3 := gp3.1
      let rg0 := gp0.2; let rg1 := gp1.2; let rg2 := gp2.2; let rg3 := gp3.2
      Option.casesOn (Bool.casesOn a0 (some (Nat.succ Nat.zero)) (snToPosNat? a00)) false fun d0 =>
        let l10 := Bool.casesOn a0 snZero (Bool.casesOn a1 snZero (snFloorDivPos (snMulNat a10 268435456) d0))
        let l20 := Bool.casesOn a0 snZero (Bool.casesOn a2 snZero (snFloorDivPos (snMulNat a20 268435456) d0))
        let l30 := Bool.casesOn a0 snZero (Bool.casesOn a3 snZero (snFloorDivPos (snMulNat a30 268435456) d0))
        let d1s := Bool.casesOn a1 (.pos (Nat.succ Nat.zero)) (snSub a11 (Bool.casesOn a0 snZero (snSubT l10 l10 d0)))
        Option.casesOn (Bool.casesOn a1 (some (Nat.succ Nat.zero)) (snToPosNat? d1s)) false fun d1 =>
          let l21 := Bool.casesOn a1 snZero (Bool.casesOn a2 snZero (snFloorDivPos (snMulNat (snSub a21 (Bool.casesOn a0 snZero (snSubT l20 l10 d0))) 268435456) d1))
          let l31 := Bool.casesOn a1 snZero (Bool.casesOn a3 snZero (snFloorDivPos (snMulNat (snSub a31 (Bool.casesOn a0 snZero (snSubT l30 l10 d0))) 268435456) d1))
          let d2s := Bool.casesOn a2 (.pos (Nat.succ Nat.zero)) (snSub (snSub a22 (Bool.casesOn a0 snZero (snSubT l20 l20 d0))) (Bool.casesOn a1 snZero (snSubT l21 l21 d1)))
          Option.casesOn (Bool.casesOn a2 (some (Nat.succ Nat.zero)) (snToPosNat? d2s)) false fun d2 =>
            let l32 := Bool.casesOn a2 snZero (Bool.casesOn a3 snZero (snFloorDivPos (snMulNat (snSub (snSub a32 (Bool.casesOn a0 snZero (snSubT l30 l20 d0))) (Bool.casesOn a1 snZero (snSubT l31 l21 d1))) 268435456) d2))
            let d3s := Bool.casesOn a3 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub a33 (Bool.casesOn a0 snZero (snSubT l30 l30 d0))) (Bool.casesOn a1 snZero (snSubT l31 l31 d1))) (Bool.casesOn a2 snZero (snSubT l32 l32 d2)))
            Option.casesOn (Bool.casesOn a3 (some (Nat.succ Nat.zero)) (snToPosNat? d3s)) false fun d3 =>
              let q10 : SN × SN := Bool.casesOn a0 (snZero, snZero) (Bool.casesOn a1 (snZero, snZero) (snFloorCeil28 (snMul l10 g0)))
              let y1 := Bool.casesOn a1 snZero (snSub g1 q10.1)
              let q20 : SN × SN := Bool.casesOn a0 (snZero, snZero) (Bool.casesOn a2 (snZero, snZero) (snFloorCeil28 (snMul l20 g0)))
              let q21 : SN × SN := Bool.casesOn a1 (snZero, snZero) (Bool.casesOn a2 (snZero, snZero) (snFloorCeil28 (snMul l21 y1)))
              let y2 := Bool.casesOn a2 snZero (snSub (snSub g2 q20.1) q21.1)
              let q30 : SN × SN := Bool.casesOn a0 (snZero, snZero) (Bool.casesOn a3 (snZero, snZero) (snFloorCeil28 (snMul l30 g0)))
              let q31 : SN × SN := Bool.casesOn a1 (snZero, snZero) (Bool.casesOn a3 (snZero, snZero) (snFloorCeil28 (snMul l31 y1)))
              let q32 : SN × SN := Bool.casesOn a2 (snZero, snZero) (Bool.casesOn a3 (snZero, snZero) (snFloorCeil28 (snMul l32 y2)))
              let y3 := Bool.casesOn a3 snZero (snSub (snSub (snSub g3 q30.1) q31.1) q32.1)
              let lin0 := Bool.casesOn a0 Nat.zero (snNatCeilShift56 (Nat.mul rg0 w0))
              let lin1 := Bool.casesOn a1 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10.1 y1) (snAdd q10.2 y1)) rg1) w1))
              let lin2 := Bool.casesOn a2 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd (snAdd q20.1 q21.1) y2) (snAdd (snAdd q20.2 q21.2) y2)) rg2) w2))
              let lin3 := Bool.casesOn a3 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g3 (snAdd (snAdd (snAdd q30.1 q31.1) q32.1) y3) (snAdd (snAdd (snAdd q30.2 q31.2) q32.2) y3)) rg3) w3))
              let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) lin2) lin3
              let q0 := Bool.casesOn a0 Nat.zero (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
              let q1 := Bool.casesOn a1 Nat.zero (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
              let q2 := Bool.casesOn a2 Nat.zero (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
              let q3 := Bool.casesOn a3 Nat.zero (let ay := snAbs y3; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d3))
              let totQ := Nat.add (Nat.add (Nat.add q0 q1) q2) q3
              Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ))
                (let fcT (a b : SN) (d : Nat) := snFloorCeil56 (snMulNat (snMul a b) d)
                 let fcL (a : SN) (d : Nat) := snFloorCeil28 (snMulNat a d)
                 let r10 := Bool.casesOn a1 Nat.zero (Bool.casesOn a0 Nat.zero (let p := fcL l10 d0; snBracketRes a10 p.1 p.2))
                 let r20 := Bool.casesOn a2 Nat.zero (Bool.casesOn a0 Nat.zero (let p := fcL l20 d0; snBracketRes a20 p.1 p.2))
                 let r21 := Bool.casesOn a2 Nat.zero (Bool.casesOn a1 Nat.zero (let p0 : SN × SN := Bool.casesOn a0 (snZero, snZero) (fcT l20 l10 d0); let p1 := fcL l21 d1; snBracketRes a21 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
                 let r30 := Bool.casesOn a3 Nat.zero (Bool.casesOn a0 Nat.zero (let p := fcL l30 d0; snBracketRes a30 p.1 p.2))
                 let r31 := Bool.casesOn a3 Nat.zero (Bool.casesOn a1 Nat.zero (let p0 : SN × SN := Bool.casesOn a0 (snZero, snZero) (fcT l30 l10 d0); let p1 := fcL l31 d1; snBracketRes a31 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
                 let r32 := Bool.casesOn a3 Nat.zero (Bool.casesOn a2 Nat.zero (let p0 : SN × SN := Bool.casesOn a0 (snZero, snZero) (fcT l30 l20 d0); let p1 : SN × SN := Bool.casesOn a1 (snZero, snZero) (fcT l31 l21 d1); let p2 := fcL l32 d2; snBracketRes a32 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
                 let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
                 let sh0 := Bool.casesOn a0 Nat.zero (let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0) (snNatCeilDiv (Nat.mul r20 w2) w0)) (snNatCeilDiv (Nat.mul r30 w3) w0); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0 (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
                 let sh1 := Bool.casesOn a1 Nat.zero (let md := Nat.add (Bool.casesOn a0 Nat.zero (sqC l10 d0)) d1; let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1)) (snNatCeilDiv (Nat.mul r31 w3) w1); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 (snSubPos (.pos (Nat.add md mo)) a11)) w1) w1))
                 let sh2 := Bool.casesOn a2 Nat.zero (let md := Nat.add (Nat.add (Bool.casesOn a0 Nat.zero (sqC l20 d0)) (Bool.casesOn a1 Nat.zero (sqC l21 d1))) d2; let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2)) (snNatCeilDiv (Nat.mul r32 w3) w2); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 (snSubPos (.pos (Nat.add md mo)) a22)) w2) w2))
                 let sh3 := Bool.casesOn a3 Nat.zero (let md := Nat.add (Nat.add (Nat.add (Bool.casesOn a0 Nat.zero (sqC l30 d0)) (Bool.casesOn a1 Nat.zero (sqC l31 d1))) (Bool.casesOn a2 Nat.zero (sqC l32 d2))) d3; let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 w0) w3) (snNatCeilDiv (Nat.mul r31 w1) w3)) (snNatCeilDiv (Nat.mul r32 w2) w3); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam3 (snSubPos (.pos (Nat.add md mo)) a33)) w3) w3))
                 let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) sh2) sh3
                 Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
                false)
    (fun _ _ => false) (fun _ _ => false)

/-- Check the derivative sign in the proposed monotone coordinate. -/
def j4CheckMonoDir (pin5 : Bool) (box : SBox56) (root : J4) (dim : Fin 6) (toHi : Bool) : Bool :=
  let d := dim.val
  let d3 := Bool.casesOn pin5 3 5
  let a3 := Bool.casesOn pin5 box.a.a3 box.a.a5
  let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
  let act := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) (Bool.casesOn (Nat.beq d 2) (Bool.casesOn (Nat.beq d d3) false a3) box.a.a2) box.a.a1) box.a.a0
  Bool.casesOn act false
    (let pb := j4PB box.w.w0 box.w.w1 box.w.w2 w3 root
     let p := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) (Bool.casesOn (Nat.beq d 2) pb.p3 pb.p2) pb.p1) pb.p0
     Bool.casesOn toHi
       (SI.casesOn p true (fun _ _ => true) (fun a _ => Nat.beq a Nat.zero) (fun a _ => Nat.beq a Nat.zero))
       (SI.casesOn p true (fun _ b => Nat.beq b Nat.zero) (fun _ _ => true) (fun _ b => Nat.beq b Nat.zero)))

/-- Check the coordinate concavity condition used for a boundary reduction. -/
def j4CheckConcave (pin5 : Bool) (box : SBox56) (root : J4) (dim : Fin 6) : Bool :=
  let d := dim.val
  let d3 := Bool.casesOn pin5 3 5
  let a3 := Bool.casesOn pin5 box.a.a3 box.a.a5
  let act := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) (Bool.casesOn (Nat.beq d 2) (Bool.casesOn (Nat.beq d d3) false a3) box.a.a2) box.a.a1) box.a.a0
  Bool.casesOn act false
    (let diag := Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) (Bool.casesOn (Nat.beq d 2) root.e33 root.e22) root.e11) root.e00
     siNonPosK diag)

/-- Check a terminal interval certificate on its assigned box. -/
noncomputable def checkPhLeaf4 (pin5 : Bool) (evs : List (SBox56 → Nat → List QR → Option J4))
    (cur : CBox6) (idx : Nat) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
             match ev box tags sqrts with
             | some root => j4SlackOk box.w.w0 box.w.w1 box.w.w2 w3 root
             | none => false
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             let a3 := Bool.casesOn pin5 box.a.a3 box.a.a5
             let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
             match ev box tags sqrts with
             | some root => j4CheckQuadCert box.a.a0 box.a.a1 box.a.a2 a3 box.w.w0 box.w.w1 box.w.w2 w3 root
             | none => false
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             let a3 := Bool.casesOn pin5 box.a.a3 box.a.a5
             let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
             let l3 := Bool.casesOn pin5 (lam 3) (lam 5)
             match ev box tags sqrts with
             | some root => j4CheckDualChol box.a.a0 box.a.a1 box.a.a2 a3 box.w.w0 box.w.w1 box.w.w2 w3 root (lam 0) (lam 1) (lam 2) l3
             | none => false
         | none => false)
  | _ => false

/-- Recursively verify subdivisions and reductions in the proof tree. -/
noncomputable def checkPhTree4 (pin5 : Bool) (evs : List (SBox56 → Nat → List QR → Option J4))
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t t s => checkPhLeaf4 pin5 evs cur 0 (.k2t t s)
  | cur, .quad t s => checkPhLeaf4 pin5 evs cur 0 (.quad t s)
  | cur, .dualChol t s l => checkPhLeaf4 pin5 evs cur 0 (.dualChol t s l)
  | cur, .disj idx leaf => checkPhLeaf4 pin5 evs cur idx leaf
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkPhTree4 pin5 evs symPairs (boxSplitLeft cur dim cut) l &&
      checkPhTree4 pin5 evs symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match evs with
      | [ev] =>
          if (Bool.casesOn (boxValidB cur.lo cur.hi) false
               (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j4CheckMonoDir pin5 box root dim toHi | none => false) : Bool)
          then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkPhTree4 pin5 [ev] nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match evs with
      | [ev] =>
          if (Bool.casesOn (boxValidB cur.lo cur.hi) false
               (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j4CheckConcave pin5 box root dim | none => false) : Bool)
          then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkPhTree4 pin5 [ev] nspLo (boxPinFace cur dim false) loChild &&
            checkPhTree4 pin5 [ev] nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | _, _ => false

theorem checkPhTree4_bisect_eq
    {pin5 : Bool} {evs : List (SBox56 → Nat → List QR → Option J4)}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkPhTree4 pin5 evs symPairs bL l = true)
    (hr : checkPhTree4 pin5 evs symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree4 pin5 evs symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkPhTree4, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkPhTree4_monoPin_eq
    {pin5 : Bool} {ev : SBox56 → Nat → List QR → Option J4}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hm : Bool.casesOn (boxValidB cur.lo cur.hi) false
      (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j4CheckMonoDir pin5 box root dim toHi | none => false) = true)
    (hc : checkPhTree4 pin5 [ev] (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree4 pin5 [ev] symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  simp only [checkPhTree4, hm, ↓reduceIte]
  exact hc

theorem checkPhTree4_concaveSplit_eq
    {pin5 : Bool} {ev : SBox56 → Nat → List QR → Option J4}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hc : (Bool.casesOn (boxValidB cur.lo cur.hi) false
      (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j4CheckConcave pin5 box root dim | none => false) : Bool) = true)
    (hlo : checkPhTree4 pin5 [ev] (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkPhTree4 pin5 [ev] (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree4 pin5 [ev] symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  simp only [checkPhTree4, hc, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

/-! ## Pre-Packed Shards Aliases -/

/-- Evaluate the four-variable Euler ear target at the ordinary score threshold. -/
noncomputable def evPh4At1AEar : SBox56 → Nat → List QR → Option J4 :=
  evPh4Ear c0EffPh1AEar

/-- Evaluate the four-variable Euler ear target at the diagonal score threshold. -/
noncomputable def evPh4At1AEarDiag : SBox56 → Nat → List QR → Option J4 :=
  evPh4Ear c0EffPh1AEarDiag

/-- Evaluate the cut Lagrange target in the four-coordinate slice with the fourth edge fixed. -/
noncomputable def evPh4At1BQCutSP : SBox56 → Nat → List QR → Option J4 :=
  evPh4LagrangePin4 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut

/-- Evaluate the standard Lagrange target in the four-coordinate slice with the fourth edge
fixed. -/
noncomputable def evPh4At1BQStdPin4 : SBox56 → Nat → List QR → Option J4 :=
  evPh4LagrangePin4 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd

end Kepler.Text.Local.PentHexDirect
