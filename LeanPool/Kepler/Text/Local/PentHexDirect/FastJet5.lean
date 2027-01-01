/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Text.Local.PentHexDirect.FastJet5 — Zero-Mathlib Flat 5D `J5` Engine & Evaluators.

Specialized for the 5 active coordinates `(0, 1, 2, 4, 5)` (`a3 = false`, `y3` pinned constant:
`1BQStd`, `1BQCutSP_hi_lo`, `1AMid*`, `5T1_Mid`).
Eliminates ALL `Option SRow3/4/5`, `SJet56` tag dispatch, `Bool.casesOn` active-flag checks in ops,
and all row/col-3 work from `AnalyticTetra56` and `sCheckDualChol56`/`sCheckQuadCert56`/`sSlackOk56`.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertCore56

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact


/-- Flat zero-`Option` 5D second-order jet (`dims 0, 1, 2, 4, 5`; `dim 3` pinned). -/
structure J5 where
  /-- Midpoint value enclosure. -/
  v : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 0. -/
  g0 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 1. -/
  g1 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 2. -/
  g2 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 4. -/
  g4 : SI
  /-- First partial derivative enclosure at the midpoint in coordinate 5. -/
  g5 : SI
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
  /-- Second-derivative interval used in the remainder for coordinates (4, 0). -/
  e40 : SI
  /-- Second-derivative interval used in the remainder for coordinates (4, 1). -/
  e41 : SI
  /-- Second-derivative interval used in the remainder for coordinates (4, 2). -/
  e42 : SI
  /-- Second-derivative interval used in the remainder for coordinates (4, 4). -/
  e44 : SI
  /-- Second-derivative interval used in the remainder for coordinates (5, 0). -/
  e50 : SI
  /-- Second-derivative interval used in the remainder for coordinates (5, 1). -/
  e51 : SI
  /-- Second-derivative interval used in the remainder for coordinates (5, 2). -/
  e52 : SI
  /-- Second-derivative interval used in the remainder for coordinates (5, 4). -/
  e54 : SI
  /-- Second-derivative interval used in the remainder for coordinates (5, 5). -/
  e55 : SI

/-- Constant jet with zero derivatives. -/
@[inline] def j5Const (v : SI) : J5 :=
  ⟨v, .zero, .zero, .zero, .zero, .zero,
   .zero, .zero, .zero, .zero, .zero, .zero,
   .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Affine jet with the supplied first derivatives and zero second derivatives. -/
@[inline] def j5Lin (v g0 g1 g2 g4 g5 : SI) : J5 :=
  ⟨v, g0, g1, g2, g4, g5,
   .zero, .zero, .zero, .zero, .zero, .zero,
   .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Componentwise addition of value and derivative enclosures. -/
@[inline] def j5Add (a b : J5) : J5 :=
  ⟨siAddK a.v b.v,
   siAddK a.g0 b.g0, siAddK a.g1 b.g1, siAddK a.g2 b.g2, siAddK a.g4 b.g4, siAddK a.g5 b.g5,
   siAddK a.e00 b.e00,
   siAddK a.e10 b.e10, siAddK a.e11 b.e11,
   siAddK a.e20 b.e20, siAddK a.e21 b.e21, siAddK a.e22 b.e22,
   siAddK a.e40 b.e40, siAddK a.e41 b.e41, siAddK a.e42 b.e42, siAddK a.e44 b.e44,
   siAddK a.e50 b.e50, siAddK a.e51 b.e51, siAddK a.e52 b.e52, siAddK a.e54 b.e54, siAddK a.e55 b.e55⟩

/-- Componentwise subtraction of value and derivative enclosures. -/
@[inline] def j5Sub (a b : J5) : J5 :=
  ⟨siSubK a.v b.v,
   siSubK a.g0 b.g0, siSubK a.g1 b.g1, siSubK a.g2 b.g2, siSubK a.g4 b.g4, siSubK a.g5 b.g5,
   siSubK a.e00 b.e00,
   siSubK a.e10 b.e10, siSubK a.e11 b.e11,
   siSubK a.e20 b.e20, siSubK a.e21 b.e21, siSubK a.e22 b.e22,
   siSubK a.e40 b.e40, siSubK a.e41 b.e41, siSubK a.e42 b.e42, siSubK a.e44 b.e44,
   siSubK a.e50 b.e50, siSubK a.e51 b.e51, siSubK a.e52 b.e52, siSubK a.e54 b.e54, siSubK a.e55 b.e55⟩

/-- Negate the value and derivative enclosures. -/
@[inline] def j5Neg (a : J5) : J5 :=
  ⟨siNegK a.v,
   siNegK a.g0, siNegK a.g1, siNegK a.g2, siNegK a.g4, siNegK a.g5,
   siNegK a.e00,
   siNegK a.e10, siNegK a.e11,
   siNegK a.e20, siNegK a.e21, siNegK a.e22,
   siNegK a.e40, siNegK a.e41, siNegK a.e42, siNegK a.e44,
   siNegK a.e50, siNegK a.e51, siNegK a.e52, siNegK a.e54, siNegK a.e55⟩

/-- Product-rule calculation shared by the kernel-oriented jet multiplication. -/
@[inline] def j5MulKBody (a : J5) (c : SI) : J5 :=
  ⟨siMul56K a.v c,
   siMul56K a.g0 c, siMul56K a.g1 c, siMul56K a.g2 c, siMul56K a.g4 c, siMul56K a.g5 c,
   siMul56K a.e00 c,
   siMul56K a.e10 c, siMul56K a.e11 c,
   siMul56K a.e20 c, siMul56K a.e21 c, siMul56K a.e22 c,
   siMul56K a.e40 c, siMul56K a.e41 c, siMul56K a.e42 c, siMul56K a.e44 c,
   siMul56K a.e50 c, siMul56K a.e51 c, siMul56K a.e52 c, siMul56K a.e54 c, siMul56K a.e55 c⟩

/-- Kernel-oriented product of two jets. -/
@[inline] def j5MulK (a : J5) (c : SI) : J5 :=
  SI.casesOn c (j5Const .zero) (fun _ _ => j5MulKBody a c) (fun _ _ => j5MulKBody a c) (fun _ _ => j5MulKBody a c)

/-- Kernel-oriented addition of two jets. -/
@[inline] def j5AddK (a : J5) (c : SI) : J5 :=
  ⟨siAddK a.v c, a.g0, a.g1, a.g2, a.g4, a.g5,
   a.e00, a.e10, a.e11, a.e20, a.e21, a.e22,
   a.e40, a.e41, a.e42, a.e44, a.e50, a.e51, a.e52, a.e54, a.e55⟩

/-- Add an affine function using its midpoint value and constant gradient. -/
@[inline] def j5AddLin (a : J5) (c0 g0 g1 g2 g4 g5 : SI) : J5 :=
  ⟨siAddK a.v c0,
   siAddK a.g0 g0, siAddK a.g1 g1, siAddK a.g2 g2, siAddK a.g4 g4, siAddK a.g5 g5,
   a.e00, a.e10, a.e11, a.e20, a.e21, a.e22,
   a.e40, a.e41, a.e42, a.e44, a.e50, a.e51, a.e52, a.e54, a.e55⟩

/-- Value and first-derivative interval bounds over a box with 5 active coordinates. -/
structure J5VBPB where
  /-- Value enclosure across the entire input box. -/
  vb : SI
  /-- First derivative enclosure across the box in coordinate 0. -/
  p0 : SI
  /-- First derivative enclosure across the box in coordinate 1. -/
  p1 : SI
  /-- First derivative enclosure across the box in coordinate 2. -/
  p2 : SI
  /-- First derivative enclosure across the box in coordinate 4. -/
  p4 : SI
  /-- First derivative enclosure across the box in coordinate 5. -/
  p5 : SI

/-- Enclose the value and first derivatives over the whole box using the midpoint jet. -/
@[inline] def j5VBPB (w : SBoxW) (x : J5) : J5VBPB :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e00) (wAbsK w.w1 x.e10)) (wAbsK w.w2 x.e20)) (wAbsK w.w4 x.e40)) (wAbsK w.w5 x.e50))
  let r1 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e10) (wAbsK w.w1 x.e11)) (wAbsK w.w2 x.e21)) (wAbsK w.w4 x.e41)) (wAbsK w.w5 x.e51))
  let r2 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e20) (wAbsK w.w1 x.e21)) (wAbsK w.w2 x.e22)) (wAbsK w.w4 x.e42)) (wAbsK w.w5 x.e52))
  let r4 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e40) (wAbsK w.w1 x.e41)) (wAbsK w.w2 x.e42)) (wAbsK w.w4 x.e44)) (wAbsK w.w5 x.e54))
  let r5 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e50) (wAbsK w.w1 x.e51)) (wAbsK w.w2 x.e52)) (wAbsK w.w4 x.e54)) (wAbsK w.w5 x.e55))
  let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w.w0 r0) (Nat.mul w.w1 r1)) (Nat.mul w.w2 r2)) (Nat.mul w.w4 r4)) (Nat.mul w.w5 r5))
  let gsum := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.g0) (wAbsK w.w1 x.g1)) (wAbsK w.w2 x.g2)) (wAbsK w.w4 x.g4)) (wAbsK w.w5 x.g5))
  ⟨siInflateK x.v (Nat.add gsum herr),
   siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2, siInflateK x.g4 r4, siInflateK x.g5 r5⟩

/-- First derivative enclosure over the full box. -/
@[inline] def j5PB (w : SBoxW) (x : J5) : J5VBPB :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e00) (wAbsK w.w1 x.e10)) (wAbsK w.w2 x.e20)) (wAbsK w.w4 x.e40)) (wAbsK w.w5 x.e50))
  let r1 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e10) (wAbsK w.w1 x.e11)) (wAbsK w.w2 x.e21)) (wAbsK w.w4 x.e41)) (wAbsK w.w5 x.e51))
  let r2 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e20) (wAbsK w.w1 x.e21)) (wAbsK w.w2 x.e22)) (wAbsK w.w4 x.e42)) (wAbsK w.w5 x.e52))
  let r4 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e40) (wAbsK w.w1 x.e41)) (wAbsK w.w2 x.e42)) (wAbsK w.w4 x.e44)) (wAbsK w.w5 x.e54))
  let r5 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e50) (wAbsK w.w1 x.e51)) (wAbsK w.w2 x.e52)) (wAbsK w.w4 x.e54)) (wAbsK w.w5 x.e55))
  ⟨.zero, siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2, siInflateK x.g4 r4, siInflateK x.g5 r5⟩

/-- Enclose a product by the first- and second-order product rules. -/
@[inline] def j5Mul (w : SBoxW) (a b : J5) : J5 :=
  let pa := j5VBPB w a
  let pb := j5VBPB w b
  let va := pa.vb; let vb := pb.vb
  ⟨siMul56K a.v b.v,
   siAddK (siMul56K b.g0 a.v) (siMul56K a.g0 b.v),
   siAddK (siMul56K b.g1 a.v) (siMul56K a.g1 b.v),
   siAddK (siMul56K b.g2 a.v) (siMul56K a.g2 b.v),
   siAddK (siMul56K b.g4 a.v) (siMul56K a.g4 b.v),
   siAddK (siMul56K b.g5 a.v) (siMul56K a.g5 b.v),
   sMulE56K va vb a.e00 b.e00 pa.p0 pa.p0 pb.p0 pb.p0,
   sMulE56K va vb a.e10 b.e10 pa.p1 pa.p0 pb.p1 pb.p0,
   sMulE56K va vb a.e11 b.e11 pa.p1 pa.p1 pb.p1 pb.p1,
   sMulE56K va vb a.e20 b.e20 pa.p2 pa.p0 pb.p2 pb.p0,
   sMulE56K va vb a.e21 b.e21 pa.p2 pa.p1 pb.p2 pb.p1,
   sMulE56K va vb a.e22 b.e22 pa.p2 pa.p2 pb.p2 pb.p2,
   sMulE56K va vb a.e40 b.e40 pa.p4 pa.p0 pb.p4 pb.p0,
   sMulE56K va vb a.e41 b.e41 pa.p4 pa.p1 pb.p4 pb.p1,
   sMulE56K va vb a.e42 b.e42 pa.p4 pa.p2 pb.p4 pb.p2,
   sMulE56K va vb a.e44 b.e44 pa.p4 pa.p4 pb.p4 pb.p4,
   sMulE56K va vb a.e50 b.e50 pa.p5 pa.p0 pb.p5 pb.p0,
   sMulE56K va vb a.e51 b.e51 pa.p5 pa.p1 pb.p5 pb.p1,
   sMulE56K va vb a.e52 b.e52 pa.p5 pa.p2 pb.p5 pb.p2,
   sMulE56K va vb a.e54 b.e54 pa.p5 pa.p4 pb.p5 pb.p4,
   sMulE56K va vb a.e55 b.e55 pa.p5 pa.p5 pb.p5 pb.p5⟩

/-- Multiply a jet by an affine factor whose only varying coordinate is 0. -/
@[inline] def j5MulAff0 (w : SBoxW) (av s : SI) (b : J5) : J5 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w.w0 s))
  let pb := j5PB w b
  let sp0 := siMul56K s pb.p0
  ⟨siMul56K av b.v,
   siAddK (siMul56K b.g0 av) (siMul56K s b.v),
   siMul56K b.g1 av, siMul56K b.g2 av, siMul56K b.g4 av, siMul56K b.g5 av,
   siAddK (siAddK (siMul56K b.e00 va) sp0) sp0,
   siAddK (siMul56K b.e10 va) (siMul56K s pb.p1), siMul56K b.e11 va,
   siAddK (siMul56K b.e20 va) (siMul56K s pb.p2), siMul56K b.e21 va, siMul56K b.e22 va,
   siAddK (siMul56K b.e40 va) (siMul56K s pb.p4), siMul56K b.e41 va, siMul56K b.e42 va, siMul56K b.e44 va,
   siAddK (siMul56K b.e50 va) (siMul56K s pb.p5), siMul56K b.e51 va, siMul56K b.e52 va, siMul56K b.e54 va, siMul56K b.e55 va⟩

/-- Multiply a jet by an affine factor whose only varying coordinate is 1. -/
@[inline] def j5MulAff1 (w : SBoxW) (av s : SI) (b : J5) : J5 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w.w1 s))
  let pb := j5PB w b
  let sp1 := siMul56K s pb.p1
  ⟨siMul56K av b.v,
   siMul56K b.g0 av, siAddK (siMul56K b.g1 av) (siMul56K s b.v),
   siMul56K b.g2 av, siMul56K b.g4 av, siMul56K b.g5 av,
   siMul56K b.e00 va,
   siAddK (siMul56K b.e10 va) (siMul56K s pb.p0),
   siAddK (siAddK (siMul56K b.e11 va) sp1) sp1,
   siMul56K b.e20 va, siAddK (siMul56K b.e21 va) (siMul56K s pb.p2), siMul56K b.e22 va,
   siMul56K b.e40 va, siAddK (siMul56K b.e41 va) (siMul56K s pb.p4), siMul56K b.e42 va, siMul56K b.e44 va,
   siMul56K b.e50 va, siAddK (siMul56K b.e51 va) (siMul56K s pb.p5), siMul56K b.e52 va, siMul56K b.e54 va, siMul56K b.e55 va⟩

/-- Multiply a jet by an affine factor whose only varying coordinate is 2. -/
@[inline] def j5MulAff2 (w : SBoxW) (av s : SI) (b : J5) : J5 :=
  let va := siInflateK av (natCeilShift56K (wAbsK w.w2 s))
  let pb := j5PB w b
  let sp2 := siMul56K s pb.p2
  ⟨siMul56K av b.v,
   siMul56K b.g0 av, siMul56K b.g1 av,
   siAddK (siMul56K b.g2 av) (siMul56K s b.v), siMul56K b.g4 av, siMul56K b.g5 av,
   siMul56K b.e00 va, siMul56K b.e10 va, siMul56K b.e11 va,
   siAddK (siMul56K b.e20 va) (siMul56K s pb.p0),
   siAddK (siMul56K b.e21 va) (siMul56K s pb.p1),
   siAddK (siAddK (siMul56K b.e22 va) sp2) sp2,
   siMul56K b.e40 va, siMul56K b.e41 va, siAddK (siMul56K b.e42 va) (siMul56K s pb.p4), siMul56K b.e44 va,
   siMul56K b.e50 va, siMul56K b.e51 va, siAddK (siMul56K b.e52 va) (siMul56K s pb.p5), siMul56K b.e54 va, siMul56K b.e55 va⟩

/-- Apply the second-order chain rule using enclosures of the outer derivatives. -/
@[inline] def j5Unary (x : J5) (pb : J5VBPB) (uV uFv uFb uSb : SI) : J5 :=
  let s0 := siMul56K pb.p0 uSb; let s1 := siMul56K pb.p1 uSb
  let s2 := siMul56K pb.p2 uSb; let s4 := siMul56K pb.p4 uSb; let s5 := siMul56K pb.p5 uSb
  ⟨uV,
   siMul56K x.g0 uFv, siMul56K x.g1 uFv, siMul56K x.g2 uFv, siMul56K x.g4 uFv, siMul56K x.g5 uFv,
   sUEH56K uFb x.e00 pb.p0 s0,
   sUEH56K uFb x.e10 pb.p1 s0, sUEH56K uFb x.e11 pb.p1 s1,
   sUEH56K uFb x.e20 pb.p2 s0, sUEH56K uFb x.e21 pb.p2 s1, sUEH56K uFb x.e22 pb.p2 s2,
   sUEH56K uFb x.e40 pb.p4 s0, sUEH56K uFb x.e41 pb.p4 s1, sUEH56K uFb x.e42 pb.p4 s2, sUEH56K uFb x.e44 pb.p4 s4,
   sUEH56K uFb x.e50 pb.p5 s0, sUEH56K uFb x.e51 pb.p5 s1, sUEH56K uFb x.e52 pb.p5 s2,
   sUEH56K uFb x.e54 pb.p5 s4, sUEH56K uFb x.e55 pb.p5 s5⟩

/-- Enclose the reciprocal jet on a strictly positive input range. -/
@[inline] def j5InvPos (w : SBoxW) (x : J5) : Option J5 :=
  let pb := j5VBPB w x
  Option.casesOn (siInvPos56K x.v) none fun invV =>
    Option.casesOn (siInvPos56K pb.vb) none fun invB =>
      let invB2 := siMul56K invB invB
      some (j5Unary x pb invV (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB)))

/-- Enclose the square-root jet when the input and derivative denominators are positive. -/
@[inline] def j5Sqrt (w : SBoxW) (p0 p1 p2 p3 : QR) (x : J5) : Option J5 :=
  let pb := j5VBPB w x
  Option.casesOn (siSqrtBr56K x.v p0 p1) none fun uV =>
    Option.casesOn (siSqrtBr56K pb.vb p2 p3) none fun uB =>
      Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
        Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
          Option.casesOn (siInvPos56K (siDblK pb.vb)) none fun inv2VB =>
            some (j5Unary x pb uV uFv uFb (siNegK (siMul56K uFb inv2VB)))

/-- Enclose the arctangent jet using bounded first and second derivatives. -/
@[inline] def j5Atan (w : SBoxW) (x : J5) : J5 :=
  let pb := j5VBPB w x
  j5Unary x pb (siAtanValue56K x.v) (siAtanFirst56K x.v) (siAtanFirst56K pb.vb) (siCapTight56K pb.vb)

/-- Closed-form 5D `TetraPre` (`a3 = false`, `y3 = c3` pinned constant). -/
structure J5Pre where
  /-- Interval jet of the tetrahedral Cayley–Menger polynomial. -/
  delta : J5
  /-- Midpoint enclosure of edge coordinate 0. -/
  c0 : SI
  /-- Midpoint enclosure of edge coordinate 1. -/
  c1 : SI
  /-- Midpoint enclosure of edge coordinate 2. -/
  c2 : SI
  /-- Midpoint enclosure of edge coordinate 4. -/
  c4 : SI
  /-- Midpoint enclosure of edge coordinate 5. -/
  c5 : SI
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
  /-- Enclosure of edge coordinate 4 across the box. -/
  by4 : SI
  /-- Enclosure of edge coordinate 5 across the box. -/
  by5 : SI
  /-- Enclosure of squared edge coordinate 0 across the box. -/
  bx0 : SI
  /-- Enclosure of squared edge coordinate 1 across the box. -/
  bx1 : SI
  /-- Enclosure of squared edge coordinate 2 across the box. -/
  bx2 : SI
  /-- Enclosure of squared edge coordinate 4 across the box. -/
  bx4 : SI
  /-- Enclosure of squared edge coordinate 5 across the box. -/
  bx5 : SI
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
  /-- Law-of-cosines numerator for face slot 1 across the box. -/
  a1b : SI
  /-- Law-of-cosines numerator for face slot 2 across the box. -/
  a2b : SI
  /-- Law-of-cosines numerator for face slot 3 across the box. -/
  a3b : SI

/-- Precompute tetrahedral geometry and its jet on the box with 5 free coordinates. -/
@[inline] def mkJ5Pre (box : SBox56) : J5Pre :=
  let a := box.a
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
  let g4 := siDblK (siMul56K c4 dx4c)
  let g5 := siDblK (siMul56K c5 dx5c)
  let by0 := Bool.casesOn a.a0 c0 (siInflateK c0 box.w.w0)
  let by1 := Bool.casesOn a.a1 c1 (siInflateK c1 box.w.w1)
  let by2 := Bool.casesOn a.a2 c2 (siInflateK c2 box.w.w2)
  let by4 := Bool.casesOn a.a4 c4 (siInflateK c4 box.w.w4)
  let by5 := Bool.casesOn a.a5 c5 (siInflateK c5 box.w.w5)
  let bx0 := Bool.casesOn a.a0 cx0 (siMul56K by0 by0)
  let bx1 := Bool.casesOn a.a1 cx1 (siMul56K by1 by1)
  let bx2 := Bool.casesOn a.a2 cx2 (siMul56K by2 by2)
  let bx4 := Bool.casesOn a.a4 cx4 (siMul56K by4 by4)
  let bx5 := Bool.casesOn a.a5 cx5 (siMul56K by5 by5)
  let u0b := siAddK (siSubK (siSubK (siAddK bx1 bx2) bx0) cx3) (siAddK bx4 bx5)
  let u1b := siAddK (siSubK (siSubK (siAddK bx0 bx2) bx1) bx4) (siAddK cx3 bx5)
  let u2b := siAddK (siSubK (siSubK (siAddK bx0 bx1) bx2) bx5) (siAddK cx3 bx4)
  let a1b := siSubK (siAddK bx1 bx2) cx3
  let a2b := siSubK (siAddK bx0 bx2) bx4
  let a3b := siSubK (siAddK bx0 bx1) bx5
  let bdx4 := siAddK (siMul56K bx1 (siSubK u1b bx4)) (siMul56K (siSubK bx2 cx3) (siSubK bx5 bx0))
  let bdx5 := siAddK (siMul56K bx2 (siSubK u2b bx5)) (siMul56K (siSubK bx0 bx4) (siSubK cx3 bx1))
  let e00 := siSubK (siDblK (siAddK (siMul56K cx3 (siSubK u0b bx0)) (siMul56K (siSubK bx1 bx2) (siSubK bx4 bx5)))) (siDblK (siQuadK (siMul56K bx0 cx3)))
  let e10 := siQuadK (siMul56K (siMul56K by1 by0) (siSubK (siAddK cx3 bx4) bx5))
  let e11 := siSubK (siDblK (siAddK (siMul56K bx4 (siSubK u1b bx1)) (siMul56K (siSubK bx2 bx0) (siSubK bx5 cx3)))) (siDblK (siQuadK (siMul56K bx1 bx4)))
  let e20 := siQuadK (siMul56K (siMul56K by2 by0) (siAddK (siSubK cx3 bx4) bx5))
  let e21 := siQuadK (siMul56K (siMul56K by2 by1) (siAddK (siSubK bx4 cx3) bx5))
  let e22 := siSubK (siDblK (siAddK (siMul56K bx5 (siSubK u2b bx2)) (siMul56K (siSubK bx0 bx1) (siSubK cx3 bx4)))) (siDblK (siQuadK (siMul56K bx2 bx5)))
  let e40 := siQuadK (siMul56K (siMul56K by4 by0) (siAddK (siSubK bx1 bx2) cx3))
  let e41 := siQuadK (siMul56K (siMul56K by4 by1) (siSubK (siSubK u1b bx1) bx4))
  let e42 := siQuadK (siMul56K (siMul56K by4 by2) (siAddK (siSubK bx1 bx0) bx5))
  let e44 := siSubK (siDblK bdx4) (siDblK (siQuadK (siMul56K bx4 bx1)))
  let e50 := siQuadK (siMul56K (siMul56K by5 by0) (siAddK (siSubK bx2 bx1) cx3))
  let e51 := siQuadK (siMul56K (siMul56K by5 by1) (siAddK (siSubK bx2 bx0) bx4))
  let e52 := siQuadK (siMul56K (siMul56K by5 by2) (siSubK (siSubK u2b bx2) bx5))
  let e54 := siQuadK (siMul56K (siMul56K by5 by4) a1b)
  let e55 := siSubK (siDblK bdx5) (siDblK (siQuadK (siMul56K bx5 bx2)))
  ⟨⟨dVal, g0, g1, g2, g4, g5,
    e00, e10, e11, e20, e21, e22, e40, e41, e42, e44, e50, e51, e52, e54, e55⟩,
   c0, c1, c2, c4, c5, cx0, cx1, cx2, cx3, cx4, cx5,
   by0, by1, by2, by4, by5, bx0, bx1, bx2, bx4, bx5,
   a1c, a2c, a3c, dx3c, dx4c, dx5c, u0b, u1b, u2b, a1b, a2b, a3b⟩

/-- Build the doubled Euler denominator jet from the precomputed incident-edge data. -/
@[inline] def mkJ5EulerA2 (p : J5Pre) : J5 :=
  let v := siAddK (siDblK (siMul56K (siMul56K p.c0 p.c1) p.c2))
             (siAddK (siAddK (siMul56K p.c0 p.a1c) (siMul56K p.c1 p.a2c)) (siMul56K p.c2 p.a3c))
  let g0 := siAddK (siAddK (siDblK (siMul56K p.c1 p.c2)) p.a1c) (siDblK (siMul56K p.c0 (siAddK p.c1 p.c2)))
  let g1 := siAddK (siAddK (siDblK (siMul56K p.c0 p.c2)) p.a2c) (siDblK (siMul56K p.c1 (siAddK p.c0 p.c2)))
  let g2 := siAddK (siAddK (siDblK (siMul56K p.c0 p.c1)) p.a3c) (siDblK (siMul56K p.c2 (siAddK p.c0 p.c1)))
  let g4 := siNegK (siDblK (siMul56K p.c1 p.c4))
  let g5 := siNegK (siDblK (siMul56K p.c2 p.c5))
  let s012 := siDblK (siAddK (siAddK p.by0 p.by1) p.by2)
  ⟨v, g0, g1, g2, g4, g5,
   siDblK (siAddK p.by1 p.by2), s012, siDblK (siAddK p.by0 p.by2),
   s012, s012, siDblK (siAddK p.by0 p.by1),
   .zero, siNegK (siDblK p.by4), .zero, siNegK (siDblK p.by1),
   .zero, .zero, siNegK (siDblK p.by5), .zero, siNegK (siDblK p.by2)⟩

/-- Construct the determinant partial-derivative jet for slot 0 on a 5-coordinate face. -/
@[inline] def mkJ5D4At0 (p : J5Pre) : J5 :=
  ⟨p.dx3c,
   siDblK (siMul56K p.c0 (siSubK (siSubK (siAddK (siAddK p.cx1 p.cx2) (siAddK p.cx4 p.cx5)) (siDblK p.cx0)) (siDblK p.cx3))),
   siDblK (siMul56K p.c1 (siAddK (siSubK p.cx0 p.cx2) p.cx4)),
   siDblK (siMul56K p.c2 (siAddK (siSubK p.cx0 p.cx1) p.cx5)),
   siDblK (siMul56K p.c4 p.a3c),
   siDblK (siMul56K p.c5 p.a2c),
   siSubK (siDblK (siSubK (siSubK p.u0b p.bx0) p.cx3)) (siQuadK (siDblK p.bx0)),
   siQuadK (siMul56K p.by1 p.by0),
   siDblK (siAddK (siSubK p.bx0 p.bx2) p.bx4),
   siQuadK (siMul56K p.by2 p.by0),
   siNegK (siQuadK (siMul56K p.by2 p.by1)),
   siDblK (siAddK (siSubK p.bx0 p.bx1) p.bx5),
   siQuadK (siMul56K p.by4 p.by0), siQuadK (siMul56K p.by4 p.by1), .zero, siDblK p.a3b,
   siQuadK (siMul56K p.by5 p.by0), .zero, siQuadK (siMul56K p.by5 p.by2),
   siNegK (siQuadK (siMul56K p.by5 p.by4)), siDblK p.a2b⟩

/-- Construct the determinant partial-derivative jet for slot 1 on a 5-coordinate face. -/
@[inline] def mkJ5D4_1 (p : J5Pre) : J5 :=
  ⟨p.dx4c,
   siDblK (siMul56K p.c0 (siAddK (siSubK p.cx1 p.cx2) p.cx3)),
   siDblK (siMul56K p.c1 (siSubK (siSubK (siAddK (siAddK p.cx0 p.cx2) (siAddK p.cx3 p.cx5)) (siDblK p.cx1)) (siDblK p.cx4))),
   siDblK (siMul56K p.c2 (siAddK (siSubK p.cx1 p.cx0) p.cx5)),
   siNegK (siQuadK (siMul56K p.c4 p.cx1)),
   siDblK (siMul56K p.c5 p.a1c),
   siDblK (siAddK (siSubK p.bx1 p.bx2) p.cx3),
   siQuadK (siMul56K p.by1 p.by0),
   siSubK (siDblK (siSubK (siSubK p.u1b p.bx1) p.bx4)) (siQuadK (siDblK p.bx1)),
   siNegK (siQuadK (siMul56K p.by2 p.by0)),
   siQuadK (siMul56K p.by2 p.by1),
   siDblK (siAddK (siSubK p.bx1 p.bx0) p.bx5),
   .zero,
   siNegK (siDblK (siQuadK (siMul56K p.by4 p.by1))), .zero, siNegK (siQuadK p.bx1),
   .zero, siQuadK (siMul56K p.by5 p.by1), siQuadK (siMul56K p.by5 p.by2), .zero, siDblK p.a1b⟩

/-- Construct the determinant partial-derivative jet for slot 2 on a 5-coordinate face. -/
@[inline] def mkJ5D4_2 (p : J5Pre) : J5 :=
  ⟨p.dx5c,
   siDblK (siMul56K p.c0 (siAddK (siSubK p.cx2 p.cx1) p.cx3)),
   siDblK (siMul56K p.c1 (siAddK (siSubK p.cx2 p.cx0) p.cx4)),
   siDblK (siMul56K p.c2 (siSubK (siSubK (siAddK (siAddK p.cx0 p.cx1) (siAddK p.cx3 p.cx4)) (siDblK p.cx2)) (siDblK p.cx5))),
   siDblK (siMul56K p.c4 p.a1c),
   siNegK (siQuadK (siMul56K p.c5 p.cx2)),
   siDblK (siAddK (siSubK p.bx2 p.bx1) p.cx3),
   siNegK (siQuadK (siMul56K p.by1 p.by0)),
   siDblK (siAddK (siSubK p.bx2 p.bx0) p.bx4),
   siQuadK (siMul56K p.by2 p.by0),
   siQuadK (siMul56K p.by2 p.by1),
   siSubK (siDblK (siSubK (siSubK p.u2b p.bx2) p.bx5)) (siQuadK (siDblK p.bx2)),
   .zero, siQuadK (siMul56K p.by4 p.by1), siQuadK (siMul56K p.by4 p.by2), siDblK p.a1b,
   .zero, .zero, siNegK (siDblK (siQuadK (siMul56K p.by5 p.by2))), .zero, siNegK (siQuadK p.bx2)⟩

/-- Evaluate the selected dihedral-angle jet from the precomputed tetrahedral data. -/
noncomputable def j5DihAnalytic (w : SBoxW) (tag : Nat) (d4 yTwoSqrtD : J5) : Option J5 :=
  Option.casesOn (j5InvPos w yTwoSqrtD) none fun invDen =>
    let t := j5Mul w (j5Neg d4) invDen
    Bool.casesOn (Nat.beq tag Nat.zero)
      (Bool.casesOn (Nat.beq tag (Nat.succ Nat.zero))
        (Option.casesOn (j5InvPos w (j5AddK t siOne56)) none fun invtp1 =>
          some (j5AddK (j5Atan w (j5Mul w (j5AddK t (siNegK siOne56)) invtp1)) phSiThreePi4))
        (Option.casesOn (j5InvPos w (j5Sub (j5Const siOne56) t)) none fun inv1mt =>
          some (j5AddK (j5Atan w (j5Mul w (j5AddK t siOne56) inv1mt)) phSiPi4)))
      (some (j5AddK (j5Atan w t) phSiPi2))

/-- Fast 5D Lagrange evaluator (`1BQStd`, `1BQCutSP_*`). Fuses `cR1*(2*y0 - y1 - y2)` into `(v, g0..2)`. -/
noncomputable def evPh5Lagrange (cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J5 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    let pre := mkJ5Pre box
    Option.casesOn (j5Sqrt box.w s0 s1 s2 s3 pre.delta) none fun sqrtD =>
      Option.casesOn (j5InvPos box.w (mkJ5EulerA2 pre)) none fun invEA2 =>
        let sol := j5MulK (j5Atan box.w (j5Mul box.w sqrtD invEA2)) phSiTwo
        let twoSqrtD := j5MulK sqrtD phSiTwo
        Option.casesOn (j5DihAnalytic box.w t0 (mkJ5D4At0 pre) (j5MulAff0 box.w box.c.c0 siOne56 twoSqrtD)) none fun dih0 =>
          Option.casesOn (j5DihAnalytic box.w t1 (mkJ5D4_1 pre) (j5MulAff1 box.w box.c.c1 siOne56 twoSqrtD)) none fun dih1 =>
            Option.casesOn (j5DihAnalytic box.w t2 (mkJ5D4_2 pre) (j5MulAff2 box.w box.c.c2 siOne56 twoSqrtD)) none fun dih2 =>
              let v0 := siAddK (siMul56K (siSubK box.c.c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
              let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiHalfRhoSlope
              let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiHalfRhoSlope
              let main := j5Add (j5MulK sol cHalfSub)
                (j5Add (j5Add (j5MulAff0 box.w v0 phSiHalfRhoSlope dih0)
                              (j5MulAff1 box.w v1 phSiHalfRhoSlope dih1))
                       (j5MulAff2 box.w v2 phSiHalfRhoSlope dih2))
              let linC := siAddK c0Eff (siMul56K cR1 (siSubK (siDblK box.c.c0) (siAddK box.c.c1 box.c.c2)))
              let negR1 := siNegK cR1
              some (j5AddLin main linC (siDblK cR1) negR1 negR1 .zero .zero)
  | _ => none

/-- Fast 5D Euler evaluator (`1AMid*`, `5T1_Mid`, zero `cy3`). -/
noncomputable def evPh5Euler (c0Eff cy0 cy1 cy2 cy4 cy5 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option J5 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
    let pre := mkJ5Pre box
    Option.casesOn (j5Sqrt box.w s0 s1 s2 s3 pre.delta) none fun sqrtD =>
      Option.casesOn (j5InvPos box.w (mkJ5EulerA2 pre)) none fun invEA2 =>
        let sol := j5MulK (j5Atan box.w (j5Mul box.w sqrtD invEA2)) phSiTwo
        let twoSqrtD := j5MulK sqrtD phSiTwo
        Option.casesOn (j5DihAnalytic box.w t0 (mkJ5D4At0 pre) (j5MulAff0 box.w box.c.c0 siOne56 twoSqrtD)) none fun dih0 =>
          Option.casesOn (j5DihAnalytic box.w t1 (mkJ5D4_1 pre) (j5MulAff1 box.w box.c.c1 siOne56 twoSqrtD)) none fun dih1 =>
            Option.casesOn (j5DihAnalytic box.w t2 (mkJ5D4_2 pre) (j5MulAff2 box.w box.c.c2 siOne56 twoSqrtD)) none fun dih2 =>
              let v0 := siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope
              let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope
              let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope
              let main := j5Add sol (j5Add (j5Add (j5MulAff0 box.w v0 phSiRhoSlope dih0)
                                                  (j5MulAff1 box.w v1 phSiRhoSlope dih1))
                                           (j5MulAff2 box.w v2 phSiRhoSlope dih2))
              let linC := siAddK (siAddK (siAddK c0Eff (siMul56K cy0 box.c.c0))
                                         (siAddK (siMul56K cy1 box.c.c1) (siMul56K cy2 box.c.c2)))
                                 (siAddK (siMul56K cy4 box.c.c4) (siMul56K cy5 box.c.c5))
              some (j5AddLin main linC cy0 cy1 cy2 cy4 cy5)
  | _ => none

/-- Fast O(1) 5D linear guard (`c0 + c1*y0 + c2*y1 + c3*y2 + c5*y4 + c6*y5`). -/
noncomputable def evPh5Linear (c0 c1 c2 c3 c5 c6 : SI)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option J5 :=
  let v := siAddK (siAddK (siAddK c0 (siMul56K c1 box.c.c0))
                          (siAddK (siMul56K c2 box.c.c1) (siMul56K c3 box.c.c2)))
                  (siAddK (siMul56K c5 box.c.c4) (siMul56K c6 box.c.c5))
  some (j5Lin v c1 c2 c3 c5 c6)

/-! ## Pure-`Nat` 5D Leaf Checkers & Tree Checker -/

/-- Check the slack conditions for the quadratic interval certificate. -/
def j5SlackOk (box : SBox56) (x : J5) : Bool :=
  SI.casesOn x.v false
    (fun lo _ =>
      let w := box.w
      let r0 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e00) (wAbsK w.w1 x.e10)) (wAbsK w.w2 x.e20)) (wAbsK w.w4 x.e40)) (wAbsK w.w5 x.e50))
      let r1 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e10) (wAbsK w.w1 x.e11)) (wAbsK w.w2 x.e21)) (wAbsK w.w4 x.e41)) (wAbsK w.w5 x.e51))
      let r2 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e20) (wAbsK w.w1 x.e21)) (wAbsK w.w2 x.e22)) (wAbsK w.w4 x.e42)) (wAbsK w.w5 x.e52))
      let r4 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e40) (wAbsK w.w1 x.e41)) (wAbsK w.w2 x.e42)) (wAbsK w.w4 x.e44)) (wAbsK w.w5 x.e54))
      let r5 := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.e50) (wAbsK w.w1 x.e51)) (wAbsK w.w2 x.e52)) (wAbsK w.w4 x.e54)) (wAbsK w.w5 x.e55))
      let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w.w0 r0) (Nat.mul w.w1 r1)) (Nat.mul w.w2 r2)) (Nat.mul w.w4 r4)) (Nat.mul w.w5 r5))
      let gsum := natCeilShift56K (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 x.g0) (wAbsK w.w1 x.g1)) (wAbsK w.w2 x.g2)) (wAbsK w.w4 x.g4)) (wAbsK w.w5 x.g5))
      Nat.ble (Nat.add (Nat.add gsum herr) (Nat.succ Nat.zero)) lo)
    (fun _ _ => false) (fun _ _ => false)

/-- Check the quadratic enclosure supplied for this leaf. -/
def j5CheckQuadCert (box : SBox56) (r : J5) : Bool :=
  SI.casesOn r.v false
    (fun vLo _ =>
      let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2; let act4 := box.a.a4; let act5 := box.a.a5
      let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w4 := box.w.w4; let w5 := box.w.w5
      let h10 := Bool.casesOn act1 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r.e10))
      let h20 := Bool.casesOn act2 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r.e20))
      let h21 := Bool.casesOn act2 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r.e21))
      let h40 := Bool.casesOn act4 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r.e40))
      let h41 := Bool.casesOn act4 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r.e41))
      let h42 := Bool.casesOn act4 Nat.zero (Bool.casesOn act2 Nat.zero (siAbsK r.e42))
      let h50 := Bool.casesOn act5 Nat.zero (Bool.casesOn act0 Nat.zero (siAbsK r.e50))
      let h51 := Bool.casesOn act5 Nat.zero (Bool.casesOn act1 Nat.zero (siAbsK r.e51))
      let h52 := Bool.casesOn act5 Nat.zero (Bool.casesOn act2 Nat.zero (siAbsK r.e52))
      let h54 := Bool.casesOn act5 Nat.zero (Bool.casesOn act4 Nat.zero (siAbsK r.e54))
      let off0 := Bool.casesOn act0 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w1) w0) (snNatCeilDiv (Nat.mul h20 w2) w0)) (snNatCeilDiv (Nat.mul h40 w4) w0)) (snNatCeilDiv (Nat.mul h50 w5) w0))
      let off1 := Bool.casesOn act1 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w0) w1) (snNatCeilDiv (Nat.mul h21 w2) w1)) (snNatCeilDiv (Nat.mul h41 w4) w1)) (snNatCeilDiv (Nat.mul h51 w5) w1))
      let off2 := Bool.casesOn act2 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h20 w0) w2) (snNatCeilDiv (Nat.mul h21 w1) w2)) (snNatCeilDiv (Nat.mul h42 w4) w2)) (snNatCeilDiv (Nat.mul h52 w5) w2))
      let off4 := Bool.casesOn act4 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h40 w0) w4) (snNatCeilDiv (Nat.mul h41 w1) w4)) (snNatCeilDiv (Nat.mul h42 w2) w4)) (snNatCeilDiv (Nat.mul h54 w5) w4))
      let off5 := Bool.casesOn act5 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h50 w0) w5) (snNatCeilDiv (Nat.mul h51 w1) w5)) (snNatCeilDiv (Nat.mul h52 w2) w5)) (snNatCeilDiv (Nat.mul h54 w4) w5))
      let c0 := sQuadCostOne act0 w0 r.g0 r.e00 off0
      let c1 := sQuadCostOne act1 w1 r.g1 r.e11 off1
      let c2 := sQuadCostOne act2 w2 r.g2 r.e22 off2
      let c4 := sQuadCostOne act4 w4 r.g4 r.e44 off4
      let c5 := sQuadCostOne act5 w5 r.g5 r.e55 off5
      SN.casesOn (snAdd (snAdd (snAdd c0 c1) c2) (snAdd c4 c5))
        (fun tot => Nat.ble (Nat.add tot (Nat.succ Nat.zero)) vLo)
        (fun tot => Bool.casesOn (Nat.beq tot Nat.zero) true (Nat.ble (Nat.succ Nat.zero) vLo)))
    (fun _ _ => false) (fun _ _ => false)

/-- Check the dual and Cholesky data that witness the quadratic bound. -/
def j5CheckDualChol (box : SBox56) (r : J5) (lam1024 : Fin 6 → Nat) : Bool :=
  SI.casesOn r.v false
    (fun vLo _ =>
      let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2; let act4 := box.a.a4; let act5 := box.a.a5
      let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2; let w4 := box.w.w4; let w5 := box.w.w5
      let p10 : SN × Nat := Bool.casesOn act1 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r.e10))
      let p20 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r.e20))
      let p21 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r.e21))
      let p40 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r.e40))
      let p41 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r.e41))
      let p42 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (Bool.casesOn act2 (snZero, Nat.zero) (siMidRad r.e42))
      let p50 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r.e50))
      let p51 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r.e51))
      let p52 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act2 (snZero, Nat.zero) (siMidRad r.e52))
      let p54 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (Bool.casesOn act4 (snZero, Nat.zero) (siMidRad r.e54))
      let off0 := Bool.casesOn act0 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p10.2 w1) w0) (snNatCeilDiv (Nat.mul p20.2 w2) w0)) (snNatCeilDiv (Nat.mul p40.2 w4) w0)) (snNatCeilDiv (Nat.mul p50.2 w5) w0))
      let off1 := Bool.casesOn act1 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p10.2 w0) w1) (snNatCeilDiv (Nat.mul p21.2 w2) w1)) (snNatCeilDiv (Nat.mul p41.2 w4) w1)) (snNatCeilDiv (Nat.mul p51.2 w5) w1))
      let off2 := Bool.casesOn act2 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p20.2 w0) w2) (snNatCeilDiv (Nat.mul p21.2 w1) w2)) (snNatCeilDiv (Nat.mul p42.2 w4) w2)) (snNatCeilDiv (Nat.mul p52.2 w5) w2))
      let off4 := Bool.casesOn act4 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p40.2 w0) w4) (snNatCeilDiv (Nat.mul p41.2 w1) w4)) (snNatCeilDiv (Nat.mul p42.2 w2) w4)) (snNatCeilDiv (Nat.mul p54.2 w5) w4))
      let off5 := Bool.casesOn act5 Nat.zero (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p50.2 w0) w5) (snNatCeilDiv (Nat.mul p51.2 w1) w5)) (snNatCeilDiv (Nat.mul p52.2 w2) w5)) (snNatCeilDiv (Nat.mul p54.2 w4) w5))
      let lam0 := Nat.mul (lam1024 0) 70368744177664
      let lam1 := Nat.mul (lam1024 1) 70368744177664
      let lam2 := Nat.mul (lam1024 2) 70368744177664
      let lam4 := Nat.mul (lam1024 4) 70368744177664
      let lam5 := Nat.mul (lam1024 5) 70368744177664
      let a00 := Bool.casesOn act0 snZero (snAdd (snSub (siLoSN r.e00) (.pos off0)) (.pos lam0))
      let a11 := Bool.casesOn act1 snZero (snAdd (snSub (siLoSN r.e11) (.pos off1)) (.pos lam1))
      let a22 := Bool.casesOn act2 snZero (snAdd (snSub (siLoSN r.e22) (.pos off2)) (.pos lam2))
      let a44 := Bool.casesOn act4 snZero (snAdd (snSub (siLoSN r.e44) (.pos off4)) (.pos lam4))
      let a55 := Bool.casesOn act5 snZero (snAdd (snSub (siLoSN r.e55) (.pos off5)) (.pos lam5))
      let a10 := p10.1; let a20 := p20.1; let a21 := p21.1
      let a40 := p40.1; let a41 := p41.1; let a42 := p42.1
      let a50 := p50.1; let a51 := p51.1; let a52 := p52.1; let a54 := p54.1
      let gp0 : SN × Nat := Bool.casesOn act0 (snZero, Nat.zero) (siMidRad r.g0)
      let gp1 : SN × Nat := Bool.casesOn act1 (snZero, Nat.zero) (siMidRad r.g1)
      let gp2 : SN × Nat := Bool.casesOn act2 (snZero, Nat.zero) (siMidRad r.g2)
      let gp4 : SN × Nat := Bool.casesOn act4 (snZero, Nat.zero) (siMidRad r.g4)
      let gp5 : SN × Nat := Bool.casesOn act5 (snZero, Nat.zero) (siMidRad r.g5)
      let g0 := gp0.1; let g1 := gp1.1; let g2 := gp2.1; let g4 := gp4.1; let g5 := gp5.1
      let rg0 := gp0.2; let rg1 := gp1.2; let rg2 := gp2.2; let rg4 := gp4.2; let rg5 := gp5.2
      Option.casesOn (Bool.casesOn act0 (some (Nat.succ Nat.zero)) (snToPosNat? a00)) false fun d0 =>
        let l10 := Bool.casesOn act0 snZero (Bool.casesOn act1 snZero (snFloorDivPos (snMulNat a10 268435456) d0))
        let l20 := Bool.casesOn act0 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat a20 268435456) d0))
        let l40 := Bool.casesOn act0 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat a40 268435456) d0))
        let l50 := Bool.casesOn act0 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat a50 268435456) d0))
        let d1s := Bool.casesOn act1 (.pos (Nat.succ Nat.zero)) (snSub a11 (Bool.casesOn act0 snZero (snSubT l10 l10 d0)))
        Option.casesOn (Bool.casesOn act1 (some (Nat.succ Nat.zero)) (snToPosNat? d1s)) false fun d1 =>
          let l21 := Bool.casesOn act1 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat (snSub a21 (Bool.casesOn act0 snZero (snSubT l20 l10 d0))) 268435456) d1))
          let l41 := Bool.casesOn act1 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub a41 (Bool.casesOn act0 snZero (snSubT l40 l10 d0))) 268435456) d1))
          let l51 := Bool.casesOn act1 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub a51 (Bool.casesOn act0 snZero (snSubT l50 l10 d0))) 268435456) d1))
          let d2s := Bool.casesOn act2 (.pos (Nat.succ Nat.zero)) (snSub (snSub a22 (Bool.casesOn act0 snZero (snSubT l20 l20 d0))) (Bool.casesOn act1 snZero (snSubT l21 l21 d1)))
          Option.casesOn (Bool.casesOn act2 (some (Nat.succ Nat.zero)) (snToPosNat? d2s)) false fun d2 =>
            let l42 := Bool.casesOn act2 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub a42 (Bool.casesOn act0 snZero (snSubT l40 l20 d0))) (Bool.casesOn act1 snZero (snSubT l41 l21 d1))) 268435456) d2))
            let l52 := Bool.casesOn act2 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub a52 (Bool.casesOn act0 snZero (snSubT l50 l20 d0))) (Bool.casesOn act1 snZero (snSubT l51 l21 d1))) 268435456) d2))
            let d4s := Bool.casesOn act4 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub a44 (Bool.casesOn act0 snZero (snSubT l40 l40 d0))) (Bool.casesOn act1 snZero (snSubT l41 l41 d1))) (Bool.casesOn act2 snZero (snSubT l42 l42 d2)))
            Option.casesOn (Bool.casesOn act4 (some (Nat.succ Nat.zero)) (snToPosNat? d4s)) false fun d4 =>
              let l54 := Bool.casesOn act4 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a54 (Bool.casesOn act0 snZero (snSubT l50 l40 d0))) (Bool.casesOn act1 snZero (snSubT l51 l41 d1))) (Bool.casesOn act2 snZero (snSubT l52 l42 d2))) 268435456) d4))
              let d5s := Bool.casesOn act5 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub (snSub a55 (Bool.casesOn act0 snZero (snSubT l50 l50 d0))) (Bool.casesOn act1 snZero (snSubT l51 l51 d1))) (Bool.casesOn act2 snZero (snSubT l52 l52 d2))) (Bool.casesOn act4 snZero (snSubT l54 l54 d4)))
              Option.casesOn (Bool.casesOn act5 (some (Nat.succ Nat.zero)) (snToPosNat? d5s)) false fun d5 =>
                let q10 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act1 (snZero, snZero) (snFloorCeil28 (snMul l10 g0)))
                let y1 := Bool.casesOn act1 snZero (snSub g1 q10.1)
                let q20 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l20 g0)))
                let q21 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l21 y1)))
                let y2 := Bool.casesOn act2 snZero (snSub (snSub g2 q20.1) q21.1)
                let q40 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l40 g0)))
                let q41 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l41 y1)))
                let q42 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l42 y2)))
                let y4 := Bool.casesOn act4 snZero (snSub (snSub (snSub g4 q40.1) q41.1) q42.1)
                let q50 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l50 g0)))
                let q51 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l51 y1)))
                let q52 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l52 y2)))
                let q54 : SN × SN := Bool.casesOn act4 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l54 y4)))
                let y5 := Bool.casesOn act5 snZero (snSub (snSub (snSub (snSub g5 q50.1) q51.1) q52.1) q54.1)
                let lin0 := Bool.casesOn act0 Nat.zero (snNatCeilShift56 (Nat.mul rg0 w0))
                let lin1 := Bool.casesOn act1 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10.1 y1) (snAdd q10.2 y1)) rg1) w1))
                let lin2 := Bool.casesOn act2 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd (snAdd q20.1 q21.1) y2) (snAdd (snAdd q20.2 q21.2) y2)) rg2) w2))
                let lin4 := Bool.casesOn act4 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g4 (snAdd (snAdd (snAdd q40.1 q41.1) q42.1) y4) (snAdd (snAdd (snAdd q40.2 q41.2) q42.2) y4)) rg4) w4))
                let lin5 := Bool.casesOn act5 Nat.zero (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g5 (snAdd (snAdd (snAdd (snAdd q50.1 q51.1) q52.1) q54.1) y5) (snAdd (snAdd (snAdd (snAdd q50.2 q51.2) q52.2) q54.2) y5)) rg5) w5))
                let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) lin2) (Nat.add lin4 lin5)
                let q0 := Bool.casesOn act0 Nat.zero (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
                let q1 := Bool.casesOn act1 Nat.zero (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
                let q2 := Bool.casesOn act2 Nat.zero (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
                let q4 := Bool.casesOn act4 Nat.zero (let ay := snAbs y4; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d4))
                let q5 := Bool.casesOn act5 Nat.zero (let ay := snAbs y5; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d5))
                let totQ := Nat.add (Nat.add (Nat.add q0 q1) q2) (Nat.add q4 q5)
                Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ))
                  (let fcT (a b : SN) (d : Nat) := snFloorCeil56 (snMulNat (snMul a b) d)
                   let fcL (a : SN) (d : Nat) := snFloorCeil28 (snMulNat a d)
                   let r10 := Bool.casesOn act1 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l10 d0; snBracketRes a10 p.1 p.2))
                   let r20 := Bool.casesOn act2 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l20 d0; snBracketRes a20 p.1 p.2))
                   let r21 := Bool.casesOn act2 Nat.zero (Bool.casesOn act1 Nat.zero
                     (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l20 l10 d0); let p1 := fcL l21 d1
                      snBracketRes a21 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
                   let r40 := Bool.casesOn act4 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l40 d0; snBracketRes a40 p.1 p.2))
                   let r41 := Bool.casesOn act4 Nat.zero (Bool.casesOn act1 Nat.zero
                     (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l40 l10 d0); let p1 := fcL l41 d1
                      snBracketRes a41 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
                   let r42 := Bool.casesOn act4 Nat.zero (Bool.casesOn act2 Nat.zero
                     (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l40 l20 d0)
                      let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l41 l21 d1); let p2 := fcL l42 d2
                      snBracketRes a42 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
                   let r50 := Bool.casesOn act5 Nat.zero (Bool.casesOn act0 Nat.zero (let p := fcL l50 d0; snBracketRes a50 p.1 p.2))
                   let r51 := Bool.casesOn act5 Nat.zero (Bool.casesOn act1 Nat.zero
                     (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l10 d0); let p1 := fcL l51 d1
                      snBracketRes a51 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
                   let r52 := Bool.casesOn act5 Nat.zero (Bool.casesOn act2 Nat.zero
                     (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l20 d0)
                      let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l51 l21 d1); let p2 := fcL l52 d2
                      snBracketRes a52 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
                   let r54 := Bool.casesOn act5 Nat.zero (Bool.casesOn act4 Nat.zero
                     (let p0 : SN × SN := Bool.casesOn act0 (snZero, snZero) (fcT l50 l40 d0)
                      let p1 : SN × SN := Bool.casesOn act1 (snZero, snZero) (fcT l51 l41 d1)
                      let p2 : SN × SN := Bool.casesOn act2 (snZero, snZero) (fcT l52 l42 d2); let p4 := fcL l54 d4
                      snBracketRes a54 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p4.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p4.2)))
                   let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
                   let sh0 := Bool.casesOn act0 Nat.zero (let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0) (snNatCeilDiv (Nat.mul r20 w2) w0)) (snNatCeilDiv (Nat.mul r40 w4) w0)) (snNatCeilDiv (Nat.mul r50 w5) w0); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0 (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
                   let sh1 := Bool.casesOn act1 Nat.zero (let md := Nat.add (Bool.casesOn act0 Nat.zero (sqC l10 d0)) d1; let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1)) (snNatCeilDiv (Nat.mul r41 w4) w1)) (snNatCeilDiv (Nat.mul r51 w5) w1); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 (snSubPos (.pos (Nat.add md mo)) a11)) w1) w1))
                   let sh2 := Bool.casesOn act2 Nat.zero (let md := Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l20 d0)) (Bool.casesOn act1 Nat.zero (sqC l21 d1))) d2; let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2)) (snNatCeilDiv (Nat.mul r42 w4) w2)) (snNatCeilDiv (Nat.mul r52 w5) w2); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 (snSubPos (.pos (Nat.add md mo)) a22)) w2) w2))
                   let sh4 := Bool.casesOn act4 Nat.zero (let md := Nat.add (Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l40 d0)) (Bool.casesOn act1 Nat.zero (sqC l41 d1))) (Bool.casesOn act2 Nat.zero (sqC l42 d2))) d4; let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 w0) w4) (snNatCeilDiv (Nat.mul r41 w1) w4)) (snNatCeilDiv (Nat.mul r42 w2) w4)) (snNatCeilDiv (Nat.mul r54 w5) w4); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam4 (snSubPos (.pos (Nat.add md mo)) a44)) w4) w4))
                   let sh5 := Bool.casesOn act5 Nat.zero (let md := Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn act0 Nat.zero (sqC l50 d0)) (Bool.casesOn act1 Nat.zero (sqC l51 d1))) (Bool.casesOn act2 Nat.zero (sqC l52 d2))) (Bool.casesOn act4 Nat.zero (sqC l54 d4))) d5; let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 w0) w5) (snNatCeilDiv (Nat.mul r51 w1) w5)) (snNatCeilDiv (Nat.mul r52 w2) w5)) (snNatCeilDiv (Nat.mul r54 w4) w5); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam5 (snSubPos (.pos (Nat.add md mo)) a55)) w5) w5))
                   let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) sh2) (Nat.add sh4 sh5)
                   Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
                  false)
    (fun _ _ => false) (fun _ _ => false)

/-- Check the derivative sign in the proposed monotone coordinate. -/
def j5CheckMonoDir (box : SBox56) (root : J5) (dim : Fin 6) (toHi : Bool) : Bool :=
  let d := dim.val
  let act := Bool.casesOn (Nat.ble d 2)
    (Bool.casesOn (Nat.beq d 4) (Bool.casesOn (Nat.beq d 5) false box.a.a5) box.a.a4)
    (Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) box.a.a2 box.a.a1) box.a.a0)
  Bool.casesOn act false
    (let pb := j5PB box.w root
     let p := Bool.casesOn (Nat.ble d 2)
       (Bool.casesOn (Nat.beq d 4) pb.p5 pb.p4)
       (Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) pb.p2 pb.p1) pb.p0)
     Bool.casesOn toHi
       (SI.casesOn p true (fun _ _ => true) (fun a _ => Nat.beq a Nat.zero) (fun a _ => Nat.beq a Nat.zero))
       (SI.casesOn p true (fun _ b => Nat.beq b Nat.zero) (fun _ _ => true) (fun _ b => Nat.beq b Nat.zero)))

/-- Check the coordinate concavity condition used for a boundary reduction. -/
def j5CheckConcave (box : SBox56) (root : J5) (dim : Fin 6) : Bool :=
  let d := dim.val
  let act := Bool.casesOn (Nat.ble d 2)
    (Bool.casesOn (Nat.beq d 4) (Bool.casesOn (Nat.beq d 5) false box.a.a5) box.a.a4)
    (Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) box.a.a2 box.a.a1) box.a.a0)
  Bool.casesOn act false
    (let diag := Bool.casesOn (Nat.ble d 2)
       (Bool.casesOn (Nat.beq d 4) root.e55 root.e44)
       (Bool.casesOn (Nat.beq d 0) (Bool.casesOn (Nat.beq d 1) root.e22 root.e11) root.e00)
     siNonPosK diag)

/-- Check a terminal interval certificate on its assigned box. -/
noncomputable def checkPhLeaf5 (evs : List (SBox56 → Nat → List QR → Option J5))
    (cur : CBox6) (idx : Nat) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev => let box := mkSBox56 cur; match ev box tags sqrts with | some root => j5SlackOk box root | none => false
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev => let box := mkSBox56 cur; match ev box tags sqrts with | some root => j5CheckQuadCert box root | none => false
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev => let box := mkSBox56 cur; match ev box tags sqrts with | some root => j5CheckDualChol box root lam | none => false
         | none => false)
  | _ => false

/-- Check a reduction to one face using the derivative sign. -/
noncomputable def checkPhMonoStep5 (ev : SBox56 → Nat → List QR → Option J5)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j5CheckMonoDir box root dim toHi | none => false)

/-- Check a reduction to both faces using coordinate concavity. -/
noncomputable def checkPhConcaveStep5 (ev : SBox56 → Nat → List QR → Option J5)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j5CheckConcave box root dim | none => false)

/-- Recursively verify subdivisions and reductions in the proof tree. -/
noncomputable def checkPhTree5 (evs : List (SBox56 → Nat → List QR → Option J5))
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t t s => checkPhLeaf5 evs cur 0 (.k2t t s)
  | cur, .quad t s => checkPhLeaf5 evs cur 0 (.quad t s)
  | cur, .dualChol t s l => checkPhLeaf5 evs cur 0 (.dualChol t s l)
  | cur, .disj idx leaf => checkPhLeaf5 evs cur idx leaf
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkPhTree5 evs symPairs (boxSplitLeft cur dim cut) l &&
      checkPhTree5 evs symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match evs with
      | [ev] =>
          if checkPhMonoStep5 ev cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkPhTree5 [ev] nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match evs with
      | [ev] =>
          if checkPhConcaveStep5 ev cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkPhTree5 [ev] nspLo (boxPinFace cur dim false) loChild &&
            checkPhTree5 [ev] nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | _, _ => false

theorem checkPhTree5_bisect_eq
    {evs : List (SBox56 → Nat → List QR → Option J5)}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkPhTree5 evs symPairs bL l = true)
    (hr : checkPhTree5 evs symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree5 evs symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkPhTree5, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkPhTree5_monoPin_eq
    {ev : SBox56 → Nat → List QR → Option J5}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : checkPhMonoStep5 ev cur dim toHi tags sqrts = true)
    (hch : checkPhTree5 [ev]
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree5 [ev] symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkPhTree5; dsimp only
  simp only [hstep, ↓reduceIte]
  exact hch

theorem checkPhTree5_concaveSplit_eq
    {ev : SBox56 → Nat → List QR → Option J5}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : checkPhConcaveStep5 ev cur dim tags sqrts = true)
    (hlo : checkPhTree5 [ev] (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkPhTree5 [ev] (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTree5 [ev] symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkPhTree5; dsimp only
  simp only [hstep, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

/-! ## Pre-Packed Shards Aliases -/

/-- Evaluate the five-coordinate Euler midpoint jet at the ordinary score threshold. -/
noncomputable def evPh5At1AMid : SBox56 → Nat → List QR → Option J5 :=
  evPh5Euler c0EffPh1AMid .zero .zero .zero .zero .zero

/-- Evaluate the five-coordinate Euler midpoint jet at the diagonal score threshold. -/
noncomputable def evPh5At1AMidDiag : SBox56 → Nat → List QR → Option J5 :=
  evPh5Euler c0EffPh1AMidDiag .zero .zero .zero .zero .zero

/-- Evaluate the five-coordinate Euler midpoint jet at the pro threshold of the target family. -/
noncomputable def evPh5At1AMidPro : SBox56 → Nat → List QR → Option J5 :=
  evPh5Euler c0EffPh1AMidPro .zero .zero .zero .zero .zero

/-- Evaluate the five-coordinate Lagrange jet at the standard score threshold. -/
noncomputable def evPh5At1BQStd : SBox56 → Nat → List QR → Option J5 :=
  evPh5Lagrange cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd

/-- Evaluate the five-coordinate Lagrange jet at the cut score threshold. -/
noncomputable def evPh5At1BQCut : SBox56 → Nat → List QR → Option J5 :=
  evPh5Lagrange cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut

/-- Evaluate the five-coordinate Euler midpoint target with rational constant and linear
coefficients. -/
noncomputable def evPh5EulerMid5 (c0 cy0 cy1 cy2 cy4 cy5 : QR) :
    SBox56 → Nat → List QR → Option J5 :=
  evPh5Euler (siSubK (siPackQR56K c0) phSiSol0)
    (siPackQR56K cy0) (siPackQR56K cy1) (siPackQR56K cy2)
    (siPackQR56K cy4) (siPackQR56K cy5)

/-- Evaluate the affine five-coordinate target with rational coefficients. -/
noncomputable def evPh5LinearQR (c0 c1 c2 c3 c5 c6 : QR) :
    SBox56 → Nat → List QR → Option J5 :=
  evPh5Linear (siPackQR56K c0) (siPackQR56K c1) (siPackQR56K c2)
    (siPackQR56K c3) (siPackQR56K c5) (siPackQR56K c6)

end Kepler.Text.Local.PentHexDirect
