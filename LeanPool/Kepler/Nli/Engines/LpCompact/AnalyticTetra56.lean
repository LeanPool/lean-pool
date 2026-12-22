/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.AnalyticTetra56 — Zero-Mathlib Closed-Form Analytic `SJet56`
Tetrahedron Geometry Engine (`delta`, `2*eulerA`, `delta4_0..2`, `sol`, `dih0..2`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCoreV2` (pure `Init`).
Uses pure `si*K` / `s*Jet56K` kernel-specialized primitives with `Bool.casesOn` / `Option.casesOn`
(zero `match`, zero `ite`, zero `*.match_*` overhead).

Replaces ~180 `SJet56` Hessian multiplications across `delta`, `2*eulerA`, and `delta4_k`
with exact closed-form `SI` value/gradient/Hessian formulas sharing a single `TetraPre56`
precomputation (`c0..c5`, `cx0..cx5`, `by0..by5`, `bx0..bx5`, `a1..a3`, `dx3..dx5`).
Also skips `siInflateK` and `by_i^2` squaring on inactive (pinned) coordinates.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.Core

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI


/-- Exact `2^56`-scaled `SI` constant `2` (re-exported from `AnalyticBase56.Core`). -/
abbrev tetraSiTwo56 : SI := AnalyticBase56.siTwo

/-- Multiply an `SI` enclosure by `4` via two exact doublings (`siDblK`). -/
abbrev siQuadK := AnalyticBase56.siQuadK

/-- Precomputed exact center & box-inflated `SI` quantities for analytic tetrahedron jets. -/
structure TetraPre56 where
  /-- Interval jet of the tetrahedral Cayley–Menger polynomial. -/
  delta : SJet56
  /-- Midpoint enclosure of edge coordinate 0. -/
  c0 : SI
  /-- Midpoint enclosure of edge coordinate 1. -/
  c1 : SI
  /-- Midpoint enclosure of edge coordinate 2. -/
  c2 : SI
  /-- Midpoint enclosure of edge coordinate 3. -/
  c3 : SI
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
  /-- Enclosure of edge coordinate 3 across the box. -/
  by3 : SI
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
  /-- Enclosure of squared edge coordinate 3 across the box. -/
  bx3 : SI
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

/-- Pure closed-form `SJet56` for `deltaY(y0..y5)` plus shared `TetraPre56` cache.
Inactive coordinates skip both `siInflateK` and box-side squaring (`bx_i := cx_i`). -/
noncomputable def mkTetraPre56 (box : SBox56) : TetraPre56 :=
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
  let g : SVec6 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siMul56K c0 (siAddK (siMul56K cx3 (siSubK u0c cx0)) (siMul56K
        (siSubK cx1 cx2) (siSubK cx4 cx5))))),
     Bool.casesOn a.a1 .zero (siDblK (siMul56K c1 (siAddK (siMul56K cx4 (siSubK u1c cx1)) (siMul56K (siSubK cx2 cx0) (siSubK cx5 cx3))))),
     Bool.casesOn a.a2 .zero (siDblK (siMul56K c2 (siAddK (siMul56K cx5 (siSubK u2c cx2)) (siMul56K (siSubK cx0 cx1) (siSubK cx3 cx4))))),
     Bool.casesOn a.a3 .zero (siDblK (siMul56K c3 dx3c)),
     Bool.casesOn a.a4 .zero (siDblK (siMul56K c4 dx4c)),
     Bool.casesOn a.a5 .zero (siDblK (siMul56K c5 dx5c))⟩
  let by0 := Bool.casesOn a.a0 c0 (siInflateK c0 box.w.w0)
  let by1 := Bool.casesOn a.a1 c1 (siInflateK c1 box.w.w1)
  let by2 := Bool.casesOn a.a2 c2 (siInflateK c2 box.w.w2)
  let by3 := Bool.casesOn a.a3 c3 (siInflateK c3 box.w.w3)
  let by4 := Bool.casesOn a.a4 c4 (siInflateK c4 box.w.w4)
  let by5 := Bool.casesOn a.a5 c5 (siInflateK c5 box.w.w5)
  let bx0 := Bool.casesOn a.a0 cx0 (siMul56K by0 by0)
  let bx1 := Bool.casesOn a.a1 cx1 (siMul56K by1 by1)
  let bx2 := Bool.casesOn a.a2 cx2 (siMul56K by2 by2)
  let bx3 := Bool.casesOn a.a3 cx3 (siMul56K by3 by3)
  let bx4 := Bool.casesOn a.a4 cx4 (siMul56K by4 by4)
  let bx5 := Bool.casesOn a.a5 cx5 (siMul56K by5 by5)
  let u0b := siAddK (siSubK (siSubK (siAddK bx1 bx2) bx0) bx3) (siAddK bx4 bx5)
  let u1b := siAddK (siSubK (siSubK (siAddK bx0 bx2) bx1) bx4) (siAddK bx3 bx5)
  let u2b := siAddK (siSubK (siSubK (siAddK bx0 bx1) bx2) bx5) (siAddK bx3 bx4)
  let a1b := siSubK (siAddK bx1 bx2) bx3
  let a2b := siSubK (siAddK bx0 bx2) bx4
  let a3b := siSubK (siAddK bx0 bx1) bx5
  let diagE (act : Bool) (dxb xi xo : SI) : SI :=
    Bool.casesOn act .zero (siSubK (siDblK dxb) (siDblK (siQuadK (siMul56K xi xo))))
  let offE (act : Bool) (yi yj hxij : SI) : SI :=
    Bool.casesOn act .zero (siQuadK (siMul56K (siMul56K yi yj) hxij))
  let r012 : SRow012 :=
    ⟨Bool.casesOn a.a0 .zero (siSubK (siDblK (siAddK (siMul56K bx3 (siSubK u0b bx0)) (siMul56K
        (siSubK bx1 bx2) (siSubK bx4 bx5)))) (siDblK (siQuadK (siMul56K bx0 bx3)))),
     offE (a.a1 && a.a0) by1 by0 (siSubK (siAddK bx3 bx4) bx5),
     Bool.casesOn a.a1 .zero (siSubK (siDblK (siAddK (siMul56K bx4 (siSubK u1b bx1)) (siMul56K (siSubK bx2 bx0) (siSubK bx5 bx3)))) (siDblK (siQuadK (siMul56K bx1 bx4)))),
     offE (a.a2 && a.a0) by2 by0 (siAddK (siSubK bx3 bx4) bx5),
     offE (a.a2 && a.a1) by2 by1 (siAddK (siSubK bx4 bx3) bx5),
     Bool.casesOn a.a2 .zero (siSubK (siDblK (siAddK (siMul56K bx5 (siSubK u2b bx2)) (siMul56K (siSubK bx0 bx1) (siSubK bx3 bx4)))) (siDblK (siQuadK (siMul56K bx2 bx5))))⟩
  let r3 : Option SRow3 := Bool.casesOn a.a3 none (some (
    let bdx3 := siAddK (siMul56K bx0 (siSubK u0b bx3)) (siMul56K (siSubK bx1 bx5) (siSubK bx4 bx2))
    ⟨offE a.a0 by3 by0 (siSubK (siSubK u0b bx0) bx3),
     offE a.a1 by3 by1 (siAddK (siSubK bx0 bx2) bx4),
     offE a.a2 by3 by2 (siAddK (siSubK bx0 bx1) bx5),
     diagE true bdx3 bx3 bx0⟩))
  let r4 : Option SRow4 := Bool.casesOn a.a4 none (some (
    let bdx4 := siAddK (siMul56K bx1 (siSubK u1b bx4)) (siMul56K (siSubK bx2 bx3) (siSubK bx5 bx0))
    ⟨offE a.a0 by4 by0 (siAddK (siSubK bx1 bx2) bx3),
     offE a.a1 by4 by1 (siSubK (siSubK u1b bx1) bx4),
     offE a.a2 by4 by2 (siAddK (siSubK bx1 bx0) bx5),
     offE a.a3 by4 by3 a3b,
     diagE true bdx4 bx4 bx1⟩))
  let r5 : Option SRow5 := Bool.casesOn a.a5 none (some (
    let bdx5 := siAddK (siMul56K bx2 (siSubK u2b bx5)) (siMul56K (siSubK bx0 bx4) (siSubK bx3 bx1))
    ⟨offE a.a0 by5 by0 (siAddK (siSubK bx2 bx1) bx3),
     offE a.a1 by5 by1 (siAddK (siSubK bx2 bx0) bx4),
     offE a.a2 by5 by2 (siSubK (siSubK u2b bx2) bx5),
     offE a.a3 by5 by3 a2b,
     offE a.a4 by5 by4 a1b,
     diagE true bdx5 bx5 bx2⟩))
  ⟨.full dVal g ⟨r012, r3, r4, r5⟩,
   c0, c1, c2, c3, c4, c5, cx0, cx1, cx2, cx3, cx4, cx5,
   by0, by1, by2, by3, by4, by5, bx0, bx1, bx2, bx3, bx4, bx5,
   a1c, a2c, a3c, dx3c, dx4c, dx5c, u0b, u1b, u2b, a1b, a2b, a3b⟩

/-- Pure closed-form `SJet56` for `twoEulerAY(y0..y5)`. -/
noncomputable def mkEulerA2Jet56 (a : SBoxA) (p : TetraPre56) : SJet56 :=
  let v := siAddK (siDblK (siMul56K (siMul56K p.c0 p.c1) p.c2))
             (siAddK (siAddK (siMul56K p.c0 p.a1c) (siMul56K p.c1 p.a2c)) (siMul56K p.c2 p.a3c))
  let g : SVec6 :=
    ⟨Bool.casesOn a.a0 .zero (siAddK (siAddK (siDblK (siMul56K p.c1 p.c2)) p.a1c) (siDblK (siMul56K
        p.c0 (siAddK p.c1 p.c2)))),
     Bool.casesOn a.a1 .zero (siAddK (siAddK (siDblK (siMul56K p.c0 p.c2)) p.a2c) (siDblK (siMul56K p.c1 (siAddK p.c0 p.c2)))),
     Bool.casesOn a.a2 .zero (siAddK (siAddK (siDblK (siMul56K p.c0 p.c1)) p.a3c) (siDblK (siMul56K p.c2 (siAddK p.c0 p.c1)))),
     Bool.casesOn a.a3 .zero (siNegK (siDblK (siMul56K p.c0 p.c3))),
     Bool.casesOn a.a4 .zero (siNegK (siDblK (siMul56K p.c1 p.c4))),
     Bool.casesOn a.a5 .zero (siNegK (siDblK (siMul56K p.c2 p.c5)))⟩
  let s012 := siDblK (siAddK (siAddK p.by0 p.by1) p.by2)
  let r012 : SRow012 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siAddK p.by1 p.by2)),
     Bool.casesOn (a.a1 && a.a0) .zero s012,
     Bool.casesOn a.a1 .zero (siDblK (siAddK p.by0 p.by2)),
     Bool.casesOn (a.a2 && a.a0) .zero s012,
     Bool.casesOn (a.a2 && a.a1) .zero s012,
     Bool.casesOn a.a2 .zero (siDblK (siAddK p.by0 p.by1))⟩
  let r3 : Option SRow3 := Bool.casesOn a.a3 none (some
    ⟨Bool.casesOn a.a0 .zero (siNegK (siDblK p.by3)), .zero, .zero, siNegK (siDblK p.by0)⟩)
  let r4 : Option SRow4 := Bool.casesOn a.a4 none (some
    ⟨.zero, Bool.casesOn a.a1 .zero (siNegK (siDblK p.by4)), .zero, .zero, siNegK (siDblK p.by1)⟩)
  let r5 : Option SRow5 := Bool.casesOn a.a5 none (some
    ⟨.zero, .zero, Bool.casesOn a.a2 .zero (siNegK (siDblK p.by5)), .zero, .zero, siNegK (siDblK p.by2)⟩)
  .full v g ⟨r012, r3, r4, r5⟩

/-- Pure closed-form `SJet56` for `deltaX4(x0, x1, x2, x3, x4, x5)` (`= dx3`). -/
noncomputable def mkD4Jet0 (a : SBoxA) (p : TetraPre56) : SJet56 :=
  let g : SVec6 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siMul56K p.c0 (siSubK (siSubK (siAddK (siAddK p.cx1 p.cx2)
        (siAddK p.cx4 p.cx5)) (siDblK p.cx0)) (siDblK p.cx3)))),
     Bool.casesOn a.a1 .zero (siDblK (siMul56K p.c1 (siAddK (siSubK p.cx0 p.cx2) p.cx4))),
     Bool.casesOn a.a2 .zero (siDblK (siMul56K p.c2 (siAddK (siSubK p.cx0 p.cx1) p.cx5))),
     Bool.casesOn a.a3 .zero (siNegK (siQuadK (siMul56K p.c3 p.cx0))),
     Bool.casesOn a.a4 .zero (siDblK (siMul56K p.c4 p.a3c)),
     Bool.casesOn a.a5 .zero (siDblK (siMul56K p.c5 p.a2c))⟩
  let q4 (act : Bool) (yi yj : SI) : SI := Bool.casesOn act .zero (siQuadK (siMul56K yi yj))
  let r012 : SRow012 :=
    ⟨Bool.casesOn a.a0 .zero (siSubK (siDblK (siSubK (siSubK p.u0b p.bx0) p.bx3)) (siQuadK (siDblK
        p.bx0))),
     q4 (a.a1 && a.a0) p.by1 p.by0,
     Bool.casesOn a.a1 .zero (siDblK (siAddK (siSubK p.bx0 p.bx2) p.bx4)),
     q4 (a.a2 && a.a0) p.by2 p.by0,
     Bool.casesOn (a.a2 && a.a1) .zero (siNegK (siQuadK (siMul56K p.by2 p.by1))),
     Bool.casesOn a.a2 .zero (siDblK (siAddK (siSubK p.bx0 p.bx1) p.bx5))⟩
  let r3 : Option SRow3 := Bool.casesOn a.a3 none (some
    ⟨Bool.casesOn a.a0 .zero (siNegK (siDblK (siQuadK (siMul56K p.by3 p.by0)))),
     .zero, .zero, siNegK (siQuadK p.bx0)⟩)
  let r4 : Option SRow4 := Bool.casesOn a.a4 none (some
    ⟨q4 a.a0 p.by4 p.by0, q4 a.a1 p.by4 p.by1, .zero, .zero, siDblK p.a3b⟩)
  let r5 : Option SRow5 := Bool.casesOn a.a5 none (some
    ⟨q4 a.a0 p.by5 p.by0, .zero, q4 a.a2 p.by5 p.by2, .zero,
     Bool.casesOn a.a4 .zero (siNegK (siQuadK (siMul56K p.by5 p.by4))), siDblK p.a2b⟩)
  .full p.dx3c g ⟨r012, r3, r4, r5⟩

/-- Pure closed-form `SJet56` for `deltaX4(x1, x2, x0, x4, x5, x3)` (`= dx4`). -/
noncomputable def mkD4Jet1 (a : SBoxA) (p : TetraPre56) : SJet56 :=
  let g : SVec6 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siMul56K p.c0 (siAddK (siSubK p.cx1 p.cx2) p.cx3))),
     Bool.casesOn a.a1 .zero (siDblK (siMul56K p.c1 (siSubK (siSubK (siAddK (siAddK p.cx0 p.cx2) (siAddK p.cx3 p.cx5)) (siDblK p.cx1)) (siDblK p.cx4)))),
     Bool.casesOn a.a2 .zero (siDblK (siMul56K p.c2 (siAddK (siSubK p.cx1 p.cx0) p.cx5))),
     Bool.casesOn a.a3 .zero (siDblK (siMul56K p.c3 p.a3c)),
     Bool.casesOn a.a4 .zero (siNegK (siQuadK (siMul56K p.c4 p.cx1))),
     Bool.casesOn a.a5 .zero (siDblK (siMul56K p.c5 p.a1c))⟩
  let q4 (act : Bool) (yi yj : SI) : SI := Bool.casesOn act .zero (siQuadK (siMul56K yi yj))
  let r012 : SRow012 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siAddK (siSubK p.bx1 p.bx2) p.bx3)),
     q4 (a.a1 && a.a0) p.by1 p.by0,
     Bool.casesOn a.a1 .zero (siSubK (siDblK (siSubK (siSubK p.u1b p.bx1) p.bx4)) (siQuadK (siDblK p.bx1))),
     Bool.casesOn (a.a2 && a.a0) .zero (siNegK (siQuadK (siMul56K p.by2 p.by0))),
     q4 (a.a2 && a.a1) p.by2 p.by1,
     Bool.casesOn a.a2 .zero (siDblK (siAddK (siSubK p.bx1 p.bx0) p.bx5))⟩
  let r3 : Option SRow3 := Bool.casesOn a.a3 none (some
    ⟨q4 a.a0 p.by3 p.by0, q4 a.a1 p.by3 p.by1, .zero, siDblK p.a3b⟩)
  let r4 : Option SRow4 := Bool.casesOn a.a4 none (some
    ⟨.zero, Bool.casesOn a.a1 .zero (siNegK (siDblK (siQuadK (siMul56K p.by4 p.by1)))),
     .zero, .zero, siNegK (siQuadK p.bx1)⟩)
  let r5 : Option SRow5 := Bool.casesOn a.a5 none (some
    ⟨.zero, q4 a.a1 p.by5 p.by1, q4 a.a2 p.by5 p.by2,
     Bool.casesOn a.a3 .zero (siNegK (siQuadK (siMul56K p.by5 p.by3))), .zero, siDblK p.a1b⟩)
  .full p.dx4c g ⟨r012, r3, r4, r5⟩

/-- Pure closed-form `SJet56` for `deltaX4(x2, x0, x1, x5, x3, x4)` (`= dx5`). -/
noncomputable def mkD4Jet2 (a : SBoxA) (p : TetraPre56) : SJet56 :=
  let g : SVec6 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siMul56K p.c0 (siAddK (siSubK p.cx2 p.cx1) p.cx3))),
     Bool.casesOn a.a1 .zero (siDblK (siMul56K p.c1 (siAddK (siSubK p.cx2 p.cx0) p.cx4))),
     Bool.casesOn a.a2 .zero (siDblK (siMul56K p.c2 (siSubK (siSubK (siAddK (siAddK p.cx0 p.cx1) (siAddK p.cx3 p.cx4)) (siDblK p.cx2)) (siDblK p.cx5)))),
     Bool.casesOn a.a3 .zero (siDblK (siMul56K p.c3 p.a2c)),
     Bool.casesOn a.a4 .zero (siDblK (siMul56K p.c4 p.a1c)),
     Bool.casesOn a.a5 .zero (siNegK (siQuadK (siMul56K p.c5 p.cx2)))⟩
  let q4 (act : Bool) (yi yj : SI) : SI := Bool.casesOn act .zero (siQuadK (siMul56K yi yj))
  let r012 : SRow012 :=
    ⟨Bool.casesOn a.a0 .zero (siDblK (siAddK (siSubK p.bx2 p.bx1) p.bx3)),
     Bool.casesOn (a.a1 && a.a0) .zero (siNegK (siQuadK (siMul56K p.by1 p.by0))),
     Bool.casesOn a.a1 .zero (siDblK (siAddK (siSubK p.bx2 p.bx0) p.bx4)),
     q4 (a.a2 && a.a0) p.by2 p.by0,
     q4 (a.a2 && a.a1) p.by2 p.by1,
     Bool.casesOn a.a2 .zero (siSubK (siDblK (siSubK (siSubK p.u2b p.bx2) p.bx5)) (siQuadK (siDblK p.bx2)))⟩
  let r3 : Option SRow3 := Bool.casesOn a.a3 none (some
    ⟨q4 a.a0 p.by3 p.by0, .zero, q4 a.a2 p.by3 p.by2, siDblK p.a2b⟩)
  let r4 : Option SRow4 := Bool.casesOn a.a4 none (some
    ⟨.zero, q4 a.a1 p.by4 p.by1, q4 a.a2 p.by4 p.by2,
     Bool.casesOn a.a3 .zero (siNegK (siQuadK (siMul56K p.by4 p.by3))), siDblK p.a1b⟩)
  let r5 : Option SRow5 := Bool.casesOn a.a5 none (some
    ⟨.zero, .zero, Bool.casesOn a.a2 .zero (siNegK (siDblK (siQuadK (siMul56K p.by5 p.by2)))),
     .zero, .zero, siNegK (siQuadK p.bx2)⟩)
  .full p.dx5c g ⟨r012, r3, r4, r5⟩

/-- Kernel-specialized dihedral angle evaluator taking precomputed `d4` and `y_k * 2 * sqrtD`. -/
noncomputable def evalDihAnalytic56 (box : SBox56) (pi2 pi4 threePi4 : SI)
    (tag : Nat) (d4 yTwoSqrtD : SJet56) : Option SJet56 :=
  Option.casesOn (sInvJet56K true box yTwoSqrtD) none (fun invDen =>
    let t := sMulJetS56K box (sSubJet56K (.const .zero) d4) invDen
    Bool.casesOn (Nat.beq tag 0)
      (Bool.casesOn (Nat.beq tag 1)
        (Option.casesOn (sInvJet56K true box (sAddJet56K t (.const siOne56))) none (fun invtp1 =>
          Option.casesOn (sAtanJet56K box (sMulJetS56K box (sSubJet56K t (.const siOne56)) invtp1)) none (fun atT =>
            some (sAddJet56K (.const threePi4) atT))))
        (Option.casesOn (sInvJet56K true box (sSubJet56K (.const siOne56) t)) none (fun inv1mt =>
          Option.casesOn (sAtanJet56K box (sMulJetS56K box (sAddJet56K t (.const siOne56)) inv1mt)) none (fun atT =>
            some (sAddJet56K (.const pi4) atT)))))
      (Option.casesOn (sAtanJet56K box t) none (fun atT =>
        some (sAddJet56K (.const pi2) atT))))

/-- Kernel-specialized fast multiplication of 1-variable affine jet `av + s * (y_0 - c_0)` by `B`. -/
noncomputable def tetraMulAff0K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w0 s))
  SJet56.casesOn B
    (fun bv => SI.casesOn bv (.const .zero)
      (fun a b => .lin (siMul56K av (.pos a b)) ⟨siMul56K s (.pos a b), .zero, .zero, .zero, .zero, .zero⟩)
      (fun a b => .lin (siMul56K av (.neg a b)) ⟨siMul56K s (.neg a b), .zero, .zero, .zero, .zero, .zero⟩)
      (fun a b => .lin (siMul56K av (.mix a b)) ⟨siMul56K s (.mix a b), .zero, .zero, .zero, .zero, .zero⟩))
    (fun bv bg =>
      let sg0 := siMul56K s bg.p0
      .full (siMul56K av bv)
        ⟨siAddK (siMul56K bg.p0 av) (siMul56K s bv), siMul56K bg.p1 av, siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siAddK sg0 sg0, siMul56K s bg.p1, .zero, siMul56K s bg.p2, .zero, .zero⟩,
         Bool.casesOn box.a.a3 none (some ⟨siMul56K s bg.p3, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨siMul56K s bg.p4, .zero, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨siMul56K s bg.p5, .zero, .zero, .zero, .zero, .zero⟩)⟩)
    (fun bv bg be =>
      let PB := sPB56K box (.full bv bg be); let b0 := be.r012; let sp0 := siMul56K s PB.p0
      .full (siMul56K av bv)
        ⟨siAddK (siMul56K bg.p0 av) (siMul56K s bv), siMul56K bg.p1 av, siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siAddK (siAddK (siMul56K b0.e00 VA) sp0) sp0,
          siAddK (siMul56K b0.e10 VA) (siMul56K s PB.p1), siMul56K b0.e11 VA,
          siAddK (siMul56K b0.e20 VA) (siMul56K s PB.p2), siMul56K b0.e21 VA, siMul56K b0.e22 VA⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero id
            some ⟨siAddK (siMul56K rb.e30 VA) (siMul56K s PB.p3), siMul56K rb.e31 VA, siMul56K rb.e32 VA, siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero id
            some ⟨siAddK (siMul56K rb.e40 VA) (siMul56K s PB.p4), siMul56K rb.e41 VA, siMul56K rb.e42 VA, siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero id
            some ⟨siAddK (siMul56K rb.e50 VA) (siMul56K s PB.p5), siMul56K rb.e51 VA, siMul56K rb.e52 VA, siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩)

/-- Kernel-specialized fast multiplication of 1-variable affine jet `av + s * (y_1 - c_1)` by `B`. -/
noncomputable def tetraMulAff1K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w1 s))
  SJet56.casesOn B
    (fun bv => SI.casesOn bv (.const .zero)
      (fun a b => .lin (siMul56K av (.pos a b)) ⟨.zero, siMul56K s (.pos a b), .zero, .zero, .zero, .zero⟩)
      (fun a b => .lin (siMul56K av (.neg a b)) ⟨.zero, siMul56K s (.neg a b), .zero, .zero, .zero, .zero⟩)
      (fun a b => .lin (siMul56K av (.mix a b)) ⟨.zero, siMul56K s (.mix a b), .zero, .zero, .zero, .zero⟩))
    (fun bv bg =>
      let sg1 := siMul56K s bg.p1
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siAddK (siMul56K bg.p1 av) (siMul56K s bv), siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨.zero, siMul56K s bg.p0, siAddK sg1 sg1, .zero, siMul56K s bg.p2, .zero⟩,
         Bool.casesOn box.a.a3 none (some ⟨.zero, siMul56K s bg.p3, .zero, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨.zero, siMul56K s bg.p4, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨.zero, siMul56K s bg.p5, .zero, .zero, .zero, .zero⟩)⟩)
    (fun bv bg be =>
      let PB := sPB56K box (.full bv bg be); let b0 := be.r012; let sp1 := siMul56K s PB.p1
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siAddK (siMul56K bg.p1 av) (siMul56K s bv), siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siMul56K b0.e00 VA,
          siAddK (siMul56K b0.e10 VA) (siMul56K s PB.p0),
          siAddK (siAddK (siMul56K b0.e11 VA) sp1) sp1,
          siMul56K b0.e20 VA,
          siAddK (siMul56K b0.e21 VA) (siMul56K s PB.p2),
          siMul56K b0.e22 VA⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero id
            some ⟨siMul56K rb.e30 VA, siAddK (siMul56K rb.e31 VA) (siMul56K s PB.p3), siMul56K rb.e32 VA, siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero id
            some ⟨siMul56K rb.e40 VA, siAddK (siMul56K rb.e41 VA) (siMul56K s PB.p4), siMul56K rb.e42 VA, siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero id
            some ⟨siMul56K rb.e50 VA, siAddK (siMul56K rb.e51 VA) (siMul56K s PB.p5), siMul56K rb.e52 VA, siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩)

/-- Kernel-specialized fast multiplication of 1-variable affine jet `av + s * (y_2 - c_2)` by `B`. -/
noncomputable def tetraMulAff2K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w2 s))
  SJet56.casesOn B
    (fun bv => SI.casesOn bv (.const .zero)
      (fun a b => .lin (siMul56K av (.pos a b)) ⟨.zero, .zero, siMul56K s (.pos a b), .zero, .zero, .zero⟩)
      (fun a b => .lin (siMul56K av (.neg a b)) ⟨.zero, .zero, siMul56K s (.neg a b), .zero, .zero, .zero⟩)
      (fun a b => .lin (siMul56K av (.mix a b)) ⟨.zero, .zero, siMul56K s (.mix a b), .zero, .zero, .zero⟩))
    (fun bv bg =>
      let sg2 := siMul56K s bg.p2
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siMul56K bg.p1 av, siAddK (siMul56K bg.p2 av) (siMul56K s bv),
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨.zero, .zero, .zero, siMul56K s bg.p0, siMul56K s bg.p1, siAddK sg2 sg2⟩,
         Bool.casesOn box.a.a3 none (some ⟨.zero, .zero, siMul56K s bg.p3, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨.zero, .zero, siMul56K s bg.p4, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨.zero, .zero, siMul56K s bg.p5, .zero, .zero, .zero⟩)⟩)
    (fun bv bg be =>
      let PB := sPB56K box (.full bv bg be); let b0 := be.r012; let sp2 := siMul56K s PB.p2
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siMul56K bg.p1 av, siAddK (siMul56K bg.p2 av) (siMul56K s bv),
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siMul56K b0.e00 VA, siMul56K b0.e10 VA, siMul56K b0.e11 VA,
          siAddK (siMul56K b0.e20 VA) (siMul56K s PB.p0),
          siAddK (siMul56K b0.e21 VA) (siMul56K s PB.p1),
          siAddK (siAddK (siMul56K b0.e22 VA) sp2) sp2⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero id
            some ⟨siMul56K rb.e30 VA, siMul56K rb.e31 VA, siAddK (siMul56K rb.e32 VA) (siMul56K s PB.p3), siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero id
            some ⟨siMul56K rb.e40 VA, siMul56K rb.e41 VA, siAddK (siMul56K rb.e42 VA) (siMul56K s PB.p4), siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero id
            some ⟨siMul56K rb.e50 VA, siMul56K rb.e51 VA, siAddK (siMul56K rb.e52 VA) (siMul56K s PB.p5), siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩)

/-- Shared closed-form analytic tetrahedron geometry `(sol, dih0, dih1, dih2)`. -/
noncomputable def evalTetraGeomAnalytic56K (box : SBox56) (pi2 pi4 threePi4 : SI)
    (tags : Nat) (s0 s1 s2 s3 : QR) : Option (SJet56 × SJet56 × SJet56 × SJet56) :=
  let t0 := tags % 4; let t1 := (tags / 4) % 4; let t2 := (tags / 16) % 4
  let pre := mkTetraPre56 box
  Option.casesOn (sSqrtJet56K box s0 s1 s2 s3 pre.delta) none (fun sqrtD =>
    let twoSqrtD := sMulJetK56K sqrtD tetraSiTwo56
    let eA2 := mkEulerA2Jet56 box.a pre
    Option.casesOn (sInvJet56K true box eA2) none (fun invEA2 =>
      Option.casesOn (sAtanJet56K box (sMulJetS56K box sqrtD invEA2)) none (fun atSol =>
        let sol := sMulJetK56K atSol tetraSiTwo56
        Option.casesOn (evalDihAnalytic56 box pi2 pi4 threePi4 t0 (mkD4Jet0 box.a pre)
            (tetraMulAff0K box box.c.c0 (Bool.casesOn box.a.a0 .zero siOne56) twoSqrtD)) none (fun dih0 =>
          Option.casesOn (evalDihAnalytic56 box pi2 pi4 threePi4 t1 (mkD4Jet1 box.a pre)
              (tetraMulAff1K box box.c.c1 (Bool.casesOn box.a.a1 .zero siOne56) twoSqrtD)) none (fun dih1 =>
            Option.casesOn (evalDihAnalytic56 box pi2 pi4 threePi4 t2 (mkD4Jet2 box.a pre)
                (tetraMulAff2K box box.c.c2 (Bool.casesOn box.a.a2 .zero siOne56) twoSqrtD)) none (fun dih2 =>
              some (sol, dih0, dih1, dih2)))))))

end Kepler.Nli.Engines.LpCompact
