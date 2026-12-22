/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.RestCompact.Gamma3fCore — Zero-Mathlib 3-Var `2^-96` DAG Builder
for `gamma3f` and `g3Fun`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus`
(pure `Init`, zero Mathlib, zero SphereKit).

Reuses `OxCompact.Core.oxLit7P` (ZERO new tag-7 constants!) to build the bit-exact
3-variable `gamma3f(y0, y1, y5, sqrt 2, lmfun) - cSubDih * dihY(y0, y1, sqrt 2, sqrt 2, sqrt 2, y5) + cC`
DAG on 6-variable boxes (variables `y0 = y1`, `y1 = y2`, `y5 = y6`):
- `cSubDih = 0`, `cC = -9/1000`: `SH_GAMMA3F_0090` (W0: `FHBVYXZb` & `QITNPEA5400790175b`)
- `cSubDih = 8/1000`, `cC = -thr`: `SH_GAMMA23_KIT` & `PEMKWU` (W2: all 4 `Rest-gamma23`)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)


/-- Six standard dihedral permutations `(i1, i2, i3, i4, i5, i6)` for a 6-edge tetrahedron. -/
def restDihPerm (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 2, 0, 4, 5, 3)
  | 2 => (2, 0, 1, 5, 3, 4)
  | 3 => (3, 2, 4, 0, 5, 1)
  | 4 => (4, 0, 5, 1, 3, 2)
  | _ => (5, 0, 4, 2, 3, 1)

/-- 9-node `deltaX4` block given node indices `xs : Fin 6 → Nat`, `sIdx`, `c2Idx`, `c3Idx`.
Result sits at `base + 8`. -/
def restDx4Block (x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx base : Nat) : List (NNode 6) := [
  mk2 3 x5 x3,               -- base+0: x5 - x3
  mk2 3 x2 x6,               -- base+1: x2 - x6
  mk2 4 base (base+1),       -- base+2: (x5 - x3)*(x2 - x6)
  mk2 4 x1 c2Idx,            -- base+3: 2*x1
  mk2 3 sIdx (base+3),       -- base+4: S - 2*x1
  mk2 4 x4 c3Idx,            -- base+5: 3*x4
  mk2 3 (base+4) (base+5),   -- base+6: S - 2*x1 - 3*x4
  mk2 4 x1 (base+6),         -- base+7: x1*(S - 2*x1 - 3*x4)
  mk2 2 (base+2) (base+7)    -- base+8: deltaX4
]

/-- 3-state Möbius dihedral block from `(yEdge, dx4Idx, twoSqrtD, c0, c1, pPi2, pPi4)`:
- `sm = 0`: `pi/2 + atan(t)` (6 nodes, result at `base + 5`)
- `sm = 1`: `pi/4 + atan((t + 1) / (1 - t))` (10 nodes, result at `base + 9`)
- `sm = 2`: `(pi/2 + pi/4) + atan((t - 1) / (t + 1))` (11 nodes, result at `base + 10`). -/
def restDihFromDx4Block (yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm base : Nat) : List (NNode 6) :=
  let core : List (NNode 6) := [
    mk2 3 c0 dx4Idx,           -- base+0: -dx4
    mk2 4 yEdge twoSD,         -- base+1: yEdge * twoSD
    mk2 5 (base+1) 0,          -- base+2: inv(yEdge * twoSD)
    mk2 4 base (base+2)        -- base+3: t = -dx4 / (yEdge * twoSD)
  ]
  if sm == 0 then
    core ++ [
      mk2 11 (base+3) 0,       -- base+4: atan(t)
      mk2 2 pPi2 (base+4)      -- base+5: pi/2 + atan(t)
    ]
  else if sm == 1 then
    core ++ [
      mk2 2 (base+3) c1,       -- base+4: t + 1
      mk2 3 c1 (base+3),       -- base+5: 1 - t
      mk2 5 (base+5) 0,        -- base+6: inv(1 - t)
      mk2 4 (base+4) (base+6), -- base+7: u = (t+1)/(1-t)
      mk2 11 (base+7) 0,       -- base+8: atan(u)
      mk2 2 pPi4 (base+8)      -- base+9: pi/4 + atan(u)
    ]
  else
    core ++ [
      mk2 3 (base+3) c1,       -- base+4: t - 1
      mk2 2 (base+3) c1,       -- base+5: t + 1
      mk2 5 (base+5) 0,        -- base+6: inv(t + 1)
      mk2 4 (base+4) (base+6), -- base+7: u = (t-1)/(t+1)
      mk2 11 (base+7) 0,       -- base+8: atan(u)
      mk2 2 pPi2 pPi4,         -- base+9: pi/2 + pi/4
      mk2 2 (base+9) (base+8)  -- base+10: 3*pi/4 + atan(u)
    ]

/-- Exact tight constant rational brackets for `sqrt 2` (`10^-12` width). -/
def sqrt2LoQR : QR := ⟨1414213562373, 999999999999⟩
/-- Exact rational parameter for certificate replay for upstream entry `sqrt2HiQR`. -/
def sqrt2HiQR : QR := ⟨1414213562374, 999999999999⟩

/-- Helper to unpack `[s0, s1, s2, s3]` from a `List QR`. -/
def unpackSqrt4 : List QR → QR × QR × QR × QR
  | [s0, s1, s2, s3] => (s0, s1, s2, s3)
  | _ => (dZero, dZero, dZero, dZero)

/-- 3-variable `gamma3f` / `g3Fun` DAG builder on `(y0, y1, y5)` reusing `oxLit7P`!
Matches `rest_l2plus_engine.py:build_gamma3f_on_vars` algebraically:
- `0..2`: `y0, y1, y5`
- `3..7`: `0, 1, 2, 3, 4`
- `8..13`: tag-7 `pPi2, pPi4, p8Mm1, p4Mm1Pi, pGchi0, pGchi1`
- `14..16`: `xa = y0^2, xb = y1^2, xc = y5^2`
- `17`: `yr = sqrt(2)`
- `18..43`: `S3` (`22`), `Delta3` (`41`), `sqrt(Delta3)` (`42`), `two_sD3` (`43`)
- Followed by 6 dihedrals of `(sqrt 2, sqrt 2, sqrt 2, y0, y1, y5)` with 2-bit shifts `sig3`,
  then exact linear combination `vol3r - vol3f - cSubDih * dih_a + cC`. -/
def mkGamma3fNodes (lmY1 : Bool) (cSubDih cC : QR) (sig3 : Nat) (sqrts : List QR) : List (NNode 6) :=
  let (s0, s1, s2, s3) := unpackSqrt4 sqrts
  -- Prelude 0..43 (44 nodes):
  let pre : List (NNode 6) := [
    mk2 1 0 0, mk2 1 1 0, mk2 1 5 0,                 -- 0: y0, 1: y1, 2: y5
    mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩, -- 3..7: 0,1,2,3,4
    mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,        -- 8..13: pi/2, pi/4, 8mm1, 4mm1/pi, gchi0, gchi1
    mk2 4 0 0, mk2 4 1 1, mk2 4 2 2,                 -- 14: xa, 15: xb, 16: xc
    mks 5 sqrt2LoQR sqrt2HiQR sqrt2LoQR sqrt2HiQR,   -- 17: yr = sqrt(2)
    -- S3 = (2+2+2) + (xa+xb+xc):
    mk2 2 5 5,           -- 18: 2+2
    mk2 2 18 5,          -- 19: 2+2+2
    mk2 2 14 15,         -- 20: xa+xb
    mk2 2 20 16,         -- 21: xa+xb+xc
    mk2 2 19 21,         -- 22: S3
    -- Delta3 on x3 = [2, 2, 2, xa, xb, xc] (nodes 5, 5, 5, 14, 15, 16):
    mk2 3 18 14,         -- 23: a1 = (2+2) - xa
    mk2 3 18 15,         -- 24: a2 = (2+2) - xb
    mk2 3 18 16,         -- 25: a3 = (2+2) - xc
    mk2 4 5 7,           -- 26: 2*4
    mk2 4 5 5,           -- 27: 2*2
    mk2 4 26 27,         -- 28: 4*2*2*2
    mk2 4 23 23,         -- 29: a1^2
    mk2 4 5 29,          -- 30: 2*a1^2
    mk2 3 28 30,         -- 31
    mk2 4 24 24,         -- 32: a2^2
    mk2 4 5 32,          -- 33: 2*a2^2
    mk2 3 31 33,         -- 34
    mk2 4 25 25,         -- 35: a3^2
    mk2 4 5 35,          -- 36: 2*a3^2
    mk2 3 34 36,         -- 37
    mk2 4 23 24,         -- 38: a1*a2
    mk2 4 38 25,         -- 39: a1*a2*a3
    mk2 2 37 39,         -- 40: Delta3
    mks 40 s0 s1 s2 s3,  -- 41: sD3 = sqrt(Delta3)
    mk2 4 41 5           -- 42: two_sD3 = 2*sD3
  ]
  -- x3 idx map: 0->5, 1->5, 2->5, 3->14, 4->15, 5->16
  -- y3 idx map: 0->17, 1->17, 2->17, 3->0, 4->1, 5->2
  let x3i (i : Nat) : Nat := match i with | 3 => 14 | 4 => 15 | 5 => 16 | _ => 5
  let y3i (i : Nat) : Nat := match i with | 3 => 0  | 4 => 1  | 5 => 2  | _ => 17
  let mkOneDih (k base : Nat) : List (NNode 6) × Nat :=
    let (i1, i2, i3, i4, i5, i6) := restDihPerm k
    let dxB := restDx4Block (x3i i1) (x3i i2) (x3i i3) (x3i i4) (x3i i5) (x3i i6) 22 5 6 base
    let dxIdx := base + 8
    let sm := (sig3 / (Nat.pow 4 k)) % 4
    let dB := restDihFromDx4Block (y3i i1) dxIdx 42 3 4 8 9 sm (base + 9)
    (dxB ++ dB, base + 9 + dB.length - 1)
  let b0 := 43
  let (bd0, d0) := mkOneDih 0 b0; let b1 := b0 + bd0.length
  let (bd1, d1) := mkOneDih 1 b1; let b2 := b1 + bd1.length
  let (bd2, d2) := mkOneDih 2 b2; let b3 := b2 + bd2.length
  let (bd3, d3) := mkOneDih 3 b3; let b4 := b3 + bd3.length
  let (bd4, d4) := mkOneDih 4 b4; let b5 := b4 + bd4.length
  let (bd5, d5) := mkOneDih 5 b5; let t := b5 + bd5.length
  -- Combine vol3r - vol3f:
  -- acc = sD3*(1/12) + p8Mm1*(3/4) + (d0+d1+d2)*(p4Mm1Pi*(-1/2)) + d3*w3 + d4*w4 + d5*w5 [+ cC]
  let head : List (NNode 6) := [
    mkc ⟨1, 11⟩,              -- t+0: 1/12
    mk2 4 41 t,               -- t+1: sD3*(1/12)
    mkc ⟨3, 3⟩,               -- t+2: 3/4
    mk2 4 10 (t+2),           -- t+3: p8Mm1*(3/4)
    mk2 2 (t+1) (t+3),        -- t+4: acc0
    mk2 2 d0 d1,              -- t+5: d0+d1
    mk2 2 (t+5) d2,           -- t+6: sum_r = d0+d1+d2
    mkc ⟨-1, 1⟩,              -- t+7: -1/2
    mk2 4 11 (t+7),           -- t+8: p4Mm1Pi*(-1/2)
    mk2 4 (t+6) (t+8),        -- t+9: sum_r * p4Mm1Pi*(-1/2)
    mk2 2 (t+4) (t+9),        -- t+10: acc1
    mkc ⟨-1, 0⟩               -- t+11: -1
  ]
  let idxAcc1 := t + 10
  let idxNeg1 := t + 11
  let bW3 := t + 12
  let w3Base : List (NNode 6) :=
    if !lmY1 then [mk2 4 11 idxNeg1]
    else [mk2 4 0 13, mk2 2 12 bW3, mk2 4 (bW3 + 1) idxNeg1]
  let idxW3Base := bW3 + w3Base.length - 1
  let bW3Sub := bW3 + w3Base.length
  let w3Sub : List (NNode 6) :=
    if cSubDih.n == 0 then []
    else [mkc (QR.neg cSubDih), mk2 2 idxW3Base bW3Sub]
  let idxW3 := if cSubDih.n == 0 then idxW3Base else bW3Sub + 1
  let u := bW3Sub + w3Sub.length
  let tailRest : List (NNode 6) := [
    mk2 4 d3 idxW3,            -- u+0: d3*w3
    mk2 2 idxAcc1 u,           -- u+1: acc2
    mk2 4 1 13,                -- u+2: y1*gchi1
    mk2 2 12 (u+2),            -- u+3: gchi0 + y1*gchi1
    mk2 4 (u+3) idxNeg1,       -- u+4: w4
    mk2 4 d4 (u+4),            -- u+5: d4*w4
    mk2 2 (u+1) (u+5),         -- u+6: acc3
    mk2 4 2 13,                -- u+7: y5*gchi1
    mk2 2 12 (u+7),            -- u+8: gchi0 + y5*gchi1
    mk2 4 (u+8) idxNeg1,       -- u+9: w5
    mk2 4 d5 (u+9),            -- u+10: d5*w5
    mk2 2 (u+6) (u+10)         -- u+11: acc4
  ]
  let idxAcc4 := u + 11
  let bC := u + 12
  let cTail : List (NNode 6) :=
    if cC.n == 0 then []
    else [mkc cC, mk2 2 idxAcc4 bC]
  pre ++ bd0 ++ bd1 ++ bd2 ++ bd3 ++ bd4 ++ bd5 ++ head ++ w3Base ++ w3Sub ++ tailRest ++ cTail

end Kepler.Nli.Engines.RestCompact
