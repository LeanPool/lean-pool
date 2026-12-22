/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Tier1Diet.W64b5b.LpExtCore — Zero-Mathlib L2+ Extension for Waves W4b & W5b.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus`.
Provides:
1. `SimTreeL2Plus` cover tree extending `LpTreeL2Plus` with `simMonoPin` (simultaneous
   disjunctive coordinate monotonicity pinning).
2. Parametric zero-Mathlib DAG builders for ALL 5 Wave W4b Box B `mud`/`flatTerm2` whales
   (`mkW4b2320Nodes`, `mkW4b7903Nodes`, `mkW4b7997Nodes`, `mkW4b2565Nodes`, `mkW4b1008Nodes`,
   `mkDeltaGtNodes`).
3. Parametric zero-Mathlib DAG builders for Wave W5b (`mkX4StarGtNodes`, `mkScoutTaumNodes`,
   `mkD234LtNodes`), reusing `LpCompact.CoreL2Plus` adapters for `CleanDeriv`/`DirtyDeriv`/`EulerTaum`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact (LpGuard LpTreeL2Plus
  lpPreludeNodes lpDeltaBlock lpDihBlock upsBlock rhoBlock deltaFromABlock)


/-! ## 1. `SimTreeL2Plus` (Extends `LpTreeL2Plus` with `simMonoPin`) -/

/-- Subdivision and reduction tree for a simultaneous family of interval inequalities. -/
inductive SimTreeL2Plus where
  | k2t (tags : Nat) (sqrts : List QR) : SimTreeL2Plus
  | quad (tags : Nat) (sqrts : List QR) : SimTreeL2Plus
  | dualChol (tags : Nat) (sqrts : List QR) (lam : Fin 6 → Nat) : SimTreeL2Plus
  | disj (dagIdx : Nat) (leaf : LpTreeL2Plus) : SimTreeL2Plus
  | bisect (dim : Fin 6) (cut : QR) (l r : SimTreeL2Plus) : SimTreeL2Plus
  | monoPin (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) (child : SimTreeL2Plus) : SimTreeL2Plus
  | simMonoPin (dim : Fin 6) (toHi : Bool) (tags : List Nat) (sqrts : List (List QR)) (child : SimTreeL2Plus) : SimTreeL2Plus
  | concaveSplit (dim : Fin 6) (tags : Nat) (sqrts : List QR) (loChild hiChild : SimTreeL2Plus) : SimTreeL2Plus
  | symPrune (a b : Fin 6) : SimTreeL2Plus
  | guardPrune : SimTreeL2Plus

/-! ## 2. Shared Building Blocks for Wave W4b (`eulerTaum`, `mud222`, `flatTerm2`, `deltaGt`) -/

/-- Exact `taum(y1..y6)` block appended after `lpPreludeNodes` (`base = 24`).
Returns `(nodes, rootIdx)` matching `_append_euler_taum` in `solve_w4b_all5.py`. -/
def eulerTaumPureBlock (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) × Nat :=
  let t0 := sig % 4; let t1 := (sig / 4) % 4; let t2 := (sig / 16) % 4
  let p0 := lpPreludeNodes                    -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24       -- 24..50 (a1=25, a2=29, a3=33, sqrtD=45)
  let bSol : List (NNode 6) := [
    mk2 4 1 2, mk2 4 0 51, mk2 4 52 14,       -- 51..53: 2*y0*y1*y2
    mk2 4 0 25, mk2 4 1 29, mk2 2 54 55,      -- 54..56: y0*a1 + y1*a2
    mk2 4 2 33, mk2 2 56 57, mk2 2 53 58,     -- 57..59: 2*eulerA
    mk2 5 59 0, mk2 4 45 60, mk2 11 61 0,     -- 60..62: atan(sqrtD/(2*eulerA))
    mk2 4 62 14                               -- 63: sol = 2*atan(...)
  ]
  let b0 := 64
  let d0 := lpDihBlock 0 t0 b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lpDihBlock 1 t1 b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lpDihBlock 2 t2 b2; let idx2 := b2 + d2.length - 1
  let b := b2 + d2.length
  let bTail : List (NNode 6) := [
    mk2 3 0 14, mk2 4 b 22,                   -- b+0..b+1: w1 = (y0-2)*rhoSlope
    mk2 3 1 14, mk2 4 (b+2) 22,               -- b+2..b+3: w2 = (y1-2)*rhoSlope
    mk2 3 2 14, mk2 4 (b+4) 22,               -- b+4..b+5: w3 = (y2-2)*rhoSlope
    mk2 4 idx0 (b+1), mk2 4 idx1 (b+3),       -- b+6..b+7
    mk2 2 (b+6) (b+7), mk2 4 idx2 (b+5),      -- b+8..b+9
    mk2 2 (b+8) (b+9),                        -- b+10: wsum
    mk2 2 63 (b+10),                          -- b+11: sol + wsum
    mk2 3 (b+11) 20                           -- b+12: taum
  ]
  (p0 ++ bd ++ bSol ++ d0 ++ d1 ++ d2 ++ bTail, b + 12)

/-- Exact `mud_{ia,ib,ic}(2,2,2)` block at `base` (24 nodes, result at `base + 23`):
`(247/2500 - (1/100)*(y_ia + y_ib)) * sqrt(deltaX(4, xa, xb, xc, 4, 4))`. -/
def mud222Block (ia ib ic : Nat) (m0 m1 m2 m3 : QR) (base : Nat) : List (NNode 6) :=
  let xa := 6 + ia; let xb := 6 + ib; let xc := 6 + ic
  let bA1 : List (NNode 6) := [
    mk2 2 xa xb,                  -- base+0: xa+xb
    mk2 3 base xc                 -- base+1: a1 = xa+xb-xc
  ]
  let bDx := deltaFromABlock 16 xa xb (base + 1) xb xa (base + 2) -- base+2..base+16 (dx = base+16)
  let bTail : List (NNode 6) := [
    mkc ⟨247, 2499⟩,              -- base+17: 247/2500
    mkc ⟨1, 99⟩,                  -- base+18: 1/100
    mk2 2 ia ib,                  -- base+19: y_ia + y_ib
    mk2 4 (base+18) (base+19),    -- base+20: (1/100)*(y_ia+y_ib)
    mk2 3 (base+17) (base+20),    -- base+21: mu
    mks (base+16) m0 m1 m2 m3,    -- base+22: sqrt(dx)
    mk2 4 (base+21) (base+22)     -- base+23: mu * sqrt(dx)
  ]
  bA1 ++ bDx ++ bTail

/-- Closed-form `flatTerm2_{ia,ib,ic}(dVal, 4, 4)` block at `base` (31 nodes, result at `base + 30`):
`sol0 * (25/13) * (sqrt(((xa+xb-xc+8)/2) + sqrt((16-xc)*ups(xa,xb,xc) - 4*dVal)/(2*y_ic)) - 63/25)`. -/
def flatTerm2Block (dVal : QR) (ia ib ic : Nat)
    (f0 f1 f2 f3 e0 e1 e2 e3 : QR) (base : Nat) : List (NNode 6) :=
  let xa := 6 + ia; let xb := 6 + ib; let xc := 6 + ic
  let bUps := upsBlock xa xb xc base -- base+0..base+5 (ups = base+5)
  let bRest : List (NNode 6) := [
    mkc ⟨16, 0⟩,                  -- base+6: 16
    mk2 3 (base+6) xc,            -- base+7: 16 - xc
    mk2 4 (base+7) (base+5),      -- base+8: (16 - xc)*ups
    mkc (dVal.mul ⟨4, 0⟩),        -- base+9: 4*dVal
    mk2 3 (base+8) (base+9),      -- base+10: disc
    mk2 2 xa xb,                  -- base+11: xa+xb
    mk2 3 (base+11) xc,           -- base+12: xa+xb-xc
    mkc ⟨8, 0⟩,                   -- base+13: 8
    mk2 2 (base+12) (base+13),    -- base+14: xa+xb-xc+8
    mkc ⟨1, 1⟩,                   -- base+15: 1/2
    mk2 4 (base+14) (base+15),    -- base+16: t1
    mks (base+10) f0 f1 f2 f3,    -- base+17: sqrt(disc)
    mk2 4 14 ic,                  -- base+18: 2*y_ic
    mk2 5 (base+18) 0,            -- base+19: inv(2*y_ic)
    mk2 4 (base+17) (base+19),    -- base+20: t2
    mk2 2 (base+16) (base+20),    -- base+21: e2
    mkc ⟨25, 12⟩,                 -- base+22: 25/13
    mk2 4 20 (base+22),           -- base+23: sol0 * (25/13)
    mks (base+21) e0 e1 e2 e3,    -- base+24: sqrt(e2)
    mkc ⟨63, 24⟩,                 -- base+25: 63/25
    mk2 3 (base+24) (base+25),    -- base+26: sqrt(e2) - 63/25
    mk2 4 (base+23) (base+26)     -- base+27: flatTerm2!
  ]
  bUps ++ bRest

/-- 0-`atan` polynomial DAG: `deltaX(sVal, xa, xb, xc, 4, 4) - thresh > 0`. -/
def mkDeltaGtNodes (sVal thresh : QR) (ia ib ic : Nat) (_tags : Nat) (_sqrts : List QR) : List (NNode 6) :=
  let xa := 6 + ia; let xb := 6 + ib; let xc := 6 + ic
  let p0 := lpPreludeNodes        -- 0..23
  let bHead : List (NNode 6) := [
    mkc sVal,                     -- 24: sVal
    mk2 2 xa xb,                  -- 25: xa+xb
    mk2 3 25 xc,                  -- 26: a1 = xa+xb-xc
    mk2 2 24 xb,                  -- 27: sVal+xb
    mk2 3 27 16,                  -- 28: a2 = sVal+xb-4
    mk2 2 24 xa,                  -- 29: sVal+xa
    mk2 3 29 16                   -- 30: a3 = sVal+xa-4
  ]
  let bDx := deltaFromABlock 24 xa xb 26 28 30 31 -- 31..45 (dx = 45)
  let bTail : List (NNode 6) := [
    mkc thresh,                   -- 46: thresh
    mk2 3 45 46                   -- 47: dx - thresh
  ]
  p0 ++ bHead ++ bDx ++ bTail

/-- W4b 1/5 (`2320951108`): `taum + mud135(2,2,2) - sol0 + c0` (`c0 = -563/1000`). -/
def mkW4b2320Nodes (c0 : QR := ⟨-563, 999⟩) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3, m0, m1, m2, m3] =>
      let (bt, tmIdx) := eulerTaumPureBlock sig s0 s1 s2 s3
      let b1 := tmIdx + 1
      let bm := mud222Block 0 2 4 m0 m1 m2 m3 b1
      let mIdx := b1 + 23
      let b2 := b1 + 24
      bt ++ bm ++ [
        mk2 2 tmIdx mIdx,         -- b2+0: tm + m135
        mk2 3 b2 20,              -- b2+1: tm + m135 - sol0
        mkc c0,                   -- b2+2: c0
        mk2 2 (b2+1) (b2+2)       -- b2+3: root
      ]
  | _ => []

/-- W4b 2/5 (`7903347843`): `taum + mud126(2,2,2) - sol0 + c0` (`c0 = -496/1000`). -/
def mkW4b7903Nodes (c0 : QR := ⟨-496, 999⟩) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3, m0, m1, m2, m3] =>
      let (bt, tmIdx) := eulerTaumPureBlock sig s0 s1 s2 s3
      let b1 := tmIdx + 1
      let bm := mud222Block 0 1 5 m0 m1 m2 m3 b1
      let mIdx := b1 + 23
      let b2 := b1 + 24
      bt ++ bm ++ [
        mk2 2 tmIdx mIdx,
        mk2 3 b2 20,
        mkc c0,
        mk2 2 (b2+1) (b2+2)
      ]
  | _ => []

/-- W4b 3/5 (`7997589055`): `taum + mud126(2,2,2) + mud135(2,2,2) - 2*sol0 + c0` (`c0 = -616/1000`). -/
def mkW4b7997Nodes (c0 : QR := ⟨-616, 999⟩) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3, a0, a1, a2, a3, b0, b1, b2, b3] =>
      let (bt, tmIdx) := eulerTaumPureBlock sig s0 s1 s2 s3
      let p1 := tmIdx + 1
      let bm1 := mud222Block 0 1 5 a0 a1 a2 a3 p1; let m1Idx := p1 + 23
      let p2 := p1 + 24
      let bm2 := mud222Block 0 2 4 b0 b1 b2 b3 p2; let m2Idx := p2 + 23
      let p3 := p2 + 24
      bt ++ bm1 ++ bm2 ++ [
        mk2 4 14 20,              -- p3+0: 2*sol0
        mk2 2 m1Idx m2Idx,        -- p3+1: m126 + m135
        mk2 2 tmIdx (p3+1),       -- p3+2: tm + m126 + m135
        mk2 3 (p3+2) p3,          -- p3+3: ... - 2*sol0
        mkc c0,                   -- p3+4: c0
        mk2 2 (p3+3) (p3+4)       -- p3+5: root
      ]
  | _ => []

/-- W4b 4/5 (`2565248885`): `taum + flatTerm2_126(0,4,4) + mud135(2,2,2) - sol0 + c0` (`c0 = -616/1000`). -/
def mkW4b2565Nodes (c0 : QR := ⟨-616, 999⟩) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3, f0, f1, f2, f3, e0, e1, e2, e3, m0, m1, m2, m3] =>
      let (bt, tmIdx) := eulerTaumPureBlock sig s0 s1 s2 s3
      let p1 := tmIdx + 1
      let bf := flatTerm2Block ⟨0, 0⟩ 0 1 5 f0 f1 f2 f3 e0 e1 e2 e3 p1; let fIdx := p1 + 27
      let p2 := p1 + 28
      let bm := mud222Block 0 2 4 m0 m1 m2 m3 p2; let mIdx := p2 + 23
      let p3 := p2 + 24
      bt ++ bf ++ bm ++ [
        mk2 2 fIdx mIdx,          -- p3+0: ft126 + m135
        mk2 2 tmIdx p3,           -- p3+1: tm + ft126 + m135
        mk2 3 (p3+1) 20,          -- p3+2: ... - sol0
        mkc c0,                   -- p3+3: c0
        mk2 2 (p3+2) (p3+3)       -- p3+4: root
      ]
  | _ => []

/-- W4b 5/5 (`1008824382`):
`taum + 0.705*flatTerm2_135(20,4,4) + flatTerm2_126(0,4,4) + cLin - (447/10000)*(y1+y3)`. -/
def mkW4b1008Nodes (cLin : QR := ⟨-21067, 62499⟩) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3, f0, f1, f2, f3, e0, e1, e2, e3, g0, g1, g2, g3, h0, h1, h2, h3] =>
      let (bt, tmIdx) := eulerTaumPureBlock sig s0 s1 s2 s3
      let p1 := tmIdx + 1
      let bf1 := flatTerm2Block ⟨20, 0⟩ 0 2 4 f0 f1 f2 f3 e0 e1 e2 e3 p1; let f1Idx := p1 + 27
      let p2 := p1 + 28
      let bSc : List (NNode 6) := [
        mkc ⟨705, 999⟩,           -- p2+0: 0.705
        mk2 4 p2 f1Idx            -- p2+1: 0.705 * ft135
      ]
      let p3 := p2 + 2
      let bf2 := flatTerm2Block ⟨0, 0⟩ 0 1 5 g0 g1 g2 g3 h0 h1 h2 h3 p3; let f2Idx := p3 + 27
      let p4 := p3 + 28
      bt ++ bf1 ++ bSc ++ bf2 ++ [
        mkc cLin,                 -- p4+0: cLin
        mkc ⟨447, 9999⟩,          -- p4+1: 447/10000
        mk2 2 0 2,                -- p4+2: y1 + y3
        mk2 4 (p4+1) (p4+2),      -- p4+3: (447/10000)*(y1+y3)
        mk2 3 p4 (p4+3),          -- p4+4: lin
        mk2 2 (p2+1) f2Idx,       -- p4+5: 0.705*ft135 + ft126
        mk2 2 tmIdx (p4+5),       -- p4+6: tm + ...
        mk2 2 (p4+6) (p4+4)       -- p4+7: root
      ]
  | _ => []

/-! ## 3. Wave W5b DAG Builders (`LP829Family` `scout_id2` 5D collapse & `Taum350B` `d234 < 98`) -/

/-- `x4* > lbSq` 0-`atan` DAG (3 sqrts = 12 QRs):
`2*x1*(x2+x3-lbSq) - p126*p135 - sqrt(u126)*sqrt(u135)*sqrt(inv1pCtan) > 0`. -/
def mkX4StarGtNodes (inv1pCtan lbSq : QR) (_tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [u0, u1, u2, u3, v0, v1, v2, v3, c0, c1, c2, c3] =>
      lpPreludeNodes ++ [
        mk2 2 6 8, mk2 3 24 10,             -- 24..25: p135 = x1+x3-x5
        mk2 2 6 7, mk2 3 26 11,             -- 26..27: p126 = x1+x2-x6
        mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3 29 30, -- 28..31: u126
        mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34, -- 32..35: u135
        mks 31 u0 u1 u2 u3,                 -- 36: s126
        mks 35 v0 v1 v2 v3,                 -- 37: s135
        mk2 4 36 37,                        -- 38: s126*s135
        mkc inv1pCtan,                      -- 39: 1/(1+c_tan)
        mks 39 c0 c1 c2 c3,                 -- 40: sqrt(1/(1+c_tan))
        mk2 4 38 40,                        -- 41: d4s
        mk2 4 14 6,                         -- 42: 2*x1
        mk2 2 7 8, mkc lbSq, mk2 3 43 44,   -- 43..45: x2+x3-lbSq
        mk2 4 42 45,                        -- 46: 2*x1*(x2+x3-lbSq)
        mk2 4 27 25,                        -- 47: p126*p135
        mk2 3 46 47,                        -- 48: rhs_lin
        mk2 3 48 41                         -- 49: rhs_lin - d4s
      ]
  | _ => []

/-- `x4* < ubSq` 0-`atan` DAG (negation of `mkX4StarGtNodes`, 51 nodes). -/
def mkX4StarLtNodes (inv1pCtan ubSq : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match mkX4StarGtNodes inv1pCtan ubSq tags sqrts with
  | [] => []
  | xs => xs ++ [mk2 3 12 49]

/-- Shifted `pi/2 - atan(num / den)` block at `base` matching `_mk_atan_shifted`. -/
def atanShiftedBlock (num den tag base : Nat) : List (NNode 6) :=
  match tag with
  | 0 => [
      mk2 5 den 0, mk2 4 num base, mk2 11 (base+1) 0, mk2 3 17 (base+2)
    ]
  | 1 => [
      mk2 3 num den, mk2 2 num den, mk2 5 (base+1) 0,
      mk2 4 base (base+2), mk2 11 (base+3) 0, mk2 3 18 (base+4)
    ]
  | 2 => [
      mk2 2 17 18,                          -- base+0: 3*pi/4
      mk2 2 num den, mk2 3 den num, mk2 5 (base+2) 0,
      mk2 4 (base+1) (base+3), mk2 11 (base+4) 0, mk2 3 base (base+5)
    ]
  | _ => [
      mk2 5 num 0, mk2 4 den base, mk2 11 (base+1) 0
    ]

/-- Exact zero-wrapping `scout_id2` 5D `taum(x4*) - cTau` DAG (ONLY 2 non-constant atans, 4 sqrts = 16 QRs!).
`dih1Mode`: `0 => atan(sc)`, `1 => pi/4 + atan((sc-1)/(sc+1))`, `2 => pi/2 - atan(1/sc)`. -/
def mkScoutTaumNodes (cTan cTau : QR) (dih1Mode : Nat) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3] =>
      let t2 := sig % 4; let t3 := (sig / 4) % 4
      let cTanP1 : QR := cTan.add ⟨1, 0⟩
      let head : List (NNode 6) := lpPreludeNodes ++ [
        mk2 2 6 8, mk2 3 24 10,             -- 24..25: p135
        mk2 2 6 7, mk2 3 26 11,             -- 26..27: p126
        mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3 29 30, -- 28..31: u126
        mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34, -- 32..35: u135
        mks 31 u0 u1 u2 u3,                 -- 36: s126
        mks 35 v0 v1 v2 v3,                 -- 37: s135
        mkc cTanP1, mks 38 p0 p1 p2 p3,     -- 38..39: scp1 = sqrt(1+c_tan)
        mkc cTan,   mks 40 q0 q1 q2 q3,     -- 40..41: sc = sqrt(c_tan)
        mk2 4 14 41,                        -- 42: two_sc = 2*sc
        mk2 4 25 36, mk2 4 39 43,           -- 43..44: q2 = scp1*(p135*s126)
        mk2 4 27 37, mk2 4 39 45,           -- 45..46: q3 = scp1*(p126*s135)
        mk2 3 44 45,                        -- 47: num2 = q2 - p126*s135
        mk2 4 0 1, mk2 4 42 48, mk2 4 49 37,-- 48..50: den2 = two_sc*y1*y2*s135
        mk2 3 46 43,                        -- 51: num3 = q3 - p135*s126
        mk2 4 0 2, mk2 4 42 52, mk2 4 53 36 -- 52..54: den3 = two_sc*y1*y3*s126
      ]
      let b1 := 55
      let d1 : List (NNode 6) :=
        match dih1Mode with
        | 0 => [mk2 11 41 0]
        | 1 => [mk2 3 41 13, mk2 2 41 13, mk2 5 (b1+1) 0, mk2 4 b1 (b1+2), mk2 11 (b1+3) 0, mk2 2 18 (b1+4)]
        | _ => [mk2 5 41 0, mk2 11 b1 0, mk2 3 17 (b1+1)]
      let idx1 := b1 + d1.length - 1
      let b2 := b1 + d1.length
      let d2 := atanShiftedBlock 47 50 t2 b2
      let idx2 := b2 + d2.length - 1
      let b3 := b2 + d2.length
      let d3 := atanShiftedBlock 51 54 t3 b3
      let idx3 := b3 + d3.length - 1
      let br := b3 + d3.length
      let r1 := rhoBlock 0 br;       let r1Idx := br + 2
      let r2 := rhoBlock 1 (br + 3); let r2Idx := br + 5
      let r3 := rhoBlock 2 (br + 6); let r3Idx := br + 8
      let bt := br + 9
      let tail : List (NNode 6) := [
        mk2 4 r1Idx idx1, mk2 4 r2Idx idx2, mk2 2 bt (bt+1),
        mk2 4 r3Idx idx3, mk2 2 (bt+2) (bt+3),
        mk2 2 19 20,                        -- bt+5: pi + sol0
        mk2 3 (bt+4) (bt+5),                -- bt+6: tm
        mkc cTau,                           -- bt+7: cTau
        mk2 3 (bt+6) (bt+7)                 -- bt+8: tm - cTau
      ]
      head ++ d1 ++ d2 ++ d3 ++ r1 ++ r2 ++ r3 ++ tail
  | _ => []

/-- `thresh - deltaX(2.52^2, x2, x3, x4, 4, 4) > 0` (0-`atan`, 0-`sqrt` DAG for `Taum350B` `d234 < 98`). -/
def mkD234LtNodes (thresh : QR := ⟨98, 0⟩) (_tags : Nat) (_sqrts : List QR) : List (NNode 6) :=
  lpPreludeNodes ++ [
    mkc ⟨3969, 624⟩,          -- 24: 2.52^2 = 3969/625
    mk2 2 7 8, mk2 3 25 9,    -- 25..26: a1 = x2+x3-x4
    mk2 2 24 8, mk2 3 27 16,  -- 27..28: a2 = 2.52^2 + x3 - 4
    mk2 2 24 7, mk2 3 29 16   -- 29..30: a3 = 2.52^2 + x2 - 4
  ] ++ deltaFromABlock 24 7 8 26 28 30 31 ++ [ -- 31..45: dx = 45
    mkc thresh,               -- 46: thresh
    mk2 3 46 45               -- 47: thresh - dx
  ]

end Kepler.Nli.Tier1Diet.W64b5b
