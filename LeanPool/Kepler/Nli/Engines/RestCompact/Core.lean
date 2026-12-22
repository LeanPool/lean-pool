/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.RestCompact.Core — Zero-Mathlib Shared `RestCompact` DAG & Tree Core.

STRICT ZERO-MATHLIB MODULE: imports ONLY `CornerGuardCore` and `Gamma3fCore`
(which import ONLY `LpCompact.CoreL2Plus`, pure `Init`, zero Mathlib).

Contents:
1. Rational helpers (`qrEqB`, `qrMidRed`) and `RestFormulaCfg`.
2. Three parametric 0-Mathlib DAG builders (ZERO new tag-7 constants!):
   - `mkRestGamma4Nodes`: general `gamma4/w + cB*dihY + cC [+ bump]` (3-state Möbius shifts)
   - `mkRestDerivNodes`: cancellation-free Schläfli `sqrt(Delta)*∂F/∂y_axis` for ALL 6 axes
   - `mkCosDihCmpNodes`: 0-`atan` `cos(c)*sqrt(u1*u2) - dx4` / `dx4 - cos(c)*sqrt(u1*u2)`
3. `SymGroupKind`, `Z2SplitMode`, box splitters, and `RestTree` (`k2t`, `quad`, `dualChol`,
   `disj`, `corner`, `ord`, `bisect`, `v4Split`, `z2Split`, `monoPin`, `concaveSplit`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.CornerGuardCore
public import LeanPool.Kepler.Nli.Engines.RestCompact.Gamma3fCore

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 mk2 mkc mks mk7 cOxIdx1 cOxIdx2 cOxIdx3)


/-! ## 1. Rational Helpers (`qrEqB`, `qrMidRed`) -/

/-- Exact `QR` equality test (`a ≤ b ∧ b ≤ a`, handles unreduced denominators). -/
def qrEqB (a b : QR) : Bool :=
  a.le b && b.le a

/-- Exact GCD-reduced midpoint `(a + b) / 2` matching Python `fractions.Fraction` bit-for-bit
so materialized `CBox6` boxes match `boxSplitV4` / `boxSplitPair` by `rfl`. -/
def qrMidRed (a b : QR) : QR :=
  let num : Int := a.n * ((b.d + 1 : Nat) : Int) + b.n * ((a.d + 1 : Nat) : Int)
  let den : Nat := 2 * (a.d + 1) * (b.d + 1)
  let q := QNorm.mkRed num den
  ⟨q.n, q.d⟩

/-! ## 2. Shared 6-Var Prelude & Parametric DAG Builders -/

/-- Parameter tuple for ANY `Rest + Tsk` `gamma4` formula (`w = 1, 2, 3`, `lmMask`, `cB`, `cC`, `hasBump`). -/
structure RestFormulaCfg where
  /-- Reciprocal of the weight divisor used on the gamma-four score. -/
  gQ : QR                -- `1 / w` (`1`, `1/2`, or `1/3`)
  /-- For each edge, select the affine cutoff branch when true, and the zero branch otherwise. -/
  lmMask : Fin 6 → Bool  -- `true` => linear `lmfun`, `false` => zero branch (`y_i ≥ 2.52`)
  /-- Coefficient of the extra dihedral term. -/
  cB : QR                -- coefficient on `dihY`
  /-- Constant term added to the target. -/
  cC : QR                -- constant term
  /-- Include the difference of the two opposite-edge bump terms. -/
  hasBump : Bool         -- `true` => `+ (bump(y0/2) - bump(y3/2))`

/-- 50-node 6-variable prelude (`0..49`):
- `0..5`: `y0..y5`
- `6..11`: `x0..x5 = y_i^2`
- `12..16`: `0, 1, 2, 3, 4`
- `17..22`: tag-7 `pPi2, pPi4, p8Mm1, p4Mm1Pi, pGchi0, pGchi1`
- `23..27`: `S = x0+x1+x2+x3+x4+x5` (at `27`)
- `28..47`: Euler `Delta` (at `47`)
- `48`: `sqrt(Delta)` if `needSqrt`, else `0`
- `49`: `2*sqrt(Delta)` (at `49`). -/
def restPreludeNodes (needSqrt : Bool) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let headPart : List (NNode 6) := [
    -- 0..5: y0..y5
    mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
    -- 6..11: x0..x5
    mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
    -- 12..16: 0, 1, 2, 3, 4
    mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
    -- 17..22: tag-7 oxLit7P constants
    mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,
    -- 23..27: S = (x0+x1+x2) + (x3+x4+x5)
    mk2 2 6 7,       -- 23: x0+x1
    mk2 2 23 8,      -- 24: x0+x1+x2
    mk2 2 9 10,      -- 25: x3+x4
    mk2 2 25 11,     -- 26: x3+x4+x5
    mk2 2 24 26      -- 27: S
  ]
  -- 28..47: Euler Delta (skipped when `!needSqrt` to save 20 6D-jet ops on 0-atan `deriv0`!)
  let deltaPart : List (NNode 6) :=
    if !needSqrt then List.replicate 20 (mkc ⟨0, 0⟩)
    else [
      mk2 2 7 8,       -- 28: x1+x2
      mk2 3 28 9,      -- 29: a1 = x1+x2-x3
      mk2 2 6 8,       -- 30: x0+x2
      mk2 3 30 10,     -- 31: a2 = x0+x2-x4
      mk2 3 23 11,     -- 32: a3 = x0+x1-x5
      mk2 4 6 16,      -- 33: 4*x0
      mk2 4 7 8,       -- 34: x1*x2
      mk2 4 33 34,     -- 35: 4*x0*x1*x2
      mk2 4 29 29,     -- 36: a1^2
      mk2 4 6 36,      -- 37: x0*a1^2
      mk2 3 35 37,     -- 38
      mk2 4 31 31,     -- 39: a2^2
      mk2 4 7 39,      -- 40: x1*a2^2
      mk2 3 38 40,     -- 41
      mk2 4 32 32,     -- 42: a3^2
      mk2 4 8 42,      -- 43: x2*a3^2
      mk2 3 41 43,     -- 44
      mk2 4 29 31,     -- 45: a1*a2
      mk2 4 45 32,     -- 46: a1*a2*a3
      mk2 2 44 46      -- 47: Delta
    ]
  -- 48..49: sqrt(Delta) and 2*sqrt(Delta)
  let tailPart : List (NNode 6) := [
    if needSqrt then mks 47 s0 s1 s2 s3 else mkc ⟨0, 0⟩,
    mk2 4 48 14
  ]
  headPart ++ deltaPart ++ tailPart

/-- 6-node `upsX(xa, xb, xc) = 4*xa*xb - (xa + xb - xc)^2` block, result at `base + 5`. -/
def restUpsBlock (xa xb xc c4 base : Nat) : List (NNode 6) := [
  mk2 2 xa xb,               -- base+0: xa + xb
  mk2 3 base xc,             -- base+1: amb = xa + xb - xc
  mk2 4 xa xb,               -- base+2: xa * xb
  mk2 4 (base+2) c4,         -- base+3: 4 * xa * xb
  mk2 4 (base+1) (base+1),   -- base+4: amb^2
  mk2 3 (base+3) (base+4)    -- base+5: upsX
]

/-- Parametric 6D `gamma4` DAG builder matching `rest_l2plus_engine.py:build_gamma4_dag`
(supports arbitrary `gQ = 1/w`, 3-state Möbius shifts `sig`, `lmMask`, `cB`, `cC`, `hasBump`). -/
def mkRestGamma4Nodes (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List QR) : List (NNode 6) :=
  let (s0, s1, s2, s3) := unpackSqrt4 sqrts
  let pre := restPreludeNodes true s0 s1 s2 s3  -- 0..49
  let mkOneDih (k base : Nat) : List (NNode 6) × Nat :=
    let (i1, i2, i3, i4, i5, i6) := restDihPerm k
    let dxB := restDx4Block (6 + i1) (6 + i2) (6 + i3) (6 + i4) (6 + i5) (6 + i6) 27 14 15 base
    let dxIdx := base + 8
    let sm := (sig / (Nat.pow 4 k)) % 4
    let dB := restDihFromDx4Block i1 dxIdx 49 12 13 17 18 sm (base + 9)
    (dxB ++ dB, base + 9 + dB.length - 1)
  let b0 := 50
  let (bd0, d0) := mkOneDih 0 b0; let b1 := b0 + bd0.length
  let (bd1, d1) := mkOneDih 1 b1; let b2 := b1 + bd1.length
  let (bd2, d2) := mkOneDih 2 b2; let b3 := b2 + bd2.length
  let (bd3, d3) := mkOneDih 3 b3; let b4 := b3 + bd3.length
  let (bd4, d4) := mkOneDih 4 b4; let b5 := b4 + bd4.length
  let (bd5, d5) := mkOneDih 5 b5; let t := b5 + bd5.length
  let g12 : QR := cfg.gQ.mul ⟨1, 11⟩
  let negG : QR := QR.neg cfg.gQ
  let head : List (NNode 6) := [
    mkc g12,            -- t+0: gQ / 12
    mk2 4 48 t,         -- t+1: sD * (gQ / 12)
    mkc cfg.gQ,         -- t+2: gQ
    mk2 4 19 (t+2),     -- t+3: p8Mm1 * gQ
    mk2 2 (t+1) (t+3),  -- t+4: acc0
    mkc negG            -- t+5: -gQ
  ]
  let idxAcc0 := t + 4
  let idxNegG := t + 5
  let addDihTerm (k : Fin 6) (dIdx accIdx base : Nat) : List (NNode 6) × Nat :=
    let wBlk : List (NNode 6) :=
      if !cfg.lmMask k then
        [mk2 4 20 idxNegG]
      else
        [mk2 4 k.val 22, mk2 2 21 base, mk2 4 (base + 1) idxNegG]
    let wIdx0 := base + wBlk.length - 1
    let bB := base + wBlk.length
    let (bBlk, wIdx) : List (NNode 6) × Nat :=
      if k.val == 0 && cfg.cB.n != 0 then
        ([mkc cfg.cB, mk2 2 wIdx0 bB], bB + 1)
      else
        ([], wIdx0)
    let bM := bB + bBlk.length
    let mBlk : List (NNode 6) := [mk2 4 dIdx wIdx, mk2 2 accIdx bM]
    (wBlk ++ bBlk ++ mBlk, bM + 1)
  let c0 := t + 6
  let (t0, a0) := addDihTerm 0 d0 idxAcc0 c0; let c1 := c0 + t0.length
  let (t1, a1) := addDihTerm 1 d1 a0 c1;      let c2 := c1 + t1.length
  let (t2, a2) := addDihTerm 2 d2 a1 c2;      let c3 := c2 + t2.length
  let (t3, a3) := addDihTerm 3 d3 a2 c3;      let c4 := c3 + t3.length
  let (t4, a4) := addDihTerm 4 d4 a3 c4;      let c5 := c4 + t4.length
  let (t5, a5) := addDihTerm 5 d5 a4 c5;      let u := c5 + t5.length
  -- Optional betaBumpForceY = (125000/106929) * ((y3/2 - 63/50)^2 - (y0/2 - 63/50)^2)
  let (bumpBlk, idxAfterBump) : List (NNode 6) × Nat :=
    if !cfg.hasBump then ([], a5)
    else
      ([ mkc ⟨1, 1⟩,                 -- u+0: 1/2
         mkc ⟨63, 49⟩,               -- u+1: 63/50
         mk2 4 0 u,                  -- u+2: y0/2
         mk2 3 (u+2) (u+1),          -- u+3: d0 = y0/2 - 63/50
         mk2 4 3 u,                  -- u+4: y3/2
         mk2 3 (u+4) (u+1),          -- u+5: d3 = y3/2 - 63/50
         mk2 4 (u+5) (u+5),          -- u+6: d3^2
         mk2 4 (u+3) (u+3),          -- u+7: d0^2
         mk2 3 (u+6) (u+7),          -- u+8: d3^2 - d0^2
         mkc ⟨125000, 106928⟩,       -- u+9: 125000/106929
         mk2 4 (u+8) (u+9),          -- u+10: bump diff
         mk2 2 a5 (u+10)             -- u+11: acc + bump
       ], u + 11)
  let v := u + bumpBlk.length
  let cTail : List (NNode 6) :=
    if cfg.cC.n == 0 then []
    else [mkc cfg.cC, mk2 2 idxAfterBump v]
  pre ++ bd0 ++ bd1 ++ bd2 ++ bd3 ++ bd4 ++ bd5 ++ head ++ t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ bumpBlk ++ cTail

/-- Static Schläfli incidence table for `axis : Fin 6`:
returns `(opp, a1, a2, da1, da2, b1, b2, db1, db2)` where `faceA = {axis, a1, a2}` and
`faceB = {axis, b1, b2}` (verified against `rest_l2plus_engine.py:537-568`). -/
def schlafliAxisTable (axis : Fin 6) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  match axis.val with
  | 0 => (3,  1, 5, 2, 4,  2, 4, 1, 5)
  | 1 => (4,  0, 5, 2, 3,  2, 3, 0, 5)
  | 2 => (5,  0, 4, 1, 3,  1, 3, 0, 4)
  | 3 => (0,  1, 2, 5, 4,  4, 5, 2, 1)
  | 4 => (1,  0, 2, 5, 3,  3, 5, 2, 0)
  | _ => (2,  0, 1, 4, 3,  3, 4, 1, 0)

/-- Cancellation-free block computing `diffC(k) = c_k * y_axis - c_axis * y_k` for `k ≠ axis`,
using `4*mm1/pi = gchi0 + gchi1 * (63/25)`.
Assumes `restPreludeNodes` at `0..49` (`gQ` at `idxGQ`, `63/25` at `idxH02`, `cB` at `idxCB`). -/
def diffCBlock (cfg : RestFormulaCfg) (axis k : Fin 6)
    (idxGQ idxH02 idxCB base : Nat) : List (NNode 6) × Nat :=
  let lmk := cfg.lmMask k
  let lma := cfg.lmMask axis
  let (b0, i0) : List (NNode 6) × Nat :=
    if lmk && lma then
      ([ mk2 4 21 idxGQ,           -- base+0: gchi0 * gQ
         mk2 3 k.val axis.val,     -- base+1: y_k - y_a
         mk2 4 base (base+1)       -- base+2: gchi0 * gQ * (y_k - y_a)
       ], base + 2)
    else if !lmk && !lma then
      ([ mk2 4 20 idxGQ,           -- base+0: (4*mm1/pi) * gQ
         mk2 3 k.val axis.val,     -- base+1: y_k - y_a
         mk2 4 base (base+1)       -- base+2
       ], base + 2)
    else if !lmk && lma then
      -- gQ * (gchi0 * (y_k - y_a) + gchi1 * y_a * (y_k - 63/25))
      ([ mk2 3 k.val axis.val,     -- base+0: y_k - y_a
         mk2 4 21 base,            -- base+1: gchi0 * (y_k - y_a)
         mk2 4 22 axis.val,        -- base+2: gchi1 * y_a
         mk2 3 k.val idxH02,       -- base+3: y_k - 63/25
         mk2 4 (base+2) (base+3),  -- base+4: gchi1 * y_a * (y_k - 63/25)
         mk2 2 (base+1) (base+4),  -- base+5: sum
         mk2 4 idxGQ (base+5)      -- base+6: gQ * sum
       ], base + 6)
    else
      -- lmk && !lma: gQ * (gchi0 * (y_k - y_a) + gchi1 * y_k * (63/25 - y_a))
      ([ mk2 3 k.val axis.val,     -- base+0: y_k - y_a
         mk2 4 21 base,            -- base+1: gchi0 * (y_k - y_a)
         mk2 4 22 k.val,           -- base+2: gchi1 * y_k
         mk2 3 idxH02 axis.val,    -- base+3: 63/25 - y_a
         mk2 4 (base+2) (base+3),  -- base+4: gchi1 * y_k * (63/25 - y_a)
         mk2 2 (base+1) (base+4),  -- base+5: sum
         mk2 4 idxGQ (base+5)      -- base+6: gQ * sum
       ], base + 6)
  let b1 := base + b0.length
  let (bC1, i1) : List (NNode 6) × Nat :=
    if k.val == 0 && cfg.cB.n != 0 then
      ([mk2 4 idxCB axis.val, mk2 2 i0 b1], b1 + 1)
    else
      ([], i0)
  let b2 := b1 + bC1.length
  let (bC2, i2) : List (NNode 6) × Nat :=
    if axis.val == 0 && cfg.cB.n != 0 then
      ([mk2 4 idxCB k.val, mk2 3 i1 b2], b2 + 1)
    else
      ([], i1)
  (b0 ++ bC1 ++ bC2, i2)

/-- Parametric Schläfli derivative DAG builder for ALL 6 axes `axis : Fin 6`,
computing `sqrt(Delta) * ∂F/∂y_axis` matching `rest_l2plus_engine.py:build_schlafli_deriv_dag`! -/
def mkRestDerivNodes (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat)
    (sqrts : List QR) : List (NNode 6) :=
  let needSqrt : Bool := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
  let (s0, s1, s2, s3) := unpackSqrt4 sqrts
  let pre := restPreludeNodes needSqrt s0 s1 s2 s3  -- 0..49
  -- All 6 dX_m (50..103): dX_0 at 58, dX_1 at 67, dX_2 at 76, dX_3 at 85, dX_4 at 94, dX_5 at 103
  let dx0 := restDx4Block 9 8 10 6 11 7 27 14 15 50    -- 50..58  (p3 = 3,2,4,0,5,1)
  let dx1 := restDx4Block 10 6 11 7 9 8 27 14 15 59    -- 59..67  (p4 = 4,0,5,1,3,2)
  let dx2 := restDx4Block 11 6 10 8 9 7 27 14 15 68    -- 68..76  (p5 = 5,0,4,2,3,1)
  let dx3 := restDx4Block 6 7 8 9 10 11 27 14 15 77    -- 77..85  (p0 = 0,1,2,3,4,5)
  let dx4 := restDx4Block 7 8 6 10 11 9 27 14 15 86    -- 86..94  (p1 = 1,2,0,4,5,3)
  let dx5 := restDx4Block 8 6 7 11 9 10 27 14 15 95    -- 95..103 (p2 = 2,0,1,5,3,4)
  let dxIdx (m : Nat) : Nat := 58 + 9 * m
  -- Constants block at 104..107:
  let g12 : QR := cfg.gQ.mul ⟨1, 11⟩
  let csts : List (NNode 6) := [
    mkc cfg.gQ,        -- 104: gQ
    mkc ⟨63, 24⟩,      -- 105: 63/25 = 2*h0
    mkc cfg.cB,        -- 106: cB
    mkc g12            -- 107: gQ / 12
  ]
  let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
  let finOf (k : Nat) : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩
  -- diffC for opp, a1, a2, b1, b2
  let p0 := 108
  let (blOpp, dOpp) := diffCBlock cfg axis (finOf opp) 104 105 106 p0; let p1 := p0 + blOpp.length
  let (blA1, dA1)   := diffCBlock cfg axis (finOf a1)  104 105 106 p1; let p2 := p1 + blA1.length
  let (blA2, dA2)   := diffCBlock cfg axis (finOf a2)  104 105 106 p2; let p3 := p2 + blA2.length
  let (blB1, dB1)   := diffCBlock cfg axis (finOf b1)  104 105 106 p3; let p4 := p3 + blB1.length
  let (blB2, dB2)   := diffCBlock cfg axis (finOf b2)  104 105 106 p4; let q0 := p4 + blB2.length
  -- upsX for faceA = (axis, a1, a2) and faceB = (axis, b1, b2)
  let upsA := restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0; let idxUpsA := q0 + 5
  let q1 := q0 + 6
  let upsB := restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1; let idxUpsB := q1 + 5
  let r := q1 + 6
  -- Assemble algebraic Schläfli core:
  -- alg = y_axis * dX_axis * (gQ/12) + 2*(dOpp * y_opp)
  --       - 2*(dA1*y_a1*dX_{da1} + dA2*y_a2*dX_{da2}) / upsA
  --       - 2*(dB1*y_b1*dX_{db1} + dB2*y_b2*dX_{db2}) / upsB
  let algBlk : List (NNode 6) := [
    mk2 4 axis.val (dxIdx axis.val), -- r+0: y_axis * dX_axis
    mk2 4 r 107,                     -- r+1: vol term = y_axis*dX_axis*(gQ/12)
    mk2 4 dOpp opp,                  -- r+2: dOpp * y_opp
    mk2 4 (r+2) 14,                  -- r+3: 2 * dOpp * y_opp
    mk2 2 (r+1) (r+3),               -- r+4: acc1
    mk2 4 dA1 a1,                    -- r+5
    mk2 4 (r+5) (dxIdx da1),         -- r+6: dA1 * y_a1 * dX_{da1}
    mk2 4 dA2 a2,                    -- r+7
    mk2 4 (r+7) (dxIdx da2),         -- r+8: dA2 * y_a2 * dX_{da2}
    mk2 2 (r+6) (r+8),               -- r+9: sumA
    mk2 5 idxUpsA 0,                 -- r+10: inv(upsA)
    mk2 4 (r+9) (r+10),              -- r+11: sumA / upsA
    mk2 4 (r+11) 14,                 -- r+12: 2 * sumA / upsA
    mk2 3 (r+4) (r+12),              -- r+13: acc2
    mk2 4 dB1 b1,                    -- r+14
    mk2 4 (r+14) (dxIdx db1),        -- r+15: dB1 * y_b1 * dX_{db1}
    mk2 4 dB2 b2,                    -- r+16
    mk2 4 (r+16) (dxIdx db2),        -- r+17: dB2 * y_b2 * dX_{db2}
    mk2 2 (r+15) (r+17),             -- r+18: sumB
    mk2 5 idxUpsB 0,                 -- r+19: inv(upsB)
    mk2 4 (r+18) (r+19),             -- r+20: sumB / upsB
    mk2 4 (r+20) 14,                 -- r+21: 2 * sumB / upsB
    mk2 3 (r+13) (r+21)              -- r+22: alg!
  ]
  let idxAlg := r + 22
  let s := r + 23
  -- Optional lmMask[axis] dihedral term: -gQ * gchi1 * sD * dih_axis
  -- Note: dih_axis uses dx4 of restDihPerm(axis), which is dX_{opp}!!
  -- Let's double check: restDihPerm(0)=(0,1,2,3,4,5) has p[3]=3=opp(0), so its dx4 IS dX_3!
  -- restDihPerm(1)=(1,2,0,4,5,3) has p[3]=4=opp(1), so its dx4 IS dX_4!
  -- restDihPerm(2)=(2,0,1,5,3,4) has p[3]=5=opp(2), so its dx4 IS dX_5!
  -- restDihPerm(3)=(3,2,4,0,5,1) has p[3]=0=opp(3), so its dx4 IS dX_0!
  -- restDihPerm(4)=(4,0,5,1,3,2) has p[3]=1=opp(4), so its dx4 IS dX_1!
  -- restDihPerm(5)=(5,0,4,2,3,1) has p[3]=2=opp(5), so its dx4 IS dX_2!
  let (dihBlk, idxAfterDih) : List (NNode 6) × Nat :=
    if !cfg.lmMask axis then ([], idxAlg)
    else
      let dB := restDihFromDx4Block axis.val (dxIdx opp) 49 12 13 17 18 (dihShift % 4) s
      let dIdx := s + dB.length - 1
      let u := s + dB.length
      let negG : QR := QR.neg cfg.gQ
      let mulBlk : List (NNode 6) := [
        mkc negG,              -- u+0: -gQ
        mk2 4 22 u,            -- u+1: gchi1 * (-gQ)
        mk2 4 48 dIdx,         -- u+2: sD * dih_axis
        mk2 4 (u+2) (u+1),     -- u+3: sD * dih_axis * (gchi1 * (-gQ))
        mk2 2 idxAlg (u+3)     -- u+4: alg + dih_term
      ]
      (dB ++ mulBlk, u + 4)
  let t := s + dihBlk.length
  let bumpBlk : List (NNode 6) :=
    if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
      let coef : QR := if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩
      [ mkc ⟨1, 1⟩,            -- t+0: 1/2
        mkc ⟨63, 49⟩,          -- t+1: 63/50
        mk2 4 axis.val t,      -- t+2: y_axis / 2
        mk2 3 (t+2) (t+1),     -- t+3: y_axis/2 - 63/50
        mkc coef,              -- t+4: ±125000/106929
        mk2 4 (t+3) (t+4),     -- t+5: bt
        mk2 4 48 (t+5),        -- t+6: sD * bt
        mk2 2 idxAfterDih (t+6) -- t+7
      ]
    else []
  pre ++ dx0 ++ dx1 ++ dx2 ++ dx3 ++ dx4 ++ dx5 ++ csts ++
    blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++ upsA ++ upsB ++ algBlk ++ dihBlk ++ bumpBlk

/-- 0-`atan` `cos_dih` comparison DAG builder:
- `greater = true` (`dihY > c`): `cCos * sqrt(u1 * u2) - dx4` (with `cCos ≤ cos c`)
- `greater = false` (`dihY < c`): `dx4 - cCos * sqrt(u1 * u2)` (with `cCos ≥ cos c`). -/
def mkCosDihCmpNodes (cCos : QR) (greater : Bool) (sqrts : List QR) : List (NNode 6) :=
  let (s0, s1, s2, s3) := unpackSqrt4 sqrts
  -- 0..20: y0..y5, x0..x5, 2, 3, 4, S (20)
  let pre : List (NNode 6) := [
    mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0, -- 0..5
    mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5, -- 6..11
    mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,                               -- 12: 2, 13: 3, 14: 4
    mk2 2 6 7,       -- 15: x0+x1
    mk2 2 15 8,      -- 16: x0+x1+x2
    mk2 2 9 10,      -- 17: x3+x4
    mk2 2 17 11,     -- 18: x3+x4+x5
    mk2 2 16 18      -- 19: S
  ]
  let dxB := restDx4Block 6 7 8 9 10 11 19 12 13 20 -- 20..28, dx4 at 28
  let u1B := restUpsBlock 6 7 11 14 29              -- 29..34, u1 at 34
  let u2B := restUpsBlock 6 8 10 14 35              -- 35..40, u2 at 40
  let tail : List (NNode 6) := [
    mk2 4 34 40,               -- 41: u1 * u2
    mks 41 s0 s1 s2 s3,        -- 42: su = sqrt(u1 * u2)
    mkc cCos,                  -- 43: cCos
    mk2 4 43 42,               -- 44: term = cCos * su
    if greater then mk2 3 44 28 else mk2 3 28 44  -- 45: term - dx4 or dx4 - term
  ]
  pre ++ dxB ++ u1B ++ u2B ++ tail

/-! ## 3. Symmetry Groups & `RestTree` Cover Tree Checker -/

/-- Supported orbit symmetry groups for `Rest + Tsk` trees. -/
inductive SymGroupKind where
  | id
  | v4        -- `{id, (23)(56), (25)(36), (26)(35)}`
  | z2_12_45  -- `{id, (23)(56)}` = `cOxIdx1`
  | z2_14_25  -- `{id, (25)(36)}` = `cOxIdx2`
  | z2_15_24  -- `{id, (26)(35)}` = `cOxIdx3`
  deriving DecidableEq

/-- Six pair-split modes corresponding to the 3 `Z2` involutions in `V4`. -/
inductive Z2SplitMode where
  | p12  -- perm `cOxIdx1`, split pair `(1, 2)`
  | p45  -- perm `cOxIdx1`, split pair `(4, 5)`
  | p14  -- perm `cOxIdx2`, split pair `(1, 4)`
  | p25  -- perm `cOxIdx2`, split pair `(2, 5)`
  | p15  -- perm `cOxIdx3`, split pair `(1, 5)`
  | p24  -- perm `cOxIdx3`, split pair `(2, 4)`
  deriving DecidableEq

/-- Coordinate permutation implementing the selected order-two symmetry. -/
def Z2SplitMode.perm : Z2SplitMode → (Fin 6 → Fin 6)
  | .p12 | .p45 => cOxIdx1
  | .p14 | .p25 => cOxIdx2
  | .p15 | .p24 => cOxIdx3

/-- Coordinates divided together by the selected order-two split. -/
def Z2SplitMode.pair : Z2SplitMode → Fin 6 × Fin 6
  | .p12 => (1, 2) | .p45 => (4, 5)
  | .p14 => (1, 4) | .p25 => (2, 5)
  | .p15 => (1, 5) | .p24 => (2, 4)

/-- Test whether the selected split permutation belongs to the given symmetry group. -/
def Z2SplitMode.allowedIn (m : Z2SplitMode) (g : SymGroupKind) : Bool :=
  match g, m with
  | .v4, _ => true
  | .z2_12_45, .p12 | .z2_12_45, .p45 => true
  | .z2_14_25, .p14 | .z2_14_25, .p25 => true
  | .z2_15_24, .p15 | .z2_15_24, .p24 => true
  | _, _ => false

/-- Check that `b` is symmetric under permutation `p` (`lo (p i) = lo i ∧ hi (p i) = hi i`). -/
def boxPermSymB (p : Fin 6 → Fin 6) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => qrEqB (b.lo (p i)) (b.lo i) && qrEqB (b.hi (p i)) (b.hi i)

/-- Check that `b` is fully `V4`-symmetric (`boxPermSymB` on `cOxIdx1`, `cOxIdx2`, `cOxIdx3`). -/
def boxV4SymB (b : CBox6) : Bool :=
  boxPermSymB cOxIdx1 b && boxPermSymB cOxIdx2 b && boxPermSymB cOxIdx3 b

/-- Half-interval selector along coordinate `i` of `b` with midpoint `m`. -/
def halfLo (lo m : QR) (isHi : Bool) : QR := if isHi then m else lo
/-- Upper endpoint of the selected half of the coordinate interval. -/
def halfHi (hi m : QR) (isHi : Bool) : QR := if isHi then hi else m

/-- One of the 7 canonical sub-boxes of `split_v4_16_to_7` on axes `(1, 2, 4, 5)`. -/
def boxSplitV4 (b : CBox6) (b1 b2 b4 b5 : Bool) : CBox6 :=
  let m := qrMidRed (b.lo 1) (b.hi 1)
  ⟨fun i =>
    if i == 1 then halfLo (b.lo 1) m b1
    else if i == 2 then halfLo (b.lo 2) m b2
    else if i == 4 then halfLo (b.lo 4) m b4
    else if i == 5 then halfLo (b.lo 5) m b5
    else b.lo i,
   fun i =>
    if i == 1 then halfHi (b.hi 1) m b1
    else if i == 2 then halfHi (b.hi 2) m b2
    else if i == 4 then halfHi (b.hi 4) m b4
    else if i == 5 then halfHi (b.hi 5) m b5
    else b.hi i⟩

/-- One of the 3 canonical sub-boxes of `split_pair_sym` on `(ia, ib)`. -/
def boxSplitPair (b : CBox6) (ia ib : Fin 6) (hiA hiB : Bool) : CBox6 :=
  let m := qrMidRed (b.lo ia) (b.hi ia)
  ⟨fun i =>
    if i == ia then halfLo (b.lo ia) m hiA
    else if i == ib then halfLo (b.lo ib) m hiB
    else b.lo i,
   fun i =>
    if i == ia then halfHi (b.hi ia) m hiA
    else if i == ib then halfHi (b.hi ib) m hiB
    else b.hi i⟩

/-- Pure-data recursive cover tree for ALL 521 `Rest + Tsk` trees! -/
inductive RestTree where
  | k2t (tags : Nat) (sqrts : List QR) : RestTree
  | quad (tags : Nat) (sqrts : List QR) : RestTree
  | dualChol (tags : Nat) (sqrts : List QR) (lam : Fin 6 → Nat) : RestTree
  | disj (dagIdx : Nat) (leaf : RestTree) : RestTree
  | corner (cg : CornerGuardKind) : RestTree
  | ord (a b : Fin 6) : RestTree
  | bisect (dim : Fin 6) (cut : QR) (l r : RestTree) : RestTree
  | v4Split (t0000 t0001 t0011 t0101 t0110 t0111 t1111 : RestTree) : RestTree
  | z2Split (mode : Z2SplitMode) (t00 t01 t11 : RestTree) : RestTree
  | monoPin (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) (child : RestTree) : RestTree
  | concaveSplit (dim : Fin 6) (tags : Nat) (sqrts : List QR) (loChild hiChild : RestTree) : RestTree

/-- Check whether `cg` is in `allowedCGs`. -/
def memCornerGuard (cgs : List CornerGuardKind) (cg : CornerGuardKind) : Bool :=
  cgs.any (fun c => c == cg)

/-- Check whether `(a, b)` is in `allowedOrds`. -/
def memOrdGuard (ords : List (Fin 6 × Fin 6)) (a b : Fin 6) : Bool :=
  ords.any (fun p => p.1 == a && p.2 == b)

end Kepler.Nli.Engines.RestCompact
