/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.TskCell3.WkgXllCore — Zero-Mathlib Core for `XLLIPLS` and `WKGUESBsym`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.RestCompact.Core`.

Defines:
1. `cfgXll : RestFormulaCfg`: the exact `gamma4fgcy` configuration for both
   `bank_TSKAJXYXLLIPLS` and `bank_TSKAJXYWKGUESBsym` (`lmMask = [F, T, T, F, T, T]`).
2. `mkQPadeCFNodes`: cancellation-free, 0-`sqrt`, 0-`atan` pure-rational Padé `[3,2]`
   lower bound on `restDerivTarget 1 cfgXll`, simultaneously proving
   `∂γ4/∂y2, ∂γ4/∂y3, ∂γ4/∂y5, ∂γ4/∂y6 > 0` across the ENTIRE 6D box
   `[2h+, √8] × [2, 2h-]² × [2h+, √8] × [2, 2h-]²` via `V4` symmetry!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Core

@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 mk2 mkc mk7)
open Kepler.Nli.Engines.RestCompact (RestFormulaCfg restDx4Block diffCBlock restUpsBlock
  schlafliAxisTable)


/-- Formula configuration for `XLLIPLS` and `WKGUESBsym` (`y1, y4 ≥ 2hplus > 2h0`;
`y2, y3, y5, y6 ≤ 2hminus < 2h0`). -/
def cfgXll : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 false true true false true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

/-- 50-node 0-`sqrt` prelude (`0..49`): identical to `restPreludeNodes true` on `0..47`
(computing `y0..y5`, `x0..x5`, `0..4`, tag-7 constants, `S` at `27`, `Delta` at `47`),
with `0` placeholders at `48..49` (NO `sqrt(Delta)` node!). -/
def qPadePreludeNodes : List (NNode 6) :=
  [ -- 0..5: y0..y5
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
    mk2 2 24 26,     -- 27: S
    -- 28..47: Euler Delta (at 47)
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
    mk2 2 44 46,     -- 47: Delta
    -- 48..49: unused placeholders
    mkc ⟨0, 0⟩, mkc ⟨0, 0⟩
  ]

/-- Cancellation-free 0-`sqrt` 0-`atan` Padé `[3,2]` lower bound on `restDerivTarget 1 cfgXll`:
`alg(1) - gchi1 * ((8/9)*(y1*Δ/Δ₅) + (50/9)*(y1*Δ*Δ₅ / (5*Δ₅² + 12*x1*Δ)))`,
where `Δ = deltaXY`, `Δ₅ = dXPartY 4 = deltaX4(x2,x3,x1,x5,x6,x4)`.
Purely rational (`op ≤ 5 ∨ op = 7`), no singularity at `Δ = 0`! -/
def mkQPadeCFNodes (_tags : Nat) (_sqrts : List QR) : List (NNode 6) :=
  let pre := qPadePreludeNodes  -- 0..49
  -- All 6 dX_m (50..103): dX_0 at 58, dX_1 at 67, dX_2 at 76, dX_3 at 85, dX_4 at 94, dX_5 at 103
  let dx0 := restDx4Block 9 8 10 6 11 7 27 14 15 50    -- 50..58
  let dx1 := restDx4Block 10 6 11 7 9 8 27 14 15 59    -- 59..67
  let dx2 := restDx4Block 11 6 10 8 9 7 27 14 15 68    -- 68..76
  let dx3 := restDx4Block 6 7 8 9 10 11 27 14 15 77    -- 77..85
  let dx4 := restDx4Block 7 8 6 10 11 9 27 14 15 86    -- 86..94 (Δ₅!)
  let dx5 := restDx4Block 8 6 7 11 9 10 27 14 15 95    -- 95..103
  let dxIdx (m : Nat) : Nat := 58 + 9 * m
  -- Constants block at 104..107:
  let csts : List (NNode 6) := [
    mkc ⟨1, 0⟩,        -- 104: gQ = 1
    mkc ⟨63, 24⟩,      -- 105: 63/25 = 2*h0
    mkc ⟨0, 0⟩,        -- 106: cB = 0
    mkc ⟨1, 11⟩        -- 107: gQ / 12 = 1/12
  ]
  -- axis = 1: (opp=4, a1=0, a2=5, da1=2, da2=3, b1=2, b2=3, db1=0, db2=5)
  let p0 := 108
  let (blOpp, dOpp) := diffCBlock cfgXll 1 4 104 105 106 p0; let p1 := p0 + blOpp.length
  let (blA1, dA1)   := diffCBlock cfgXll 1 0 104 105 106 p1; let p2 := p1 + blA1.length
  let (blA2, dA2)   := diffCBlock cfgXll 1 5 104 105 106 p2; let p3 := p2 + blA2.length
  let (blB1, dB1)   := diffCBlock cfgXll 1 2 104 105 106 p3; let p4 := p3 + blB1.length
  let (blB2, dB2)   := diffCBlock cfgXll 1 3 104 105 106 p4; let q0 := p4 + blB2.length
  let upsA := restUpsBlock 7 6 11 16 q0; let idxUpsA := q0 + 5
  let q1 := q0 + 6
  let upsB := restUpsBlock 7 8 9 16 q1;  let idxUpsB := q1 + 5
  let r := q1 + 6
  let algBlk : List (NNode 6) := [
    mk2 4 1 (dxIdx 1),               -- r+0: y1 * dX_1
    mk2 4 r 107,                     -- r+1: y1 * dX_1 * (1/12)
    mk2 4 dOpp 4,                    -- r+2: dOpp * y4
    mk2 4 (r+2) 14,                  -- r+3: 2 * dOpp * y4
    mk2 2 (r+1) (r+3),               -- r+4: acc1
    mk2 4 dA1 0,                     -- r+5
    mk2 4 (r+5) (dxIdx 2),           -- r+6: dA1 * y0 * dX_2
    mk2 4 dA2 5,                     -- r+7
    mk2 4 (r+7) (dxIdx 3),           -- r+8: dA2 * y5 * dX_3
    mk2 2 (r+6) (r+8),               -- r+9: sumA
    mk2 5 idxUpsA 0,                 -- r+10: inv(upsA)
    mk2 4 (r+9) (r+10),              -- r+11: sumA / upsA
    mk2 4 (r+11) 14,                 -- r+12: 2 * sumA / upsA
    mk2 3 (r+4) (r+12),              -- r+13: acc2
    mk2 4 dB1 2,                     -- r+14
    mk2 4 (r+14) (dxIdx 0),          -- r+15: dB1 * y2 * dX_0
    mk2 4 dB2 3,                     -- r+16
    mk2 4 (r+16) (dxIdx 5),          -- r+17: dB2 * y3 * dX_5
    mk2 2 (r+15) (r+17),             -- r+18: sumB
    mk2 5 idxUpsB 0,                 -- r+19: inv(upsB)
    mk2 4 (r+18) (r+19),             -- r+20: sumB / upsB
    mk2 4 (r+20) 14,                 -- r+21: 2 * sumB / upsB
    mk2 3 (r+13) (r+21)              -- r+22: alg
  ]
  let idxAlg := r + 22
  let s := r + 23
  -- Padé [3,2] upper bound on gchi1 * sqrt(Delta) * dihY(y2,y3,y1,y5,y6,y4):
  -- gchi1 * ((8/9)*(y1*D/d5) + (50/9)*(y1*D*d5 / (5*d5^2 + 12*x1*D)))
  -- where D = node 47, d5 = node 94, y1 = node 1, x1 = node 7, gchi1 = node 22
  let padeBlk : List (NNode 6) := [
    mk2 5 94 0,                      -- s+0: invD5 = 1 / d5
    mk2 4 94 94,                     -- s+1: d5^2
    mkc ⟨5, 0⟩,                      -- s+2: 5
    mk2 4 (s+2) (s+1),               -- s+3: 5 * d5^2
    mk2 4 7 47,                      -- s+4: x1 * D
    mkc ⟨12, 0⟩,                     -- s+5: 12
    mk2 4 (s+5) (s+4),               -- s+6: 12 * x1 * D
    mk2 2 (s+3) (s+6),               -- s+7: pDen = 5*d5^2 + 12*x1*D
    mk2 5 (s+7) 0,                   -- s+8: invPDen = 1 / pDen
    mk2 4 1 47,                      -- s+9: y1 * D
    mk2 4 (s+9) s,                   -- s+10: y1 * D / d5
    mkc ⟨8, 8⟩,                      -- s+11: 8/9
    mk2 4 (s+11) (s+10),             -- s+12: (8/9) * (y1 * D / d5)
    mk2 4 (s+9) 94,                  -- s+13: y1 * D * d5
    mk2 4 (s+13) (s+8),              -- s+14: y1 * D * d5 / pDen
    mkc ⟨50, 8⟩,                     -- s+15: 50/9
    mk2 4 (s+15) (s+14),             -- s+16: (50/9) * (y1 * D * d5 / pDen)
    mk2 2 (s+12) (s+16),             -- s+17: psum
    mk2 4 22 (s+17),                 -- s+18: gchi1 * psum
    mk2 3 idxAlg (s+18)              -- s+19: alg - pade
  ]
  pre ++ dx0 ++ dx1 ++ dx2 ++ dx3 ++ dx4 ++ dx5 ++ csts ++
    blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++ upsA ++ upsB ++ algBlk ++ padeBlk

end Kepler.Nli.TskCell3
