/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.OxCompact.Masters.WingConcavCore — Zero-Mathlib 0-`atan`, 0-`sqrt` Euclidean Schläfli
Wing Concavity Core Checker (`-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂² > 0`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Y4MonoCore` (pure `Init`).
Reuses `Y4MonoCore.derivPreludeNodes`, `dxAllNodes`, `derivCoefBlock`, and `derivAlgBody`,
appending a compact ~74-node pure rational tail (0 `atan`, 0 `sqrt`!) for `∂²/∂y₂² < 0`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact


/-! ## 1. Compact 6D box leaf (0-`atan`, 0-`sqrt` — no `sig` or `sqrt` witness needed!) -/

/-- Pure 6D box leaf for 0-`atan`, 0-`sqrt` `d2` wing-concavity certs. -/
structure LeafD2 where
  /-- Lower endpoint of the interval. -/
  lo : Fin 6 → QR
  /-- Upper endpoint of the interval. -/
  hi : Fin 6 → QR

/-! ## 2. Exact 0-`atan`, 0-`sqrt` DAG for `-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂² > 0` -/

/-- Pure rational second-derivative tail appended right after `derivAlgBody` for `j = 1` (`y2`).
Uses precomputed indices inside `derivPreludeNodes` (`0..48`), `dxAllNodes` (`49..102`),
`head` (`103: negG`, `104: B`), `c0..c5`, and `derivAlgBody` (`bAlg..bAlg+56`):
- `r = bAlg + 20`: `invUa = r+0`, `invUb = r+1`, `cd4 = r+4`, `cd0 = r+8`, `cd5 = r+13`,
  `termA = r+17`, `cd2 = r+21`, `cd3 = r+26`, `termB = r+30`, `cVol = r+33`, `alg1 = r+36`.
- `dxAllNodes`: `dX0 = 57`, `dX1 = 66`, `dX2 = 75`, `dX3 = 84`, `dX4 = 93`, `dX5 = 102`.
- `prelude`: `y0..y5 = 0..5`, `x0..x5 = 6..11`, `0..4 = 12..16`, `Delta = 37`, `gchi1 = 47`. -/
def d2WingTailNodes (c0 c2 c3 c4 c5 bAlg : Nat) : List (NNode 6) :=
  let r := bAlg + 20
  let invUa := r + 0
  let invUb := r + 1
  let cd0   := r + 8
  let cd5   := r + 13
  let termA := r + 17
  let cd2   := r + 21
  let cd3   := r + 26
  let termB := r + 30
  let cVol  := r + 33
  let alg1  := r + 36
  let t := bAlg + 57
  [
    mk2 5 37 0,                  -- t+0: invD = inv(Delta)
    mk2 4 47 103,                -- t+1: dc1 = gchi1 * negG = -g*gchi1 (const!)
    mk2 4 1 14,                  -- t+2: two_y1 = y1 * 2
    -- ddX0 = 2*y1*(x3 + x4 - x5)
    mk2 2 9 10,                  -- t+3: x3 + x4
    mk2 3 (t+3) 11,              -- t+4: x3 + x4 - x5
    mk2 4 (t+2) (t+4),           -- t+5: ddX0
    -- ddX1 = (y1 * x4) * (-4)
    mk2 4 1 10,                  -- t+6: y1 * x4
    mkc ⟨-4, 0⟩,                 -- t+7: -4
    mk2 4 (t+6) (t+7),           -- t+8: ddX1
    -- ddX2 = 2*y1*(x5 + x4 - x3)
    mk2 2 11 10,                 -- t+9: x5 + x4
    mk2 3 (t+9) 9,               -- t+10: x5 + x4 - x3
    mk2 4 (t+2) (t+10),          -- t+11: ddX2
    -- ddX3 = 2*y1*(x0 + x4 - x2)
    mk2 2 6 10,                  -- t+12: x0 + x4
    mk2 3 (t+12) 8,              -- t+13: x0 + x4 - x2
    mk2 4 (t+2) (t+13),          -- t+14: ddX3
    -- ddX5 = 2*y1*(x2 + x4 - x0)
    mk2 2 8 10,                  -- t+15: x2 + x4
    mk2 3 (t+15) 6,              -- t+16: x2 + x4 - x0
    mk2 4 (t+2) (t+16),          -- t+17: ddX5
    -- dUa = 4*y1*(x0 + x5 - x1), dUb = 4*y1*(x2 + x3 - x1)
    mk2 4 1 16,                  -- t+18: four_y1 = y1 * 4
    mk2 2 6 11,                  -- t+19: x0 + x5
    mk2 3 (t+19) 7,              -- t+20: x0 + x5 - x1
    mk2 4 (t+18) (t+20),         -- t+21: dUa
    mk2 2 8 9,                   -- t+22: x2 + x3
    mk2 3 (t+22) 7,              -- t+23: x2 + x3 - x1
    mk2 4 (t+18) (t+23),         -- t+24: dUb
    -- d_opp = (c4 - y4*dc1) * y4
    mk2 4 4 (t+1),               -- t+25: y4 * dc1
    mk2 3 c4 (t+25),             -- t+26: dcd4 = c4 - y4*dc1
    mk2 4 (t+26) 4,              -- t+27: d_opp
    -- dnA = ((dcd0*y0)*dX2 + (cd0*y0)*ddX2) + ((dcd5*y5)*dX3 + (cd5*y5)*ddX3)
    mk2 4 0 (t+1),               -- t+28: y0 * dc1
    mk2 3 c0 (t+28),             -- t+29: dcd0
    mk2 4 (t+29) 0,              -- t+30: dcd0 * y0
    mk2 4 (t+30) 75,             -- t+31: (dcd0 * y0) * dX2
    mk2 4 cd0 0,                 -- t+32: cd0 * y0
    mk2 4 (t+32) (t+11),         -- t+33: (cd0 * y0) * ddX2
    mk2 2 (t+31) (t+33),         -- t+34: dnA_0
    mk2 4 5 (t+1),               -- t+35: y5 * dc1
    mk2 3 c5 (t+35),             -- t+36: dcd5
    mk2 4 (t+36) 5,              -- t+37: dcd5 * y5
    mk2 4 (t+37) 84,             -- t+38: (dcd5 * y5) * dX3
    mk2 4 cd5 5,                 -- t+39: cd5 * y5
    mk2 4 (t+39) (t+14),         -- t+40: (cd5 * y5) * ddX3
    mk2 2 (t+38) (t+40),         -- t+41: dnA_5
    mk2 2 (t+34) (t+41),         -- t+42: dnA
    -- dnB = ((dcd2*y2)*dX0 + (cd2*y2)*ddX0) + ((dcd3*y3)*dX5 + (cd3*y3)*ddX5)
    mk2 4 2 (t+1),               -- t+43: y2 * dc1
    mk2 3 c2 (t+43),             -- t+44: dcd2
    mk2 4 (t+44) 2,              -- t+45: dcd2 * y2
    mk2 4 (t+45) 57,             -- t+46: (dcd2 * y2) * dX0
    mk2 4 cd2 2,                 -- t+47: cd2 * y2
    mk2 4 (t+47) (t+5),          -- t+48: (cd2 * y2) * ddX0
    mk2 2 (t+46) (t+48),         -- t+49: dnB_2
    mk2 4 3 (t+1),               -- t+50: y3 * dc1
    mk2 3 c3 (t+50),             -- t+51: dcd3
    mk2 4 (t+51) 3,              -- t+52: dcd3 * y3
    mk2 4 (t+52) 102,            -- t+53: (dcd3 * y3) * dX5
    mk2 4 cd3 3,                 -- t+54: cd3 * y3
    mk2 4 (t+54) (t+17),         -- t+55: (cd3 * y3) * ddX5
    mk2 2 (t+53) (t+55),         -- t+56: dnB_3
    mk2 2 (t+49) (t+56),         -- t+57: dnB
    -- d_termA = (dnA - termA*dUa)*invUa, d_termB = (dnB - termB*dUb)*invUb
    mk2 4 termA (t+21),          -- t+58: termA * dUa
    mk2 3 (t+42) (t+58),         -- t+59: dnA - termA*dUa
    mk2 4 (t+59) invUa,          -- t+60: d_termA
    mk2 4 termB (t+24),          -- t+61: termB * dUb
    mk2 3 (t+57) (t+61),         -- t+62: dnB - termB*dUb
    mk2 4 (t+62) invUb,          -- t+63: d_termB
    mk2 3 (t+27) (t+60),         -- t+64: d_opp - d_termA
    mk2 3 (t+64) (t+63),         -- t+65: d_dsum
    mk2 4 (t+65) 14,             -- t+66: 2 * d_dsum
    -- d_vol = (dX1 + y1*ddX1) * cVol
    mk2 4 1 (t+8),               -- t+67: y1 * ddX1
    mk2 2 66 (t+67),             -- t+68: dX1 + y1*ddX1
    mk2 4 (t+68) cVol,           -- t+69: d_vol
    mk2 2 (t+69) (t+66),         -- t+70: d_alg1
    -- part1 = d_alg1 - alg1 * ((y1 * dX1) * invD)
    mk2 4 1 66,                  -- t+71: y1 * dX1
    mk2 4 (t+71) (t+0),          -- t+72: (y1 * dX1) * invD
    mk2 4 alg1 (t+72),           -- t+73: alg1 * ((y1 * dX1) * invD)
    mk2 3 (t+70) (t+73),         -- t+74: part1
    -- part2 = (dc1 * (-2)) * (x4 - (x0*dX2 + x5*dX3)*invUa - (x2*dX0 + x3*dX5)*invUb)
    mkc ⟨-2, 0⟩,                 -- t+75: -2
    mk2 4 (t+1) (t+75),          -- t+76: neg2_dc1 = 2*g*gchi1 (const!)
    mk2 4 6 75,                  -- t+77: x0 * dX2
    mk2 4 11 84,                 -- t+78: x5 * dX3
    mk2 2 (t+77) (t+78),         -- t+79: x0*dX2 + x5*dX3
    mk2 4 (t+79) invUa,          -- t+80: qA
    mk2 4 8 57,                  -- t+81: x2 * dX0
    mk2 4 9 102,                 -- t+82: x3 * dX5
    mk2 2 (t+81) (t+82),         -- t+83: x2*dX0 + x3*dX5
    mk2 4 (t+83) invUb,          -- t+84: qB
    mk2 3 10 (t+80),             -- t+85: x4 - qA
    mk2 3 (t+85) (t+84),         -- t+86: qTot
    mk2 4 (t+76) (t+86),         -- t+87: part2
    mk2 2 (t+74) (t+87),         -- t+88: d2_norm = part1 + part2
    mk2 3 12 (t+88)              -- t+89: -d2_norm > 0!
  ]

/-- Full 0-`atan`, 0-`sqrt` DAG for `-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂² > 0`. -/
def mkOxD2WingNodes (cfg : OxDebtCfg) : List (NNode 6) :=
  let pre := derivPreludeNodes false dZero dZero dZero dZero ++ dxAllNodes -- 0..102
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let head : List (NNode 6) := [mkc cNegG, mkc cfg.cB]                     -- 103, 104
  let b0 := 105
  let k0 := derivCoefBlock (cfg.lmMask 0) true  0 103 104 b0; let c0 := b0 + k0.length - 1
  let b1 := b0 + k0.length
  let k1 := derivCoefBlock (cfg.lmMask 1) false 1 103 104 b1; let c1 := b1 + k1.length - 1
  let b2 := b1 + k1.length
  let k2 := derivCoefBlock (cfg.lmMask 2) false 2 103 104 b2; let c2 := b2 + k2.length - 1
  let b3 := b2 + k2.length
  let k3 := derivCoefBlock (cfg.lmMask 3) false 3 103 104 b3; let c3 := b3 + k3.length - 1
  let b4 := b3 + k3.length
  let k4 := derivCoefBlock (cfg.lmMask 4) false 4 103 104 b4; let c4 := b4 + k4.length - 1
  let b5 := b4 + k4.length
  let k5 := derivCoefBlock (cfg.lmMask 5) false 5 103 104 b5; let c5 := b5 + k5.length - 1
  let bAlg := b5 + k5.length
  let alg := derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1 bAlg
  let tail := d2WingTailNodes c0 c2 c3 c4 c5 bAlg
  pre ++ head ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ alg ++ tail

/-! ## 3. Root-box side-condition checks for `d2` wing concavity -/

/-- Zero-Mathlib mirror of `Y4Mono.checkDerivRootB` (valid box, `Delta >= 50`, `2 <= y_i <= 2.8284`,
and `lmMask` consistency — NO 6-dihedral `shift_lo` guard, which is never used by `Y4Mono` or `d2`!). -/
def checkDerivRootCoreB (cfg : OxDebtCfg) (root : CBox6) : Bool :=
  boxValidB root.lo root.hi &&
  ((⟨2463, 999⟩ : QR).le (root.lo 0)) && ((root.hi 0).le ⟨26508, 9999⟩) &&
  ((List.finRange 6).all fun i =>
    (⟨2, 0⟩ : QR).le (root.lo i) &&
    (root.hi i).le ⟨28284, 9999⟩ &&
    (if cfg.lmMask i then (root.hi i).le ⟨63, 24⟩ else (⟨63, 24⟩ : QR).le (root.lo i)))

/-- Root-box side-condition check for `d2` wing concavity: valid box, `Delta >= 50`, `lmMask`,
and `lmMask 1 = true`. (Also ensures `upsX > 0` on faces `{1,0,5}` and `{1,2,3}` via `Delta > 0`.) -/
def checkD2WingRootB (cfg : OxDebtCfg) (root : CBox6) : Bool :=
  cfg.lmMask 1 && checkDerivRootCoreB cfg root

end Kepler.Nli.OxCompact.Masters
