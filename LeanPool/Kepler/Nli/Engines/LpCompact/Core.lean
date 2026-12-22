/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.Core — Zero-Mathlib Shared LP Compact Engine Core.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Core`
(which itself imports ONLY `Kepler.OxIsland.PackedFastDefs`, pure `Init`).
Every generated LP certificate shard imports ONLY this module, eliminating
the ~5 GiB / 5 s Mathlib startup tax per shard.

Contents:
1. Seven pre-packed `2^-96` tag-7 LP constants (`pi/2`, `pi/4`, `pi`, `sol0`,
   `const1`, `25*const1/13`, `sqrt 8`).
2. Pure-`Int` root evaluators on `SymK2`:
   - `pEvalRoot`: runs `SymK2.pFuseNodesSymK2S lpLit7P`
   - `pCheckQuadCert`: completing-the-square signed-Hessian leaf checker (pure `Int`)
   - `pCheckMonoDir`: `pPB` whole-box coordinate monotonicity checker
   - `pCheckConcave`: diagonal Hessian concavity checker (`e[k,k].hi <= 0`)
3. Generic recursive cover tree `LpTree` (`k2t / quad / bisect / monoPin /
   concaveSplit / symPrune`) + `checkLpTree` parameterized by ANY DAG builder
   `mkNodes : Nat → List QR → List (NNode 6)` (covers W0 and W1–W3 without
   touching `CoreSound`).
4. Four parametric DAG builders:
   - `mkCleanDerivNodes` (0-`atan`, 0-`sqrt` clean-slot `num1`)
   - `mkDirtyDerivNodes` (1-`atan`, 1-`sqrt` dirty-slot `y1/y2/y3` derivative)
   - `mkEulerTaumNodes` (Euler-factored `taum + a*dihY + affine`)
   - `mkCosElimNodes` (0-`atan`, 0-`inv`, 0-`Delta` `-sin(L - pi/2)` cosine elimination)

Soundness & Mathlib/SphereKit bridges live in `CoreSound.lean` and `Bridges.lean`
(compiled ONCE for the entire LP family).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 qrMid qrRad boxSubB boxValidB
  boxSplitLeft boxSplitRight pPi2 pPi4 pCst6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.OxCompact.SymK2 (pFuseNodesSymK2S)


/-! ## 1. Seven pre-packed `2^-96` LP constants (tag-7 literals) -/

/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pPi`. -/
def pPi : PQI := ⟨⟨248902613304308268978886080462⟩, ⟨248902613320153901482531229607⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pSol0`. -/
def pSol0 : PQI := ⟨⟨43677344783738257600375648653⟩, ⟨43677345116496540160285866547⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pConst1`. -/
def pConst1 : PQI := ⟨⟨13902930616364222288292188872⟩, ⟨13902930790666179819673731579⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pRhoSlope`. -/
def pRhoSlope : PQI := ⟨⟨26736405038783027094186302071⟩, ⟨26736405359352361574978929566⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pSqrt8`. -/
def pSqrt8 : PQI := ⟨⟨224091083891206682339687358501⟩, ⟨224091083907131543005054490359⟩⟩

/-- Interpret a code-seven literal of the LP checker as a fixed-point constant jet. -/
def lpLit7P (nd : NNode 6) : Option (PJet 6) :=
  match nd.a with
  | 0 => some (pCst6 pPi2)
  | 1 => some (pCst6 pPi4)
  | 2 => some (pCst6 pPi)
  | 3 => some (pCst6 pSol0)
  | 4 => some (pCst6 pConst1)
  | 5 => some (pCst6 pRhoSlope)
  | 6 => some (pCst6 pSqrt8)
  | _ => none

/-! ## 2. Pure-`Int` root evaluators (`K2T`, `QuadCert`, `MonoPin`, `ConcaveSplit`) -/

/-- Compute each box radius and round it upwards for packed jet evaluation. -/
def wpOfBox (b : CBox6) : Fin 6 → PInt :=
  fun i => packQRup (qrRad (b.lo i) (b.hi i))

/-- Pair the six-coordinate rational box with its ordered evaluation nodes. -/
def mkLpCert (b : CBox6) (nodes : List (NNode 6)) : NLICert 6 :=
  ⟨b.lo, b.hi, fun i => qrMid (b.lo i) (b.hi i), fun i => qrRad (b.lo i) (b.hi i), nodes⟩

/-- Evaluate the compiled LP expression and read its root jet. -/
noncomputable def pEvalRoot (wp : Fin 6 → PInt) (cert : NLICert 6) : Option (PJet 6) :=
  match pFuseNodesSymK2S lpLit7P wp cert cert.nodes [] with
  | some (root :: _) => some root
  | _ => none

/-- Exact floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` is Euclidean floor). -/
def pFloorDiv (a b : Int) : Int := a.ediv b

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`. -/
def pCeilDiv (a b : Int) : Int := (a + b - 1).ediv b

/-- Packed interval absolute-value upper bound (`pS`-scaled integer). -/
def pIabsN (I : PQI) : Int := max (-I.lo.n) I.hi.n

/-- Symmetric Hessian entry accessor on a packed jet. -/
def pSymE (root : PJet 6) (i j : Fin 6) : PQI :=
  if j ≤ i then root.e i j else root.e j i

/-- Completing-the-square signed-Hessian cost for coordinate `i` (`pS`-scaled integer).
For every `δ_i ∈ [-w_i, w_i]`, `-G_i |δ_i| + (1/2) d_i δ_i^2 ≥ -cost_i / pS`. -/
def pQuadCostCoord (wp : Fin 6 → PInt) (root : PJet 6) (i : Fin 6) : Int :=
  let wi := (wp i).n
  if wi ≤ 0 then 0
  else
    let Gi := pIabsN (root.g i)
    let off := (List.finRange 6).foldl (fun acc j =>
      if j = i then acc
      else
        let wj := (wp j).n
        if wj ≤ 0 then acc
        else
          let Mij := pIabsN (pSymE root i j)
          acc + pCeilDiv (Mij * wj) wi) 0
    let di := (root.e i i).lo.n - off
    if 0 < di && Gi * (pS : Int) ≤ di * wi then
      pCeilDiv (Gi * Gi) (2 * di)
    else
      pCeilDiv (Gi * wi) (pS : Int) -
        pFloorDiv (di * wi * wi) (2 * (pS : Int) * (pS : Int))

/-- Pure-`Int` completing-the-square signed-Hessian positivity certificate. -/
def pCheckQuadCert (wp : Fin 6 → PInt) (root : PJet 6) : Bool :=
  let tot := (List.finRange 6).foldl (fun acc i => acc + pQuadCostCoord wp root i) 0
  decide (tot < root.v.lo.n)

/-- Whole-box coordinate monotonicity test via `pPB`:
- `toHi = false`: `∂f/∂x_dim ≥ 0` on box (minimum attained at `lo[dim]`)
- `toHi = true`:  `∂f/∂x_dim ≤ 0` on box (minimum attained at `hi[dim]`). -/
def pCheckMonoDir (wp : Fin 6 → PInt) (root : PJet 6) (dim : Fin 6) (toHi : Bool) : Bool :=
  let pb := pPB wp root dim
  if toHi then decide (pb.hi.n ≤ 0) else decide (0 ≤ pb.lo.n)

/-- Whole-box diagonal concavity test: `∂²f/∂x_dim² ≤ 0` on box
(minimum attained at `{lo[dim], hi[dim]}`). -/
def pCheckConcave (root : PJet 6) (dim : Fin 6) : Bool :=
  decide ((root.e dim dim).hi.n ≤ 0)

/-! ## 3. Generic helper `boxPinFace` & `memSymPair` -/

/-- Pin coordinate `d` of box `b` to its lower (`toHi = false`) or upper (`toHi = true`) face. -/
def boxPinFace (b : CBox6) (d : Fin 6) (toHi : Bool) : CBox6 :=
  let v := if toHi then b.hi d else b.lo d
  ⟨fun i => if i = d then v else b.lo i, fun i => if i = d then v else b.hi i⟩

/-- Check that `(a, b)` is one of the allowed WLOG symmetry pairs `x a ≤ x b`. -/
def memSymPair (pairs : List (Fin 6 × Fin 6)) (a b : Fin 6) : Bool :=
  pairs.any (fun p => p.1 == a && p.2 == b)

/-! ## 4. Shared LP prelude & reusable DAG blocks -/

/-- 24-node lightweight LP prelude (ZERO `Delta`, ZERO `sqrt`):
- `0..5`: `y0..y5`
- `6..11`: `x0..x5 = y_i^2`
- `12..16`: `0, 1, 2, 3, 4`
- `17..23`: tag-7 constants `pi/2, pi/4, pi, sol0, const1, rhoSlope, sqrt8`. -/
def lpPreludeNodes : List (NNode 6) := [
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
  mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
  mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
  mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5, mk7 6
]

/-- 27-node Euler `Delta`, `sqrt(Delta)`, `S = sum x_i`, and `2*sqrt(Delta)` block
appended at `base = 24`:
- `base+1`: `a1 = x1+x2-x3`
- `base+5`: `a2 = x0+x2-x4`
- `base+9`: `a3 = x0+x1-x5`
- `base+20`: `Delta`
- `base+21`: `sqrt(Delta)`
- `base+25`: `S = x0+x1+x2+x3+x4+x5`
- `base+26`: `2*sqrt(Delta)`. -/
def lpDeltaBlock (s0 s1 s2 s3 : QR) (base : Nat) : List (NNode 6) := [
  mk2 2 7 8,                   -- base+0: x1+x2
  mk2 3 base 9,                -- base+1: a1 = x1+x2-x3
  mk2 4 (base+1) (base+1),     -- base+2: a1^2
  mk2 4 6 (base+2),            -- base+3: x0*a1^2
  mk2 2 6 8,                   -- base+4: x0+x2
  mk2 3 (base+4) 10,           -- base+5: a2 = x0+x2-x4
  mk2 4 (base+5) (base+5),     -- base+6: a2^2
  mk2 4 7 (base+6),            -- base+7: x1*a2^2
  mk2 2 6 7,                   -- base+8: x0+x1
  mk2 3 (base+8) 11,           -- base+9: a3 = x0+x1-x5
  mk2 4 (base+9) (base+9),     -- base+10: a3^2
  mk2 4 8 (base+10),           -- base+11: x2*a3^2
  mk2 4 6 16,                  -- base+12: x0*4
  mk2 4 7 8,                   -- base+13: x1*x2
  mk2 4 (base+12) (base+13),   -- base+14: 4*x0*x1*x2
  mk2 3 (base+14) (base+3),    -- base+15
  mk2 3 (base+15) (base+7),    -- base+16
  mk2 3 (base+16) (base+11),   -- base+17
  mk2 4 (base+1) (base+5),     -- base+18: a1*a2
  mk2 4 (base+18) (base+9),    -- base+19: a1*a2*a3
  mk2 2 (base+17) (base+19),   -- base+20: Delta
  mks (base+20) s0 s1 s2 s3,   -- base+21: sqrt(Delta)
  mk2 2 9 10,                  -- base+22: x3+x4
  mk2 2 (base+22) 11,          -- base+23: x3+x4+x5
  mk2 2 (base+8) 8,            -- base+24: x0+x1+x2
  mk2 2 (base+24) (base+23),   -- base+25: S
  mk2 4 (base+21) 14           -- base+26: 2*sqrt(Delta)
]

/-- Cyclic 3-slot permutation for `dih1/dih2/dih3` (also used by `CleanDeriv` / `DirtyDeriv`). -/
def cycPerm (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 2, 0, 4, 5, 3)
  | _ => (2, 0, 1, 5, 3, 4)

/-- 3-state Möbius dihedral block (`tag = 0` plain, `1` `shift_lo`, `2` `shift_hi`).
Assumes `lpPreludeNodes ++ lpDeltaBlock` sits at indices `0..50` (`S = 49`, `2*sqrt(Delta) = 50`). -/
def lpDihBlock (k tag base : Nat) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm k
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let core : List (NNode 6) := [
    mk2 3 x5 x3,               -- base+0: x5 - x3
    mk2 3 x2 x6,               -- base+1: x2 - x6
    mk2 4 base (base+1),       -- base+2: (x5-x3)*(x2-x6)
    mk2 4 x4 15,               -- base+3: x4*3
    mk2 4 x1 14,               -- base+4: x1*2
    mk2 3 49 (base+4),         -- base+5: S - 2*x1
    mk2 3 (base+5) (base+3),   -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),         -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7),   -- base+8: deltaX4
    mk2 3 12 (base+8),         -- base+9: -deltaX4
    mk2 4 i1 50,               -- base+10: y_{i1} * (2*sqrt(Delta))
    mk2 5 (base+10) 0,         -- base+11: inv(denom)
    mk2 4 (base+9) (base+11)   -- base+12: t = -deltaX4 / (2*y_{i1}*sqrt(Delta))
  ]
  if tag == 0 then
    core ++ [mk2 11 (base+12) 0, mk2 2 17 (base+13)]
  else if tag == 1 then
    core ++ [
      mk2 2 (base+12) 13,        -- base+13: t + 1
      mk2 3 13 (base+12),        -- base+14: 1 - t
      mk2 5 (base+14) 0,         -- base+15: inv(1 - t)
      mk2 4 (base+13) (base+15), -- base+16: u = (t+1)/(1-t)
      mk2 11 (base+16) 0,        -- base+17: atan(u)
      mk2 2 18 (base+17)         -- base+18: pi/4 + atan(u)
    ]
  else
    core ++ [
      mk2 3 (base+12) 13,        -- base+13: t - 1
      mk2 2 (base+12) 13,        -- base+14: t + 1
      mk2 5 (base+14) 0,         -- base+15: inv(t + 1)
      mk2 4 (base+13) (base+15), -- base+16: u = (t-1)/(t+1)
      mk2 11 (base+16) 0,        -- base+17: atan(u)
      mk2 4 18 15,               -- base+18: (pi/4) * 3
      mk2 2 (base+18) (base+17)  -- base+19: 3*pi/4 + atan(u)
    ]

/-- Helper: `xrr(ya, yb, yc) = 4 * (yc^2 - (ya - yb)^2) * inv(ya * yb)` (8 nodes, result at `base+7`). -/
def xrrBlock (ya yb yc base : Nat) : List (NNode 6) := [
  mk2 3 ya yb,                -- base+0: ya - yb
  mk2 4 base base,            -- base+1: (ya - yb)^2
  mk2 3 (6 + yc) (base+1),    -- base+2: yc^2 - (ya - yb)^2
  mk2 4 (base+2) 16,          -- base+3: (yc^2 - (ya - yb)^2) * 4
  mk2 4 ya yb,                -- base+4: ya * yb
  mk2 5 (base+4) 0,           -- base+5: inv(ya * yb)
  mk2 4 (base+3) (base+5)     -- base+6: xrr(ya, yb, yc)
]

/-- Helper: `rho(y_i) = 1 + (y_i - 2) * rhoSlope` (3 nodes, result at `base+2`). -/
def rhoBlock (yi base : Nat) : List (NNode 6) := [
  mk2 3 yi 14,                -- base+0: y_i - 2
  mk2 4 base 22,              -- base+1: (y_i - 2) * rhoSlope
  mk2 2 13 (base+1)           -- base+2: 1 + (y_i - 2) * rhoSlope
]

/-- Helper: `upsX(xa, xb, xc) = 4*(xa*xb) - (xa + xb - xc)^2` (6 nodes, result at `base+5`). -/
def upsBlock (xa xb xc base : Nat) : List (NNode 6) := [
  mk2 2 xa xb,                -- base+0: xa + xb
  mk2 3 base xc,              -- base+1: xa + xb - xc
  mk2 4 (base+1) (base+1),    -- base+2: (xa + xb - xc)^2
  mk2 4 xa xb,                -- base+3: xa * xb
  mk2 4 (base+3) 16,          -- base+4: (xa * xb) * 4
  mk2 3 (base+4) (base+2)     -- base+5: upsX(xa, xb, xc)
]

/-- Helper: `deltaX4` using `S` at index `idxS` (9 nodes, result at `base+8`). -/
def d4Block (x1 x2 x3 x4 x5 x6 idxS base : Nat) : List (NNode 6) := [
  mk2 3 x5 x3,                -- base+0: x5 - x3
  mk2 3 x2 x6,                -- base+1: x2 - x6
  mk2 4 base (base+1),        -- base+2: (x5 - x3)*(x2 - x6)
  mk2 4 x4 15,                -- base+3: x4 * 3
  mk2 4 x1 14,                -- base+4: x1 * 2
  mk2 3 idxS (base+4),        -- base+5: S - 2*x1
  mk2 3 (base+5) (base+3),    -- base+6: S - 2*x1 - 3*x4
  mk2 4 x1 (base+6),          -- base+7: x1 * (S - 2*x1 - 3*x4)
  mk2 2 (base+2) (base+7)     -- base+8: deltaX4
]

/-! ## 5. Parametric DAG Builder 1: `mkCleanDerivNodes` (0-`atan`, 0-`sqrt` `num1`) -/

/-- Builds `±num1(e1, e2, e3, u, v, w)` for clean slot `slot ∈ {0=y4, 1=y5, 2=y6}` of `taumCombo aDih`. -/
def mkCleanDerivNodes (slot : Fin 3) (negate : Bool) (aDih : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let p0 := lpPreludeNodes                    -- len 24
  let bu := xrrBlock i2 i3 i4 24              -- 24..30, u = 30
  let bv := xrrBlock i1 i3 i5 31              -- 31..37, v = 37
  let bw := xrrBlock i1 i2 i6 38              -- 38..44, w = 44
  let br1 := rhoBlock i1 45                   -- 45..47, r1 = 47
  let br2 := rhoBlock i2 48                   -- 48..50, r2 = 50
  let br3 := rhoBlock i3 51                   -- 51..53, r3 = 53
  -- Add `aDih` to whichever rotated rho corresponds to original slot 0:
  let ba : List (NNode 6) := [
    mkc aDih,                                 -- 54: aDih
    mk2 2 (if i1 == 0 then 47 else if i2 == 0 then 50 else 53) 54 -- 55: rho(y0) + aDih
  ]
  let e1 := if i1 == 0 then 55 else 47
  let e2 := if i2 == 0 then 55 else 50
  let e3 := if i3 == 0 then 55 else 53
  -- 56..73: N = 4 * (u * ((16 - u)*e1 - (8 - v)*e2 - (8 - w)*e3) - 8 * (v - w) * (e2 - e3))
  let body : List (NNode 6) := [
    mkc ⟨8, 0⟩,             -- 56: 8
    mkc ⟨16, 0⟩,            -- 57: 16
    mk2 3 57 30,            -- 58: 16 - u
    mk2 3 56 37,            -- 59: 8 - v
    mk2 3 56 44,            -- 60: 8 - w
    mk2 4 58 e1,            -- 61: (16 - u) * e1
    mk2 4 59 e2,            -- 62: (8 - v) * e2
    mk2 4 60 e3,            -- 63: (8 - w) * e3
    mk2 3 61 62,            -- 64
    mk2 3 64 63,            -- 65: (16 - u)*e1 - (8 - v)*e2 - (8 - w)*e3
    mk2 4 30 65,            -- 66: u * (...)
    mk2 3 37 44,            -- 67: v - w
    mk2 3 e2 e3,            -- 68: e2 - e3
    mk2 4 67 68,            -- 69: (v - w)*(e2 - e3)
    mk2 4 69 56,            -- 70: (v - w)*(e2 - e3) * 8
    mk2 3 66 70,            -- 71: inner
    mk2 4 71 16             -- 72: num1
  ]
  let tail : List (NNode 6) := if negate then [mk2 3 12 72] else []
  p0 ++ bu ++ bv ++ bw ++ br1 ++ br2 ++ br3 ++ ba ++ body ++ tail

/-! ## 6. Parametric DAG Builder 2: `mkDirtyDerivNodes` (1-`atan`, 1-`sqrt` dirty `y1/y2/y3`) -/

/-- Builds `± ∂(taum + aDih * dihY)/∂y_{kDirty+1}` for `kDirty ∈ {0=y1, 1=y2, 2=y3}`. -/
def mkDirtyDerivNodes (kDirty : Fin 3) (negate : Bool) (aDih : QR) (tag : Nat)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm kDirty.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                     -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50 (sqrtD = 45, S = 49, 2*sqrtD = 50)
  let bdih := lpDihBlock kDirty.val tag 51     -- 51..(51+len-1)
  let dihIdx := 51 + bdih.length - 1
  let b := 51 + bdih.length
  -- b+0: rhoSlope * dih_k
  let bAtan : List (NNode 6) := [mk2 4 dihIdx 22]
  let b1 := b + 1
  -- b1..b1+5: u126 = ups(x1, x2, x6); b1+6..b1+11: u135 = ups(x1, x3, x5)
  let bu1 := upsBlock x1 x2 x6 b1              -- res = b1+5
  let u126Idx := b1 + 5
  let bu2 := upsBlock x1 x3 x5 (b1 + 6)        -- res = b1+11
  let u135Idx := b1 + 11
  let b2 := b1 + 12
  -- b2+0: inv(u126), b2+1: inv(u135)
  let bInvU : List (NNode 6) := [mk2 5 u126Idx 0, mk2 5 u135Idx 0]
  let invU126 := b2; let invU135 := b2 + 1
  let b3 := b2 + 2
  -- d4_1, d4_2, d4_3 (9 nodes each)
  let bd41 := d4Block x1 x2 x3 x4 x5 x6 49 b3;        let d41 := b3 + 8
  let bd42 := d4Block x2 x3 x1 x5 x6 x4 49 (b3 + 9);  let d42 := b3 + 17
  let bd43 := d4Block x3 x1 x2 x6 x4 x5 49 (b3 + 18); let d43 := b3 + 26
  let b4 := b3 + 27
  -- Algebraic numerators g1_num, g2_num, g3_num (29 nodes):
  let bG : List (NNode 6) := [
    mk2 4 x1 15,                 -- b4+0: 3*x1
    mk2 4 x4 15,                 -- b4+1: 3*x4
    mk2 3 49 b4,                 -- b4+2: S - 3*x1
    mk2 3 (b4+2) (b4+1),         -- b4+3: dd4_1 = S - 3*x1 - 3*x4
    mk2 3 12 (b4+3),             -- b4+4: -dd4_1
    mk2 2 x2 x6,                 -- b4+5: x2 + x6
    mk2 3 (b4+5) x1,             -- b4+6: x2 + x6 - x1
    mk2 4 (b4+6) invU126,        -- b4+7: (x2+x6-x1)/u126
    mk2 2 x3 x5,                 -- b4+8: x3 + x5
    mk2 3 (b4+8) x1,             -- b4+9: x3 + x5 - x1
    mk2 4 (b4+9) invU135,        -- b4+10: (x3+x5-x1)/u135
    mk2 2 (b4+7) (b4+10),        -- b4+11
    mk2 4 d41 (b4+11),           -- b4+12
    mk2 2 (b4+4) (b4+12),        -- b4+13: g1_num
    mk2 5 i2 0,                  -- b4+14: inv(y2)
    mk2 4 i1 (b4+14),            -- b4+15: y1 / y2
    mk2 3 x2 x3,                 -- b4+16: x2 - x3
    mk2 2 (b4+16) x4,            -- b4+17: x2 - x3 + x4
    mk2 3 12 (b4+17),            -- b4+18: -(x2 - x3 + x4)
    mk2 4 d42 (b4+7),            -- b4+19: d4_2 * (x2+x6-x1)/u126
    mk2 2 (b4+18) (b4+19),       -- b4+20
    mk2 4 (b4+15) (b4+20),       -- b4+21: g2_num
    mk2 5 i3 0,                  -- b4+22: inv(y3)
    mk2 4 i1 (b4+22),            -- b4+23: y1 / y3
    mk2 3 x3 x2,                 -- b4+24: x3 - x2
    mk2 2 (b4+24) x4,            -- b4+25: x3 - x2 + x4
    mk2 3 12 (b4+25),            -- b4+26: -(x3 - x2 + x4)
    mk2 4 d43 (b4+10),           -- b4+27: d4_3 * (x3+x5-x1)/u135
    mk2 2 (b4+26) (b4+27),       -- b4+28
    mk2 4 (b4+23) (b4+28)        -- b4+29: g3_num
  ]
  let g1Idx := b4 + 13; let g2Idx := b4 + 21; let g3Idx := b4 + 29
  let b5 := b4 + 30
  let br1 := rhoBlock i1 b5;       let r1 := b5 + 2
  let br2 := rhoBlock i2 (b5 + 3); let r2 := b5 + 5
  let br3 := rhoBlock i3 (b5 + 6); let r3 := b5 + 8
  let b6 := b5 + 9
  let ba : List (NNode 6) := [
    mkc aDih,                                 -- b6+0: aDih
    mk2 2 (if i1 == 0 then r1 else if i2 == 0 then r2 else r3) b6 -- b6+1: rho(y0) + aDih
  ]
  let e1 := if i1 == 0 then b6 + 1 else r1
  let e2 := if i2 == 0 then b6 + 1 else r2
  let e3 := if i3 == 0 then b6 + 1 else r3
  let b7 := b6 + 2
  let bFin : List (NNode 6) := [
    mk2 4 e1 g1Idx,              -- b7+0: e1*g1_num
    mk2 4 e2 g2Idx,              -- b7+1: e2*g2_num
    mk2 2 b7 (b7+1),             -- b7+2
    mk2 4 e3 g3Idx,              -- b7+3: e3*g3_num
    mk2 2 (b7+2) (b7+3),         -- b7+4: num_sum
    mk2 5 45 0,                  -- b7+5: inv(sqrtD)
    mk2 4 (b7+4) (b7+5),         -- b7+6: alg
    mk2 2 b (b7+6)               -- b7+7: tot = rhoSlope*dih_k + alg
  ]
  let tail : List (NNode 6) := if negate then [mk2 3 12 (b7+7)] else []
  p0 ++ bd ++ bdih ++ bAtan ++ bu1 ++ bu2 ++ bInvU ++ bd41 ++ bd42 ++ bd43 ++
    bG ++ br1 ++ br2 ++ br3 ++ ba ++ bFin ++ tail

/-! ## 7. Parametric DAG Builder 3: `mkEulerTaumNodes` (Euler-factored `taumCombo + affine`) -/

/-- Structural-recursion helper for `appendAffineTerms` (reduces in kernel `decide` with zero `WellFounded.fix`). -/
def appendAffineAux (cy : Fin 6 → QR) : Nat → Nat → Nat → Nat → List (NNode 6)
  | 0, _, _, _ => []
  | fuel + 1, k, accIdx, base =>
      if h : k < 6 then
        let c := cy ⟨k, h⟩
        if c.n == 0 then
          appendAffineAux cy fuel (k + 1) accIdx base
        else
          let blk : List (NNode 6) := [
            mkc c,                   -- base+0: c_k
            mk2 4 k base,            -- base+1: y_k * c_k (const right)
            mk2 2 accIdx (base+1)    -- base+2: acc + c_k * y_k
          ]
          blk ++ appendAffineAux cy fuel (k + 1) (base + 2) (base + 3)
      else []

/-- Append `c_k * y_k` terms for nonzero `cy k` onto accumulator `accIdx`. -/
def appendAffineTerms (cy : Fin 6 → QR) (k : Nat) (accIdx base : Nat) : List (NNode 6) :=
  appendAffineAux cy (6 - k) k accIdx base

/-- Builds Euler-factored `taum + aDih * dihY + c0 + ∑ cy_k * y_k`:
`2 * atan(sqrt(Delta) / (2*eulerA)) + w1*dih1 + w2*dih2 + w3*dih3 - sol0 + c0 + ∑ cy_k * y_k`,
with per-dihedral Möbius tags `t0 = sig % 4`, `t1 = (sig / 4) % 4`, `t2 = (sig / 16) % 4`. -/
def mkEulerTaumNodes (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let p0 := lpPreludeNodes                     -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50 (a1=25, a2=29, a3=33, sqrtD=45, S=49, 2*sqrtD=50)
  -- 51..61: sol = 2 * atan(sqrtD * inv(2*eulerA))
  let bSol : List (NNode 6) := [
    mk2 4 1 2,                   -- 51: y1*y2
    mk2 4 0 51,                  -- 52: y0*y1*y2
    mk2 4 52 14,                 -- 53: 2*y0*y1*y2
    mk2 4 0 25,                  -- 54: y0*a1
    mk2 4 1 29,                  -- 55: y1*a2
    mk2 2 54 55,                 -- 56: y0*a1 + y1*a2
    mk2 4 2 33,                  -- 57: y2*a3
    mk2 2 56 57,                 -- 58: y0*a1 + y1*a2 + y2*a3
    mk2 2 53 58,                 -- 59: 2*eulerA
    mk2 5 59 0,                  -- 60: inv(2*eulerA)
    mk2 4 45 60,                 -- 61: sqrtD * inv(2*eulerA)
    mk2 11 61 0,                 -- 62: atan(...)
    mk2 4 62 14                  -- 63: sol = 2*atan(...)
  ]
  let b0 := 64
  let d0 := lpDihBlock 0 t0 b0;  let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lpDihBlock 1 t1 b1;  let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lpDihBlock 2 t2 b2;  let idx2 := b2 + d2.length - 1
  let b := b2 + d2.length
  -- Assemble taumCombo + c0:
  let bTail : List (NNode 6) := [
    mk2 3 0 14,                  -- b+0: y0 - 2
    mk2 4 b 22,                  -- b+1: (y0 - 2) * rhoSlope
    mkc aDih,                    -- b+2: aDih
    mk2 2 (b+1) (b+2),           -- b+3: w1 = (y0 - 2)*rhoSlope + aDih
    mk2 3 1 14,                  -- b+4: y1 - 2
    mk2 4 (b+4) 22,              -- b+5: w2 = (y1 - 2)*rhoSlope
    mk2 3 2 14,                  -- b+6: y2 - 2
    mk2 4 (b+6) 22,              -- b+7: w3 = (y2 - 2)*rhoSlope
    mk2 4 idx0 (b+3),            -- b+8: dih1 * w1
    mk2 4 idx1 (b+5),            -- b+9: dih2 * w2
    mk2 2 (b+8) (b+9),           -- b+10: dih1*w1 + dih2*w2
    mk2 4 idx2 (b+7),            -- b+11: dih3 * w3
    mk2 2 (b+10) (b+11),         -- b+12: weighted dih sum
    mk2 2 63 (b+12),             -- b+13: sol + weighted dih sum
    mk2 3 (b+13) 20,             -- b+14: taum + aDih*dih1
    mkc c0,                      -- b+15: c0
    mk2 2 (b+14) (b+15)          -- b+16: taum + aDih*dih1 + c0
  ]
  let bAff := appendAffineTerms cy 0 (b + 16) (b + 17)
  p0 ++ bd ++ bSol ++ d0 ++ d1 ++ d2 ++ bTail ++ bAff

/-! ## 8. Parametric DAG Builder 4: `mkCosElimNodes` (0-`atan`, 0-`inv`, 0-`Delta` `-sin(L - pi/2)`) -/

/-- Permutation for `dihY` (`0`), `dih2Y` (`1`), `dih3Y` (`2`). -/
def dihSlotPerm (slot : Fin 3) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match slot.val with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 0, 2, 4, 3, 5)
  | _ => (2, 0, 1, 5, 3, 4)

/-- Builds 0-`atan`, 0-`inv`, 0-`Delta` cosine-eliminated DAG for `±dih_slot(y) + affine > 0`:
- `negSign = false`: `cos_lb(L(y)) * sqrt(u126) * sqrt(u135) - deltaX4`
- `negSign = true`:  `deltaX4 - cos_ub(L(y)) * sqrt(u126) * sqrt(u135)`
where `cos(L) = -sin(L - pi/2)` is bounded by its degree-11 Horner Taylor polynomial `∓ remQ`. -/
def mkCosElimNodes (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (u0 u1 u2 u3 v0 v1 v2 v3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := dihSlotPerm dihSlot
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                     -- 0..23
  -- 24..25: Lc0 - pi/2, then append ∑ Ly_k * y_k
  let bT0 : List (NNode 6) := [
    mkc Lc0,                     -- 24: Lc0
    mk2 3 24 17                  -- 25: Lc0 - pi/2
  ]
  let bTAff := appendAffineTerms Ly 0 25 26
  let tIdx := 25 + bTAff.length
  let b := 26 + bTAff.length
  -- Degree-11 Horner polynomial for `-sin(t) = t * (-1 + t^2*(1/6 + ... + t^2*(1/39916800)))`:
  let bPoly : List (NNode 6) := [
    mk2 4 tIdx tIdx,             -- b+0: t2 = t*t
    mkc ⟨1, 39916799⟩,           -- b+1: 1/11!
    mk2 4 b (b+1),               -- b+2
    mkc ⟨-1, 362879⟩,            -- b+3: -1/9!
    mk2 2 (b+3) (b+2),           -- b+4
    mk2 4 b (b+4),               -- b+5
    mkc ⟨1, 5039⟩,               -- b+6: 1/7!
    mk2 2 (b+6) (b+5),           -- b+7
    mk2 4 b (b+7),               -- b+8
    mkc ⟨-1, 119⟩,               -- b+9: -1/5!
    mk2 2 (b+9) (b+8),           -- b+10
    mk2 4 b (b+10),              -- b+11
    mkc ⟨1, 5⟩,                  -- b+12: 1/3!
    mk2 2 (b+12) (b+11),         -- b+13
    mk2 4 b (b+13),              -- b+14
    mkc ⟨-1, 0⟩,                 -- b+15: -1
    mk2 2 (b+15) (b+14),         -- b+16
    mk2 4 tIdx (b+16),           -- b+17: -sin_poly11(t)
    mkc remQ,                    -- b+18: remQ
    if negSign then mk2 2 (b+17) (b+18) else mk2 3 (b+17) (b+18) -- b+19: cos_bnd
  ]
  let cosIdx := b + 19
  let b1 := b + 20
  let bu1 := upsBlock x1 x2 x6 b1;        let u1Idx := b1 + 5
  let bu2 := upsBlock x1 x3 x5 (b1 + 6);  let u2Idx := b1 + 11
  let b2 := b1 + 12
  let bSu : List (NNode 6) := [
    mks u1Idx u0 u1 u2 u3,       -- b2+0: sqrt(u126)
    mks u2Idx v0 v1 v2 v3,       -- b2+1: sqrt(u135)
    mk2 4 b2 (b2+1)              -- b2+2: su = sqrt(u126) * sqrt(u135)
  ]
  let suIdx := b2 + 2
  let b3 := b2 + 3
  -- S = x0+x1+x2+x3+x4+x5 (5 nodes), then d4Block (9 nodes)
  let bS : List (NNode 6) := [
    mk2 2 6 7,                   -- b3+0
    mk2 2 b3 8,                  -- b3+1
    mk2 2 9 10,                  -- b3+2
    mk2 2 (b3+2) 11,             -- b3+3
    mk2 2 (b3+1) (b3+3)          -- b3+4: S
  ]
  let idxS := b3 + 4
  let b4 := b3 + 5
  let bd4 := d4Block x1 x2 x3 x4 x5 x6 idxS b4
  let d4Idx := b4 + 8
  let b5 := b4 + 9
  let bRoot : List (NNode 6) := [
    mk2 4 cosIdx suIdx,          -- b5+0: cos_bnd * su
    if negSign then mk2 3 d4Idx b5 else mk2 3 b5 d4Idx -- b5+1: root!
  ]
  p0 ++ bT0 ++ bTAff ++ bPoly ++ bu1 ++ bu2 ++ bSu ++ bS ++ bd4 ++ bRoot

/-! ## 9. Standard `mkNodes` adapters for `checkLpTree` -/

/-- Adapt the clean dihedral-derivative formula to the checker evaluation interface. -/
def mkCleanDerivAdapter (slot : Fin 3) (negate : Bool) (aDih : QR) :
    Nat → List QR → List (NNode 6) :=
  fun _ _ => mkCleanDerivNodes slot negate aDih

/-- Adapt the derivative formula with a dihedral contribution to the checker evaluation
interface. -/
def mkDirtyDerivAdapter (kDirty : Fin 3) (negate : Bool) (aDih : QR) :
    Nat → List QR → List (NNode 6)
  | tag, [s0, s1, s2, s3] => mkDirtyDerivNodes kDirty negate aDih tag s0 s1 s2 s3
  | _, _ => []

/-- Adapt the Euler score expression to the checker evaluation interface. -/
def mkEulerTaumAdapter (aDih c0 : QR) (cy : Fin 6 → QR) :
    Nat → List QR → List (NNode 6)
  | sig, [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3
  | _, _ => []

/-- Adapt the cosine-elimination expression to the checker evaluation interface. -/
def mkCosElimAdapter (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [u0, u1, u2, u3, v0, v1, v2, v3] =>
      mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3
  | _, _ => []

/-! ## 10. Batch-composition lemmas (pure `Init`, zero Mathlib) for `< 500 MB` RSS cert shards -/

theorem cbox_ext {b1 b2 : CBox6}
    (h0 : b1.lo 0 = b2.lo 0) (h1 : b1.lo 1 = b2.lo 1) (h2 : b1.lo 2 = b2.lo 2)
    (h3 : b1.lo 3 = b2.lo 3) (h4 : b1.lo 4 = b2.lo 4) (h5 : b1.lo 5 = b2.lo 5)
    (g0 : b1.hi 0 = b2.hi 0) (g1 : b1.hi 1 = b2.hi 1) (g2 : b1.hi 2 = b2.hi 2)
    (g3 : b1.hi 3 = b2.hi 3) (g4 : b1.hi 4 = b2.hi 4) (g5 : b1.hi 5 = b2.hi 5) :
    b1 = b2 := by
  cases b1; cases b2; congr 1
  · funext ⟨i, hi⟩
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
    | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  · funext ⟨i, hi⟩
    match i with
    | 0 => exact g0 | 1 => exact g1 | 2 => exact g2
    | 3 => exact g3 | 4 => exact g4 | 5 => exact g5

/-- Single-step `monoPin` verifier (allows splitting deep `monoPin` chains into small `decide` batches). -/
noncomputable def checkMonoStep (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let wp := wpOfBox cur
    match pEvalRoot wp (mkLpCert cur (mkNodes tags sqrts)) with
    | some root => pCheckMonoDir wp root dim toHi
    | none => false
  else false

/-- Single-step `concaveSplit` verifier. -/
noncomputable def checkConcaveStep (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let wp := wpOfBox cur
    match pEvalRoot wp (mkLpCert cur (mkNodes tags sqrts)) with
    | some root => pCheckConcave root dim
    | none => false
  else false

end Kepler.Nli.Engines.LpCompact
