/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.OxCompact.Masters.PJet2Core — Zero-Mathlib 2-Variable (`PJet 2`) Ox Corner Checker.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Core` (pure `Init`).
Used by ALL 2D/1D Master Corner Polynomial shards (`MasterM1..M4`, 3,046 leaves total).
Instantiating `OxCompact.Core.SymK2` at `n = 2` reduces the symmetric Hessian from 21 to 3
entries (~7x faster kernel reduction under `by decide +kernel`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact


/-! ## 1. Pure-`Init` 2D box, 2D polynomial, and corner configuration -/

/-- Pure-`Init` 2-element vector constructor. -/
def vec2 {α : Type} (a0 a1 : α) : Fin 2 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1

/-- Pure-`Init` 2D rational box (`(y1, y4)` endpoints). -/
structure CBox2 where
  /-- Lower endpoint of the interval. -/
  lo : Fin 2 → QR
  /-- Upper endpoint of the interval. -/
  hi : Fin 2 → QR

/-- Exact rational degree <= 5 polynomial in centered coordinates `(u1 = y1 - m1, u4 = y4 - m4)`.
Degree 4 and 5 coefficients default to `dZero` so existing degree-3 literals stay valid. -/
structure Poly2D where
  /-- Expansion center for the polynomial in the first variable edge length. -/
  m1  : QR
  /-- Expansion center for the polynomial in the second variable edge length. -/
  m4  : QR
  /-- Coefficient or derivative enclosure at bidegree (0, 0). -/
  c00 : QR
  /-- Coefficient or derivative enclosure at bidegree (1, 0). -/
  c10 : QR
  /-- Coefficient or derivative enclosure at bidegree (0, 1). -/
  c01 : QR
  /-- Coefficient or derivative enclosure at bidegree (2, 0). -/
  c20 : QR
  /-- Coefficient or derivative enclosure at bidegree (1, 1). -/
  c11 : QR
  /-- Coefficient or derivative enclosure at bidegree (0, 2). -/
  c02 : QR
  /-- Coefficient or derivative enclosure at bidegree (3, 0). -/
  c30 : QR
  /-- Coefficient or derivative enclosure at bidegree (2, 1). -/
  c21 : QR
  /-- Coefficient or derivative enclosure at bidegree (1, 2). -/
  c12 : QR
  /-- Coefficient or derivative enclosure at bidegree (0, 3). -/
  c03 : QR
  /-- Coefficient or derivative enclosure at bidegree (4, 0). -/
  c40 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (3, 1). -/
  c31 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (2, 2). -/
  c22 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (1, 3). -/
  c13 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (0, 4). -/
  c04 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (5, 0). -/
  c50 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (4, 1). -/
  c41 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (3, 2). -/
  c32 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (2, 3). -/
  c23 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (1, 4). -/
  c14 : QR := dZero
  /-- Coefficient or derivative enclosure at bidegree (0, 5). -/
  c05 : QR := dZero

/-- Configuration for a single 2D corner master certificate:
`g*gamma4fgcy(y1, w2, w3, y4, w5, w6) + cB*dihY(...) - P(y1 - m1, y4 - m4) > 0`. -/
structure Poly2DCfg where
  /-- Whether to use the half-weight gamma-four formula. -/
  gHalf : Bool
  /-- Whether the edge at axis zero uses the affine dihedral weighting branch. -/
  lm0   : Bool
  /-- Whether the edge at axis three uses the affine dihedral weighting branch. -/
  lm3   : Bool
  /-- Additional coefficient on the first dihedral term. -/
  cB    : QR
  /-- Fixed wing edge length at position 2 of the tetrahedron. -/
  w2    : QR
  /-- Fixed wing edge length at position 3 of the tetrahedron. -/
  w3    : QR
  /-- Fixed wing edge length at position 5 of the tetrahedron. -/
  w5    : QR
  /-- Fixed wing edge length at position 6 of the tetrahedron. -/
  w6    : QR
  /-- Polynomial lower bound checked against the geometric target. -/
  poly  : Poly2D

/-- Compact 2D leaf payload: `(lo0, lo1, hi0, hi1)`, 6-bit dihedral sig, and `sqrt(Delta)` witness. -/
structure Leaf2D where
  /-- Lower endpoint of the first variable edge in the leaf box. -/
  lo0 : QR
  /-- Lower endpoint of the second variable edge in the leaf box. -/
  lo1 : QR
  /-- Upper endpoint of the first variable edge in the leaf box. -/
  hi0 : QR
  /-- Upper endpoint of the second variable edge in the leaf box. -/
  hi1 : QR
  /-- Six bits selecting the arctangent branch for each dihedral angle. -/
  sig : Nat
  /-- Lower square-root enclosure endpoint for the center value. -/
  s0  : QR
  /-- Upper square-root enclosure endpoint for the center value. -/
  s1  : QR
  /-- Lower square-root enclosure endpoint over the entire box. -/
  s2  : QR
  /-- Upper square-root enclosure endpoint over the entire box. -/
  s3  : QR

/-! ## 2. Pre-packed `2^-96` tag-7 Ox constants lifted to `PJet 2` -/

/-- Lift a packed interval to a constant two-dimensional Taylor jet. -/
def pCst2 (v : PQI) : PJet 2 :=
  ⟨v, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

/-- Decode the OX table of fixed geometric constants as a Taylor jet. -/
def oxLit7P2 (nd : NNode 2) : Option (PJet 2) :=
  match nd.a with
  | 0 => some (pCst2 pPi2)
  | 1 => some (pCst2 pPi4)
  | 2 => some (pCst2 p8Mm1)
  | 3 => some (pCst2 p4Mm1Pi)
  | 4 => some (pCst2 pGchi0)
  | 5 => some (pCst2 pGchi1)
  | _ => none

/-! ## 3. 2-variable (`NNode 2`) DAG builder for `g*gamma4 + cB*dihY - P(y1, y4)` -/

/-- Build a binary arithmetic node with two predecessor indices. -/
def mk2_2 (op a b : Nat) : NNode 2 :=
  ⟨op, a, b, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩
/-- Build a node containing a rational constant. -/
def mkc_2 (q : QR) : NNode 2 :=
  ⟨0, 0, 0, q, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩
/-- Build a square-root node with its input and witness bounds. -/
def mks_2 (a : Nat) (p0 p1 p2 p3 : QR) : NNode 2 :=
  ⟨6, a, 0, p0, p1, p2, p3, 0, 0, dZeroJet 2⟩
/-- Build a literal-table node with its geometric constant index. -/
def mk7_2 (a : Nat) : NNode 2 :=
  ⟨7, a, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩

/-- 50-node 2D prelude: `y0 = var 0`, `y1 = const w2`, `y2 = const w3`, `y3 = var 1`,
`y4 = const w5`, `y5 = const w6`, followed by `x0..x5`, `0..4`, `Delta`, `sqrt(Delta)`,
`S`, 6 tag-7 Ox constants, and `2*sqrt(Delta)`. -/
def prelude2DNodes (w2 w3 w5 w6 s0 s1 s2 s3 : QR) : List (NNode 2) := [
  -- 0..5: y0..y5 (only y0 = var 0 and y3 = var 1 are variables!)
  mk2_2 1 0 0, mkc_2 w2, mkc_2 w3, mk2_2 1 1 0, mkc_2 w5, mkc_2 w6,
  -- 6..11: x0..x5 = y_i * y_i
  mk2_2 4 0 0, mk2_2 4 1 1, mk2_2 4 2 2, mk2_2 4 3 3, mk2_2 4 4 4, mk2_2 4 5 5,
  -- 12..16: 0, 1, 2, 3, 4
  mkc_2 ⟨0, 0⟩, mkc_2 ⟨1, 0⟩, mkc_2 ⟨2, 0⟩, mkc_2 ⟨3, 0⟩, mkc_2 ⟨4, 0⟩,
  -- 17..37: Euler Delta(x0..x5)
  mk2_2 2 7 8,       -- 17
  mk2_2 3 17 9,      -- 18: a1
  mk2_2 4 18 18,     -- 19
  mk2_2 4 6 19,      -- 20
  mk2_2 2 6 8,       -- 21
  mk2_2 3 21 10,     -- 22: a2
  mk2_2 4 22 22,     -- 23
  mk2_2 4 7 23,      -- 24
  mk2_2 2 6 7,       -- 25
  mk2_2 3 25 11,     -- 26: a3
  mk2_2 4 26 26,     -- 27
  mk2_2 4 8 27,      -- 28
  mk2_2 4 6 16,      -- 29
  mk2_2 4 7 8,       -- 30
  mk2_2 4 29 30,     -- 31
  mk2_2 3 31 20,     -- 32
  mk2_2 3 32 24,     -- 33
  mk2_2 3 33 28,     -- 34
  mk2_2 4 18 22,     -- 35
  mk2_2 4 35 26,     -- 36
  mk2_2 2 34 36,     -- 37: Delta
  -- 38: sqrt(Delta)
  mks_2 37 s0 s1 s2 s3,
  -- 39..42: S = sum x_i
  mk2_2 2 9 10,      -- 39
  mk2_2 2 39 11,     -- 40
  mk2_2 2 25 8,      -- 41
  mk2_2 2 41 40,     -- 42: S
  -- 43..48: tag-7 Ox constants
  mk7_2 0, mk7_2 1, mk7_2 2, mk7_2 3, mk7_2 4, mk7_2 5,
  -- 49: 2*sqrt(Delta)
  mk2_2 4 38 14
]

/-- 2D-lifted dihedral block `k` (15 nodes plain, 19 nodes shifted). -/
def dih2DNodes (k : Nat) (shifted : Bool) (base : Nat) : List (NNode 2) :=
  let (i1, i2, i3, i4, i5, i6) := dihPerm k
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let core : List (NNode 2) := [
    mk2_2 3 x5 x3,
    mk2_2 3 x2 x6,
    mk2_2 4 base (base+1),
    mk2_2 4 x4 15,
    mk2_2 4 x1 14,
    mk2_2 3 42 (base+4),
    mk2_2 3 (base+5) (base+3),
    mk2_2 4 x1 (base+6),
    mk2_2 2 (base+2) (base+7),
    mk2_2 3 12 (base+8),
    mk2_2 4 i1 49,
    mk2_2 5 (base+10) 0,
    mk2_2 4 (base+9) (base+11)
  ]
  if !shifted then
    core ++ [mk2_2 11 (base+12) 0, mk2_2 2 43 (base+13)]
  else
    core ++ [
      mk2_2 2 (base+12) 13,
      mk2_2 3 13 (base+12),
      mk2_2 5 (base+14) 0,
      mk2_2 4 (base+13) (base+15),
      mk2_2 11 (base+16) 0,
      mk2_2 2 44 (base+17)
    ]

/-- 2D-lifted dihedral weight-and-accumulate block for axis `k`. -/
def dihAcc2DBlock (isLin isZeroAxis : Bool) (k negGIdx bIdx accIdx di curBase : Nat) :
    List (NNode 2) :=
  let blk : List (NNode 2) :=
    if !isLin then
      [mk2_2 4 46 negGIdx]
    else
      [mk2_2 4 k 48, mk2_2 2 47 curBase, mk2_2 4 (curBase+1) negGIdx]
  let wIdx := curBase + blk.length - 1
  let cur2 := curBase + blk.length
  let blkB : List (NNode 2) :=
    if isZeroAxis then [mk2_2 2 wIdx bIdx] else []
  let wIdx2 := if isZeroAxis then cur2 else wIdx
  let cur3 := cur2 + blkB.length
  blk ++ blkB ++ [mk2_2 4 di wIdx2, mk2_2 2 accIdx cur3]

/-- Helper: append one polynomial monomial term `acc + mon * c` (omits if `c.n == 0`). -/
def polyTermNodes (c : QR) (monIdx accIdx curBase : Nat) : List (NNode 2) × Nat :=
  if c.n == 0 then ([], accIdx)
  else
    ([mkc_2 c, mk2_2 4 monIdx curBase, mk2_2 2 accIdx (curBase + 1)], curBase + 2)

/-- Fold a list of `(coeff, monIdx)` polynomial terms onto `accIdx`, skipping zero coeffs. -/
def polyTermsNodes : List (QR × Nat) → Nat → Nat → List (NNode 2) × Nat
  | [], accIdx, _ => ([], accIdx)
  | (c, m) :: rest, accIdx, curBase =>
      let (t, a') := polyTermNodes c m accIdx curBase
      let (tr, aFinal) := polyTermsNodes rest a' (curBase + t.length)
      (t ++ tr, aFinal)

/-- Append exact degree <= 5 centered polynomial subtraction `accOx - P(y0 - m1, y3 - m4)`.
Evaluates all degree 1..5 monomials compactly and skips zero-coefficient terms for speed. -/
def poly2DSubTail (p : Poly2D) (accOx base : Nat) : List (NNode 2) :=
  let setup : List (NNode 2) := [
    mkc_2 p.m1,                  -- base+0:  m1
    mk2_2 3 0 base,              -- base+1:  u1 = y0 - m1
    mkc_2 p.m4,                  -- base+2:  m4
    mk2_2 3 3 (base+2),          -- base+3:  u4 = y3 - m4
    mk2_2 4 (base+1) (base+1),   -- base+4:  u1^2
    mk2_2 4 (base+1) (base+3),   -- base+5:  u1*u4
    mk2_2 4 (base+3) (base+3),   -- base+6:  u4^2
    mk2_2 4 (base+4) (base+1),   -- base+7:  u1^3
    mk2_2 4 (base+4) (base+3),   -- base+8:  u1^2*u4
    mk2_2 4 (base+1) (base+6),   -- base+9:  u1*u4^2
    mk2_2 4 (base+6) (base+3),   -- base+10: u4^3
    mk2_2 4 (base+7) (base+1),   -- base+11: u1^4
    mk2_2 4 (base+7) (base+3),   -- base+12: u1^3*u4
    mk2_2 4 (base+4) (base+6),   -- base+13: u1^2*u4^2
    mk2_2 4 (base+1) (base+10),  -- base+14: u1*u4^3
    mk2_2 4 (base+10) (base+3),  -- base+15: u4^4
    mk2_2 4 (base+11) (base+1),  -- base+16: u1^5
    mk2_2 4 (base+11) (base+3),  -- base+17: u1^4*u4
    mk2_2 4 (base+7) (base+6),   -- base+18: u1^3*u4^2
    mk2_2 4 (base+4) (base+10),  -- base+19: u1^2*u4^3
    mk2_2 4 (base+1) (base+15),  -- base+20: u1*u4^4
    mk2_2 4 (base+15) (base+3),  -- base+21: u4^5
    mkc_2 p.c00                  -- base+22: poly_acc0 = c00
  ]
  let terms : List (QR × Nat) := [
    (p.c10, base+1),  (p.c01, base+3),
    (p.c20, base+4),  (p.c11, base+5),  (p.c02, base+6),
    (p.c30, base+7),  (p.c21, base+8),  (p.c12, base+9),  (p.c03, base+10),
    (p.c40, base+11), (p.c31, base+12), (p.c22, base+13), (p.c13, base+14), (p.c04, base+15),
    (p.c50, base+16), (p.c41, base+17), (p.c32, base+18), (p.c23, base+19), (p.c14, base+20), (p.c05, base+21)
  ]
  let (ts, aFinal) := polyTermsNodes terms (base + 22) (base + 23)
  setup ++ ts ++ [mk2_2 3 accOx aFinal]

/-- Full 2-variable (`NNode 2`) DAG for `g*gamma4 + cB*dihY - P(y1, y4)` at fixed wing corner. -/
def mkOxCorner2DNodes (cfg : Poly2DCfg) (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 2) :=
  let n0 := prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3
  let b0 := 50
  let d0 := dih2DNodes 0 (sigBit sig 0) b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := dih2DNodes 1 (sigBit sig 1) b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := dih2DNodes 2 (sigBit sig 2) b2; let idx2 := b2 + d2.length - 1
  let b3 := b2 + d2.length
  let d3 := dih2DNodes 3 (sigBit sig 3) b3; let idx3 := b3 + d3.length - 1
  let b4 := b3 + d3.length
  let d4 := dih2DNodes 4 (sigBit sig 4) b4; let idx4 := b4 + d4.length - 1
  let b5 := b4 + d4.length
  let d5 := dih2DNodes 5 (sigBit sig 5) b5; let idx5 := b5 + d5.length - 1
  let base := b5 + d5.length
  let cVol : QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let tHead : List (NNode 2) := [
    mkc_2 cVol,
    mk2_2 4 38 base,
    mkc_2 cG,
    mk2_2 4 45 (base+2),
    mk2_2 2 (base+1) (base+3),
    mkc_2 cNegG,
    mkc_2 cfg.cB
  ]
  let negGIdx := base + 5
  let bIdx := base + 6
  let a0 := dihAcc2DBlock cfg.lm0 true  0 negGIdx bIdx (base + 4) idx0 (base + 7)
  let c1 := base + 7 + a0.length
  let a1 := dihAcc2DBlock true    false 1 negGIdx bIdx (c1 - 1) idx1 c1
  let c2 := c1 + a1.length
  let a2 := dihAcc2DBlock true    false 2 negGIdx bIdx (c2 - 1) idx2 c2
  let c3 := c2 + a2.length
  let a3 := dihAcc2DBlock cfg.lm3 false 3 negGIdx bIdx (c3 - 1) idx3 c3
  let c4 := c3 + a3.length
  let a4 := dihAcc2DBlock true    false 4 negGIdx bIdx (c4 - 1) idx4 c4
  let c5 := c4 + a4.length
  let a5 := dihAcc2DBlock true    false 5 negGIdx bIdx (c5 - 1) idx5 c5
  let c6 := c5 + a5.length
  let tail := poly2DSubTail cfg.poly (c6 - 1) c6
  n0 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ tail

/-! ## 4. 2D leaf checker, root-box checker, and 2D cover tree checker -/

/-- Assemble the coordinate box from the stored leaf endpoints. -/
def leaf2DBox (lf : Leaf2D) : CBox2 :=
  ⟨vec2 lf.lo0 lf.lo1, vec2 lf.hi0 lf.hi1⟩

/-- Check containment of one rational coordinate box in another. -/
def box2SubB (bSub bSup : CBox2) : Bool :=
  (bSup.lo 0).le (bSub.lo 0) && (bSub.hi 0).le (bSup.hi 0) &&
  (bSup.lo 1).le (bSub.lo 1) && (bSub.hi 1).le (bSup.hi 1)

/-- Check the ordering of rational endpoints on both coordinates. -/
def box2ValidB (b : CBox2) : Bool :=
  (b.lo 0).le (b.hi 0) && (b.lo 1).le (b.hi 1)

/-- Assemble the geometric expression certificate for the fixed sides and leaf witness. -/
def mkOxCorner2DCert (cfg : Poly2DCfg) (lf : Leaf2D) : NLICert 2 :=
  let lo := vec2 lf.lo0 lf.lo1
  let hi := vec2 lf.hi0 lf.hi1
  ⟨lo, hi, fun i => qrMid (lo i) (hi i), fun i => qrRad (lo i) (hi i),
   mkOxCorner2DNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3⟩

/-- Extract the widths used by the two-variable Taylor checker. -/
def wpOfLeaf2D (lf : Leaf2D) : Fin 2 → PInt :=
  let lo := vec2 lf.lo0 lf.lo1
  let hi := vec2 lf.hi0 lf.hi1
  fun i => packQRup (qrRad (lo i) (hi i))

/-- Verify one Taylor leaf and its coverage bounds. -/
noncomputable def checkLeaf2D (cfg : Poly2DCfg) (root : CBox2) (lf : Leaf2D) : Bool :=
  let b := leaf2DBox lf
  box2SubB b root &&
  box2ValidB b &&
  SymK2.pCheckFuseSymK2S oxLit7P2 (wpOfLeaf2D lf) (mkOxCorner2DCert cfg lf)

/-- Verify all Taylor leaves over the common root box. -/
noncomputable def checkLeaf2DBatch (cfg : Poly2DCfg) (root : CBox2) (leaves : List Leaf2D) : Bool :=
  leaves.all (checkLeaf2D cfg root)

/-- Embed a 2D `(y1, y4)` box + fixed wing corner into a 6D `CBox6`. -/
def embedCornerBox6 (cfg : Poly2DCfg) (root : CBox2) : CBox6 :=
  ⟨vec6 (root.lo 0) cfg.w2 cfg.w3 (root.lo 1) cfg.w5 cfg.w6,
   vec6 (root.hi 0) cfg.w2 cfg.w3 (root.hi 1) cfg.w5 cfg.w6⟩

/-- Associated `OxDebtCfg` for root-box checking (`checkOxRootB`). -/
def cornerOxCfg (cfg : Poly2DCfg) : OxDebtCfg :=
  ⟨cfg.gHalf, false, vec6 cfg.lm0 true true cfg.lm3 true true, cfg.cB, dZero, dZero, dZero⟩

/-- Pure-data 2D binary cover tree (internal nodes store ONLY `(dim : Fin 2, cut : QR)`). -/
inductive Tree2D where
  | cert (idx : Nat) : Tree2D
  | node (dim : Fin 2) (cut : QR) (l r : Tree2D) : Tree2D

/-- Lower half of the box along the indicated splitting coordinate. -/
def box2SplitLeft (b : CBox2) (d : Fin 2) (c : QR) : CBox2 :=
  ⟨b.lo, fun i => if i = d then c else b.hi i⟩

/-- Upper half of the box along the indicated splitting coordinate. -/
def box2SplitRight (b : CBox2) (d : Fin 2) (c : QR) : CBox2 :=
  ⟨fun i => if i = d then c else b.lo i, b.hi⟩

/-- Check all root-box analytic side-conditions (`Delta >= 50`, `lmMask`, `t_k < 1` on all 6 dihedrals),
with automatic 2x2 midpoint-quadrant refinement for tight wide corners like `H_HH_neg c0`. -/
def checkCornerRoot2DB (cfg : Poly2DCfg) (root : CBox2) : Bool :=
  let c := cornerOxCfg cfg
  checkOxRootB c (embedCornerBox6 cfg root) ||
  let m0 := qrMid (root.lo 0) (root.hi 0)
  let m1 := qrMid (root.lo 1) (root.hi 1)
  let bL := box2SplitLeft root 0 m0
  let bR := box2SplitRight root 0 m0
  checkOxRootB c (embedCornerBox6 cfg (box2SplitLeft bL 1 m1)) &&
  checkOxRootB c (embedCornerBox6 cfg (box2SplitRight bL 1 m1)) &&
  checkOxRootB c (embedCornerBox6 cfg (box2SplitLeft bR 1 m1)) &&
  checkOxRootB c (embedCornerBox6 cfg (box2SplitRight bR 1 m1))

/-- Check the two-variable bisection tree against its certified leaves. -/
def checkTree2D (certBoxes : Array CBox2) : CBox2 → Tree2D → Bool
  | cur, .cert idx =>
      match certBoxes[idx]? with
      | some cb => box2SubB cur cb
      | none => false
  | cur, .node d c l r =>
      checkTree2D certBoxes (box2SplitLeft cur d c) l &&
      checkTree2D certBoxes (box2SplitRight cur d c) r

theorem checkLeaf2DBatch_append {cfg : Poly2DCfg} {root : CBox2} {l1 l2 : List Leaf2D}
    (h1 : checkLeaf2DBatch cfg root l1 = true) (h2 : checkLeaf2DBatch cfg root l2 = true) :
    checkLeaf2DBatch cfg root (l1 ++ l2) = true := by
  unfold checkLeaf2DBatch at *; rw [List.all_append, h1, h2]; rfl

theorem oxForallMem_nil {α : Type} {P : α → Prop} : ∀ b ∈ ([] : List α), P b :=
  fun _ h => nomatch h

theorem oxForallMem_cons {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b :=
  fun _ h => by cases h with | head => exact ha | tail _ h' => exact hl _ h'

end Kepler.Nli.OxCompact.Masters
