/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Core, Y4MonoCore
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.PackedFastDefs

@[expose] public section

/-! ### Section: `Core` -/
section
namespace Kepler.Nli.Engines.OxCompact

open OxI


/-! ## 1. Domain & compact leaf structures (`vec6`, `CBox6`, `qrMid`, `qrRad` re-exported from `BoxQRCore`) -/

/-- Parameter tuple characterizing ANY of the 103 open Ox `gamma4fgcy` debts. -/
structure OxDebtCfg where
  /-- Whether the gamma-four coefficient uses the half-weight branch. -/
  gHalf : Bool           -- false => gcoef = 1 (n=2,3,4), true => gcoef = 1/2 (n=1)
  /-- Whether the geometric target includes the Flyspeck bump contribution. -/
  hasBump : Bool         -- true => + (bump (y0/2) - bump (y3/2)) (n=1)
  /-- Flags selecting the affine edge-weight branch at each of the six edges. -/
  lmMask : Fin 6 → Bool  -- false => zero branch (y_i >= 2*h0), true => linear branch (y_i <= 2*h0)
  /-- Rational coefficient of the dihedral term in the certificate target. -/
  cB : QR                -- coefficient on `dihY`
  /-- Rational coefficient of the first edge length in the target. -/
  cA : QR                -- coefficient on `y0`
  /-- Rational coefficient of the sum of the four wing edge lengths. -/
  cBb : QR               -- coefficient on `y1 + y2 + y4 + y5`
  /-- Rational constant term of the configured geometric target. -/
  cC : QR                -- constant term

/-- Compact per-leaf payload: ONLY 16 rationals + 6-bit dihedral signature.
Midpoint `cq` and radius `wq` are derived on the fly from `(lo, hi)` with zero storage. -/
structure CompactLeaf where
  /-- Lower endpoint of the interval. -/
  lo : Fin 6 → QR
  /-- Upper endpoint of the interval. -/
  hi : Fin 6 → QR
  /-- Six bits selecting the arctangent branch for the corresponding dihedral angles. -/
  sig : Nat
  /-- Lower square-root enclosure endpoint for the center value. -/
  s0 : QR
  /-- Upper square-root enclosure endpoint for the center value. -/
  s1 : QR
  /-- Lower square-root enclosure endpoint over the entire box. -/
  s2 : QR
  /-- Upper square-root enclosure endpoint over the entire box. -/
  s3 : QR

/-! ## 2. Zero-Mathlib `SymK2` executable mirrors (tags `{0..7, 11}`) -/

namespace SymK2

/-- Sign-dispatched packed interval product (verbatim `Packed.PQI.mulS`). -/
def pMulS (I J : PQI) : PQI :=
  if 0 ≤ J.lo.n then
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.lo.n * J.lo.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.hi.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
  else if J.hi.n ≤ 0 then
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.lo.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.hi.n * J.hi.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
  else
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (min (I.lo.n * J.hi.n) (I.hi.n * J.lo.n))⟩,
          ⟨pCeil (max (I.lo.n * J.lo.n) (I.hi.n * J.hi.n))⟩⟩

/-- Exact zero test for a packed interval (verbatim `Packed.pqiZeroB`). -/
def pqiZeroB (I : PQI) : Bool := (I.lo.n == 0) && (I.hi.n == 0)

/-- Exact constant-jet test (verbatim `Packed.pjConstB`). -/
def pjConstB {n : Nat} (X : PJet n) : Bool :=
  ((List.finRange n).all (fun i => pqiZeroB (X.g i))) &&
  ((List.finRange n).all (fun i => (List.finRange n).all (fun j => pqiZeroB (X.e i j))))

/-- Scalar product jet for constant `B` (verbatim `Packed.pMulJetK`). -/
def pMulJetK {n : Nat} (A B : PJet n) : PJet n :=
  { v := pMulS A.v B.v
    g := fun i => pMulS B.v (A.g i)
    e := fun i j => if j ≤ i then pMulS B.v (A.e i j) else pMulS B.v (A.e j i) }

/-- Symmetric-Hessian `mulS` product jet (verbatim `Packed.pMulJetS`). -/
def pMulJetS {n : Nat} (w : Fin n → PInt) (A B : PJet n) : PJet n :=
  let VA := pVB w A
  let VB := pVB w B
  let PA : Fin n → PQI := fun i => pPB w A i
  let PB : Fin n → PQI := fun i => pPB w B i
  { v := pMulS A.v B.v
    g := fun i => (pMulS A.v (B.g i)).add (pMulS B.v (A.g i))
    e := fun i j =>
      if j ≤ i then
        (((pMulS VA (B.e i j)).add (pMulS (PB i) (PA j))).add
          (((pMulS VB (A.e i j)).add (pMulS (PA i) (PB j)))))
      else
        (((pMulS VA (B.e j i)).add (pMulS (PB j) (PA i))).add
          (((pMulS VB (A.e j i)).add (pMulS (PA j) (PB i))))) }

/-- Sign-dispatched `inv` jet (verbatim `Packed.pInvJetS`). -/
def pInvJetS {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pInv A.v
    g := fun i => pMulS (pInvFirst A.v) (A.g i)
    e := fun i j => (pMulS (pMulS (pInvSecond VB) (PA j)) (PA i)).add
      (pMulS (pInvFirst VB) (A.e i j)) }

/-- Sign-dispatched `sqrt` jet (verbatim `Packed.pSqrtJetS`). -/
def pSqrtJetS {n : Nat} (w : Fin n → PInt) (V1 V2 : QI) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := packQI V1
    g := fun i => pMulS (pSqFactor V1) (A.g i)
    e := fun i j => (pMulS (pMulS (pSqSecond V2 VB) (PA j)) (PA i)).add
      (pMulS (pSqFactor V2) (A.e i j)) }

/-- Sign-dispatched native `atan` jet (verbatim `Packed.pAtanNativeJetTS`). -/
def pAtanNativeJetTS {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  let CT : PQI := pCapTight VB
  { v := pAtanValueP A.v
    g := fun i => pMulS UFv (A.g i)
    e := fun i j => (pMulS (pMulS CT (PA j)) (PA i)).add (pMulS UFb (A.e i j)) }

/-- Packed half-pi lower bracket (verbatim `Packed.pHalfPiLoP`). -/
def pHalfPiLoP : PInt := ⟨124451306656115542615156257110⟩

/-- Packed half-pi upper bracket (verbatim `Packed.pHalfPiHiP`). -/
def pHalfPiHiP : PInt := ⟨124451306656115542615552397924⟩

/-- Rounded-down dyadic approximation of `-1/q` for `q.n < 0` (verbatim `Packed.pRecipNegLo`). -/
def pRecipNegLo (q : PInt) : PInt := ⟨(pS * pS / (-q.n).natAbs : Nat)⟩

/-- Rounded-up dyadic approximation of `-1/q` for `q.n < 0` (verbatim `Packed.pRecipNegHi`). -/
def pRecipNegHi (q : PInt) : PInt :=
  ⟨((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : Nat)⟩

/-- Rounded-down dyadic approximation of `1/q` for `q.n > 0` (verbatim `Packed.pRecipPosLo`). -/
def pRecipPosLo (q : PInt) : PInt := ⟨(pS * pS / q.n.natAbs : Nat)⟩

/-- Rounded-up dyadic approximation of `1/q` for `q.n > 0` (verbatim `Packed.pRecipPosHi`). -/
def pRecipPosHi (q : PInt) : PInt :=
  ⟨((pS * pS + q.n.natAbs - 1) / q.n.natAbs : Nat)⟩

/-- Packed branch-4 lower endpoint (verbatim `Packed.pAtanLoB4`). -/
def pAtanLoB4 (q : PInt) : PInt := PInt.sub (pAtanLoPoly (pRecipNegLo q)) pHalfPiHiP

/-- Packed branch-4 upper endpoint (verbatim `Packed.pAtanHiB4`). -/
def pAtanHiB4 (q : PInt) : PInt := PInt.sub (pAtanHiPoly (pRecipNegHi q)) pHalfPiLoP

/-- Endpoint-wise wide packed `atan` lower envelope (verbatim `Packed.pAtanLoPt`). -/
def pAtanLoPt (q : PInt) : PInt :=
  if dOne.le q.toQR = true then PInt.sub pHalfPiLoP (pAtanHiPoly (pRecipPosHi q))
  else if dZero.le q.toQR = true then pAtanLoPoly q
  else if (QR.neg dOne).le q.toQR = true then (pAtanHiPoly q.neg).neg
  else pAtanLoB4 q

/-- Endpoint-wise wide packed `atan` upper envelope (verbatim `Packed.pAtanHiPt`). -/
def pAtanHiPt (q : PInt) : PInt :=
  if dOne.le q.toQR = true then PInt.sub pHalfPiHiP (pAtanLoPoly (pRecipPosLo q))
  else if dZero.le q.toQR = true then pAtanHiPoly q
  else if (QR.neg dOne).le q.toQR = true then (pAtanLoPoly q.neg).neg
  else pAtanHiB4 q

/-- Endpoint-wise wide packed `atan` value bracket (verbatim `Packed.pAtanValuePX`). -/
def pAtanValuePX (V : PQI) : PQI := ⟨pAtanLoPt V.lo, pAtanHiPt V.hi⟩

/-- Wide tag-11 packed `atan` jet (verbatim `Packed.pAtanNativeJetSX`). -/
def pAtanNativeJetSX {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  { v := pAtanValuePX A.v
    g := (pAtanNativeJetTS w A).g
    e := (pAtanNativeJetTS w A).e }

/-- Tag-11 value-class guard (verbatim `Packed.pAtanClassOK`). -/
def pAtanClassOK (V : PQI) : Bool :=
  pAtanValOK V || PInt.lt V.hi pNegOne || PInt.lt pOne V.lo

/-- Symmetric fused rule on Ox tags `{0..7, 11}` (agrees with `Packed.pRuleSymK2` on all `nd.op ≠ 12`). -/
noncomputable def pRuleSymK2 {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 11 then
    match idxGetG pre nd.a with
    | some A => if pAtanClassOK A.v then some (pAtanNativeJetSX wp A) else none
    | none => none
  else if nd.op = 4 then
    match idxGetG pre nd.a, idxGetG pre nd.b with
    | some A, some B =>
      some (if pjConstB B then pMulJetK A B
            else if pjConstB A then pMulJetK B A
            else pMulJetS wp A B)
    | _, _ => none
  else if nd.op = 5 then
    match idxGetG pre nd.a with
    | some A =>
      if dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
      then some (pInvJetS wp A) else none
    | none => none
  else if nd.op = 6 then
    match idxGetG pre nd.a with
    | some A =>
      if dSqrtOK A.toJet.v ⟨nd.p0, nd.p1⟩
           && dSqrtOK (pVB wp A).toQI ⟨nd.p2, nd.p3⟩
      then
        (if pScaleTwoOK ⟨nd.p0, nd.p1⟩
             && pScaleTwoOK ⟨nd.p2, nd.p3⟩
             && pScaleTwoPOK (pVB wp A)
         then some (pSqrtJetS wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none)
      else none
    | none => none
  else pRuleXWith lit7 wp cert pre nd

/-- Static-wf SymK2 fused walk: skips redundant `pjWfB` on tag 11 (statically proved in `CoreSound`). -/
noncomputable def pFuseNodesSymK2S {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSymK2 lit7 wp cert pre nd with
        | some R => pFuseNodesSymK2S lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- Top-level static-wf SymK2 fused certificate checker. -/
noncomputable def pCheckFuseSymK2S {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSymK2S lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

end SymK2

/-- Exported alias for `SymK2.pCheckFuseSymK2S`. -/
noncomputable abbrev pCheckFuseSymK2S := @SymK2.pCheckFuseSymK2S

/-! ## 3. Six pre-packed `2^-96` Ox constants (tag-7 literals) -/

/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pPi2`. -/
def pPi2 : PQI := ⟨⟨124451306655252223495945759180⟩, ⟨124451306656916014908745310271⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pPi4`. -/
def pPi4 : PQI := ⟨⟨62225653327229970935401557902⟩, ⟨62225653328893762348201108992⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `p8Mm1`. -/
def p8Mm1 : PQI := ⟨⟨641482436764437969594622718926⟩, ⟨641482475239218249771670341104⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `p4Mm1Pi`. -/
def p4Mm1Pi : PQI := ⟨⟨102095100714315126907495758233⟩, ⟨102095106848159468761840774726⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pGchi0`. -/
def pGchi0 : PQI := ⟨⟨77246689473637395805984618552⟩, ⟨77246700829251472650463597161⟩⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `pGchi1`. -/
def pGchi1 : PQI := ⟨⟨9860478578138205273617914954⟩, ⟨9860480651856130921972687128⟩⟩

/-- Lift a packed interval to a constant Taylor enclosure in six variables. -/
def pCst6 (v : PQI) : PJet 6 := ⟨v, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

/-- Decode the fixed Flyspeck constants used by the OX certificate evaluator. -/
def oxLit7P (nd : NNode 6) : Option (PJet 6) :=
  match nd.a with
  | 0 => some (pCst6 pPi2)
  | 1 => some (pCst6 pPi4)
  | 2 => some (pCst6 p8Mm1)
  | 3 => some (pCst6 p4Mm1Pi)
  | 4 => some (pCst6 pGchi0)
  | 5 => some (pCst6 pGchi1)
  | _ => none

/-! ## 4. Parametric 6-dihedral factored DAG builder -/

/-- Build a binary arithmetic node with two predecessor indices. -/
def mk2 (op a b : Nat) : NNode 6 :=
  ⟨op, a, b, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
/-- Build a node containing a rational constant. -/
def mkc (q : QR) : NNode 6 :=
  ⟨0, 0, 0, q, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
/-- Build a square-root node with its input and witness bounds. -/
def mks (a : Nat) (p0 p1 p2 p3 : QR) : NNode 6 :=
  ⟨6, a, 0, p0, p1, p2, p3, 0, 0, dZeroJet 6⟩
/-- Build a literal-table node with its geometric constant index. -/
def mk7 (a : Nat) : NNode 6 :=
  ⟨7, a, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩

/-- The 6 canonical dihedral edge permutations of `vol4f_eq`. -/
def dihPerm (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 2, 0, 4, 5, 3)
  | 2 => (2, 0, 1, 5, 3, 4)
  | 3 => (3, 2, 4, 0, 5, 1)
  | 4 => (4, 0, 5, 1, 3, 2)
  | _ => (5, 0, 4, 2, 3, 1)

/-- 50-node prelude: `y0..y5`, `x0..x5`, small ints `0..4`, Euler `deltaX`,
`sqrt(deltaX)`, `S = sum x_i`, 6 tag-7 Ox constants, and `2*sqrt(deltaX)`.
Constants are placed on the RIGHT of `mul` so `pjConstB B` succeeds on the first check. -/
def preludeNodes (s0 s1 s2 s3 : QR) : List (NNode 6) := [
  -- 0..5: y0..y5
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
  -- 6..11: x0..x5 = y_i * y_i
  mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
  -- 12..16: 0, 1, 2, 3, 4
  mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
  -- 17..37: Euler Delta(x0..x5)
  mk2 2 7 8,       -- 17: x1+x2
  mk2 3 17 9,      -- 18: a1 = x1+x2-x3
  mk2 4 18 18,     -- 19: a1^2
  mk2 4 6 19,      -- 20: x0*a1^2
  mk2 2 6 8,       -- 21: x0+x2
  mk2 3 21 10,     -- 22: a2 = x0+x2-x4
  mk2 4 22 22,     -- 23: a2^2
  mk2 4 7 23,      -- 24: x1*a2^2
  mk2 2 6 7,       -- 25: x0+x1
  mk2 3 25 11,     -- 26: a3 = x0+x1-x5
  mk2 4 26 26,     -- 27: a3^2
  mk2 4 8 27,      -- 28: x2*a3^2
  mk2 4 6 16,      -- 29: x0*4 (const right)
  mk2 4 7 8,       -- 30: x1*x2
  mk2 4 29 30,     -- 31: 4*x0*x1*x2
  mk2 3 31 20,     -- 32
  mk2 3 32 24,     -- 33
  mk2 3 33 28,     -- 34
  mk2 4 18 22,     -- 35: a1*a2
  mk2 4 35 26,     -- 36: a1*a2*a3
  mk2 2 34 36,     -- 37: idxD = deltaX
  -- 38: sqrt(Delta) -- THE ONLY LEAF-DEPENDENT SQRT
  mks 37 s0 s1 s2 s3,
  -- 39..42: S = x0+x1+x2+x3+x4+x5
  mk2 2 9 10,      -- 39
  mk2 2 39 11,     -- 40
  mk2 2 25 8,      -- 41
  mk2 2 41 40,     -- 42: idxS
  -- 43..48: pre-packed tag-7 Ox constants
  mk7 0,           -- 43: pi/2
  mk7 1,           -- 44: pi/4
  mk7 2,           -- 45: 8*mm1
  mk7 3,           -- 46: 4*mm1/pi
  mk7 4,           -- 47: gchi0
  mk7 5,           -- 48: gchi1
  -- 49: 2*sqrt(Delta) (const right)
  mk2 4 38 14
]

/-- Dihedral block `k` (15 nodes if `plain`, 19 nodes if `shift_lo`),
evaluating `dihY (perm_k y)` using factored `deltaX4` and `2*y_{i1}*sqrt(Delta)`. -/
def dihNodes (k : Nat) (shifted : Bool) (base : Nat) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := dihPerm k
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let core : List (NNode 6) := [
    mk2 3 x5 x3,               -- base+0: x5 - x3
    mk2 3 x2 x6,               -- base+1: x2 - x6
    mk2 4 base (base+1),       -- base+2: (x5-x3)*(x2-x6)
    mk2 4 x4 15,               -- base+3: x4*3 (const right)
    mk2 4 x1 14,               -- base+4: x1*2 (const right)
    mk2 3 42 (base+4),         -- base+5: S - 2*x1
    mk2 3 (base+5) (base+3),   -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),         -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7),   -- base+8: deltaX4
    mk2 3 12 (base+8),         -- base+9: -deltaX4
    mk2 4 i1 49,               -- base+10: y_{i1} * (2*sqrt(Delta))
    mk2 5 (base+10) 0,         -- base+11: inv(denom)
    mk2 4 (base+9) (base+11)   -- base+12: t = -deltaX4 / (2*y_{i1}*sqrt(Delta))
  ]
  if !shifted then
    core ++ [mk2 11 (base+12) 0, mk2 2 43 (base+13)]
  else
    core ++ [
      mk2 2 (base+12) 13,        -- base+13: t + 1
      mk2 3 13 (base+12),        -- base+14: 1 - t
      mk2 5 (base+14) 0,         -- base+15: inv(1 - t)
      mk2 4 (base+13) (base+15), -- base+16: u = (t+1)/(1-t)
      mk2 11 (base+16) 0,        -- base+17: atan(u)
      mk2 2 44 (base+17)         -- base+18: pi/4 + atan(u)
    ]

/-- Read the bit choosing the arctangent form for one dihedral angle. -/
def sigBit (sig k : Nat) : Bool := (sig / (2 ^ k)) % 2 == 1

/-- Bump tail for `n=1` debts: `bump(y0/2) - bump(y3/2) = KB * ((y3/2 - h0)^2 - (y0/2 - h0)^2)`,
where `KB = (1/200) * (5000/327)^2 = 125000 / 106929`. -/
def bumpNodes (accIdx base : Nat) : List (NNode 6) := [
  mkc ⟨1, 1⟩,                -- base+0: 1/2
  mkc ⟨63, 49⟩,              -- base+1: h0 = 63/50
  mk2 4 0 base,              -- base+2: y0 * (1/2)
  mk2 3 (base+2) (base+1),   -- base+3: d0 = y0/2 - h0
  mk2 4 (base+3) (base+3),   -- base+4: d0^2
  mk2 4 3 base,              -- base+5: y3 * (1/2)
  mk2 3 (base+5) (base+1),   -- base+6: d3 = y3/2 - h0
  mk2 4 (base+6) (base+6),   -- base+7: d3^2
  mk2 3 (base+7) (base+4),   -- base+8: d3^2 - d0^2
  mkc ⟨125000, 106928⟩,      -- base+9: KB = 125000/106929
  mk2 4 (base+8) (base+9),   -- base+10: KB * (d3^2 - d0^2)
  mk2 2 accIdx (base+10)     -- base+11: acc + bump_diff
]

/-- Single dihedral weight-and-accumulate block for axis `k`. -/
def dihAccBlock (isLin isZeroAxis : Bool) (k negGIdx bIdx accIdx di curBase : Nat) :
    List (NNode 6) :=
  let blk : List (NNode 6) :=
    if !isLin then
      [mk2 4 46 negGIdx]                   -- curBase+0: (4*mm1/pi) * (-gcoef)
    else
      [mk2 4 k 48,                         -- curBase+0: y_k * gchi1
       mk2 2 47 curBase,                   -- curBase+1: gchi(y_k)
       mk2 4 (curBase+1) negGIdx]          -- curBase+2: gchi(y_k) * (-gcoef)
  let wIdx := curBase + blk.length - 1
  let cur2 := curBase + blk.length
  let blkB : List (NNode 6) :=
    if isZeroAxis then [mk2 2 wIdx bIdx] else []
  let wIdx2 := if isZeroAxis then cur2 else wIdx
  let cur3 := cur2 + blkB.length
  blk ++ blkB ++ [mk2 4 di wIdx2, mk2 2 accIdx cur3]

/-- Full parametric Ox DAG for ANY debt `cfg`, signature `sig`, and `sqrt(Delta)` bracket. -/
def mkOxNodes (cfg : OxDebtCfg) (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let n0 := preludeNodes s0 s1 s2 s3
  let b0 := 50
  let d0 := dihNodes 0 (sigBit sig 0) b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := dihNodes 1 (sigBit sig 1) b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := dihNodes 2 (sigBit sig 2) b2; let idx2 := b2 + d2.length - 1
  let b3 := b2 + d2.length
  let d3 := dihNodes 3 (sigBit sig 3) b3; let idx3 := b3 + d3.length - 1
  let b4 := b3 + d3.length
  let d4 := dihNodes 4 (sigBit sig 4) b4; let idx4 := b4 + d4.length - 1
  let b5 := b4 + d4.length
  let d5 := dihNodes 5 (sigBit sig 5) b5; let idx5 := b5 + d5.length - 1
  let base := b5 + d5.length
  let cVol : QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let tHead : List (NNode 6) := [
    mkc cVol,                -- base+0: gcoef/12
    mk2 4 38 base,           -- base+1: sqrt(Delta)*(gcoef/12)
    mkc cG,                  -- base+2: gcoef
    mk2 4 45 (base+2),       -- base+3: (8*mm1)*gcoef
    mk2 2 (base+1) (base+3), -- base+4: acc0
    mkc cNegG,               -- base+5: -gcoef
    mkc cfg.cB               -- base+6: B
  ]
  let negGIdx := base + 5
  let bIdx := base + 6
  let a0 := dihAccBlock (cfg.lmMask 0) true  0 negGIdx bIdx (base + 4) idx0 (base + 7)
  let c1 := base + 7 + a0.length
  let a1 := dihAccBlock (cfg.lmMask 1) false 1 negGIdx bIdx (c1 - 1) idx1 c1
  let c2 := c1 + a1.length
  let a2 := dihAccBlock (cfg.lmMask 2) false 2 negGIdx bIdx (c2 - 1) idx2 c2
  let c3 := c2 + a2.length
  let a3 := dihAccBlock (cfg.lmMask 3) false 3 negGIdx bIdx (c3 - 1) idx3 c3
  let c4 := c3 + a3.length
  let a4 := dihAccBlock (cfg.lmMask 4) false 4 negGIdx bIdx (c4 - 1) idx4 c4
  let c5 := c4 + a4.length
  let a5 := dihAccBlock (cfg.lmMask 5) false 5 negGIdx bIdx (c5 - 1) idx5 c5
  let c6 := c5 + a5.length
  let tBump : List (NNode 6) := if cfg.hasBump then bumpNodes (c6 - 1) c6 else []
  let curLin := c6 + tBump.length
  let accBeforeLin := curLin - 1
  let tLin : List (NNode 6) := [
    mk2 2 1 2,                   -- curLin+0: y1+y2
    mk2 2 4 5,                   -- curLin+1: y4+y5
    mk2 2 curLin (curLin+1),     -- curLin+2: y1+y2+y4+y5
    mkc cfg.cA,                  -- curLin+3: a
    mk2 4 0 (curLin+3),          -- curLin+4: y0*a
    mkc cfg.cBb,                 -- curLin+5: b
    mk2 4 (curLin+2) (curLin+5), -- curLin+6: (y1+y2+y4+y5)*b
    mk2 2 (curLin+4) (curLin+6), -- curLin+7: a*y0 + b*(...)
    mkc cfg.cC,                  -- curLin+8: c
    mk2 2 (curLin+7) (curLin+8), -- curLin+9: lin
    mk2 2 accBeforeLin (curLin+9) -- curLin+10: root!
  ]
  n0 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ tBump ++ tLin

/-- Assemble the OX arithmetic DAG and Taylor box from a leaf witness. -/
def mkOxCert (cfg : OxDebtCfg) (lf : CompactLeaf) : NLICert 6 :=
  ⟨lf.lo, lf.hi, fun i => qrMid (lf.lo i) (lf.hi i), fun i => qrRad (lf.lo i) (lf.hi i),
   mkOxNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3⟩

/-- Round the radii of the leaf box upward for the packed Taylor evaluator. -/
def wpOfLeaf (lf : CompactLeaf) : Fin 6 → PInt :=
  fun i => packQRup (qrRad (lf.lo i) (lf.hi i))

/-! ## 5. Batch leaf checker -/

/-- Check one OX certificate leaf against the expected root box. -/
noncomputable def checkCompactLeaf (cfg : OxDebtCfg) (root : CBox6) (lf : CompactLeaf) : Bool :=
  boxSubB ⟨lf.lo, lf.hi⟩ root &&
  boxValidB lf.lo lf.hi &&
  SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) (mkOxCert cfg lf)

/-- Check each leaf of the OX certificate batch with the shared parameters. -/
noncomputable def checkLeafBatch (cfg : OxDebtCfg) (root : CBox6) (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkCompactLeaf cfg root)

/-! ## 6. Generic root-box numeric checker (`BoxBounds` replacement) -/

/-- Exact rational lower bound on `deltaX4` for permutation `k` on box `root`,
using `deltaX4 = -(x3-x5)(x2-x6) + x1*(x2+x3+x5+x6 - x1 - 2*x4)` and `x_i = y_i^2`. -/
def dX4LowerQR (root : CBox6) (k : Nat) : QR :=
  let (i1, i2, i3, i4, i5, i6) := dihPerm k
  let xl (i : Nat) : QR :=
    if h : i < 6 then let v := root.lo ⟨i, h⟩; v.mul v else dZero
  let xh (i : Nat) : QR :=
    if h : i < 6 then let v := root.hi ⟨i, h⟩; v.mul v else dZero
  let a1 := (xh i3).sub (xl i5)
  let a2 := (xh i5).sub (xl i3)
  let aMax := a1.max a2
  let b1 := (xh i2).sub (xl i6)
  let b2 := (xh i6).sub (xl i2)
  let bMax := b1.max b2
  let prodLo := (aMax.mul bMax).neg
  let linLo := (((((xl i2).add (xl i3)).add (xl i5)).add (xl i6)).sub (xh i1)).sub
                ((⟨2, 0⟩ : QR).mul (xh i4))
  let x1Mul := if dZero.le linLo then (xl i1).mul linLo else (xh i1).mul linLo
  prodLo.add x1Mul

/-- Check `t_k < 1` on `root` given `Delta >= 50`: either `dX4LowerQR >= 0`, or
`dX4LowerQR^2 < 200 * (root.lo i1)^2` (since `4 * x1 * Delta >= 200 * x1`). -/
def checkDihShiftOKB (root : CBox6) (k : Nat) : Bool :=
  let (i1, _, _, _, _, _) := dihPerm k
  let d4 := dX4LowerQR root k
  let x1lo := if h : i1 < 6 then let v := root.lo ⟨i1, h⟩; v.mul v else dZero
  dZero.le d4 || (d4.mul d4).lt ((⟨200, 0⟩ : QR).mul x1lo)

/-- Generic Bool checker for all root-box analytic side-conditions:
1. `root` valid (`lo <= hi`) and `2 <= lo i` (all coords positive);
2. `root` contained in `dX_box_ge_wide`'s y-domain `[2.463, 2.6508] x [2, 2.8284]^5`
   (implies `Delta >= 50 > 0`);
3. `lmMask` matches `2*h0 = 63/25` on every axis;
4. All 6 dihedrals satisfy `t_k < 1` on `root` (justifies `shift_lo` anywhere in `root`). -/
def checkOxRootB (cfg : OxDebtCfg) (root : CBox6) : Bool :=
  boxValidB root.lo root.hi &&
  ((⟨2463, 999⟩ : QR).le (root.lo 0)) && ((root.hi 0).le ⟨26508, 9999⟩) &&
  ((List.finRange 6).all fun i =>
    (⟨2, 0⟩ : QR).le (root.lo i) &&
    (root.hi i).le ⟨28284, 9999⟩ &&
    (if cfg.lmMask i then (root.hi i).le ⟨63, 24⟩ else (⟨63, 24⟩ : QR).le (root.lo i))) &&
  ((List.range 6).all fun k => checkDihShiftOKB root k)

/-! ## 7. Compact V4 orbit cover tree (zero `Boxes.lean`) -/

/-- Pure-data M4b orbit cover tree: internal nodes store ONLY `(dim, cut)` —
child boxes are computed top-down; mirror leaves reference a cert leaf index + V4 perm. -/
inductive CompactTree where
  | cert (idx : Nat) : CompactTree
  | mirror (perm : Fin 3) (idx : Nat) : CompactTree
  | node (dim : Fin 6) (cut : QR) (l r : CompactTree) : CompactTree

/-- Tetrahedral relabeling exchanging axes one and two and axes four and five. -/
def cOxIdx1 : Fin 6 → Fin 6 := vec6 0 2 1 3 5 4
/-- Tetrahedral relabeling exchanging axes one and four and axes two and five. -/
def cOxIdx2 : Fin 6 → Fin 6 := vec6 0 4 5 3 1 2
/-- Tetrahedral relabeling exchanging axes one and five and axes two and four. -/
def cOxIdx3 : Fin 6 → Fin 6 := vec6 0 5 4 3 2 1

/-- Retrieve the coordinate permutation encoded by the OX symmetry index. -/
def oxIdxOf : Fin 3 → Fin 6 → Fin 6
  | ⟨0, _⟩ => cOxIdx1
  | ⟨1, _⟩ => cOxIdx2
  | ⟨2, _⟩ => cOxIdx3

/-- Check containment of the permuted coordinate box. -/
def cBoxPermSubB (p : Fin 6 → Fin 6) (bSub bSup : CBox6) : Bool :=
  (List.finRange 6).all fun i =>
    (bSup.lo i).le (bSub.lo (p i)) && (bSub.hi (p i)).le (bSup.hi i)

/-- Check leaf coverage and bisection nodes in the compact OX certificate. -/
def checkCompactTree (certBoxes : Array CBox6) : CBox6 → CompactTree → Bool
  | cur, .cert idx =>
      match certBoxes[idx]? with
      | some cb => boxSubB cur cb
      | none => false
  | cur, .mirror p idx =>
      match certBoxes[idx]? with
      | some cb => cBoxPermSubB (oxIdxOf p) cur cb
      | none => false
  | cur, .node d c l r =>
      checkCompactTree certBoxes (boxSplitLeft cur d c) l &&
      checkCompactTree certBoxes (boxSplitRight cur d c) r

end Kepler.Nli.Engines.OxCompact
end

/-! ### Section: `Y4MonoCore` -/
section
namespace Kepler.Nli.Engines.OxCompact

open OxI


/-! ## 1. Derivative modes & shared prelude (`0..102`) -/

/-- Derivative expressions supported by the OX checker. -/
inductive OxDerivMode where
  | d4Alg   -- pure rational `sqrt(Delta) * ∂(F - bump)/∂y4` (0 sqrt, 0 atan)
  | d4Full  -- `sqrt(Delta) * ∂F/∂y4` with bump' term (1 sqrt, 0 atan)
  | d1      -- `sqrt(Delta) * ∂F/∂y1` for `lmMask 0 = false` (1 sqrt, 0 atan)
  | d2      -- `sqrt(Delta) * ∂F/∂y2` for `lmMask 1 = true` via `shift_lo` (1 sqrt, 1 atan)
  deriving DecidableEq

/-- 49-node derivative prelude (`0..48`):
`y0..y5`, `x0..x5`, `0..4`, Euler `Delta` (`37`), optional `sqrt(Delta)` (`38`),
`S = sum x_i` (`42`), tag-7 constants `pi/2` (`43`), `pi/4` (`44`), `4*mm1/pi` (`45`),
`gchi0` (`46`), `gchi1` (`47`), and `2*sqrt(Delta)` (`48`). -/
def derivPreludeNodes (needSqrt : Bool) (s0 s1 s2 s3 : QR) : List (NNode 6) := [
  -- 0..5: y0..y5
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
  -- 6..11: x0..x5
  mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
  -- 12..16: 0, 1, 2, 3, 4
  mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
  -- 17..37: Euler Delta(x0..x5)
  mk2 2 7 8,       -- 17
  mk2 3 17 9,      -- 18
  mk2 4 18 18,     -- 19
  mk2 4 6 19,      -- 20
  mk2 2 6 8,       -- 21
  mk2 3 21 10,     -- 22
  mk2 4 22 22,     -- 23
  mk2 4 7 23,      -- 24
  mk2 2 6 7,       -- 25
  mk2 3 25 11,     -- 26
  mk2 4 26 26,     -- 27
  mk2 4 8 27,      -- 28
  mk2 4 6 16,      -- 29
  mk2 4 7 8,       -- 30
  mk2 4 29 30,     -- 31
  mk2 3 31 20,     -- 32
  mk2 3 32 24,     -- 33
  mk2 3 33 28,     -- 34
  mk2 4 18 22,     -- 35
  mk2 4 35 26,     -- 36
  mk2 2 34 36,     -- 37: Delta
  -- 38: sqrt(Delta) if needed, else dummy 0
  if needSqrt then mks 37 s0 s1 s2 s3 else mkc ⟨0, 0⟩,
  -- 39..42: S = x0+x1+x2+x3+x4+x5
  mk2 2 9 10,      -- 39
  mk2 2 39 11,     -- 40
  mk2 2 25 8,      -- 41
  mk2 2 41 40,     -- 42: S
  -- 43..47: tag-7 constants
  mk7 0,           -- 43: pi/2
  mk7 1,           -- 44: pi/4
  mk7 3,           -- 45: 4*mm1/pi
  mk7 4,           -- 46: gchi0
  mk7 5,           -- 47: gchi1
  -- 48: 2*sqrt(Delta) (const right)
  mk2 4 38 14
]

/-- 9-node factored `deltaX4` block for permutation `(i1,i2,i3,i4,i5,i6)`, output at `base+8`. -/
def dxOneNodes (i1 i2 i3 i4 i5 i6 base : Nat) : List (NNode 6) :=
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  [ mk2 3 x5 x3,             -- base+0: x5 - x3
    mk2 3 x2 x6,             -- base+1: x2 - x6
    mk2 4 base (base+1),     -- base+2: (x5-x3)*(x2-x6)
    mk2 4 x4 15,             -- base+3: 3*x4
    mk2 4 x1 14,             -- base+4: 2*x1
    mk2 3 42 (base+4),       -- base+5: S - 2*x1
    mk2 3 (base+5) (base+3), -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),       -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7)  -- base+8: deltaX4
  ]

/-- 54-node block (`49..102`) computing all 6 partials `∂deltaX/∂x_m` (`m = 0..5`):
`dX_0` at 57, `dX_1` at 66, `dX_2` at 75, `dX_3` at 84, `dX_4` at 93, `dX_5` at 102. -/
def dxAllNodes : List (NNode 6) :=
  dxOneNodes 3 2 4 0 5 1 49 ++
  dxOneNodes 4 0 5 1 3 2 58 ++
  dxOneNodes 5 0 4 2 3 1 67 ++
  dxOneNodes 0 1 2 3 4 5 76 ++
  dxOneNodes 1 2 0 4 5 3 85 ++
  dxOneNodes 2 0 1 5 3 4 94

/-- 10-node Heron factorization of `upsX (y_a^2) (y_b^2) (y_c^2)`, output at `base+9`. -/
def heronUpsNodes (a b c base : Nat) : List (NNode 6) := [
  mk2 2 a b,               -- base+0: ya + yb
  mk2 2 base c,            -- base+1: ya + yb + yc
  mk2 3 base c,            -- base+2: ya + yb - yc
  mk2 2 a c,               -- base+3: ya + yc
  mk2 3 (base+3) b,        -- base+4: ya + yc - yb
  mk2 2 b c,               -- base+5: yb + yc
  mk2 3 (base+5) a,        -- base+6: yb + yc - ya
  mk2 4 (base+1) (base+2), -- base+7
  mk2 4 (base+4) (base+6), -- base+8
  mk2 4 (base+7) (base+8)  -- base+9: upsX(xa, xb, xc)
]

/-- Single dihedral weight block (`-gcoef * w_k + [B if k=0]`), output at `base + len - 1`. -/
def derivCoefBlock (isLin isZeroAxis : Bool) (k negGIdx bIdx base : Nat) : List (NNode 6) :=
  let blk : List (NNode 6) :=
    if !isLin then
      [mk2 4 45 negGIdx]
    else
      [mk2 4 k 47, mk2 2 46 base, mk2 4 (base + 1) negGIdx]
  let wIdx := base + blk.length - 1
  if isZeroAxis then blk ++ [mk2 2 wIdx bIdx] else blk

/-- Euclidean Schläfli algebraic core for `sqrt(Delta) * ∂(γ4*g + B*dihY)/∂y_j`:
Uses `∑_{k=0}^5 c_k * (2 * y_j * d_k) = 2 * ∑_{k ≠ j} (c_k * y_j - c_j * y_k) * d_k`,
eliminating the `slot = 0` term (`1 / (y_j * Ua * Ub)`) completely!
Only TWO `upsX` denominators (`invUa`, `invUb`) remain (57 nodes total; output at `base + 56`). -/
def derivAlgBody (cfg : OxDebtCfg) (j opp dxJ : Nat)
    (a1 a2 da1 da2 b1 b2 db1 db2 : Nat)
    (cOpp cA1 cA2 cB1 cB2 cJ base : Nat) : List (NNode 6) :=
  let ua := heronUpsNodes j a1 a2 base          -- base..base+9, idxUa = base+9
  let idxUa := base + 9
  let bUb := base + 10
  let ub := heronUpsNodes j b1 b2 bUb           -- bUb..bUb+9, idxUb = bUb+9
  let idxUb := bUb + 9
  let r := bUb + 10
  let cVol : QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let tail : List (NNode 6) := [
    mk2 5 idxUa 0,               -- r+0: invUa
    mk2 5 idxUb 0,               -- r+1: invUb
    mk2 4 cOpp j,                -- r+2: cOpp * y_j
    mk2 4 cJ opp,                -- r+3: cJ * y_opp
    mk2 3 (r+2) (r+3),           -- r+4: cOpp*y_j - cJ*y_opp
    mk2 4 (r+4) opp,             -- r+5: opp_term
    mk2 4 cA1 j,                 -- r+6
    mk2 4 cJ a1,                 -- r+7
    mk2 3 (r+6) (r+7),           -- r+8
    mk2 4 (r+8) a1,              -- r+9
    mk2 4 (r+9) da1,             -- r+10
    mk2 4 cA2 j,                 -- r+11
    mk2 4 cJ a2,                 -- r+12
    mk2 3 (r+11) (r+12),         -- r+13
    mk2 4 (r+13) a2,             -- r+14
    mk2 4 (r+14) da2,            -- r+15
    mk2 2 (r+10) (r+15),         -- r+16: numA
    mk2 4 (r+16) r,              -- r+17: termA
    mk2 3 (r+5) (r+17),          -- r+18: dsum1
    mk2 4 cB1 j,                 -- r+19
    mk2 4 cJ b1,                 -- r+20
    mk2 3 (r+19) (r+20),         -- r+21
    mk2 4 (r+21) b1,             -- r+22
    mk2 4 (r+22) db1,            -- r+23
    mk2 4 cB2 j,                 -- r+24
    mk2 4 cJ b2,                 -- r+25
    mk2 3 (r+24) (r+25),         -- r+26
    mk2 4 (r+26) b2,             -- r+27
    mk2 4 (r+27) db2,            -- r+28
    mk2 2 (r+23) (r+28),         -- r+29: numB
    mk2 4 (r+29) (r+1),          -- r+30: termB
    mk2 3 (r+18) (r+30),         -- r+31: dsum
    mk2 4 (r+31) 14,             -- r+32: 2 * dsum
    mkc cVol,                    -- r+33: gcoef / 12
    mk2 4 j dxJ,                 -- r+34: y_j * dX_j
    mk2 4 (r+34) (r+33),         -- r+35: y_j * dX_j * (gcoef / 12)
    mk2 2 (r+35) (r+32)          -- r+36: alg_j!
  ]
  ua ++ ub ++ tail

/-- Parametric derivative DAG builder for all 4 modes (`d4Alg`, `d4Full`, `d1`, `d2`). -/
def mkOxDerivNodes (mode : OxDerivMode) (cfg : OxDebtCfg) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let needSqrt : Bool := mode != .d4Alg
  let pre := derivPreludeNodes needSqrt s0 s1 s2 s3 ++ dxAllNodes -- 0..102 (103 nodes)
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let head : List (NNode 6) := [mkc cNegG, mkc cfg.cB]           -- 103: negG, 104: B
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
  let prefixNodes := pre ++ head ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5
  match mode with
  | .d4Alg =>
      -- j=3, opp=0, dxJ=84 (dX_3)
      -- Face A: {3, 1, 2}, k=1 uses dX_5 (102), k=2 uses dX_4 (93)
      -- Face B: {3, 4, 5}, k=4 uses dX_2 (75),  k=5 uses dX_1 (66)
      let alg := derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 bAlg
      prefixNodes ++ alg
  | .d4Full =>
      let alg := derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 bAlg
      let idxAlg := bAlg + alg.length - 1
      let t := bAlg + alg.length
      let tail : List (NNode 6) :=
        if !cfg.hasBump then []
        else [
          mkc ⟨1, 1⟩,                -- t+0: 1/2
          mkc ⟨63, 49⟩,              -- t+1: h0 = 63/50
          mkc ⟨125000, 106928⟩,      -- t+2: KB = 125000/106929
          mk2 4 3 t,                 -- t+3: y3 * (1/2)
          mk2 3 (t+3) (t+1),         -- t+4: y3/2 - h0
          mk2 4 (t+4) (t+2),         -- t+5: KB * (y3/2 - h0)
          mk2 4 (t+5) 38,            -- t+6: bump' * sqrt(Delta)
          mk2 2 idxAlg (t+6)         -- t+7: alg4 + bump'*sqrt(Delta)
        ]
      prefixNodes ++ alg ++ tail
  | .d1 =>
      -- j=0, opp=3, dxJ=57 (dX_0)
      -- Face A: {0, 1, 5}, k=1 uses dX_2 (75), k=5 uses dX_4 (93)
      -- Face B: {0, 2, 4}, k=2 uses dX_1 (66), k=4 uses dX_5 (102)
      let alg := derivAlgBody cfg 0 3 57 1 5 75 93 2 4 66 102 c3 c1 c5 c2 c4 c0 bAlg
      let idxAlg := bAlg + alg.length - 1
      let t := bAlg + alg.length
      let tail : List (NNode 6) :=
        if !cfg.hasBump then [
          mkc cfg.cA,                -- t+0: cA
          mk2 4 t 38,                -- t+1: cA * sqrt(Delta)
          mk2 2 idxAlg (t+1)         -- t+2
        ] else [
          mkc cfg.cA,                -- t+0: cA
          mkc ⟨1, 1⟩,                -- t+1: 1/2
          mkc ⟨63, 49⟩,              -- t+2: h0
          mkc ⟨125000, 106928⟩,      -- t+3: KB
          mk2 4 0 (t+1),             -- t+4: y0/2
          mk2 3 (t+4) (t+2),         -- t+5: y0/2 - h0
          mk2 4 (t+5) (t+3),         -- t+6: KB*(y0/2 - h0)
          mk2 3 t (t+6),             -- t+7: cA - KB*(y0/2 - h0)
          mk2 4 (t+7) 38,            -- t+8: na * sqrt(Delta)
          mk2 2 idxAlg (t+8)         -- t+9
        ]
      prefixNodes ++ alg ++ tail
  | .d2 =>
      -- j=1, opp=4, dxJ=66 (dX_1)
      -- Face A: {1, 0, 5}, k=0 uses dX_2 (75), k=5 uses dX_3 (84)
      -- Face B: {1, 2, 3}, k=2 uses dX_0 (57), k=3 uses dX_5 (102)
      let alg := derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1 bAlg
      let idxAlg := bAlg + alg.length - 1
      let t := bAlg + alg.length
      let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
      let tail : List (NNode 6) := [
        mkc cG,                      -- t+0: gcoef
        mk2 4 47 t,                  -- t+1: alpha = gchi1 * gcoef
        mk2 4 1 48,                  -- t+2: den = y1 * (2*sqrt(Delta))
        mk2 3 (t+2) 93,              -- t+3: den - dX_4
        mk2 2 (t+2) 93,              -- t+4: den + dX_4
        mk2 5 (t+4) 0,               -- t+5: inv(den + dX_4)
        mk2 4 (t+3) (t+5),           -- t+6: v = (den - dX_4)/(den + dX_4)
        mk2 11 (t+6) 0,              -- t+7: atan(v)
        mk2 2 44 (t+7),              -- t+8: dih_2 = pi/4 + atan(v)
        mk2 4 (t+8) (t+1),           -- t+9: dih_2 * alpha
        mkc cfg.cBb,                 -- t+10: cBb
        mk2 3 (t+10) (t+9),          -- t+11: cBb - alpha * dih_2
        mk2 4 (t+11) 38,             -- t+12: na * sqrt(Delta)
        mk2 2 idxAlg (t+12)          -- t+13: alg2 + na * sqrt(Delta)
      ]
      prefixNodes ++ alg ++ tail

/-! ## 2. Batch derivative leaf checker & plain (non-V4) cover tree checker -/

/-- Construct the Taylor certificate DAG for the chosen derivative. -/
def mkOxDerivCert (mode : OxDerivMode) (cfg : OxDebtCfg) (lf : CompactLeaf) : NLICert 6 :=
  ⟨lf.lo, lf.hi, fun i => qrMid (lf.lo i) (lf.hi i), fun i => qrRad (lf.lo i) (lf.hi i),
   mkOxDerivNodes mode cfg lf.s0 lf.s1 lf.s2 lf.s3⟩

/-- Verify the chosen OX derivative inequality on a certificate leaf. -/
noncomputable def checkDerivLeaf (mode : OxDerivMode) (cfg : OxDebtCfg) (root : CBox6)
    (lf : CompactLeaf) : Bool :=
  boxSubB ⟨lf.lo, lf.hi⟩ root &&
  boxValidB lf.lo lf.hi &&
  SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) (mkOxDerivCert mode cfg lf)

/-- Non-V4 plain tree checker (rejects `.mirror` nodes; used for `d2` where `y2` is distinguished). -/
def checkPlainTree (certBoxes : Array CBox6) : CBox6 → CompactTree → Bool
  | cur, .cert idx =>
      match certBoxes[idx]? with
      | some cb => boxSubB cur cb
      | none => false
  | _, .mirror _ _ => false
  | cur, .node d c l r =>
      checkPlainTree certBoxes (boxSplitLeft cur d c) l &&
      checkPlainTree certBoxes (boxSplitRight cur d c) r

/-! ## 3. Box pin / wing-slab helpers -/

/-- Pin axis `d` of `b` to its lower endpoint `b.lo d`. -/
def pinLoBox (b : CBox6) (d : Fin 6) : CBox6 :=
  ⟨b.lo, fun i => if i = d then b.lo d else b.hi i⟩

/-- Restrict wing axis `1` (`y2`) of `b` to `[2, cut]` for `d2` monotonicity slab. -/
def wingSlabD2Box (b : CBox6) (cut : QR) : CBox6 :=
  ⟨b.lo, fun i => if i = 1 then cut else b.hi i⟩

/-- Construct one of the 7 V4 wing-slab orbit boxes from a 5D/4D box `b` and cut `cut`:
`m1, m2, m4, m5 : Bool` selects `false => pinned to 2`, `true => [cut, hi]`. -/
def wingOrbitBox (b : CBox6) (cut : QR) (m1 m2 m4 m5 : Bool) : CBox6 :=
  let lo' : Fin 6 → QR := fun i =>
    match i with
    | ⟨1, _⟩ => if m1 then cut else ⟨2, 0⟩
    | ⟨2, _⟩ => if m2 then cut else ⟨2, 0⟩
    | ⟨4, _⟩ => if m4 then cut else ⟨2, 0⟩
    | ⟨5, _⟩ => if m5 then cut else ⟨2, 0⟩
    | _ => b.lo i
  let hi' : Fin 6 → QR := fun i =>
    match i with
    | ⟨1, _⟩ => if m1 then b.hi 1 else ⟨2, 0⟩
    | ⟨2, _⟩ => if m2 then b.hi 2 else ⟨2, 0⟩
    | ⟨4, _⟩ => if m4 then b.hi 4 else ⟨2, 0⟩
    | ⟨5, _⟩ => if m5 then b.hi 5 else ⟨2, 0⟩
    | _ => b.hi i
  ⟨lo', hi'⟩

/-- Extra root-box check for `d2` (`shift_lo` on `dih_2` requires `0 < deltaX4(perm_1) = dX_4`,
and `(cB, cBb)` dominance uses `0 < dX_2 = deltaX4(perm_2)`). -/
def checkD2RootExtraB (root : CBox6) : Bool :=
  dZero.lt (dX4LowerQR root 1) && dZero.lt (dX4LowerQR root 2)

end Kepler.Nli.Engines.OxCompact
end
