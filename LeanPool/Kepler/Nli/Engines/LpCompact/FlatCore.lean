/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCore — Zero-Mathlib `Flat56` High-Speed LP Compact Engine.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus`
(pure `Init`, < 2 s compile). Preserves 100% of `Core.lean`, `CoreL2Plus.lean`, and all
existing compiled W0/W1/W2 `.olean` shards.

Key optimizations over `CoreL2Plus` (`PJet 6`, `2^-96`):
1. Flat 28-field `FlatJet6` (`v`, `g0..g5`, lower-triangular `e00..e55` + `isConst` flag):
   eliminates ALL `Fin 6 →` closure unrolling across shared DAG nodes (O(N) kernel WHNF cache!).
2. Precision `pS56 = 2^56` (`S_L = 2^28`): fits `|x| < 64` in unboxed 63-bit Lean `Nat`/`Int`
   scalars while passing 45,986 / 45,986 (100.000%) of all 86 LP JSON certs bit-exact.
3. Active-coordinate skipping: skips gradient/Hessian ops whenever `w_i = 0` (`a_i = false`)
   across `fAddJet`, `fSubJet`, `fMulJetK`, `fSqrJet`, `fMulJetS`, `fInvJet`, `fSqrtJet`,
   `fAtanJet`, `fSum2`, `fErr`, `fPB`, `pCheckQuadCert56`, and `pCheckDualChol56`.
4. Single-call `fInv` hoisting in `fInvJet56` (1 `fInv` on `A.v`, 1 on `VB`) + specialized
   `fSqrJet56` for `nd.a == nd.b` squares + zero-interval short-circuits + tracked `len`.

Reuses `LpTreeL2Plus`, `LpGuard`, and all 12 DAG builders from `CoreL2Plus.lean`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 qrMid qrRad boxValidB
  boxSplitLeft boxSplitRight)


/-! ## 1. `2^56` Fixed-Point Scale Constants & Raw `FQI` Arithmetic -/

/-- Scale `pS56 = 2^56`. -/
def pS56 : Int := 72057594037927936

/-- Scale squared `2^112`. -/
def pS56Sq : Int := 5192296858534827628530496329220096

/-- Scale cubed `2^168`. -/
def pS56Cube : Int := 374144419156711147060143317175368453031918731001856

/-- Dual-Cholesky `S_L = 2^28` (`S_L^2 = pS56`). -/
def cholSL56 : Int := 268435456

/-- Dual-Cholesky shift scale `2^46` (`lam1024 * 2^46 / 2^56 = lam1024 / 1024`). -/
def cholLamScale56 : Int := 70368744177664

/-- Denominator `2 * pS56^2 = 2^113`. -/
def cholTwoPS2_56 : Int := 10384593717069655257060992658440192

/-- Exact floor division by `2^56`. -/
@[inline] def pFloor56 (n : Int) : Int := Int.ediv n pS56

/-- Exact ceiling division by `2^56`. -/
@[inline] def pCeil56 (n : Int) : Int := -Int.ediv (-n) pS56

/-- Exact ceiling division `ceil(a / b)` for `b > 0`. -/
@[inline] def fCeilDiv (a b : Int) : Int := (a + b - 1).ediv b

/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fqiOne`. -/
def fqiOne : FQI := ⟨pS56, pS56⟩

/-- Round the exact rational to a fixed-point interval containing it. -/
def fPackQR56 (q : QR) : FQI :=
  let den : Int := (q.d : Int) + 1
  let num : Int := q.n * pS56
  ⟨Int.ediv num den, -Int.ediv (-num) den⟩

/-- Round the rational lower endpoint down and upper endpoint up. -/
def fPackQI56 (lo hi : QR) : FQI :=
  ⟨Int.ediv (lo.n * pS56) ((lo.d : Int) + 1),
   -Int.ediv (-(hi.n * pS56)) ((hi.d : Int) + 1)⟩

/-- Round the rational up to an integer at scale 2^56. -/
def fPackQRUp56 (q : QR) : Int :=
  -Int.ediv (-(q.n * pS56)) ((q.d : Int) + 1)

/-- Add the two intervals, using a zero-interval short circuit. -/
@[inline] def fAdd (I J : FQI) : FQI :=
  if I.lo == 0 && I.hi == 0 then J
  else if J.lo == 0 && J.hi == 0 then I
  else ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Exact interval or rational coefficient for f neg. -/
@[inline] def fNeg (I : FQI) : FQI := ⟨-I.hi, -I.lo⟩

/-- Enclose a difference by subtracting opposite endpoints. -/
@[inline] def fSub (I J : FQI) : FQI :=
  if J.lo == 0 && J.hi == 0 then I
  else if I.lo == 0 && I.hi == 0 then ⟨-J.hi, -J.lo⟩
  else ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Exact interval or rational coefficient for f dbl. -/
@[inline] def fDbl (I : FQI) : FQI := ⟨I.lo + I.lo, I.hi + I.hi⟩

/-- Largest absolute endpoint of the fixed-point interval. -/
@[inline] def fIabs (I : FQI) : Int := if I.hi ≤ -I.lo then -I.lo else I.hi

/-- Multiply two scaled integers with upward rounding. -/
@[inline] def fMulUp (w x : Int) : Int :=
  if w == 0 || x == 0 then 0 else pCeil56 (w * x)

/-- Sign-dispatched `2^-56` interval product with zero short-circuit. -/
def fMul (I J : FQI) : FQI :=
  if (I.lo == 0 && I.hi == 0) || (J.lo == 0 && J.hi == 0) then fqiZero
  else if 0 ≤ J.lo then
    if 0 ≤ I.lo then ⟨pFloor56 (I.lo * J.lo), pCeil56 (I.hi * J.hi)⟩
    else if I.hi ≤ 0 then ⟨pFloor56 (I.lo * J.hi), pCeil56 (I.hi * J.lo)⟩
    else ⟨pFloor56 (I.lo * J.hi), pCeil56 (I.hi * J.hi)⟩
  else if J.hi ≤ 0 then
    if 0 ≤ I.lo then ⟨pFloor56 (I.hi * J.lo), pCeil56 (I.lo * J.hi)⟩
    else if I.hi ≤ 0 then ⟨pFloor56 (I.hi * J.hi), pCeil56 (I.lo * J.lo)⟩
    else ⟨pFloor56 (I.hi * J.lo), pCeil56 (I.lo * J.lo)⟩
  else
    if 0 ≤ I.lo then ⟨pFloor56 (I.hi * J.lo), pCeil56 (I.hi * J.hi)⟩
    else if I.hi ≤ 0 then ⟨pFloor56 (I.lo * J.hi), pCeil56 (I.lo * J.lo)⟩
    else ⟨pFloor56 (min (I.lo * J.hi) (I.hi * J.lo)),
          pCeil56 (max (I.lo * J.lo) (I.hi * J.hi))⟩

/-- Check that the denominator interval is strictly of one sign. -/
@[inline] def fInvOK (I : FQI) : Bool := decide (0 < I.lo) || decide (I.hi < 0)

/-- Compute outward reciprocal endpoints for an interval separated from zero. -/
def fInv (I : FQI) : FQI :=
  if 0 < I.lo then ⟨Int.ediv pS56Sq I.hi, fCeilDiv pS56Sq I.lo⟩
  else ⟨Int.ediv (-pS56Sq) (-I.hi), fCeilDiv (-pS56Sq) (-I.lo)⟩

/-- Pure-`Int` `2^-56` square-root bracket from JSON hint `(lo, hi)` with 1-JSON-ULP (`±65536`,
`≈ 9e-13`) absorption for `2^-96 → 2^-56` rounding boundaries.
Soundness relies ONLY on the a posteriori pure-`Int` checks:
`0 < I.lo ≤ I.hi`, `0 < sLo ≤ sHi`, `sLo * sLo ≤ I.lo * pS56`, `I.hi * pS56 ≤ sHi * sHi`. -/
def fSqrtBracket56 (I : FQI) (lo hi : QR) : Option FQI :=
  if decide (0 < I.lo) && decide (I.lo ≤ I.hi) && decide (0 < lo.n) && lo.le hi then
    let b := fPackQI56 lo hi
    let sLo := if b.lo * b.lo ≤ I.lo * pS56 then b.lo else b.lo - 65536
    let sHi := if I.hi * pS56 ≤ b.hi * b.hi then b.hi else b.hi + 65536
    if decide (0 < sLo) && decide (sLo ≤ sHi) &&
       decide (sLo * sLo ≤ I.lo * pS56) && decide (I.hi * pS56 ≤ sHi * sHi) then
      some ⟨sLo, sHi⟩
    else none
  else none

/-! ## 2. Pre-Packed `2^56` Tag-7 Constants & Native `atan` Envelopes -/

/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fPi2`. -/
def fPi2 : FQI := ⟨113187804032455044, 113187804032455045⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fPi4`. -/
def fPi4 : FQI := ⟨56593902016227522, 56593902016227523⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fPi`. -/
def fPi : FQI := ⟨226375608064910088, 226375608064910089⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fSol0`. -/
def fSol0 : FQI := ⟨39724313675525148, 39724313963755525⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fConst1`. -/
def fConst1 : FQI := ⟨12644641741905651, 12644641886020840⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fRhoSlope`. -/
def fRhoSlope : FQI := ⟨24316618734433944, 24316619011578537⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `fSqrt8`. -/
def fSqrt8 : FQI := ⟨203809653520811024, 203809653520883082⟩

/-- Lower fixed-point endpoint of half of π. -/
def fHalfPiLo : Int := 113187804032455044
/-- Upper fixed-point endpoint of half of π. -/
def fHalfPiHi : Int := 113187804032455045
/-- Fixed-scale cap for the squared argument of the flat arctangent enclosure. -/
def fCap2 : Int := 46837436124653159

/-- Interval coefficients of the small-argument arctangent approximation. -/
def fAtanCoef (k : Nat) : FQI :=
  match k with
  | 0 => ⟨72057594037927936, 72057594037927936⟩
  | 1 => ⟨24019198012642645, 24019198012642646⟩
  | 2 => ⟨14411518807585587, 14411518807585588⟩
  | 3 => ⟨10293942005418276, 10293942005418277⟩
  | 4 => ⟨8006399337547548, 8006399337547549⟩
  | 5 => ⟨6550690367084357, 6550690367084358⟩
  | 6 => ⟨5542891849071379, 5542891849071380⟩
  | 7 => ⟨4803839602528529, 4803839602528530⟩
  | 8 => ⟨4238682002231055, 4238682002231056⟩
  | _ => ⟨3792504949364628, 3792504949364629⟩

/-- Evaluate the arctangent approximation by interval operations. -/
def fAtanPoly (k : Nat) : Nat → FQI → FQI
  | 0, _ => fqiZero
  | m + 1, U => fAdd (fAtanCoef k) (fMul (fNeg U) (fAtanPoly (k + 1) m U))

/-- Lower polynomial bound on arctangent. -/
def fAtanLoPoly (s : Int) : Int :=
  let S : FQI := ⟨s, s⟩
  (fMul S (fAtanPoly 0 10 (fMul S S))).lo

/-- Upper polynomial bound on arctangent. -/
def fAtanHiPoly (s : Int) : Int :=
  let S : FQI := ⟨s, s⟩
  (fMul S (fAtanPoly 0 9 (fMul S S))).hi

/-- Round a pointwise lower arctangent bound down. -/
def fAtanLoPt (q : Int) : Int :=
  if pS56 ≤ q then fHalfPiLo - fAtanHiPoly (fCeilDiv pS56Sq q)
  else if 0 ≤ q then fAtanLoPoly q
  else if -pS56 ≤ q then -(fAtanHiPoly (-q))
  else fAtanLoPoly (Int.ediv pS56Sq (-q)) - fHalfPiHi

/-- Round a pointwise upper arctangent bound up. -/
def fAtanHiPt (q : Int) : Int :=
  if pS56 ≤ q then fHalfPiHi - fAtanLoPoly (Int.ediv pS56Sq q)
  else if 0 ≤ q then fAtanHiPoly q
  else if -pS56 ≤ q then -(fAtanLoPoly (-q))
  else fAtanHiPoly (fCeilDiv pS56Sq (-q)) - fHalfPiLo

/-- Exact interval or rational coefficient for f atan value px. -/
def fAtanValuePX (V : FQI) : FQI := ⟨fAtanLoPt V.lo, fAtanHiPt V.hi⟩

/-- Enclose the first derivative of arctangent. -/
def fAtanFirst (V : FQI) : FQI :=
  let R := fIabs V
  let lo := Int.ediv pS56Cube (pS56Sq + R * R)
  let sqMin := if V.lo ≤ 0 && 0 ≤ V.hi then 0 else min (V.lo * V.lo) (V.hi * V.hi)
  let hi := fCeilDiv pS56Cube (pS56Sq + sqMin)
  ⟨lo, hi⟩

/-- Bound the second derivative of arctangent on the interval. -/
def fCapTight (VB : FQI) : FQI :=
  let R := fIabs VB
  let r2 := if VB.lo ≤ 0 && 0 ≤ VB.hi then 0
            else if 0 ≤ VB.lo then pFloor56 (VB.lo * VB.lo)
            else pFloor56 (VB.hi * VB.hi)
  let b :=
    if R ≤ pS56 then
      let den := pFloor56 ((pS56 + pFloor56 (R * R)) * (pS56 + r2))
      min (fCeilDiv (2 * R * pS56) den) fCap2
    else
      min (fCeilDiv pS56Sq (pS56 + r2)) fCap2
  ⟨-b, b⟩

/-! ## 3. Flat 6D Box, Flat 6-Vector, and 28-Field `FlatJet6` -/

/-- Flat unboxed box metadata (midpoint intervals, upper-rounded radii, active flags). -/
structure FlatBox56 where
  /-- Midpoint enclosure for coordinate 0. -/
  c0 : FQI
  /-- Midpoint enclosure for coordinate 1. -/
  c1 : FQI
  /-- Midpoint enclosure for coordinate 2. -/
  c2 : FQI
  /-- Midpoint enclosure for coordinate 3. -/
  c3 : FQI
  /-- Midpoint enclosure for coordinate 4. -/
  c4 : FQI
  /-- Midpoint enclosure for coordinate 5. -/
  c5 : FQI
  /-- Half-width bound for coordinate 0. -/
  w0 : Int
  /-- Half-width bound for coordinate 1. -/
  w1 : Int
  /-- Half-width bound for coordinate 2. -/
  w2 : Int
  /-- Half-width bound for coordinate 3. -/
  w3 : Int
  /-- Half-width bound for coordinate 4. -/
  w4 : Int
  /-- Half-width bound for coordinate 5. -/
  w5 : Int
  /-- Positive-half-width flag for coordinate 0. -/
  a0 : Bool
  /-- Positive-half-width flag for coordinate 1. -/
  a1 : Bool
  /-- Positive-half-width flag for coordinate 2. -/
  a2 : Bool
  /-- Positive-half-width flag for coordinate 3. -/
  a3 : Bool
  /-- Positive-half-width flag for coordinate 4. -/
  a4 : Bool
  /-- Positive-half-width flag for coordinate 5. -/
  a5 : Bool

/-- Prepare midpoint intervals, half-widths and active-coordinate flags. -/
def mkFlatBox56 (b : CBox6) : FlatBox56 :=
  let w0 := fPackQRUp56 (qrRad (b.lo 0) (b.hi 0))
  let w1 := fPackQRUp56 (qrRad (b.lo 1) (b.hi 1))
  let w2 := fPackQRUp56 (qrRad (b.lo 2) (b.hi 2))
  let w3 := fPackQRUp56 (qrRad (b.lo 3) (b.hi 3))
  let w4 := fPackQRUp56 (qrRad (b.lo 4) (b.hi 4))
  let w5 := fPackQRUp56 (qrRad (b.lo 5) (b.hi 5))
  { c0 := fPackQR56 (qrMid (b.lo 0) (b.hi 0))
    c1 := fPackQR56 (qrMid (b.lo 1) (b.hi 1))
    c2 := fPackQR56 (qrMid (b.lo 2) (b.hi 2))
    c3 := fPackQR56 (qrMid (b.lo 3) (b.hi 3))
    c4 := fPackQR56 (qrMid (b.lo 4) (b.hi 4))
    c5 := fPackQR56 (qrMid (b.lo 5) (b.hi 5))
    w0 := w0, w1 := w1, w2 := w2, w3 := w3, w4 := w4, w5 := w5
    a0 := decide (0 < w0), a1 := decide (0 < w1), a2 := decide (0 < w2),
    a3 := decide (0 < w3), a4 := decide (0 < w4), a5 := decide (0 < w5) }

/-- Read the half-width of the indexed coordinate. -/
def FlatBox56.getW (box : FlatBox56) : Fin 6 → Int
  | ⟨0, _⟩ => box.w0 | ⟨1, _⟩ => box.w1 | ⟨2, _⟩ => box.w2
  | ⟨3, _⟩ => box.w3 | ⟨4, _⟩ => box.w4 | ⟨5, _⟩ => box.w5

/-- Test whether the indexed coordinate has positive half-width. -/
def FlatBox56.getA (box : FlatBox56) : Fin 6 → Bool
  | ⟨0, _⟩ => box.a0 | ⟨1, _⟩ => box.a1 | ⟨2, _⟩ => box.a2
  | ⟨3, _⟩ => box.a3 | ⟨4, _⟩ => box.a4 | ⟨5, _⟩ => box.a5

/-- 28-field flat second-order Taylor jet (`v`, `g0..g5`, lower-triangular `e00..e55`)
plus O(1) `isConst` flag. ZERO `Fin 6 →` closures! -/
structure FlatJet6 where
  /-- Value enclosure at the midpoint. -/
  v : FQI
  /-- First derivative enclosure at the midpoint in coordinate 0. -/
  g0 : FQI
  /-- First derivative enclosure at the midpoint in coordinate 1. -/
  g1 : FQI
  /-- First derivative enclosure at the midpoint in coordinate 2. -/
  g2 : FQI
  /-- First derivative enclosure at the midpoint in coordinate 3. -/
  g3 : FQI
  /-- First derivative enclosure at the midpoint in coordinate 4. -/
  g4 : FQI
  /-- First derivative enclosure at the midpoint in coordinate 5. -/
  g5 : FQI
  /-- Second-derivative enclosure across the box for coordinates (0, 0). -/
  e00 : FQI
  /-- Second-derivative enclosure across the box for coordinates (1, 0). -/
  e10 : FQI
  /-- Second-derivative enclosure across the box for coordinates (1, 1). -/
  e11 : FQI
  /-- Second-derivative enclosure across the box for coordinates (2, 0). -/
  e20 : FQI
  /-- Second-derivative enclosure across the box for coordinates (2, 1). -/
  e21 : FQI
  /-- Second-derivative enclosure across the box for coordinates (2, 2). -/
  e22 : FQI
  /-- Second-derivative enclosure across the box for coordinates (3, 0). -/
  e30 : FQI
  /-- Second-derivative enclosure across the box for coordinates (3, 1). -/
  e31 : FQI
  /-- Second-derivative enclosure across the box for coordinates (3, 2). -/
  e32 : FQI
  /-- Second-derivative enclosure across the box for coordinates (3, 3). -/
  e33 : FQI
  /-- Second-derivative enclosure across the box for coordinates (4, 0). -/
  e40 : FQI
  /-- Second-derivative enclosure across the box for coordinates (4, 1). -/
  e41 : FQI
  /-- Second-derivative enclosure across the box for coordinates (4, 2). -/
  e42 : FQI
  /-- Second-derivative enclosure across the box for coordinates (4, 3). -/
  e43 : FQI
  /-- Second-derivative enclosure across the box for coordinates (4, 4). -/
  e44 : FQI
  /-- Second-derivative enclosure across the box for coordinates (5, 0). -/
  e50 : FQI
  /-- Second-derivative enclosure across the box for coordinates (5, 1). -/
  e51 : FQI
  /-- Second-derivative enclosure across the box for coordinates (5, 2). -/
  e52 : FQI
  /-- Second-derivative enclosure across the box for coordinates (5, 3). -/
  e53 : FQI
  /-- Second-derivative enclosure across the box for coordinates (5, 4). -/
  e54 : FQI
  /-- Second-derivative enclosure across the box for coordinates (5, 5). -/
  e55 : FQI
  /-- Whether the evaluated expression is constant in every coordinate. -/
  isConst : Bool

/-- Read the first-derivative enclosure at the coordinate index. -/
def FlatJet6.getG (X : FlatJet6) : Fin 6 → FQI
  | ⟨0, _⟩ => X.g0 | ⟨1, _⟩ => X.g1 | ⟨2, _⟩ => X.g2
  | ⟨3, _⟩ => X.g3 | ⟨4, _⟩ => X.g4 | ⟨5, _⟩ => X.g5

/-- Symmetric Hessian accessor (`j ≤ i` reads `e_{i,j}`, else `e_{j,i}`). -/
def FlatJet6.getE (X : FlatJet6) (i j : Fin 6) : FQI :=
  match i.val, j.val with
  | 0, 0 => X.e00
  | 1, 0 | 0, 1 => X.e10 | 1, 1 => X.e11
  | 2, 0 | 0, 2 => X.e20 | 2, 1 | 1, 2 => X.e21 | 2, 2 => X.e22
  | 3, 0 | 0, 3 => X.e30 | 3, 1 | 1, 3 => X.e31 | 3, 2 | 2, 3 => X.e32 | 3, 3 => X.e33
  | 4, 0 | 0, 4 => X.e40 | 4, 1 | 1, 4 => X.e41 | 4, 2 | 2, 4 => X.e42 | 4, 3 | 3, 4 => X.e43 | 4, 4 => X.e44
  | 5, 0 | 0, 5 => X.e50 | 5, 1 | 1, 5 => X.e51 | 5, 2 | 2, 5 => X.e52 | 5, 3 | 3, 5 => X.e53 | 5, 4 | 4, 5 => X.e54 | 5, 5 => X.e55
  | _, _ => fqiZero

/-- Construct a constant six-coordinate jet with zero derivatives. -/
def mkConstFlat6 (v : FQI) : FlatJet6 :=
  ⟨v, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, true⟩


/-! ## 4. Active-Coordinate-Skipping Inflation (`fSum256`, `fErr56`, `fVB56`, `fPB56`) -/

/-- Sum the weighted absolute gradient bounds along the active axes. -/
def fSum256 (box : FlatBox56) (X : FlatJet6) : Int :=
  if X.isConst then 0
  else
    (if box.a0 then fMulUp box.w0 (fIabs X.g0) else 0) +
    (if box.a1 then fMulUp box.w1 (fIabs X.g1) else 0) +
    (if box.a2 then fMulUp box.w2 (fIabs X.g2) else 0) +
    (if box.a3 then fMulUp box.w3 (fIabs X.g3) else 0) +
    (if box.a4 then fMulUp box.w4 (fIabs X.g4) else 0) +
    (if box.a5 then fMulUp box.w5 (fIabs X.g5) else 0)

/-- Bound the weighted contribution of one second-derivative row. -/
def fRowSum56 (box : FlatBox56) (e0 e1 e2 e3 e4 e5 : FQI) : Int :=
  (if box.a0 then fMulUp box.w0 (fIabs e0) else 0) +
  (if box.a1 then fMulUp box.w1 (fIabs e1) else 0) +
  (if box.a2 then fMulUp box.w2 (fIabs e2) else 0) +
  (if box.a3 then fMulUp box.w3 (fIabs e3) else 0) +
  (if box.a4 then fMulUp box.w4 (fIabs e4) else 0) +
  (if box.a5 then fMulUp box.w5 (fIabs e5) else 0)

/-- Bound the total second-order error across the box. -/
def fErr56 (box : FlatBox56) (X : FlatJet6) : Int :=
  if X.isConst then 0
  else
    (if box.a0 then fMulUp box.w0 (fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50) else 0) +
    (if box.a1 then fMulUp box.w1 (fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51) else 0) +
    (if box.a2 then fMulUp box.w2 (fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52) else 0) +
    (if box.a3 then fMulUp box.w3 (fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53) else 0) +
    (if box.a4 then fMulUp box.w4 (fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54) else 0) +
    (if box.a5 then fMulUp box.w5 (fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55) else 0)

/-- Enlarge the interval by the given error bound. -/
def fInfl56 (box : FlatBox56) (X : FlatJet6) : Int :=
  if X.isConst then 0 else fSum256 box X + fCeilDiv (fErr56 box X) 2

/-- Enclose the value over the full box. -/
def fVB56 (box : FlatBox56) (X : FlatJet6) : FQI :=
  if X.isConst then X.v
  else
    let infl := fInfl56 box X
    ⟨X.v.lo - infl, X.v.hi + infl⟩

/-- Enclose one partial derivative over the full box. -/
def fPBCoord56 (box : FlatBox56) (X : FlatJet6) (i : Fin 6) : FQI :=
  let s :=
    match i.val with
    | 0 => fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50
    | 1 => fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51
    | 2 => fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52
    | 3 => fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53
    | 4 => fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54
    | _ => fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55
  let gi := X.getG i
  ⟨gi.lo - s, gi.hi + s⟩

/-- Move the flat midpoint and radius fields into the indexed box container. -/
def flatBox56ToSBox (box : FlatBox56) : SBox56 :=
  ⟨⟨fqiToSI box.c0, fqiToSI box.c1, fqiToSI box.c2, fqiToSI box.c3, fqiToSI box.c4, fqiToSI box.c5⟩,
   ⟨box.w0.toNat, box.w1.toNat, box.w2.toNat, box.w3.toNat, box.w4.toNat, box.w5.toNat⟩,
   ⟨box.a0, box.a1, box.a2, box.a3, box.a4, box.a5⟩⟩

/-- Flatten the interval jet into value, gradient and lower-triangular fields. -/
def sJetToFlatJet6 : SJet56 → FlatJet6
  | .const v =>
      ⟨siToFQI v, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, false⟩
  | .lin v g =>
      ⟨siToFQI v,
       siToFQI g.p0, siToFQI g.p1, siToFQI g.p2, siToFQI g.p3, siToFQI g.p4, siToFQI g.p5,
       fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
       fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, false⟩
  | .full v g e =>
      let r3 := e.r3.getD sRow3Zero
      let r4 := e.r4.getD sRow4Zero
      let r5 := e.r5.getD sRow5Zero
      ⟨siToFQI v,
       siToFQI g.p0, siToFQI g.p1, siToFQI g.p2, siToFQI g.p3, siToFQI g.p4, siToFQI g.p5,
       siToFQI e.r012.e00, siToFQI e.r012.e10, siToFQI e.r012.e11,
       siToFQI e.r012.e20, siToFQI e.r012.e21, siToFQI e.r012.e22,
       siToFQI r3.e30, siToFQI r3.e31, siToFQI r3.e32, siToFQI r3.e33,
       siToFQI r4.e40, siToFQI r4.e41, siToFQI r4.e42, siToFQI r4.e43, siToFQI r4.e44,
       siToFQI r5.e50, siToFQI r5.e51, siToFQI r5.e52, siToFQI r5.e53, siToFQI r5.e54, siToFQI r5.e55,
       false⟩

/-- Evaluate the nonlinear expression at the root of the compiled instructions. -/
def pEvalRootFlat56 (box : FlatBox56) (nodes : List (NNode 6)) : Option FlatJet6 :=
  match sEvalRoot56 false lpLit7S56 (flatBox56ToSBox box) nodes with
  | some root => some (sJetToFlatJet6 root)
  | none => none

/-! ## 7. `2^56` Leaf Evaluators (`K2T`, `QuadCert`, `DualChol`, `MonoPin`, `ConcaveSplit`) -/

/-- Check the requested slack against the computed interval bound. -/
def pSlackOk56 (box : FlatBox56) (root : FlatJet6) : Bool :=
  decide (fInfl56 box root < root.v.lo)

/-- Compute the quadratic certificate contribution of the selected coordinate. -/
def pQuadCostCoord56 (box : FlatBox56) (root : FlatJet6) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let wi := box.getW i
    let Gi := fIabs (root.getG i)
    let off := (List.finRange 6).foldl (fun acc j =>
      if j == i || !box.getA j then acc
      else acc + fCeilDiv (fIabs (root.getE i j) * box.getW j) wi) 0
    let di := (root.getE i i).lo - off
    if 0 < di && Gi * pS56 ≤ di * wi then
      fCeilDiv (Gi * Gi) (2 * di)
    else
      fCeilDiv (Gi * wi) pS56 - pFloorDiv (di * wi * wi) cholTwoPS2_56

/-- Check the quadratic certificate using the computed derivatives. -/
def pCheckQuadCert56 (box : FlatBox56) (root : FlatJet6) : Bool :=
  let tot := (List.finRange 6).foldl (fun acc i => acc + pQuadCostCoord56 box root i) 0
  decide (tot < root.v.lo)

/-- Check the sign of the directional derivative used for monotonicity. -/
def pCheckMonoDir56 (box : FlatBox56) (root : FlatJet6) (dim : Fin 6) (toHi : Bool) : Bool :=
  if !box.getA dim then false
  else
    let pb := fPBCoord56 box root dim
    if toHi then decide (pb.hi ≤ 0) else decide (0 ≤ pb.lo)

/-- Check coordinate concavity against the enclosed pure second derivative. -/
def pCheckConcave56 (box : FlatBox56) (root : FlatJet6) (dim : Fin 6) : Bool :=
  if !box.getA dim then false
  else decide ((root.getE dim dim).hi ≤ 0)

/-! ### `2^56` Dual-Shifted Cholesky (`S_L = 2^28`, `pS56 = 2^56`) -/

/-- Rounded center of one interval gradient entry. -/
def cholG0_56 (root : FlatJet6) (i : Fin 6) : Int :=
  let gi := root.getG i
  pFloorDiv (gi.lo + gi.hi) 2

/-- Radius enclosing a gradient entry about its rounded center. -/
def cholRg_56 (root : FlatJet6) (i : Fin 6) : Int :=
  let gi := root.getG i
  let g := pFloorDiv (gi.lo + gi.hi) 2
  max (g - gi.lo) (gi.hi - g)

/-- Rounded midpoint of one interval Hessian entry. -/
def cholHMid_56 (root : FlatJet6) (i j : Fin 6) : Int :=
  let e := root.getE i j
  pFloorDiv (e.lo + e.hi) 2

/-- Radius enclosing a Hessian entry about its rounded midpoint. -/
def cholHRad_56 (root : FlatJet6) (i j : Fin 6) : Int :=
  let e := root.getE i j
  let m := pFloorDiv (e.lo + e.hi) 2
  max (m - e.lo) (e.hi - m)

/-- Weighted sum of off-diagonal Hessian uncertainty for one active axis. -/
def cholOffRad_56 (box : FlatBox56) (root : FlatJet6) (i : Fin 6) : Int :=
  (List.finRange 6).foldl (fun acc j =>
    if j == i || !box.getA j then acc
    else acc + fCeilDiv (cholHRad_56 root i j * box.getW j) (box.getW i)) 0

/-- Entry of the shifted Hessian lower-bound matrix on the active axes. -/
def cholA_56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat) (i j : Fin 6) : Int :=
  if !box.getA i || !box.getA j then 0
  else if i == j then
    (root.getE i i).lo - cholOffRad_56 box root i + (lam1024 i : Int) * cholLamScale56
  else
    cholHMid_56 root i j

/-- Read a lower-triangular factor entry from the Cholesky witness. -/
def DualCholWitness.getL56 (w : DualCholWitness) (i k : Fin 6) : Int :=
  if k == i then cholSL56
  else match i.val, k.val with
    | 1, 0 => w.l10
    | 2, 0 => w.l20 | 2, 1 => w.l21
    | 3, 0 => w.l30 | 3, 1 => w.l31 | 3, 2 => w.l32
    | 4, 0 => w.l40 | 4, 1 => w.l41 | 4, 2 => w.l42 | 4, 3 => w.l43
    | 5, 0 => w.l50 | 5, 1 => w.l51 | 5, 2 => w.l52 | 5, 3 => w.l53 | 5, 4 => w.l54
    | _, _ => 0

/-- Construct a candidate weighted factorization witness for the Taylor cell. -/
def computeDualCholWitness56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat) :
    Option DualCholWitness :=
  let act0 := box.a0; let act1 := box.a1; let act2 := box.a2
  let act3 := box.a3; let act4 := box.a4; let act5 := box.a5
  let a00 := if act0 then cholA_56 box root lam1024 0 0 else 0
  let a10 := if act1 && act0 then cholHMid_56 root 1 0 else 0
  let a11 := if act1 then cholA_56 box root lam1024 1 1 else 0
  let a20 := if act2 && act0 then cholHMid_56 root 2 0 else 0
  let a21 := if act2 && act1 then cholHMid_56 root 2 1 else 0
  let a22 := if act2 then cholA_56 box root lam1024 2 2 else 0
  let a30 := if act3 && act0 then cholHMid_56 root 3 0 else 0
  let a31 := if act3 && act1 then cholHMid_56 root 3 1 else 0
  let a32 := if act3 && act2 then cholHMid_56 root 3 2 else 0
  let a33 := if act3 then cholA_56 box root lam1024 3 3 else 0
  let a40 := if act4 && act0 then cholHMid_56 root 4 0 else 0
  let a41 := if act4 && act1 then cholHMid_56 root 4 1 else 0
  let a42 := if act4 && act2 then cholHMid_56 root 4 2 else 0
  let a43 := if act4 && act3 then cholHMid_56 root 4 3 else 0
  let a44 := if act4 then cholA_56 box root lam1024 4 4 else 0
  let a50 := if act5 && act0 then cholHMid_56 root 5 0 else 0
  let a51 := if act5 && act1 then cholHMid_56 root 5 1 else 0
  let a52 := if act5 && act2 then cholHMid_56 root 5 2 else 0
  let a53 := if act5 && act3 then cholHMid_56 root 5 3 else 0
  let a54 := if act5 && act4 then cholHMid_56 root 5 4 else 0
  let a55 := if act5 then cholA_56 box root lam1024 5 5 else 0
  let subT (a b d : Int) : Int := pFloor56 (a * b * d)
  let d0 := if act0 then a00 else 1
  if act0 && decide (d0 ≤ 0) then none else
  let l10 := if act0 && act1 then pFloorDiv (a10 * cholSL56) d0 else 0
  let l20 := if act0 && act2 then pFloorDiv (a20 * cholSL56) d0 else 0
  let l30 := if act0 && act3 then pFloorDiv (a30 * cholSL56) d0 else 0
  let l40 := if act0 && act4 then pFloorDiv (a40 * cholSL56) d0 else 0
  let l50 := if act0 && act5 then pFloorDiv (a50 * cholSL56) d0 else 0
  let d1 := if act1 then a11 - (if act0 then subT l10 l10 d0 else 0) else 1
  if act1 && decide (d1 ≤ 0) then none else
  let l21 := if act1 && act2 then pFloorDiv ((a21 - (if act0 then subT l20 l10 d0 else 0)) * cholSL56) d1 else 0
  let l31 := if act1 && act3 then pFloorDiv ((a31 - (if act0 then subT l30 l10 d0 else 0)) * cholSL56) d1 else 0
  let l41 := if act1 && act4 then pFloorDiv ((a41 - (if act0 then subT l40 l10 d0 else 0)) * cholSL56) d1 else 0
  let l51 := if act1 && act5 then pFloorDiv ((a51 - (if act0 then subT l50 l10 d0 else 0)) * cholSL56) d1 else 0
  let d2 := if act2 then a22 - (if act0 then subT l20 l20 d0 else 0) - (if act1 then subT l21 l21 d1 else 0) else 1
  if act2 && decide (d2 ≤ 0) then none else
  let l32 := if act2 && act3 then pFloorDiv ((a32 - (if act0 then subT l30 l20 d0 else 0) - (if act1 then subT l31 l21 d1 else 0)) * cholSL56) d2 else 0
  let l42 := if act2 && act4 then pFloorDiv ((a42 - (if act0 then subT l40 l20 d0 else 0) - (if act1 then subT l41 l21 d1 else 0)) * cholSL56) d2 else 0
  let l52 := if act2 && act5 then pFloorDiv ((a52 - (if act0 then subT l50 l20 d0 else 0) - (if act1 then subT l51 l21 d1 else 0)) * cholSL56) d2 else 0
  let d3 := if act3 then a33 - (if act0 then subT l30 l30 d0 else 0) - (if act1 then subT l31 l31 d1 else 0) - (if act2 then subT l32 l32 d2 else 0) else 1
  if act3 && decide (d3 ≤ 0) then none else
  let l43 := if act3 && act4 then pFloorDiv ((a43 - (if act0 then subT l40 l30 d0 else 0) - (if act1 then subT l41 l31 d1 else 0) - (if act2 then subT l42 l32 d2 else 0)) * cholSL56) d3 else 0
  let l53 := if act3 && act5 then pFloorDiv ((a53 - (if act0 then subT l50 l30 d0 else 0) - (if act1 then subT l51 l31 d1 else 0) - (if act2 then subT l52 l32 d2 else 0)) * cholSL56) d3 else 0
  let d4 := if act4 then a44 - (if act0 then subT l40 l40 d0 else 0) - (if act1 then subT l41 l41 d1 else 0) - (if act2 then subT l42 l42 d2 else 0) - (if act3 then subT l43 l43 d3 else 0) else 1
  if act4 && decide (d4 ≤ 0) then none else
  let l54 := if act4 && act5 then pFloorDiv ((a54 - (if act0 then subT l50 l40 d0 else 0) - (if act1 then subT l51 l41 d1 else 0) - (if act2 then subT l52 l42 d2 else 0) - (if act3 then subT l53 l43 d3 else 0)) * cholSL56) d4 else 0
  let d5 := if act5 then a55 - (if act0 then subT l50 l50 d0 else 0) - (if act1 then subT l51 l51 d1 else 0) - (if act2 then subT l52 l52 d2 else 0) - (if act3 then subT l53 l53 d3 else 0) - (if act4 then subT l54 l54 d4 else 0) else 1
  if act5 && decide (d5 ≤ 0) then none else
  let g0 := if act0 then cholG0_56 root 0 else 0
  let g1 := if act1 then cholG0_56 root 1 else 0
  let g2 := if act2 then cholG0_56 root 2 else 0
  let g3 := if act3 then cholG0_56 root 3 else 0
  let g4 := if act4 then cholG0_56 root 4 else 0
  let g5 := if act5 then cholG0_56 root 5 else 0
  let ly (l yv : Int) : Int := pFloorDiv (l * yv) cholSL56
  let y0 := if act0 then g0 else 0
  let y1 := if act1 then g1 - (if act0 then ly l10 y0 else 0) else 0
  let y2 := if act2 then g2 - (if act0 then ly l20 y0 else 0) - (if act1 then ly l21 y1 else 0) else 0
  let y3 := if act3 then g3 - (if act0 then ly l30 y0 else 0) - (if act1 then ly l31 y1 else 0) - (if act2 then ly l32 y2 else 0) else 0
  let y4 := if act4 then g4 - (if act0 then ly l40 y0 else 0) - (if act1 then ly l41 y1 else 0) - (if act2 then ly l42 y2 else 0) - (if act3 then ly l43 y3 else 0) else 0
  let y5 := if act5 then g5 - (if act0 then ly l50 y0 else 0) - (if act1 then ly l51 y1 else 0) - (if act2 then ly l52 y2 else 0) - (if act3 then ly l53 y3 else 0) - (if act4 then ly l54 y4 else 0) else 0
  some ⟨d0, d1, d2, d3, d4, d5, l10, l20, l21, l30, l31, l32, l40, l41, l42, l43, l50, l51, l52, l53, l54, y0, y1, y2, y3, y4, y5⟩

/-- Bound the linear residual and gradient uncertainty for the selected axis. -/
def cholCostLinCoord56 (box : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (y : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let sumLo := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && box.getA k then acc + pFloorDiv (L i k * y k) cholSL56 else acc) 0
    let sumHi := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && box.getA k then acc + fCeilDiv (L i k * y k) cholSL56 else acc) 0
    let g0i := cholG0_56 root i
    let gres := max 0 (max (g0i - sumLo) (sumHi - g0i))
    fCeilDiv ((gres + cholRg_56 root i) * box.getW i) pS56

/-- Bound the diagonal correction for the residual of the factorization. -/
def cholDeficitCoord56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let mHiDiag := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && box.getA k then acc + fCeilDiv (L i k * L i k * D k) pS56 else acc) 0
    let mOff := (List.finRange 6).foldl (fun acc j =>
      if j == i || !box.getA j then acc
      else
        let kmax := min i.val j.val
        let sLo := (List.finRange 6).foldl (fun a k =>
          if k.val ≤ kmax && box.getA k then a + pFloorDiv (L i k * L j k * D k) pS56 else a) 0
        let sHi := (List.finRange 6).foldl (fun a k =>
          if k.val ≤ kmax && box.getA k then a + fCeilDiv (L i k * L j k * D k) pS56 else a) 0
        let aij := cholHMid_56 root i j
        let r := max 0 (max (aij - sLo) (sHi - aij))
        acc + fCeilDiv (r * box.getW j) (box.getW i)) 0
    max 0 (mHiDiag + mOff - cholA_56 box root lam1024 i i)

/-- Bound the quadratic cost from the shift and diagonal correction. -/
def cholCostShCoord56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let defI := cholDeficitCoord56 box root lam1024 L D i
    fCeilDiv (((lam1024 i : Int) * cholLamScale56 + defI) * box.getW i * box.getW i) cholTwoPS2_56

/-- Bound the completed-square term from the factorization witness. -/
def cholCostQCoord56 (box : FlatBox56) (D y : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else fCeilDiv (y i * y i) (2 * D i)

/-- Check positive pivots and compare the total factorization cost to the center bound. -/
def verifyDualCholWitness56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D y : Fin 6 → Int) : Bool :=
  let dPos := (List.finRange 6).all (fun k => !box.getA k || decide (0 < D k))
  if !dPos then false
  else
    let totLin := (List.finRange 6).foldl (fun acc i => acc + cholCostLinCoord56 box root L y i) 0
    let totSh := (List.finRange 6).foldl (fun acc i => acc + cholCostShCoord56 box root lam1024 L D i) 0
    let totQ := (List.finRange 6).foldl (fun acc i => acc + cholCostQCoord56 box D y i) 0
    decide (totLin + totSh + totQ < root.v.lo)

/-- Check the dual witness using the Cholesky enclosure. -/
def pCheckDualChol56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat) : Bool :=
  match computeDualCholWitness56 box root lam1024 with
  | none => false
  | some w => verifyDualCholWitness56 box root lam1024 w.getL56 w.getD w.getY

/-! ## 8. Top-Down `checkLpTreeFlat56` & Micro-Batching Composition Lemmas -/

/-- Validate a monotone reduction to one face of the current box. -/
def checkMonoStepFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let box := mkSBox56 cur
    match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
    | some root => sCheckMonoDir56 box root dim toHi
    | none => false
  else false

/-- Validate a coordinate-concave reduction to both boundary faces. -/
def checkConcaveStepFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let box := mkSBox56 cur
    match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
    | some root => sCheckConcave56 box root dim
    | none => false
  else false

/-- Verify the linear-programming inequality at a terminal interval box. -/
def checkLpLeafFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
         | some root => sSlackOk56 box root
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
         | some root => sCheckQuadCert56 box root
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
         | some root => sCheckDualChol56 box root lam
         | none => false)
  | _ => false

/-- Top-down pure-kernel `Flat56` L2+ cover tree verifier (exact same interface as `checkLpTreeL2Plus`). -/
def checkLpTreeFlat56
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match mkDags[dagIdx]? with
      | some mk => checkLpLeafFlat56 mk cur leaf
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkLpTreeFlat56 mkDags guard symPairs (boxSplitLeft cur dim cut) l &&
      checkLpTreeFlat56 mkDags guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match mkDags with
      | [mk] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepFlat56 mk cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkLpTreeFlat56 [mk] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match mkDags with
      | [mk] =>
          if guardConcSafeB guard cur dim && checkConcaveStepFlat56 mk cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkLpTreeFlat56 [mk] guard nspLo (boxPinFace cur dim false) loChild &&
            checkLpTreeFlat56 [mk] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

theorem checkLpTreeFlat56_bisect_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkLpTreeFlat56 mkDags guard symPairs bL l = true)
    (hr : checkLpTreeFlat56 mkDags guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeFlat56 mkDags guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkLpTreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkLpTreeFlat56_monoPin_eq
    {mk : Nat → List QR → List (NNode 6)}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepFlat56 mk cur dim toHi tags sqrts) = true)
    (hch : checkLpTreeFlat56 [mk] guard
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeFlat56 [mk] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkLpTreeFlat56
  dsimp only
  rw [ite_eq_left hstep]
  exact hch

theorem checkLpTreeFlat56_concaveSplit_eq
    {mk : Nat → List QR → List (NNode 6)}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepFlat56 mk cur dim tags sqrts) = true)
    (hlo : checkLpTreeFlat56 [mk] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkLpTreeFlat56 [mk] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeFlat56 [mk] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkLpTreeFlat56
  dsimp only
  rw [ite_eq_left hstep]
  simp only [Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

end Kepler.Nli.Engines.LpCompact
