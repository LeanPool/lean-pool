/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval
public import LeanPool.YuHalfStability.YuHalf.Cert.ProfileEval

/-!
# `YuHalf.Cert.Check3Eval`: Check 3 Pure-Core Verifier (`n ≤ 3` Base Cases & `n = 4` `b₄` Bound)

Pure Lean 4 core with dependencies on `YuHalf.Cert.KernelEval` and `YuHalf.Cert.ProfileEval`.
`check3All` follows the third check (lines 1475–1611) in
`yu_gm_090_1_bundle/cert_yu_gm_arb.py` from the
[released high-correlation bundle](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/yu_gm_090_1_bundle.tar.zst).

* **3a (`checkMono3Base`)**: Enumerates all 256 truth tables `mask < 256` on `{0, 1}³`, verifies
  exact counts (`2` constants, `3` dictators, `15` with strict inequality). For each of those
  15 functions it certifies `√(y(d) · z(d)) - S_iso(k / 8) ≥ 2221670 / 100000000 > 0`
  uniformly across all 64 contiguous rational intervals partitioning `d ∈ [0, 1/20]`.
* **3b (`checkMono4B4`)**: Represents monotone truth tables on `{0, 1}⁴` by pairs
  `(lo8, hi8)` of monotone `{0, 1}³` tables with `lo8 ≤ hi8` bitwise. There are 168 pairs.
  It verifies `∑_{b=0}^3 Inf_b(h) ≤ b₄(2 E[h] - 1)` in units scaled by 8.
-/

@[expose] public section

namespace YuHalf.Cert.Check3Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval

/-! ## Bitwise Truth-Table Helpers on `{0, 1}³` and `{0, 1}⁴` -/

/-- Read the bit indexed by `x` from a natural-number mask. -/
def bitAt (mask x : Nat) : Nat :=
  Nat.land (Nat.shiftRight mask x) 1

/-- Count set bits in a three-bit cube vertex. -/
def popcount3Bits (v : Nat) : Nat :=
  Nat.add (Nat.land v 1)
    (Nat.add (Nat.land (Nat.shiftRight v 1) 1) (Nat.land (Nat.shiftRight v 2) 1))

/-- Check monotonicity in the comparisons between one vertex and its successors. -/
def checkMono3Pair (mask u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let okUV :=
      bsel (Nat.beq (Nat.land u v) u)
        (bsel (Nat.blt (bitAt mask v) (bitAt mask u)) false true)
        true
    band okUV (checkMono3Pair mask u v)

/-- Check all coordinate comparisons based at one vertex of the three-dimensional cube. -/
def checkMono3Row (mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 => band (checkMono3Pair mask u 8) (checkMono3Row mask u)

/-- `true` iff `mask < 256` defines a monotone Boolean function on `{0, 1}³`. -/
def isMono3 (mask : Nat) : Bool :=
  checkMono3Row mask 8

/-- Count the selected vertices of a three-dimensional cube mask recursively. -/
def popcount8Loop (mask : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => Nat.add (bitAt mask x) (popcount8Loop mask x)

/-- Count the selected vertices in the eight-entry truth table. -/
def popcount8 (mask : Nat) : Nat :=
  popcount8Loop mask 8

/-- Recognize the three increasing coordinate functions on the three-dimensional cube. -/
def isDict3 (mask : Nat) : Bool :=
  bor (Nat.beq mask 0xAA) (bor (Nat.beq mask 0xCC) (Nat.beq mask 0xF0))

/-- Construct the truth table of the reflected complement recursively. -/
def dualMaskLoop (mask : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 =>
    let b := Nat.sub 1 (bitAt mask (Nat.sub 7 x))
    Nat.add (Nat.shiftLeft b x) (dualMaskLoop mask x)

/-- Compute the reflected complement of a three-dimensional truth table. -/
def dualMask3 (mask : Nat) : Nat :=
  dualMaskLoop mask 8

/-! ## Cancellation-Free Vertex Evaluator `G((T_ρ f)(x)) / s(d)` on `d_iv ⊆ [0, 1/20]` -/

/-- Tally the truth-table contributions by Hamming distance from a fixed vertex. -/
def countDiffLoop (mask bx x : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, acc => acc
  | y + 1, (c1, c2, c3) =>
    let acc' :=
      bsel (Nat.beq (bitAt mask y) bx) (c1, c2, c3)
        (let hd := popcount3Bits (Nat.xor x y)
         bsel (Nat.beq hd 1) (Nat.add c1 1, c2, c3)
           (bsel (Nat.beq hd 2) (c1, Nat.add c2 1, c3)
             (bsel (Nat.beq hd 3) (c1, c2, Nat.add c3 1) (c1, c2, c3))))
    countDiffLoop mask bx x y acc'

/-- Evaluate the normalized profile bound at a single noisy cube vertex. -/
def evalGVertexOverS (mask x : Nat) (dIv : B) : B :=
  let bx := bitAt mask x
  let (c1, c2, c3) := countDiffLoop mask bx x 8 (0, 0, 0)
  let om := B.sub B.one dIv
  let bc1 := B.ofInt (Int.ofNat c1)
  let bc2 := B.ofInt (Int.ofNat c2)
  let bc3 := B.ofInt (Int.ofNat c3)
  let q := B.add (B.mul bc1 (B.sq om))
    (B.add (B.mul bc2 (B.mul dIv om)) (B.mul bc3 (B.sq dIv)))
  let sd := B.sqrtNonneg dIv
  let sDen := B.mul B.two (B.sub B.one (B.div sd (B.add B.one (B.sqrt om))))
  bsel (Nat.beq bx 1)
    (bsel (Nat.blt 0 c1)
      (let sqQ := B.sqrt q
       let tArg := B.mul sd sqQ
       B.div (B.mul sqQ (gtildeVal tArg)) sDen)
      (let q2 := B.add (B.mul bc2 om) (B.mul bc3 dIv)
       let sqQ2 := B.sqrtNonneg q2
       B.div (B.mul (B.mul sd sqQ2) (gtildeVal (B.mul dIv sqQ2))) sDen))
    (let tArg := B.sqrtNonneg (B.mul dIv q)
     B.div (B.mul (B.mul sd q) (B.sub fourL (B.mul tArg (psiVal tArg)))) sDen)

/-- Sum the normalized profile bounds over an initial segment of cube vertices. -/
def sumVerticesLoop (mask : Nat) (dIv : B) : Nat → B → B
  | 0, acc => acc
  | x + 1, acc => sumVerticesLoop mask dIv x (B.add acc (evalGVertexOverS mask x dIv))

/-- Average the normalized profile bounds over the eight vertices. -/
def avgGOverS (mask : Nat) (dIv : B) : B :=
  B.div (sumVerticesLoop mask dIv 8 B.zero) B.eight

/-! ## 3a. All 64 Contiguous `d`-Intervals in `[0, 1/20]` (`[0, 160/3200]`) -/

/-- Dyadic noise interval at the given index in the verification partition. -/
def dIntervalAt (idx : Nat) : B :=
  bsel (Nat.blt idx 16)
    (B.hull (B.ofRat (Int.ofNat idx) 3200) (B.ofRat (Int.ofNat (Nat.add idx 1)) 3200))
    (let j := Nat.sub idx 16
     let lo := Nat.add 16 (Nat.mul 3 j)
     let hi := Nat.add 16 (Nat.mul 3 (Nat.add j 1))
     B.hull (B.ofRat (Int.ofNat lo) 3200) (B.ofRat (Int.ofNat hi) 3200))

/-- Rational lower bound required in the strict base-case checks. -/
def minStrictMargin : B := B.ofRat 2221670 100000000

/-- Verify the strict margin for one truth table over the noise partition. -/
def checkStrictMaskLoop (mask dualM : Nat) (sc : B) : Nat → Bool
  | 0 => true
  | idx + 1 =>
    let dIv := dIntervalAt idx
    let yIv := avgGOverS mask dIv
    let zIv := avgGOverS dualM dIv
    let gap := B.sub (B.sqrt (B.mul yIv zIv)) sc
    band (B.le minStrictMargin gap) (checkStrictMaskLoop mask dualM sc idx)

/-- Collect the monotone three-dimensional truth tables by bounded enumeration. -/
def collectMono3Loop : Nat → List Nat → List Nat
  | 0, acc => acc
  | m + 1, acc =>
    collectMono3Loop m (bsel (isMono3 m) (m :: acc) acc)

/-- List of monotone truth tables on the three-dimensional cube. -/
def mono3List : List Nat := collectMono3Loop 256 []

/-- Run the base-case inequalities for each table in a list. -/
def checkMono3List : List Nat → Nat → Nat → Nat → Bool
  | [], nC, nD, nS =>
    band (Nat.beq nC 2) (band (Nat.beq nD 3) (Nat.beq nS 15))
  | mask :: rest, nC, nD, nS =>
    let k := popcount8 mask
    bsel (bor (Nat.beq k 0) (Nat.beq k 8))
      (checkMono3List rest (Nat.add nC 1) nD nS)
      (bsel (isDict3 mask)
        (checkMono3List rest nC (Nat.add nD 1) nS)
        (let sc := SValPt (B.ofRat (Int.ofNat k) 8)
         let dualM := dualMask3 mask
         band (checkStrictMaskLoop mask dualM sc 64)
           (checkMono3List rest nC nD (Nat.add nS 1))))

/-- Boolean certificate for all three-dimensional base cases. -/
def checkMono3Base : Bool :=
  band (Nat.beq mono3List.length 20) (checkMono3List mono3List 0 0 0)

/-! ## 3b. All 168 Monotone `n = 4` Truth Tables for `b₄` Influence Bound -/

/-- Total contribution of Hamming-distance counts for a truth table. -/
def totDiff3 (mask : Nat) : Nat :=
  let d0 := popcount8 (Nat.xor (Nat.land mask 0x55) (Nat.land (Nat.shiftRight mask 1) 0x55))
  let d1 := popcount8 (Nat.xor (Nat.land mask 0x33) (Nat.land (Nat.shiftRight mask 2) 0x33))
  let d2 := popcount8 (Nat.xor (Nat.land mask 0x0F) (Nat.land (Nat.shiftRight mask 4) 0x0F))
  Nat.add d0 (Nat.add d1 d2)

/-- Scaled lower bound used for the four-dimensional auxiliary count. -/
def b4Bound32 (k4 : Nat) : Nat :=
  let twoK := Nat.mul 2 k4
  let absDiff := Nat.add (Nat.sub twoK 16) (Nat.sub 16 twoK)
  let bMid := Nat.sub 18 absDiff
  let bEnd := Nat.mul 4 (B.natMin k4 (Nat.sub 16 k4))
  B.natMin 12 (B.natMin bMid bEnd)

/-- Check the truth tables for one fixed lower slice of a four-dimensional function. -/
def checkMono4Inner (lo8 kLo dLo : Nat) : List Nat → Nat → Bool × Nat
  | [], cnt => (true, cnt)
  | hi8 :: rest, cnt =>
    bsel (Nat.beq (Nat.land lo8 hi8) lo8)
      (let kHi := popcount8 hi8
       let dHi := totDiff3 hi8
       let d3 := Nat.sub kHi kLo
       let tot := Nat.add (Nat.add dLo dHi) d3
       let bnd := b4Bound32 (Nat.add kLo kHi)
       let okHere := bsel (Nat.blt bnd tot) false true
       let (okRest, cnt') := checkMono4Inner lo8 kLo dLo rest (Nat.add cnt 1)
       (band okHere okRest, cnt'))
      (checkMono4Inner lo8 kLo dLo rest cnt)

/-- Check all compatible lower and upper three-dimensional slices. -/
def checkMono4Outer (allM3 : List Nat) : List Nat → Nat → Bool
  | [], cnt => Nat.beq cnt 168
  | lo8 :: rest, cnt =>
    let (okRow, cnt') := checkMono4Inner lo8 (popcount8 lo8) (totDiff3 lo8) allM3 cnt
    band okRow (checkMono4Outer allM3 rest cnt')

/-- Boolean certificate for the four-dimensional auxiliary count bound. -/
def checkMono4B4 : Bool :=
  checkMono4Outer mono3List mono3List 0

/-- Master Check 3 certificate predicate (`n ≤ 3` base cases + `n = 4` `b₄` bound). -/
def check3All : Bool :=
  band checkMono3Base checkMono4B4

theorem check3All_true : check3All = true := by decide +kernel

end YuHalf.Cert.Check3Eval
