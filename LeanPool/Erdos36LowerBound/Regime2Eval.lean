/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.TrigArithmetic

/-!
# Pure-Integer Fixed-Point Evaluator for Regime II Certificates

Defines the pure-`Int` interval arithmetic (`2^-36` scale matching `TrigBounds.sinCosInt`)
used by `Regime2Bin0Cert`, `Regime2Bin1Cert`, and `Regime2Bin2Cert` to certify the three
trigonometric witness bins covering `μ_f ∈ [81/25000, 11/50]`.
-/

@[expose] public section

open Erdos36.TrigBounds

namespace Erdos36.Regime2Eval

/-- Denominator of the test points used to sample each Regime II weight. -/
def D2 : Int := 512
/-- Common fixed-point denominator for the Regime II coefficient data. -/
def CDEN : Int := 1000000000
/-- Denominator for frequencies in the certificate that are given as rationals. -/
def XIDEN : Int := 1000000

/-- A Regime II frequency and its weight and phase coefficients. -/
structure FreqItem where
  /-- Whether the frequency is specified as a multiple of π. -/
  isPiMult : Bool
  /-- Stored numerator or multiple of π of the frequency. -/
  xiNum : Int
  /-- Numerator of the weight coefficient. -/
  lamNum : Int
  /-- Numerator of the phase coefficient. -/
  alphaNum : Int

/-- Certificate coefficients for one range of the Regime II moment. -/
structure BinData where
  /-- Numerator of the lower endpoint of the moment range. -/
  muLoNum : Int
  /-- Denominator of the lower endpoint of the moment range. -/
  muLoDen : Int
  /-- Numerator of the upper endpoint of the moment range. -/
  muHiNum : Int
  /-- Denominator of the upper endpoint of the moment range. -/
  muHiDen : Int
  /-- Numerator of the constant polynomial coefficient. -/
  c0Num : Int
  /-- Numerator of the linear polynomial coefficient. -/
  c1Num : Int
  /-- Numerator of the quadratic polynomial coefficient. -/
  c2Num : Int
  /-- Integer frequencies and coefficients of the sine terms. -/
  gamSin : List (Nat × Int)
  /-- Frequency and phase data for the remaining trigonometric terms. -/
  freqs : List FreqItem
  /-- Fixed-point bound on the second derivative of the weight. -/
  b2Int : Int

/-- Given `den > 0` and `lo ≤ x ≤ hi`, returns `(rLo, rHi)` with `rLo ≤ (num / den) * x ≤ rHi`. -/
def scaleIntInterval (num den lo hi : Int) : Int × Int :=
  let a := num * lo
  let b := num * hi
  (min a b / den, (max a b + den - 1) / den)

/-- Given `0 < denLo ≤ den ≤ denHi` and `lo ≤ x ≤ hi`, returns `(rLo, rHi)` with `rLo ≤ x / den ≤
rHi`. -/
def divPosInterval (lo hi denLo denHi : Int) : Int × Int :=
  (min (lo / denLo) (lo / denHi), max ((hi + denLo - 1) / denLo) ((hi + denHi - 1) / denHi))

/-- Accumulate fixed-point weight and primitive bounds for the sine series. -/
def addGamTerms (tNum : Int) : List (Nat × Int) → Int × Int × Int × Int → Int × Int × Int × Int
  | [], acc => acc
  | (m, gnum) :: rest, (wLo, wHi, fLo, fHi) =>
    let k : Int := (m : Int) * tNum
    let a := k * piLo36
    let b := k * piHi36
    let xLo := min a b / D2
    let xHi := (max a b + D2 - 1) / D2
    let (s, c, e) := sinCosInt xLo xHi
    let (tLo, tHi) := scaleIntInterval gnum CDEN (s - e) (s + e)
    let a1 := (-gnum) * TS * (c - e)
    let a2 := (-gnum) * TS * (c + e)
    let (uLo, uHi) := divPosInterval (min a1 a2) (max a1 a2) (CDEN * (m : Int) * piLo36) (CDEN * (m
      : Int) * piHi36)
    addGamTerms tNum rest (wLo + tLo, wHi + tHi, fLo + uLo, fHi + uHi)

/-- Accumulate fixed-point weight and primitive bounds for the frequency data. -/
def addFreqTerms (tNum : Int) : List FreqItem → Int × Int × Int × Int → Int × Int × Int × Int
  | [], acc => acc
  | it :: rest, (wLo, wHi, fLo, fHi) =>
    let (xLo, xHi) :=
      if it.isPiMult then
        let k := it.xiNum * tNum
        let a := k * piLo36
        let b := k * piHi36
        (min a b / D2, (max a b + D2 - 1) / D2)
      else
        let v := it.xiNum * tNum * TS
        let den := XIDEN * D2
        (v / den, (v + den - 1) / den)
    let (s, c, e) := sinCosInt xLo xHi
    let (asLo, asHi) := scaleIntInterval it.alphaNum CDEN (s - e) (s + e)
    let (tLo, tHi) := scaleIntInterval (-it.lamNum) CDEN ((c - e) - asHi) ((c + e) - asLo)
    let (acLo, acHi) := scaleIntInterval it.alphaNum CDEN (c - e) (c + e)
    let sumLo := (s - e) + acLo
    let sumHi := (s + e) + acHi
    let (uLo, uHi) :=
      if it.isPiMult then
        let a1 := (-it.lamNum) * TS * sumLo
        let a2 := (-it.lamNum) * TS * sumHi
        divPosInterval (min a1 a2) (max a1 a2) (CDEN * it.xiNum * piLo36) (CDEN * it.xiNum * piHi36)
      else
        scaleIntInterval (-it.lamNum * XIDEN) (CDEN * it.xiNum) sumLo sumHi
    addFreqTerms tNum rest (wLo + tLo, wHi + tHi, fLo + uLo, fHi + uHi)

/-- Rigorous fixed-point enclosure `(wLo, wHi, fLo, fHi)` for `W(tNum/D2)` and `F(tNum/D2)` at
scale `TS`. -/
def evalNode (bin : BinData) (tNum : Int) : Int × Int × Int × Int :=
  let pW := (bin.c0Num * D2 * D2 + bin.c1Num * tNum * D2 + bin.c2Num * tNum * tNum) * TS
  let dW := CDEN * D2 * D2
  let wLo0 := pW / dW
  let wHi0 := (pW + dW - 1) / dW
  let pF := (6 * bin.c0Num * tNum * D2 * D2 + 3 * bin.c1Num * tNum * tNum * D2 +
    2 * bin.c2Num * tNum * tNum * tNum) * TS
  let dF := 6 * CDEN * D2 * D2 * D2
  let fLo0 := pF / dF
  let fHi0 := (pF + dF - 1) / dF
  addFreqTerms tNum bin.freqs (addGamTerms tNum bin.gamSin (wLo0, wHi0, fLo0, fHi0))

/-- Upper bound on `TS * ∫_{a/D2}^{b/D2} max(W(t), 0) dt` matching
`TrigBounds.integral_max_zero_le_of_envelope`. -/
def segBound (B2 a waLo waHi faLo b wbLo wbHi fbHi : Int) : Int :=
  let h := b - a
  let eps := (B2 * h * h * TS + 8 * D2 * D2 - 1) / (8 * D2 * D2)
  if max waHi wbHi + eps ≤ 0 then 0
  else if 0 ≤ min waLo wbLo - eps then fbHi - faLo
  else
    let ua := max (waHi + eps) 0
    let ub := max (wbHi + eps) 0
    (h * (ua + ub) + 2 * D2 - 1) / (2 * D2)

/-- Evaluate the fixed-point weight and primitive bounds at all listed nodes. -/
def evalNodes (bin : BinData) : List Int → List (Int × Int × Int × Int × Int)
  | [] => []
  | t :: ts =>
    let (wLo, wHi, fLo, fHi) := evalNode bin t
    (t, wLo, wHi, fLo, fHi) :: evalNodes bin ts

/-- Add the positive-part integral bounds over successive node pairs. -/
def sumSegBounds (B2 : Int) : List (Int × Int × Int × Int × Int) → Int
  | [] => 0
  | [_] => 0
  | (a, waLo, waHi, faLo, _) :: (b, wbLo, wbHi, fbLo, fbHi) :: rest =>
    segBound B2 a waLo waHi faLo b wbLo wbHi fbHi +
      sumSegBounds B2 ((b, wbLo, wbHi, fbLo, fbHi) :: rest)

/-- Test that consecutive sampling nodes are strictly increasing. -/
def isStrictInc : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

/-- Check endpoints, strict order, and the integral bound of one sampling chunk. -/
def checkChunk (bin : BinData) (a b : Int) (nodes : List Int) (bound : Int) : Bool :=
  nodes.head? == some a && nodes.getLast? == some b && isStrictInc nodes &&
  decide (sumSegBounds bin.b2Int (evalNodes bin nodes) ≤ bound)

/-- Sum the second-derivative bounds for the sine terms. -/
def sumGamB2 : List (Nat × Int) → Int
  | [] => 0
  | (m, g) :: rest =>
    let t := ((Int.natAbs g : Int) * (m : Int) * (m : Int) * piHi36 * piHi36 + CDEN * TS - 1) /
      (CDEN * TS)
    t + sumGamB2 rest

/-- Sum the second-derivative bounds for the frequency terms. -/
def sumFreqB2 : List FreqItem → Int
  | [] => 0
  | it :: rest =>
    let t :=
      if it.isPiMult then
        (it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum * piHi36 *
          piHi36 +
          CDEN * CDEN * TS - 1) / (CDEN * CDEN * TS)
      else
        (it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum * TS +
          CDEN * CDEN * XIDEN * XIDEN - 1) / (CDEN * CDEN * XIDEN * XIDEN)
    t + sumFreqB2 rest

/-- Check the Regime II range, coefficient constraints, and derivative bound. -/
def checkB2 (bin : BinData) : Bool :=
  let tPoly := (2 * (Int.natAbs bin.c2Num : Int) * TS + CDEN - 1) / CDEN
  decide (bin.c2Num ≤ 0) &&
  decide (0 < bin.muLoDen) && decide (0 < bin.muHiDen) &&
  decide (bin.muLoNum * bin.muHiDen ≤ bin.muHiNum * bin.muLoDen) &&
  bin.gamSin.all (fun p => decide (0 < p.1)) &&
  bin.freqs.all (fun f => decide (0 ≤ f.lamNum) && decide (0 < f.xiNum) && (!f.isPiMult ||
    f.alphaNum == 0)) &&
  decide (tPoly + sumGamB2 bin.gamSin + sumFreqB2 bin.freqs ≤ bin.b2Int * TS)

/-- Integer lower bound from the polynomial part of the numerator over one moment range. -/
def polyMuLo (bin : BinData) (p q : Int) : Int :=
  ((3 * bin.c0Num * q * q + 6 * bin.c1Num * p * q +
    bin.c2Num * (2 * q * q + 6 * p * p)) * TS) / (3 * CDEN * q * q)

/-- Sum the conservative frequency penalties for the numerator lower bound. -/
def sumFreqPen : List FreqItem → Int
  | [] => 0
  | it :: rest =>
    let t :=
      if it.isPiMult then 0
      else
        let v := it.xiNum * TS
        let (s, _, e) := sinCosInt (v / XIDEN) ((v + XIDEN - 1) / XIDEN)
        let sAbs := (Int.natAbs s : Int) + e
        let nT := it.lamNum * (CDEN * CDEN + it.alphaNum * it.alphaNum) * sAbs * sAbs * XIDEN *
          XIDEN
        let dT := CDEN * CDEN * CDEN * TS * it.xiNum * it.xiNum
        (nT + dT - 1) / dT
    t + sumFreqPen rest

/-- Check the proposed lower bound on the certificate numerator. -/
def checkNumLo (bin : BinData) (numLo : Int) : Bool :=
  let pLo := min (polyMuLo bin bin.muLoNum bin.muLoDen) (polyMuLo bin bin.muHiNum bin.muHiDen)
  decide (numLo ≤ pLo - sumFreqPen bin.freqs)


/-- Test that the supplied chunk intervals join from the first to last endpoint. -/
def checkGroupChain (a b : Int) : List (Int × Int × List Int × Int) → Bool
  | [] => a == b
  | (x, y, _, _) :: rest => (a == x) && checkGroupChain y b rest

/-- Add the stored integral bounds for all chunks in a certificate group. -/
def sumGroupBounds : List (Int × Int × List Int × Int) → Int
  | [] => 0
  | (_, _, _, bnd) :: rest => bnd + sumGroupBounds rest

theorem checkGroupChain_append (a m b : Int) (xs ys : List (Int × Int × List Int × Int))
    (hx : checkGroupChain a m xs = true) (hy : checkGroupChain m b ys = true) :
    checkGroupChain a b (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [checkGroupChain, beq_iff_eq] at hx
    subst hx; exact hy
  | cons hd tl ih =>
    rcases hd with ⟨x, y, nds, bnd⟩
    simp only [List.cons_append, checkGroupChain, Bool.and_eq_true, beq_iff_eq] at hx ⊢
    exact ⟨hx.1, ih y hx.2⟩

theorem sumGroupBounds_append (xs ys : List (Int × Int × List Int × Int)) :
    sumGroupBounds (xs ++ ys) = sumGroupBounds xs + sumGroupBounds ys := by
  induction xs with
  | nil => simp [sumGroupBounds]
  | cons hd tl ih =>
    rcases hd with ⟨x, y, nds, bnd⟩
    simp [sumGroupBounds, ih, Int.add_assoc]

end Erdos36.Regime2Eval
