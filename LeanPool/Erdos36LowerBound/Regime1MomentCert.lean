/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime1IntegerArithmetic

/-! # Weight and moment checks for Regime I -/

@[expose] public section

open Erdos36.Regime1Data

namespace Erdos36.Regime1Cert

/-! ### Dimensions, Partition Order, and Autocorrelation Checks -/

/-- Check the lengths of the stored inputs to the Regime I certificate. -/
def checkDims : Bool :=
  qInt.length == 41 && aInt.length == 41 && edgesNum.length == 80 && invPNum.length == 79 &&
  zwHiTerms.length == 41 && zwLoTerms.length == 41 && iwLoTerms.length == 41 &&
  intPHiTerms.length == 79 &&
  momChunk0.length == 81 && momChunk1.length == 81 && momChunk2.length == 81 &&
  momChunk3.length == 81 && momApprox.length == 81 &&
  geTildeRows.length == 41 && geTildeRows.all (fun r => r.length == 41) &&
  goTildeRows.length == 40 && goTildeRows.all (fun r => r.length == 40) &&
  deApprox.length == 40 && deApprox.all (fun r => r.length == 40) &&
  doApprox.length == 40 && doApprox.all (fun r => r.length == 40) &&
  beCols.length == 40 && beCols.all (fun c => c.length == 41) &&
  boCols.length == 40 && boCols.all (fun c => c.length == 40) &&
  reCols.length == 40 && reCols.all (fun c => c.length == 40) &&
  roCols.length == 40 && roCols.all (fun c => c.length == 40) &&
  qeCols.length == 40 && qeCols.all (fun c => c.length == 41) &&
  qoCols.length == 40 && qoCols.all (fun c => c.length == 40)

theorem h_dims : checkDims = true := by decide +kernel

/-- Check that the weight-bin edges are strictly increasing. -/
def checkEdges : Bool :=
  edgesNum.getD 0 999 == 0 && edgesNum.getD 79 0 == 256 &&
  (List.range 79).all (fun b => edgesNum.getD b 0 < edgesNum.getD (b + 1) 0) &&
  invPNum.all (fun n => 0 < n)

theorem h_edges : checkEdges = true := by decide +kernel

/-- Integer autocorrelation of the certificate weight coefficients at a fixed lag. -/
def autocorrInt (d : Nat) : Int :=
  if d == 0 then sumSqList qInt
  else 2 * sumList ((List.range (41 - d)).map (fun m => qInt.getD m 0 * qInt.getD (m + d) 0))

/-- Check the stored autocorrelation coefficients against the integer weight data. -/
def checkAutocorr : Bool :=
  (List.range 41).all (fun d => aInt.getD d 0 == autocorrInt d)

theorem h_autocorr : checkAutocorr = true := by decide +kernel

/-! ### 60-Bit Scalar Constants & Final Regime I Bound -/

/-- Fixed-point scale 2^60 for the integer certificate. -/
def S60 : Int := 2 ^ 60

/-- Check `zwLoTerms[d] / 2^60 ≤ 4 * aInt[d] / (qDen^2 * (1 - 4*d^2)) ≤ zwHiTerms[d] / 2^60`. -/
def checkZwTerm (d : Nat) : Bool :=
  let a := aInt.getD d 0
  let lo := zwLoTerms.getD d 0
  let hi := zwHiTerms.getD d 0
  if d == 0 then
    lo * qDenSq ≤ 4 * a * S60 && 4 * a * S60 ≤ hi * qDenSq
  else
    let den : Int := qDenSq * (4 * (d : Int) * (d : Int) - 1) -- positive
    -- 4*a / (-den) = (-4*a) / den
    lo * den ≤ (-4 * a) * S60 && (-4 * a) * S60 ≤ hi * den

/-- Check `iwLoTerms[d] / 2^60 ≤ (aInt[d] / qDen^2) * chebJ d`. -/
def checkIwTerm (d : Nat) : Bool :=
  let a := aInt.getD d 0
  let lo := iwLoTerms.getD d 0
  if d == 0 then
    lo * qDenSq ≤ a * S60
  else if d == 1 then
    lo * (3 * qDenSq) ≤ (-2 * a) * S60
  else
    let dI : Int := d
    -- chebJ d = -2 / (4d^2 - 1) + (if d % 2 == 0 then 1 / (d^2 - 1) else 0)
    let p1 : Int := 4 * dI * dI - 1
    let p2 : Int := dI * dI - 1
    let numJ : Int := if d % 2 == 0 then -2 * p2 + p1 else -2 * p2
    let denJ : Int := qDenSq * p1 * p2 -- positive
    lo * denJ ≤ (a * numJ) * S60

/-- Check `2 * ((edges[b+1] - edges[b]) / 256) * (1000 / invPNum[b]) ≤ intPHiTerms[b] / 2^60`. -/
def checkIntPTerm (b : Nat) : Bool :=
  let dx : Int := (edgesNum.getD (b + 1) 0 : Int) - (edgesNum.getD b 0 : Int)
  let nb : Int := invPNum.getD b 1
  let hi := intPHiTerms.getD b 0
  2 * dx * invPDen * S60 ≤ hi * (256 * nb)

theorem h_zw_terms : (List.range 41).all checkZwTerm = true := by decide +kernel
theorem h_iw_terms : (List.range 41).all checkIwTerm = true := by decide +kernel
theorem h_intP_terms_0 : (List.range 40).all checkIntPTerm = true := by decide +kernel
theorem h_intP_terms_1 : (List.range 39).all (fun t => checkIntPTerm (40 + t)) = true := by
  decide +kernel

theorem h_sum_zwHi : sumList zwHiTerms = 1152926418554212858 := by decide +kernel
theorem h_sum_zwLo : sumList zwLoTerms = 1152926418554212817 := by decide +kernel
theorem h_sum_iwLo : sumList iwLoTerms = 444578737467002181 := by decide +kernel
theorem h_sum_intPHi_0 : sumList (intPHiTerms.take 40) = 397109878799284 := by decide +kernel
theorem h_sum_intPHi_1 : sumList (intPHiTerms.drop 40) = 5390681143858193 := by decide +kernel

theorem h_sum_intPHi : sumList intPHiTerms = 5787791022657477 := by
  rw [← List.take_append_drop 40 intPHiTerms, sumList_append, h_sum_intPHi_0, h_sum_intPHi_1]
  decide

theorem h_scalar_ineq :
    0 < sumList zwLoTerms ∧
    38058 * sumList zwHiTerms * gammaDen * (mu1Den * mu1Den) ≤
      100000 * ((sumList iwLoTerms - sumList intPHiTerms) * gammaDen * (mu1Den * mu1Den) -
        4 * gammaNum * (mu1Num * mu1Num) * S60) := by
  rw [h_sum_zwLo, h_sum_zwHi, h_sum_iwLo, h_sum_intPHi]
  decide

/-! ### 4-Chunk Exact Integer Chebyshev Moments (52-bit Approximation) -/

/-- Fixed-point scale 2^56 for the integer certificate. -/
def S56 : Int := 2 ^ 56

/-- Build the edge-weight list `(e_k, n_{k-1} - n_k)` for interior edges `k ∈ [lo+1 .. hi]`. -/
def edgeChunkPairs (lo hi : Nat) : List (Int × Int) :=
  (List.range (hi - lo)).map fun t =>
    let k := lo + t + 1
    ((edgesNum.getD k 0 : Int), (invPNum.getD (k - 1) 0 : Int) - (invPNum.getD k 0 : Int))

/-- One-pass sweep checking all `r = 1..80` for an edge chunk against `approx` (scaled by `2^56`).
-/
def checkChunkLoop (approx : List Int) :
    Nat → Nat → Int → List (Int × Int × Int × Int) → Bool
  | 0, _, _, _ => true
  | rem + 1, r, pow256, st =>
    let st2r := st.map fun (e, w, sp, sc) => (e, w, sc, 2 * e * sc - 65536 * sp)
    let st2rp1 := st2r.map fun (e, w, sp, sc) => (e, w, sc, 2 * e * sc - 65536 * sp)
    let powNext := pow256 * 65536
    let rI : Int := r
    let numR := sumList ((st.zip st2rp1).map fun ((_, w, _, s2rm1), (_, _, _, s2rp1)) =>
      w * ((2 * rI - 1) * s2rp1 - (2 * rI + 1) * 65536 * s2rm1))
    let denR : Int := 1000 * (2 * rI + 1) * (2 * rI - 1) * powNext
    let appR := approx.getD r 0
    let ok := Int.natAbs (S56 * numR - denR * appR) ≤ Int.natAbs denR
    ok && checkChunkLoop approx rem (r + 1) powNext st2rp1

/-- Check the zeroth moment and initialize the chosen moment recurrence. -/
def checkMomChunkWith
    (loop : Nat → Nat → Int → List (Int × Int × Int × Int) → Bool)
    (lo hi : Nat) (approx : List Int) : Bool :=
  let pairs := edgeChunkPairs lo hi
  let numerator := 2 * sumList (pairs.map fun (edge, weight) => weight * edge)
  let denominator : Int := 256000
  let ok := Int.natAbs (S56 * numerator - denominator * approx.getD 0 0) ≤ Int.natAbs denominator
  let state := pairs.map fun (edge, weight) => (edge, weight, (1 : Int), edge)
  ok && loop 80 1 256 state

/-- Check the rounded Chebyshev moments contributed by one block of weight bins. -/
def checkMomChunk (lo hi : Nat) (approx : List Int) : Bool :=
  checkMomChunkWith (checkChunkLoop approx) lo hi approx

private abbrev MomentEdgeState := Int × Int × Int × Int

/-- Advance each edge twice and accumulate its contribution to the new moment numerator. -/
private def momentStep (r : Int) : List MomentEdgeState → Int × List MomentEdgeState
  | [] => (0, [])
  | (edge, weight, previous, current) :: rest =>
    let twiceEdge := 2 * edge
    let middle := twiceEdge * current - 65536 * previous
    let next := twiceEdge * middle - 65536 * current
    let term := weight * ((2 * r - 1) * next - (2 * r + 1) * 65536 * current)
    let tail := momentStep r rest
    (term + tail.1, (edge, weight, middle, next) :: tail.2)

private theorem momentStep_eq (r : Int) (state : List MomentEdgeState) :
    momentStep r state =
      let step := fun (edge, weight, previous, current) =>
        (edge, weight, current, 2 * edge * current - 65536 * previous)
      let next := (state.map step).map step
      (sumList ((state.zip next).map fun ((_, w, _, previous), (_, _, _, current)) =>
        w * ((2 * r - 1) * current - (2 * r + 1) * 65536 * previous)), next) := by
  induction state with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨edge, weight, previous, current⟩
    simp only [momentStep, ih, List.map_cons, List.zip_cons_cons, sumList]

/-- Check the moment recurrence using one traversal of the edge state per step. -/
private def checkMomentLoop (approx : List Int) :
    Nat → Nat → Int → List MomentEdgeState → Bool
  | 0, _, _, _ => true
  | remaining + 1, r, scale, state =>
    let result := momentStep r state
    let nextScale := scale * 65536
    let denominator : Int := 1000 * (2 * (r : Int) + 1) * (2 * (r : Int) - 1) * nextScale
    let ok := Int.natAbs (S56 * result.1 - denominator * approx.getD r 0) ≤ Int.natAbs denominator
    ok && checkMomentLoop approx remaining (r + 1) nextScale result.2

private theorem checkMomentLoop_eq (approx : List Int) (remaining r : Nat) (scale : Int)
    (state : List MomentEdgeState) :
    checkMomentLoop approx remaining r scale state =
      checkChunkLoop approx remaining r scale state := by
  induction remaining generalizing r scale state with
  | zero => rfl
  | succ remaining ih =>
    simp only [checkMomentLoop, momentStep_eq, ih]
    rfl

/-- Replay the moment chunk using the fused edge traversal. -/
private def checkMomChunkFused (lo hi : Nat) (approx : List Int) : Bool :=
  checkMomChunkWith (checkMomentLoop approx) lo hi approx

private theorem checkMomChunkFused_eq (lo hi : Nat) (approx : List Int) :
    checkMomChunkFused lo hi approx = checkMomChunk lo hi approx := by
  have loop_eq : checkMomentLoop approx = checkChunkLoop approx := by
    funext remaining r scale state
    exact checkMomentLoop_eq approx remaining r scale state
  unfold checkMomChunkFused checkMomChunk
  rw [loop_eq]

section MomentChecks

@[instance_reducible]
private def checkMomChunkDecidable (lo hi : Nat) (approx : List Int) :
    Decidable (checkMomChunk lo hi approx = true) :=
  decidable_of_iff (checkMomChunkFused lo hi approx = true) (by rw [checkMomChunkFused_eq])

attribute [local instance] checkMomChunkDecidable

theorem h_mom_chunk0 : checkMomChunk 0 20 momChunk0 = true := by decide +kernel
theorem h_mom_chunk1 : checkMomChunk 20 40 momChunk1 = true := by decide +kernel
theorem h_mom_chunk2 : checkMomChunk 40 60 momChunk2 = true := by decide +kernel
theorem h_mom_chunk3 : checkMomChunk 60 78 momChunk3 = true := by decide +kernel

end MomentChecks

/-- Combine the 4 chunk bounds (each `≤ 2^-56`, total `≤ 2^-54`) with the `x = 1` endpoint term
and verify `|chunkSum + endTerm - momApprox[r]/2^52| ≤ 3 / 2^54`, giving total error `≤ 2^-52`. -/
def checkMomCombine : Bool :=
  let n78 : Int := invPNum.getD 78 0
  (List.range 81).all fun r =>
    let sChunks := momChunk0.getD r 0 + momChunk1.getD r 0 + momChunk2.getD r 0 + momChunk3.getD r 0
    let app := momApprox.getD r 0
    if r == 0 then
      -- |sChunks / 2^56 + 2*n78/1000 - app/2^52| ≤ 3 / 2^54
      -- Multiply by 1000 * 2^56: |1000 * sChunks + 2*n78 * 2^56 - 1000 * 16 * app| ≤ 3 * 4 * 1000
      Int.natAbs (1000 * sChunks + 2 * n78 * S56 - 16000 * app) ≤ 12000
    else
      let rI : Int := r
      let dEnd : Int := 1000 * (2 * rI + 1) * (2 * rI - 1)
      -- endTerm = -2 * n78 / dEnd
      Int.natAbs (dEnd * sChunks - 2 * n78 * S56 - 16 * dEnd * app) ≤ Int.natAbs (12 * dEnd)

theorem h_mom_combine : checkMomCombine = true := by decide +kernel

end Erdos36.Regime1Cert
