/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Tier1Diet.W64b5b.W6Flat56Core — Zero-Mathlib `FlatCoreV2` (`2^-56` `SI`/`SJet56`) Engine for Wave W6 & Cell3.

STRICT ZERO-MATHLIB MODULE: imports ONLY `LpCompact.FlatCore` (pure `Init`).
Accelerates Wave W6 stragglers (`W6_Qitnpea`, `W6_Wt0`, `W6_Wt1`) and Cell3 (`wt0corner`, `wt0sqrt8`, `wt2A`):
1. `checkQitLeafFlat56` / `checkQitBatchFlat56`: rides `FlatCoreV2`'s `sEvalRoot56 true oxLit7S56` + `sSlackOk56`.
2. `siMatanPt56` / `siMatanInterval56` / `sMatanJet56`: pure-`Nat`/shift `2^-56` `OP_MATAN`
   reusing `FlatCoreV2`'s 1-step `atanLoNonNeg56`/`atanHiNonNeg56` (zero half-angle reductions!)
   for `x > 1/4` and short `2^-56` series (`N = 14` vs `40`, `36` vs `80`, `110` vs `190`) for `-3/4 < x ≤ 1/4`.
3. `evalWtFlat56` & `evalWt2AFlat56`: direct 3D `SJet56` evaluators (mapping `(y4,y5,y6) → (0,1,2)` so `r3=r4=r5=none`,
   zero `NNode 6`, zero `Tree4`!) for `wtTargetFun m4 sub008` and `wt2ATargetFun m4 m5 sub016`, with
   `checkWtTreeFlat56` / `checkWt2ATreeFlat56` / `checkWt2AAll3MonoFlat56` and micro-batching lemmas.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 OxDebtCfg CompactLeaf
  boxValidB boxSubB boxSplitLeft boxSplitRight mkOxNodes)
open Kepler.Nli.Engines.LpCompact (pSNat56 natCeilShift56 natCeilDiv
  pFloorDiv pCeilDiv vec6Nat boxPinFace memSymPair cbox_ext
  FQI SI siAdd siSub siMul56 siNeg siToFQI siOne56
  atanLoNonNeg56 atanHiNonNeg56 oxLit7S56
  SBox56 SBoxW SJet56 mkSBox56 sVB56 sEvalRoot56 sSlackOk56
  sAddJet56 sSubJet56 sMulJetK56 sMulJetS56 sSqrJet56 sInvJet56 sUnaryJet56
  sCheckDualChol56 sCheckMonoDir56
  natCeilShift56K natCeilShift57K natCeilDivK atanLoNonNeg56K atanHiNonNeg56K
  wAbsK siInflateK siAddK siSubK siNegK siDblK
  siMul56K siInvPos56K sSqE56K sMulE56K sUEH56K)


/-! ## 1. `W6_Qitnpea` `FlatCoreV2` Batch Checker -/

/-- Verify one QITNPEA certificate leaf with the packed Taylor evaluator. -/
noncomputable def checkQitLeafFlat56 (cfg : OxDebtCfg) (root : CBox6) (lf : CompactLeaf) : Bool :=
  let b : CBox6 := ⟨lf.lo, lf.hi⟩
  boxSubB b root &&
  boxValidB lf.lo lf.hi &&
  let sb := mkSBox56 b
  match sEvalRoot56 true oxLit7S56 sb (mkOxNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) with
  | some r => sSlackOk56 sb r
  | none => false

/-- Verify all QITNPEA certificate leaves in the same root box. -/
noncomputable def checkQitBatchFlat56 (cfg : OxDebtCfg) (root : CBox6) (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkQitLeafFlat56 cfg root)

theorem checkQitBatchFlat56_append {cfg : OxDebtCfg} {root : CBox6}
    {l1 l2 : List CompactLeaf}
    (h1 : checkQitBatchFlat56 cfg root l1 = true)
    (h2 : checkQitBatchFlat56 cfg root l2 = true) :
    checkQitBatchFlat56 cfg root (l1 ++ l2) = true := by
  unfold checkQitBatchFlat56 at *
  rw [List.all_append, h1, h2]; rfl

/-! ## 2. Exact `2^-56` Constants & Pure-`Nat` `OP_MATAN` Evaluator -/

/-- Numerical parameter for exact certificate evaluation for upstream entry `qtrNat56`. -/
noncomputable def qtrNat56 : Nat := 18014398509481984
/-- Numerical parameter for exact certificate evaluation for upstream entry `halfNat56`. -/
noncomputable def halfNat56 : Nat := 36028797018963968
/-- Numerical parameter for exact certificate evaluation for upstream entry `threeQtrNat56`. -/
noncomputable def threeQtrNat56 : Nat := 54043195528445952
/-- Numerical parameter for exact certificate evaluation for upstream entry `qtrInt56`. -/
noncomputable def qtrInt56 : Int := 18014398509481984
/-- Numerical parameter for exact certificate evaluation for upstream entry `threeQtrInt56`. -/
noncomputable def threeQtrInt56 : Int := 54043195528445952

/-- Fixed-point interval enclosing 2. -/
noncomputable def siTwo56W6 : SI := .pos (2 * pSNat56) (2 * pSNat56)
/-- Fixed-point interval enclosing 4. -/
noncomputable def siFour56W6 : SI := .pos (4 * pSNat56) (4 * pSNat56)
/-- Fixed-point interval enclosing one half. -/
noncomputable def siHalf56W6 : SI := .pos halfNat56 halfNat56
/-- Fixed-point interval enclosing one quarter. -/
noncomputable def siQtr56W6 : SI := .pos qtrNat56 qtrNat56
/-- Fixed-scale interval enclosing the square root of two. -/
noncomputable def siSqrt2At56 : SI := .pos 101904826760412361 101904826760412362
/-- Fixed-scale interval enclosing half the square root of two. -/
noncomputable def siSqrt2Half56 : SI := .pos 50952413380206180 50952413380206181
/-- Fixed-scale enclosure of twice the Flyspeck constant m₁ divided by pi. -/
noncomputable def siTwoMm1Pi56 : SI := .pos 46427476588681842 46427479377310732
/-- Fixed-scale enclosure of the slope of the affine dihedral weight. -/
noncomputable def siGchi1At56 : SI := .pos 8968053024488273 8968054909071502
/-- Fixed-scale enclosure of one twelfth. -/
noncomputable def siOne12At56 : SI := .pos 6004799503160661 6004799503160662
/-- Fixed-scale enclosure of one divided by 125. -/
noncomputable def siOne125At56 : SI := .pos 576460752303423 576460752303424
/-- Fixed-scale enclosure of two divided by 125. -/
noncomputable def siTwo125At56 : SI := .pos 1152921504606846 1152921504606847
/-- Fixed-scale enclosure of the standard edge cutoff 2.52. -/
noncomputable def si252At56 : SI := .pos 181585136975578398 181585136975578399

/-- Cover tree syntax shared by W6 (`wt0`/`wt1`) and Cell3 (`wt0sqrt8`/`wt2A`). -/
inductive MatanTree where
  | k2t : MatanTree
  | dualChol (lam : Fin 6 → Nat) : MatanTree
  | bisect (dim : Fin 6) (cut : QR) (l r : MatanTree) : MatanTree
  | monoPin (dim : Fin 6) (toHi : Bool) (child : MatanTree) : MatanTree
  | symPrune (a b : Fin 6) : MatanTree

/-- Convert an `Int` bracket `(lo, hi)` (with `lo ≤ hi`) into sign-tagged `SI`. -/
noncomputable def intBoundsToSI (lo hi : Int) : SI :=
  match lo, hi with
  | Int.ofNat 0, Int.ofNat 0 => .zero
  | Int.ofNat a, Int.ofNat b => .pos a b
  | Int.negSucc a, Int.negSucc b => .neg (a + 1) (b + 1)
  | Int.negSucc a, Int.ofNat b => .mix (a + 1) b
  | Int.ofNat a, Int.negSucc _ => .pos a a

/-- Fixed-step `Nat` Heron loop for `isqrt(v)` (kernel-primitive `Nat.rec`). Soundness does NOT
depend on this loop: `natSqrt56` checks `0 < slo && slo * slo ≤ v && v ≤ shi * shi` a posteriori! -/
noncomputable def natHeronLoopK (v n s : Nat) : Nat :=
  Nat.rec (fun s => s) (fun _ ih s => ih (Nat.shiftRight (Nat.add s (Nat.div v s)) 1)) n s

/-- Run bounded Heron iteration for the natural-number square-root candidate. -/
noncomputable def natHeronLoop (v : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
      if s == 0 then 1
      else natHeronLoop v n ((s + v / s) >>> 1)

/-- A-posteriori verifier for `natSqrt56`: independent of how `s1` was computed! -/
noncomputable def natSqrt56Check (v s1 : Nat) : Option (Nat × Nat) :=
  let slo := if decide (s1 * s1 ≤ v) then s1 else s1 - 1
  let shi := if slo * slo == v then slo else slo + 1
  if decide (0 < slo) && decide (slo * slo ≤ v) && decide (v ≤ shi * shi) then
    some (slo, shi)
  else none

/-- A-posteriori-verified `2^-56` square root of `x > 0`:
returns `(slo, shi)` satisfying `0 < slo ∧ slo^2 ≤ x * 2^56 ∧ x * 2^56 ≤ shi^2`. -/
noncomputable def natSqrt56 (x : Nat) : Option (Nat × Nat) :=
  if x == 0 then none
  else
    let v := x <<< 56
    let s0 := (x >>> 1) + halfNat56
    let s1 := natHeronLoopK v 7 (if s0 == 0 then 1 else s0)
    natSqrt56Check v s1

/-- Forward alternating series loop at `2^-56` for `0 < x ≤ 1/4` (`k = 0..N`).
Uses pure-`Nat` power tracking `(plo * x) >>> 56` and `natCeilShift56 (phi * x)`. -/
noncomputable def matanPosSeries56 (x : Nat) : Nat → Nat → Nat → Nat → Int → Int → Int → Int → Int → Int →
    (Int × Int) × (Int × Int) × (Int × Int) × Nat
  | 0, _, _, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      let d0 := 2 * k + 1
      let d1 := 2 * k + 3
      let d2 := 2 * k + 5
      let m1 := k + 1
      let m2 := (k + 2) * (k + 1)
      let t0lo : Int := Int.ofNat (plo / d0)
      let t0hi : Int := Int.ofNat (natCeilDiv phi d0)
      let t1lo : Int := Int.ofNat ((plo * m1) / d1)
      let t1hi : Int := Int.ofNat (natCeilDiv (phi * m1) d1)
      let t2lo : Int := Int.ofNat ((plo * m2) / d2)
      let t2hi : Int := Int.ofNat (natCeilDiv (phi * m2) d2)
      let (flo', fhi', fplo', fphi', fpplo', fpphi') :=
        if k % 2 == 0 then
          (flo + t0lo, fhi + t0hi, fplo - t1hi, fphi - t1lo, fpplo + t2lo, fpphi + t2hi)
        else
          (flo - t0hi, fhi - t0lo, fplo + t1lo, fphi + t1hi, fpplo - t2hi, fpphi - t2lo)
      let plo' := (plo * x) >>> 56
      let phi' := natCeilShift56 (phi * x)
      matanPosSeries56 x rem (k + 1) plo' phi' flo' fhi' fplo' fphi' fpplo' fpphi'

/-- Forward positive-term series loop at `2^-56` for `-3/4 < x < 0` (`r = -x ∈ (0, 3/4)`). -/
noncomputable def matanNegSeries56 (r : Nat) : Nat → Nat → Nat → Nat → Int → Int → Int → Int → Int → Int →
    (Int × Int) × (Int × Int) × (Int × Int) × Nat
  | 0, _, _, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      let d0 := 2 * k + 1
      let d1 := 2 * k + 3
      let d2 := 2 * k + 5
      let m1 := k + 1
      let m2 := (k + 2) * (k + 1)
      let flo' := flo + Int.ofNat (plo / d0)
      let fhi' := fhi + Int.ofNat (natCeilDiv phi d0)
      let fplo' := fplo - Int.ofNat (natCeilDiv (phi * m1) d1)
      let fphi' := fphi - Int.ofNat ((plo * m1) / d1)
      let fpplo' := fpplo + Int.ofNat ((plo * m2) / d2)
      let fpphi' := fpphi + Int.ofNat (natCeilDiv (phi * m2) d2)
      let plo' := (plo * r) >>> 56
      let phi' := natCeilShift56 (phi * r)
      matanNegSeries56 r rem (k + 1) plo' phi' flo' fhi' fplo' fphi' fpplo' fpphi'

/-- Determine the number of terms needed for the positive-argument modified arctangent series. -/
noncomputable def matanPosN56 (xN : Nat) : Nat :=
  if decide (xN ≤ 1125899906842624) then 4
  else if decide (xN ≤ 2251799813685248) then 6
  else if decide (xN ≤ 4503599627370496) then 8
  else 14

/-- Determine the number of terms needed for the negative-argument modified arctangent series. -/
noncomputable def matanNegN56 (rN : Nat) : Nat :=
  if decide (rN ≤ 1125899906842624) then 4
  else if decide (rN ≤ 2251799813685248) then 6
  else if decide (rN ≤ 4503599627370496) then 8
  else if decide (rN ≤ qtrNat56) then 16
  else if decide (rN ≤ halfNat56) then 36
  else 110

/-- Point evaluator for `(matan x, matan' x, matan'' x)` at `x / 2^56` (`x > -3/4`).
Uses `FlatCoreV2`'s 1-step `atanLoNonNeg56`/`atanHiNonNeg56` for `x > 1/4` (zero half-angle loops!)
and adaptive pure-`Nat`-shift power series for `-3/4 < x ≤ 1/4`. -/
noncomputable def siMatanPt56 (x : Int) : Option ((Int × Int) × (Int × Int) × (Int × Int)) :=
  if decide (x ≤ -threeQtrInt56) then none
  else if x == 0 then
    some (((pSNat56 : Int), (pSNat56 : Int)),
          (pFloorDiv (-(pSNat56 : Int)) 3, pCeilDiv (-(pSNat56 : Int)) 3),
          (pFloorDiv (2 * (pSNat56 : Int)) 5, pCeilDiv (2 * (pSNat56 : Int)) 5))
  else if decide (0 < x) && decide (x ≤ qtrInt56) then
    let xN := x.toNat
    let N : Nat := matanPosN56 xN
    let ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi) :=
      matanPosSeries56 xN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
    let k1 : Nat := N + 1
    let flo' := flo - Int.ofNat (natCeilDiv phi (2 * k1 + 1))
    let fphi' := fphi + Int.ofNat (natCeilDiv (phi * (k1 + 1)) (2 * k1 + 3))
    let fpplo' := fpplo - Int.ofNat (natCeilDiv (phi * (k1 + 2) * (k1 + 1)) (2 * k1 + 5))
    some ((flo', fhi), (fplo, fphi'), (fpplo', fpphi))
  else if decide (x < 0) then
    let rN := (-x).toNat
    let omr := pSNat56 - rN
    let N : Nat := matanNegN56 rN
    let ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi) :=
      matanNegSeries56 rN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
    let k1 : Nat := N + 1
    let tail1 := natCeilDiv (phi <<< 56) omr
    let fhi' := fhi + Int.ofNat (natCeilDiv tail1 (2 * k1 + 1))
    let tail2 := natCeilDiv (tail1 <<< 56) omr
    let fplo' := fplo - Int.ofNat (natCeilDiv (tail2 * (k1 + 1)) (2 * k1 + 3))
    let tail3 := natCeilDiv (tail2 <<< 56) omr
    let fpphi' := fpphi + Int.ofNat (natCeilDiv (tail3 * (k1 + 2) * (k1 + 1)) (2 * k1 + 5))
    some ((flo, fhi'), (fplo', fphi), (fpplo, fpphi'))
  else
    -- x > 1/4: 1-step `natSqrt56` + `FlatCoreV2` `atanLoNonNeg56`/`atanHiNonNeg56`!
    let xN := x.toNat
    match natSqrt56 xN with
    | none => none
    | some (slo, shi) =>
      let atlo := atanLoNonNeg56 slo
      let athi := atanHiNonNeg56 shi
      let flo : Int := Int.ofNat ((atlo <<< 56) / shi)
      let fhi : Int := Int.ofNat (natCeilDiv (athi <<< 56) slo)
      let opx := pSNat56 + xN
      let invLo : Int := Int.ofNat ((pSNat56 <<< 56) / opx)
      let invHi : Int := Int.ofNat (natCeilDiv (pSNat56 <<< 56) opx)
      let twoXN := 2 * xN
      let twoX : Int := Int.ofNat twoXN
      let fplo := pFloorDiv ((invLo - fhi) * (pSNat56 : Int)) twoX
      let fphi := pCeilDiv ((invHi - flo) * (pSNat56 : Int)) twoX
      let opx2Lo := (opx * opx) >>> 56
      let opx2Hi := natCeilShift56 (opx * opx)
      let num35 := 3 * pSNat56 + 5 * xN
      let qLo : Int := Int.ofNat ((num35 <<< 56) / opx2Hi)
      let qHi : Int := Int.ofNat (natCeilDiv (num35 <<< 56) opx2Lo)
      let nlo := 3 * flo - qHi
      let nhi := 3 * fhi - qLo
      let fx2Lo : Int := Int.ofNat ((twoXN * twoXN) >>> 56)
      let fx2Hi : Int := Int.ofNat (natCeilShift56 (twoXN * twoXN))
      if decide (0 < fx2Lo) && decide (0 < opx2Lo) then
        let fpplo := if decide (0 ≤ nlo) then pFloorDiv (nlo * (pSNat56 : Int)) fx2Hi else pFloorDiv (nlo * (pSNat56 : Int)) fx2Lo
        let fpphi := if decide (0 ≤ nhi) then pCeilDiv (nhi * (pSNat56 : Int)) fx2Lo else pCeilDiv (nhi * (pSNat56 : Int)) fx2Hi
        some ((flo, fhi), (fplo, fphi), (fpplo, fpphi))
      else none

/-- Interval evaluator for `(matan, matan', matan'')` on `V : SI` (`V ⊂ (-3/4, ∞)`). -/
noncomputable def siMatanInterval56 (V : SI) : Option (SI × SI × SI) :=
  let fq := siToFQI V
  if decide (fq.hi < fq.lo) then none
  else
    match siMatanPt56 fq.lo, siMatanPt56 fq.hi with
    | some ((_, faHi), (fpaLo, _), (_, fppaHi)), some ((fbLo, _), (_, fpbHi), (fppbLo, _)) =>
        if decide (fbLo ≤ faHi) && decide (fpaLo ≤ fpbHi) && decide (fppbLo ≤ fppaHi) then
          some (intBoundsToSI fbLo faHi, intBoundsToSI fpaLo fpbHi, intBoundsToSI fppbLo fppaHi)
        else none
    | _, _ => none

/-- Second-order `SJet56` rule for `OP_MATAN`. -/
noncomputable def sMatanJet56 (sb : SBox56) (A : SJet56) : Option SJet56 :=
  match A with
  | .const v =>
      match siMatanInterval56 v with
      | some (Fv, _, _) => some (.const Fv)
      | none => none
  | _ =>
      match siMatanInterval56 A.val, siMatanInterval56 (sVB56 sb A) with
      | some (Fv, Fpv, _), some (_, Fpb, Fppb) =>
          some (sUnaryJet56 sb A Fv Fpv Fpb Fppb)
      | _, _ => none

/-! ## 2b. Kernel-Primitive Pure-`Nat` Twin for `siMatanInterval56` (`siMatanInterval56K`) -/

/-- Boolean comparison of signed integers used by the packed bounds. -/
@[inline] noncomputable def intBleK (a b : Int) : Bool :=
  Int.casesOn a
    (fun na => Int.casesOn b (fun nb => Nat.ble na nb) (fun _ => false))
    (fun na => Int.casesOn b (fun _ => true) (fun nb => Nat.ble nb na))

/-- Signed difference of two natural magnitudes. -/
@[inline] noncomputable def intSubNatK (a b : Nat) : Int :=
  Bool.casesOn (Nat.ble b a)
    (Int.negSucc (Nat.sub (Nat.sub b a) 1))
    (Int.ofNat (Nat.sub a b))

/-- Convert a natural magnitude to its negative signed value. -/
@[inline] noncomputable def intNegNatK (n : Nat) : Int :=
  Bool.casesOn (Nat.beq n 0) (Int.negSucc (Nat.sub n 1)) (Int.ofNat 0)

/-- Round down a scaled signed quotient for the lower interval endpoint. -/
@[inline] noncomputable def floorDivShift56K (a b d : Nat) : Int :=
  Bool.casesOn (Nat.ble b a)
    (intNegNatK (natCeilDivK (Nat.shiftLeft (Nat.sub b a) 56) d))
    (Int.ofNat (Nat.div (Nat.shiftLeft (Nat.sub a b) 56) d))

/-- Round up a scaled signed quotient for the upper interval endpoint. -/
@[inline] noncomputable def ceilDivShift56K (a b d : Nat) : Int :=
  Bool.casesOn (Nat.ble b a)
    (intNegNatK (Nat.div (Nat.shiftLeft (Nat.sub b a) 56) d))
    (Int.ofNat (natCeilDivK (Nat.shiftLeft (Nat.sub a b) 56) d))

/-- Check that the computed fixed-point square-root bounds enclose the input. -/
noncomputable def natSqrt56CheckK (v s1 : Nat) : Option (Nat × Nat) :=
  let slo := Bool.casesOn (Nat.ble (Nat.mul s1 s1) v) (Nat.sub s1 1) s1
  let slosq := Nat.mul slo slo
  let shi := Bool.casesOn (Nat.beq slosq v) (Nat.add slo 1) slo
  Bool.casesOn (Nat.blt 0 slo) none
    (Bool.casesOn (Nat.ble slosq v) none
      (Bool.casesOn (Nat.ble v (Nat.mul shi shi)) none (some (slo, shi))))

/-- Compute the fixed-point square-root approximation. -/
noncomputable def natSqrt56K (x : Nat) : Option (Nat × Nat) :=
  Bool.casesOn (Nat.beq x 0)
    (let v := Nat.shiftLeft x 56
     let s0 := Nat.add (Nat.shiftRight x 1) halfNat56
     natSqrt56CheckK v (natHeronLoopK v 7 (Bool.casesOn (Nat.beq s0 0) s0 1)))
    none

/-- Determine the number of terms needed for the positive-argument modified arctangent series. -/
noncomputable def matanPosN56K (xN : Nat) : Nat :=
  Bool.casesOn (Nat.ble xN 1125899906842624)
    (Bool.casesOn (Nat.ble xN 2251799813685248)
      (Bool.casesOn (Nat.ble xN 4503599627370496) 14 8) 6) 4

/-- Determine the number of terms needed for the negative-argument modified arctangent series. -/
noncomputable def matanNegN56K (rN : Nat) : Nat :=
  Bool.casesOn (Nat.ble rN 1125899906842624)
    (Bool.casesOn (Nat.ble rN 2251799813685248)
      (Bool.casesOn (Nat.ble rN 4503599627370496)
        (Bool.casesOn (Nat.ble rN qtrNat56)
          (Bool.casesOn (Nat.ble rN halfNat56) 110 36) 16) 8) 6) 4

/-- Pure-`Nat` alternating series for `0 < x ≤ 1/4` using `(pos, neg)` accumulators (zero `Int` inside loop). -/
noncomputable def matanPosSeries56K (x steps : Nat) :
    Nat → Bool → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Int × Int) × (Int × Int) × (Int × Int) × Nat :=
  Nat.rec
    (fun _ _ _ phi floP floN fhiP fhiN fploP fploN fphiP fphiN fpploP fpploN fpphiP fpphiN =>
      ((intSubNatK floP floN, intSubNatK fhiP fhiN),
       (intSubNatK fploP fploN, intSubNatK fphiP fphiN),
       (intSubNatK fpploP fpploN, intSubNatK fpphiP fpphiN), phi))
    (fun _ ih k isEven plo phi floP floN fhiP fhiN fploP fploN fphiP fphiN fpploP fpploN fpphiP fpphiN =>
      let k2 := Nat.add k k
      let d0 := Nat.add k2 1
      let d1 := Nat.add k2 3
      let d2 := Nat.add k2 5
      let m1 := Nat.add k 1
      let m2 := Nat.mul (Nat.add k 2) m1
      let t0lo := Nat.div plo d0
      let t0hi := natCeilDivK phi d0
      let t1lo := Nat.div (Nat.mul plo m1) d1
      let t1hi := natCeilDivK (Nat.mul phi m1) d1
      let t2lo := Nat.div (Nat.mul plo m2) d2
      let t2hi := natCeilDivK (Nat.mul phi m2) d2
      let plo' := Nat.shiftRight (Nat.mul plo x) 56
      let phi' := natCeilShift56K (Nat.mul phi x)
      Bool.casesOn isEven
        (ih (Nat.add k 1) true plo' phi'
          floP (Nat.add floN t0hi) fhiP (Nat.add fhiN t0lo)
          (Nat.add fploP t1lo) fploN (Nat.add fphiP t1hi) fphiN
          fpploP (Nat.add fpploN t2hi) fpphiP (Nat.add fpphiN t2lo))
        (ih (Nat.add k 1) false plo' phi'
          (Nat.add floP t0lo) floN (Nat.add fhiP t0hi) fhiN
          fploP (Nat.add fploN t1hi) fphiP (Nat.add fphiN t1lo)
          (Nat.add fpploP t2lo) fpploN (Nat.add fpphiP t2hi) fpphiN))
    steps

/-- Pure-`Nat` positive-term series for `-3/4 < x < 0` (zero `Int` inside loop). -/
noncomputable def matanNegSeries56K (r steps : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × Nat :=
  Nat.rec
    (fun _ _ phi flo fhi fploM fphiM fpplo fpphi =>
      ((flo, fhi), (fploM, fphiM), (fpplo, fpphi), phi))
    (fun _ ih k plo phi flo fhi fploM fphiM fpplo fpphi =>
      let k2 := Nat.add k k
      let d0 := Nat.add k2 1
      let d1 := Nat.add k2 3
      let d2 := Nat.add k2 5
      let m1 := Nat.add k 1
      let m2 := Nat.mul (Nat.add k 2) m1
      let plo' := Nat.shiftRight (Nat.mul plo r) 56
      let phi' := natCeilShift56K (Nat.mul phi r)
      ih (Nat.add k 1) plo' phi'
        (Nat.add flo (Nat.div plo d0))
        (Nat.add fhi (natCeilDivK phi d0))
        (Nat.add fploM (natCeilDivK (Nat.mul phi m1) d1))
        (Nat.add fphiM (Nat.div (Nat.mul plo m1) d1))
        (Nat.add fpplo (Nat.div (Nat.mul plo m2) d2))
        (Nat.add fpphi (natCeilDivK (Nat.mul phi m2) d2)))
    steps

/-- Compute a pointwise fixed-point modified-arctangent enclosure. -/
noncomputable def siMatanPt56K (x : Int) : Option ((Int × Int) × (Int × Int) × (Int × Int)) :=
  Int.casesOn x
    (fun xN =>
      Bool.casesOn (Nat.beq xN 0)
        (Bool.casesOn (Nat.ble xN qtrNat56)
          -- x > 1/4: pure-Nat sqrt + FlatCoreV2Kernel atan + pure-Nat shifted div!
          (Option.casesOn (natSqrt56K xN) none fun sp =>
            let slo := sp.1; let shi := sp.2
            let atlo := atanLoNonNeg56K slo
            let athi := atanHiNonNeg56K shi
            let floN := Nat.div (Nat.shiftLeft atlo 56) shi
            let fhiN := natCeilDivK (Nat.shiftLeft athi 56) slo
            let opx := Nat.add pSNat56 xN
            let invLoN := Nat.div (Nat.shiftLeft pSNat56 56) opx
            let invHiN := natCeilDivK (Nat.shiftLeft pSNat56 56) opx
            let twoXN := Nat.add xN xN
            let fplo := floorDivShift56K invLoN fhiN twoXN
            let fphi := ceilDivShift56K invHiN floN twoXN
            let opxSq := Nat.mul opx opx
            let opx2Lo := Nat.shiftRight opxSq 56
            let opx2Hi := natCeilShift56K opxSq
            let num35 := Nat.add (Nat.mul 3 pSNat56) (Nat.mul 5 xN)
            let qLoN := Nat.div (Nat.shiftLeft num35 56) opx2Hi
            let qHiN := natCeilDivK (Nat.shiftLeft num35 56) opx2Lo
            let tflo := Nat.mul 3 floN
            let tfhi := Nat.mul 3 fhiN
            let fx2Sq := Nat.mul twoXN twoXN
            let fx2Lo := Nat.shiftRight fx2Sq 56
            let fx2Hi := natCeilShift56K fx2Sq
            Bool.casesOn (Nat.blt 0 fx2Lo) none
              (Bool.casesOn (Nat.blt 0 opx2Lo) none
                (let fpplo := Bool.casesOn (Nat.ble qHiN tflo)
                   (floorDivShift56K tflo qHiN fx2Lo)
                   (floorDivShift56K tflo qHiN fx2Hi)
                 let fpphi := Bool.casesOn (Nat.ble qLoN tfhi)
                   (ceilDivShift56K tfhi qLoN fx2Hi)
                   (ceilDivShift56K tfhi qLoN fx2Lo)
                 some ((Int.ofNat floN, Int.ofNat fhiN), (fplo, fphi), (fpplo, fpphi)))))
          -- 0 < x ≤ 1/4: pure-Nat alternating series
          (let N := matanPosN56K xN
           let k1 := Nat.add N 1
           let res := matanPosSeries56K xN k1 0 true pSNat56 pSNat56 0 0 0 0 0 0 0 0 0 0 0 0
           let phi := res.2.2.2
           let k12 := Nat.add k1 k1
           let flo' := Int.sub res.1.1 (Int.ofNat (natCeilDivK phi (Nat.add k12 1)))
           let fphi' := Int.add res.2.1.2 (Int.ofNat (natCeilDivK (Nat.mul phi (Nat.add k1 1)) (Nat.add k12 3)))
           let fpplo' := Int.sub res.2.2.1.1 (Int.ofNat (natCeilDivK (Nat.mul (Nat.mul phi (Nat.add k1 2)) (Nat.add k1 1)) (Nat.add k12 5)))
           some ((flo', res.1.2), (res.2.1.1, fphi'), (fpplo', res.2.2.1.2))))
        -- x = 0: precomputed exact 2^-56 constants
        (some ((Int.ofNat pSNat56, Int.ofNat pSNat56),
               (Int.negSucc 24019198012642645, Int.negSucc 24019198012642644),
               (Int.ofNat 28823037615171174, Int.ofNat 28823037615171175))))
    (fun a =>
      let rN := Nat.add a 1
      Bool.casesOn (Nat.blt rN threeQtrNat56) none
        (let omr := Nat.sub pSNat56 rN
         let N := matanNegN56K rN
         let k1 := Nat.add N 1
         let res := matanNegSeries56K rN k1 0 pSNat56 pSNat56 0 0 0 0 0 0
         let phi := res.2.2.2
         let k12 := Nat.add k1 k1
         let tail1 := natCeilDivK (Nat.shiftLeft phi 56) omr
         let fhi' := Nat.add res.1.2 (natCeilDivK tail1 (Nat.add k12 1))
         let tail2 := natCeilDivK (Nat.shiftLeft tail1 56) omr
         let fploM' := Nat.add res.2.1.1 (natCeilDivK (Nat.mul tail2 (Nat.add k1 1)) (Nat.add k12 3))
         let tail3 := natCeilDivK (Nat.shiftLeft tail2 56) omr
         let fpphi' := Nat.add res.2.2.1.2 (natCeilDivK (Nat.mul (Nat.mul tail3 (Nat.add k1 2)) (Nat.add k1 1)) (Nat.add k12 5))
         some ((Int.ofNat res.1.1, Int.ofNat fhi'),
               (intNegNatK fploM', intNegNatK res.2.1.2),
               (Int.ofNat res.2.2.1.1, Int.ofNat fpphi'))))

/-- Compute an interval enclosure of modified arctangent. -/
noncomputable def siMatanInterval56K (V : SI) : Option (SI × SI × SI) :=
  let lo := SI.casesOn V (Int.ofNat 0) (fun a _ => Int.ofNat a)
    (fun a _ => intNegNatK a) (fun a _ => intNegNatK a)
  let hi := SI.casesOn V (Int.ofNat 0) (fun _ b => Int.ofNat b)
    (fun _ b => intNegNatK b) (fun _ b => Int.ofNat b)
  Bool.casesOn (intBleK lo hi) none
    (Option.casesOn (siMatanPt56K lo) none fun pa =>
      Option.casesOn (siMatanPt56K hi) none fun pb =>
        let faHi := pa.1.2; let fpaLo := pa.2.1.1; let fppaHi := pa.2.2.2
        let fbLo := pb.1.1; let fpbHi := pb.2.1.2; let fppbLo := pb.2.2.1
        Bool.casesOn (intBleK fbLo faHi) none
          (Bool.casesOn (intBleK fpaLo fpbHi) none
            (Bool.casesOn (intBleK fppbLo fppaHi) none
              (some (intBoundsToSI fbLo faHi, intBoundsToSI fpaLo fpbHi, intBoundsToSI fppbLo fppaHi)))))

/-! ## 3. Flat Zero-`Option` 3D `W3J` Engine & Direct 3D Evaluators for `W6_Wt0`, `W6_Wt1`, and `Cell3` -/

/-- Compress the 3 active coords `(y4, y5, y6)` (`3, 4, 5`) of a W6 `CBox6` into coords `(0, 1, 2)`
so `SBox56.a` has `a3 = a4 = a5 = false` (`r3 = r4 = r5 = none`, 6 Hessian entries instead of 21!). -/
noncomputable def cbox3dOf6 (cur : CBox6) : CBox6 :=
  ⟨vec6 (cur.lo 3) (cur.lo 4) (cur.lo 5) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
   vec6 (cur.hi 3) (cur.hi 4) (cur.hi 5) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩⟩

/-- Restrict the certificate shift coefficients to the active three-coordinate box. -/
noncomputable def lam3dOf6 (lam : Fin 6 → Nat) : Fin 6 → Nat :=
  vec6Nat (lam 3) (lam 4) (lam 5) 0 0 0

/-- Translate a six-coordinate index to the active three-coordinate index when present. -/
noncomputable def dim3dOf6 (d : Fin 6) : Option (Fin 6) :=
  match d.val with
  | 3 => some 0
  | 4 => some 1
  | 5 => some 2
  | _ => none

/-- Flat zero-`Option` 3D second-order jet (`dims 0, 1, 2`) for W6 & Cell3 `matan` shards. -/
structure W3J where
  /-- Value enclosure at the midpoint. -/
  v : SI
  /-- First derivative enclosure at the midpoint in coordinate 0. -/
  g0 : SI
  /-- First derivative enclosure at the midpoint in coordinate 1. -/
  g1 : SI
  /-- First derivative enclosure at the midpoint in coordinate 2. -/
  g2 : SI
  /-- Second-derivative enclosure across the box for coordinates (0, 0). -/
  e00 : SI
  /-- Second-derivative enclosure across the box for coordinates (1, 0). -/
  e10 : SI
  /-- Second-derivative enclosure across the box for coordinates (1, 1). -/
  e11 : SI
  /-- Second-derivative enclosure across the box for coordinates (2, 0). -/
  e20 : SI
  /-- Second-derivative enclosure across the box for coordinates (2, 1). -/
  e21 : SI
  /-- Second-derivative enclosure across the box for coordinates (2, 2). -/
  e22 : SI

/-- Cached whole-box interval for a three-coordinate jet and its partial derivatives. -/
structure W3JVBPB where
  /-- Value enclosure over the entire box for the three-coordinate jet. -/
  vb : SI
  /-- First derivative enclosure for coordinate 0 across the entire box. -/
  p0 : SI
  /-- First derivative enclosure for coordinate 1 across the entire box. -/
  p1 : SI
  /-- First derivative enclosure for coordinate 2 across the entire box. -/
  p2 : SI

/-- Embed the three-coordinate jet into the six-coordinate evaluator representation. -/
@[inline] noncomputable def w3jToSJet (x : W3J) : SJet56 :=
  .full x.v ⟨x.g0, x.g1, x.g2, .zero, .zero, .zero⟩
    ⟨⟨x.e00, x.e10, x.e11, x.e20, x.e21, x.e22⟩, none, none, none⟩

/-- Constant jet in three coordinates. -/
@[inline] noncomputable def w3jConst (v : SI) : W3J :=
  ⟨v, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Three-coordinate jet for the edge-coordinate projection 0. -/
@[inline] noncomputable def w3jY0 (c : SI) : W3J :=
  ⟨c, siOne56, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Three-coordinate jet for the edge-coordinate projection 1. -/
@[inline] noncomputable def w3jY1 (c : SI) : W3J :=
  ⟨c, .zero, siOne56, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Three-coordinate jet for the edge-coordinate projection 2. -/
@[inline] noncomputable def w3jY2 (c : SI) : W3J :=
  ⟨c, .zero, .zero, siOne56, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Add the value and derivative enclosures componentwise. -/
@[inline] noncomputable def w3jAdd (a b : W3J) : W3J :=
  ⟨siAddK a.v b.v,
   siAddK a.g0 b.g0, siAddK a.g1 b.g1, siAddK a.g2 b.g2,
   siAddK a.e00 b.e00, siAddK a.e10 b.e10, siAddK a.e11 b.e11,
   siAddK a.e20 b.e20, siAddK a.e21 b.e21, siAddK a.e22 b.e22⟩

/-- Subtract the value and derivative enclosures componentwise. -/
@[inline] noncomputable def w3jSub (a b : W3J) : W3J :=
  ⟨siSubK a.v b.v,
   siSubK a.g0 b.g0, siSubK a.g1 b.g1, siSubK a.g2 b.g2,
   siSubK a.e00 b.e00, siSubK a.e10 b.e10, siSubK a.e11 b.e11,
   siSubK a.e20 b.e20, siSubK a.e21 b.e21, siSubK a.e22 b.e22⟩

/-- Add a constant to the center value of a wing Taylor jet. -/
@[inline] noncomputable def w3jAddConst (a : W3J) (c : SI) : W3J :=
  ⟨siAddK a.v c, a.g0, a.g1, a.g2, a.e00, a.e10, a.e11, a.e20, a.e21, a.e22⟩

/-- Subtract the jet from a constant. -/
@[inline] noncomputable def w3jConstSub (c : SI) (a : W3J) : W3J :=
  ⟨siSubK c a.v,
   siNegK a.g0, siNegK a.g1, siNegK a.g2,
   siNegK a.e00, siNegK a.e10, siNegK a.e11,
   siNegK a.e20, siNegK a.e21, siNegK a.e22⟩

/-- Double each component of the jet. -/
@[inline] noncomputable def w3jDbl (a : W3J) : W3J :=
  ⟨siDblK a.v,
   siDblK a.g0, siDblK a.g1, siDblK a.g2,
   siDblK a.e00, siDblK a.e10, siDblK a.e11,
   siDblK a.e20, siDblK a.e21, siDblK a.e22⟩

/-- Scale the jet by the constant interval factor. -/
@[inline] noncomputable def w3jMulK (a : W3J) (c : SI) : W3J :=
  ⟨siMul56K a.v c,
   siMul56K a.g0 c, siMul56K a.g1 c, siMul56K a.g2 c,
   siMul56K a.e00 c, siMul56K a.e10 c, siMul56K a.e11 c,
   siMul56K a.e20 c, siMul56K a.e21 c, siMul56K a.e22 c⟩

/-- Enclose the full-box value and gradient for a three-coordinate jet. -/
@[inline] noncomputable def w3jVBPB (w : SBoxW) (x : W3J) : W3JVBPB :=
  let r0 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e00) (wAbsK w.w1 x.e10)) (wAbsK w.w2 x.e20))
  let r1 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e10) (wAbsK w.w1 x.e11)) (wAbsK w.w2 x.e21))
  let r2 := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.e20) (wAbsK w.w1 x.e21)) (wAbsK w.w2 x.e22))
  let herr := natCeilShift57K (Nat.add (Nat.add (Nat.mul w.w0 r0) (Nat.mul w.w1 r1)) (Nat.mul w.w2 r2))
  let gsum := natCeilShift56K (Nat.add (Nat.add (wAbsK w.w0 x.g0) (wAbsK w.w1 x.g1)) (wAbsK w.w2 x.g2))
  ⟨siInflateK x.v (Nat.add gsum herr), siInflateK x.g0 r0, siInflateK x.g1 r1, siInflateK x.g2 r2⟩

/-- Compute a square with the differentiated square rule. -/
@[inline] noncomputable def w3jSqr (w : SBoxW) (x : W3J) : W3J :=
  let pb := w3jVBPB w x
  let va := pb.vb
  ⟨siMul56K x.v x.v,
   siDblK (siMul56K x.g0 x.v), siDblK (siMul56K x.g1 x.v), siDblK (siMul56K x.g2 x.v),
   sSqE56K va x.e00 pb.p0 pb.p0,
   sSqE56K va x.e10 pb.p1 pb.p0, sSqE56K va x.e11 pb.p1 pb.p1,
   sSqE56K va x.e20 pb.p2 pb.p0, sSqE56K va x.e21 pb.p2 pb.p1, sSqE56K va x.e22 pb.p2 pb.p2⟩

/-- Multiply jets using interval enclosures of the product derivatives. -/
@[inline] noncomputable def w3jMul (w : SBoxW) (a b : W3J) : W3J :=
  let pa := w3jVBPB w a
  let pb := w3jVBPB w b
  let va := pa.vb; let vb := pb.vb
  ⟨siMul56K a.v b.v,
   siAddK (siMul56K b.g0 a.v) (siMul56K a.g0 b.v),
   siAddK (siMul56K b.g1 a.v) (siMul56K a.g1 b.v),
   siAddK (siMul56K b.g2 a.v) (siMul56K a.g2 b.v),
   sMulE56K va vb a.e00 b.e00 pa.p0 pa.p0 pb.p0 pb.p0,
   sMulE56K va vb a.e10 b.e10 pa.p1 pa.p0 pb.p1 pb.p0,
   sMulE56K va vb a.e11 b.e11 pa.p1 pa.p1 pb.p1 pb.p1,
   sMulE56K va vb a.e20 b.e20 pa.p2 pa.p0 pb.p2 pb.p0,
   sMulE56K va vb a.e21 b.e21 pa.p2 pa.p1 pb.p2 pb.p1,
   sMulE56K va vb a.e22 b.e22 pa.p2 pa.p2 pb.p2 pb.p2⟩

/-- Compose a wing Taylor jet with a unary interval rule. -/
@[inline] noncomputable def w3jUnary (x : W3J) (p0 p1 p2 uV uFv uFb uSb : SI) : W3J :=
  let s0 := siMul56K p0 uSb; let s1 := siMul56K p1 uSb; let s2 := siMul56K p2 uSb
  ⟨uV,
   siMul56K x.g0 uFv, siMul56K x.g1 uFv, siMul56K x.g2 uFv,
   sUEH56K uFb x.e00 p0 s0,
   sUEH56K uFb x.e10 p1 s0, sUEH56K uFb x.e11 p1 s1,
   sUEH56K uFb x.e20 p2 s0, sUEH56K uFb x.e21 p2 s1, sUEH56K uFb x.e22 p2 s2⟩

/-- Enclose the reciprocal jet on the positive input domain. -/
@[inline] noncomputable def w3jInvPos (w : SBoxW) (x : W3J) : Option W3J :=
  let pb := w3jVBPB w x
  Option.casesOn (siInvPos56K x.v) none fun invV =>
    Option.casesOn (siInvPos56K pb.vb) none fun invB =>
      let invB2 := siMul56K invB invB
      some (w3jUnary x pb.p0 pb.p1 pb.p2 invV
        (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB)))

/-- Enclose the modified-arctangent jet using interval derivative bounds. -/
@[inline] noncomputable def w3jMatan (w : SBoxW) (x : W3J) : Option W3J :=
  let pb := w3jVBPB w x
  Option.casesOn (siMatanInterval56K x.v) none fun r1 =>
    Option.casesOn (siMatanInterval56K pb.vb) none fun r2 =>
      some (w3jUnary x pb.p0 pb.p1 pb.p2 r1.1 r1.2.1 r2.2.1 r2.2.2)

/-- Three-coordinate jet for the square of the edge-coordinate projection 0. -/
@[inline] noncomputable def w3jSqrY0 (c : SI) : W3J :=
  ⟨siMul56K c c, siDblK c, .zero, .zero, siTwo56W6, .zero, .zero, .zero, .zero, .zero⟩

/-- Three-coordinate jet for the square of the edge-coordinate projection 1. -/
@[inline] noncomputable def w3jSqrY1 (c : SI) : W3J :=
  ⟨siMul56K c c, .zero, siDblK c, .zero, .zero, .zero, siTwo56W6, .zero, .zero, .zero⟩

/-- Three-coordinate jet for the square of the edge-coordinate projection 2. -/
@[inline] noncomputable def w3jSqrY2 (c : SI) : W3J :=
  ⟨siMul56K c c, .zero, .zero, siDblK c, .zero, .zero, .zero, .zero, .zero, siTwo56W6⟩

/-- Direct 3D `W3J` evaluation of `wtSolTerm ya yb xa xb xc d`. -/
noncomputable def evalWtSolW3J (w : SBoxW) (ya yb xa xb xc d : W3J) : Option W3J :=
  let sumY := w3jAdd ya yb
  let halfSumY := w3jMulK sumY siHalf56W6
  let s2Plus := w3jAddConst halfSumY siSqrt2At56
  let term1 := w3jMul w (w3jMul w ya yb) s2Plus
  let term2 := w3jMulK (w3jSub (w3jAdd xa xb) xc) siSqrt2Half56
  let A := w3jAdd term1 term2
  Option.casesOn (w3jInvPos w A) none fun invA =>
    let t := w3jMul w d (w3jMulK (w3jSqr w invA) siQtr56W6)
    Option.casesOn (w3jMatan w t) none fun mt =>
      some (w3jMul w mt invA)

/-- Direct 3D `W3J` evaluation of `wtDihTerm ya xa xb xc d`. -/
noncomputable def evalWtDihW3J (w : SBoxW) (ya xa xb xc d4x : W3J) : Option W3J :=
  let f := w3jMul w ya (w3jSub (w3jAdd xb xc) xa)
  Option.casesOn (w3jInvPos w f) none fun invF =>
    let t := w3jMul w d4x (w3jSqr w invF)
    Option.casesOn (w3jMatan w t) none fun mt =>
      some (w3jMul w (w3jDbl invF) mt)

/-- Evaluate the wing weight formula as a three-coordinate Taylor jet. -/
noncomputable def evalWtW3JBody (m4 sub008 : Bool) (w : SBoxW)
    (y4 y5 y6 x4 x5 x6 d d4x : W3J) : Option W3J :=
  Option.casesOn (evalWtSolW3J w y5 y4 x5 x4 x6 d) none fun s1 =>
  Option.casesOn (evalWtSolW3J w y6 y5 x6 x5 x4 d) none fun s2 =>
  Option.casesOn (evalWtSolW3J w y4 y6 x4 x6 x5 d) none fun s3 =>
  Option.casesOn (evalWtDihW3J w y4 x4 x5 x6 d4x) none fun d4 =>
  Option.casesOn (evalWtDihW3J w y5 x5 x6 x4 d4x) none fun d5 =>
  Option.casesOn (evalWtDihW3J w y6 x6 x4 x5 d4x) none fun d6 =>
    let acc0 := w3jConstSub siOne12At56
      (w3jMulK (w3jAdd (w3jAdd s1 s2) s3) siTwoMm1Pi56)
    let w5 := w3jMul w (w3jConstSub si252At56 y5) d5
    let w6 := w3jMul w (w3jConstSub si252At56 y6) d6
    let wSum :=
      Bool.casesOn m4 (w3jAdd w5 w6)
        (w3jAdd (w3jAdd w5 w6) (w3jMul w (w3jConstSub si252At56 y4) d4))
    let acc1 := w3jAdd acc0 (w3jMulK wSum siGchi1At56)
    let acc2 := Bool.casesOn sub008 acc1 (w3jSub acc1 (w3jMulK d4 siOne125At56))
    some acc2

/-- Direct 3D `W3J` evaluator for `wtTargetFun m4 sub008` on `sb = mkSBox56 (cbox3dOf6 cur)`. -/
noncomputable def evalWtFlat56 (m4 sub008 : Bool) (sb : SBox56) : Option SJet56 :=
  let w := sb.w
  let y4 := w3jY0 sb.c.c0
  let y5 := w3jY1 sb.c.c1
  let y6 := w3jY2 sb.c.c2
  let x4 := w3jSqrY0 sb.c.c0
  let x5 := w3jSqrY1 sb.c.c1
  let x6 := w3jSqrY2 sb.c.c2
  let sqSum := w3jAdd (w3jAdd (w3jSqr w x4) (w3jSqr w x5)) (w3jSqr w x6)
  let x45 := w3jMul w x4 x5
  let pairSum := w3jAdd (w3jAdd x45 (w3jMul w x4 x6)) (w3jMul w x5 x6)
  let triple := w3jMul w x45 x6
  let d := w3jSub (w3jSub (w3jDbl (w3jDbl pairSum)) (w3jDbl sqSum)) triple
  let d4x := w3jDbl (w3jDbl d)
  Option.map w3jToSJet (evalWtW3JBody m4 sub008 w y4 y5 y6 x4 x5 x6 d d4x)

/-- Pure-kernel `FlatCoreV2` monotonicity check for `MatanTree.monoPin`. -/
noncomputable def checkWtMonoStepFlat56 (m4 sub008 : Bool) (cur : CBox6) (dim : Fin 6) (toHi : Bool) : Bool :=
  if boxValidB cur.lo cur.hi then
    match dim3dOf6 dim with
    | none => false
    | some d3 =>
        let sb := mkSBox56 (cbox3dOf6 cur)
        match evalWtFlat56 m4 sub008 sb with
        | some root => sCheckMonoDir56 sb root d3 toHi
        | none => false
  else false

/-- Pure-kernel `FlatCoreV2` cover tree verifier for W6 `wt0`/`wt1` (`MatanTree`). -/
noncomputable def checkWtTreeFlat56 (m4 sub008 : Bool)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → MatanTree → Bool
  | cur, .k2t =>
      if boxValidB cur.lo cur.hi then
        let sb := mkSBox56 (cbox3dOf6 cur)
        match evalWtFlat56 m4 sub008 sb with
        | some root => sSlackOk56 sb root
        | none => false
      else false
  | cur, .dualChol lam =>
      if boxValidB cur.lo cur.hi then
        let sb := mkSBox56 (cbox3dOf6 cur)
        match evalWtFlat56 m4 sub008 sb with
        | some root => sCheckDualChol56 sb root (lam3dOf6 lam)
        | none => false
      else false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkWtTreeFlat56 m4 sub008 symPairs (boxSplitLeft cur dim cut) l &&
      checkWtTreeFlat56 m4 sub008 symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi child =>
      if checkWtMonoStepFlat56 m4 sub008 cur dim toHi then
        let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        checkWtTreeFlat56 m4 sub008 nsp (boxPinFace cur dim toHi) child
      else false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

theorem checkWtTreeFlat56_bisect_eq
    {m4 sub008 : Bool} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : MatanTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkWtTreeFlat56 m4 sub008 symPairs bL l = true)
    (hr : checkWtTreeFlat56 m4 sub008 symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkWtTreeFlat56 m4 sub008 symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkWtTreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkWtTreeFlat56_monoPin_eq
    {m4 sub008 : Bool} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {child : MatanTree}
    (bC : CBox6)
    (hstep : checkWtMonoStepFlat56 m4 sub008 cur dim toHi = true)
    (hch : checkWtTreeFlat56 m4 sub008
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkWtTreeFlat56 m4 sub008 symPairs cur (.monoPin dim toHi child) = true := by
  subst hbC
  unfold checkWtTreeFlat56; dsimp only; simp only [hstep, ↓reduceIte]; exact hch

/-! ## 4. Direct 3D `W3J` Evaluator & Tree Checker for Cell3 (`wt0corner`, `wt0sqrt8`, `wt2A`) -/

/-- Evaluate the second wing-weight target with the three-coordinate Taylor arithmetic. -/
noncomputable def evalWt2AW3JBody (m4 m5 sub016 : Bool) (w : SBoxW)
    (y4 y5 y6 x4 x5 x6 d d4x : W3J) : Option W3J :=
  Option.casesOn (evalWtSolW3J w y5 y4 x5 x4 x6 d) none fun s1 =>
  Option.casesOn (evalWtSolW3J w y6 y5 x6 x5 x4 d) none fun s2 =>
  Option.casesOn (evalWtSolW3J w y4 y6 x4 x6 x5 d) none fun s3 =>
  Option.casesOn (evalWtDihW3J w y6 x6 x4 x5 d4x) none fun d6 =>
  Option.casesOn (Bool.casesOn m5 (some (w3jConst .zero)) (evalWtDihW3J w y5 x5 x6 x4 d4x)) none fun d5 =>
  Option.casesOn (Bool.casesOn (m4 || sub016) (some (w3jConst .zero)) (evalWtDihW3J w y4 x4 x5 x6 d4x)) none fun d4 =>
    let acc0 := w3jConstSub siOne12At56
      (w3jMulK (w3jAdd (w3jAdd s1 s2) s3) siTwoMm1Pi56)
    let w6 := w3jMul w (w3jConstSub si252At56 y6) d6
    let w5 := Bool.casesOn m5 w6 (w3jAdd w6 (w3jMul w (w3jConstSub si252At56 y5) d5))
    let wSum := Bool.casesOn m4 w5 (w3jAdd w5 (w3jMul w (w3jConstSub si252At56 y4) d4))
    let acc1 := w3jAdd acc0 (w3jMulK wSum siGchi1At56)
    let acc2 := Bool.casesOn sub016 acc1 (w3jSub acc1 (w3jMulK d4 siTwo125At56))
    some acc2

/-- Direct 3D `W3J` evaluator for `wt2ATargetFun m4 m5 sub016` on `sb = mkSBox56 (cbox3dOf6 cur)`. -/
noncomputable def evalWt2AFlat56 (m4 m5 sub016 : Bool) (sb : SBox56) : Option SJet56 :=
  let w := sb.w
  let y4 := w3jY0 sb.c.c0
  let y5 := w3jY1 sb.c.c1
  let y6 := w3jY2 sb.c.c2
  let x4 := w3jSqrY0 sb.c.c0
  let x5 := w3jSqrY1 sb.c.c1
  let x6 := w3jSqrY2 sb.c.c2
  let sqSum := w3jAdd (w3jAdd (w3jSqr w x4) (w3jSqr w x5)) (w3jSqr w x6)
  let x45 := w3jMul w x4 x5
  let pairSum := w3jAdd (w3jAdd x45 (w3jMul w x4 x6)) (w3jMul w x5 x6)
  let triple := w3jMul w x45 x6
  let d := w3jSub (w3jSub (w3jDbl (w3jDbl pairSum)) (w3jDbl sqSum)) triple
  let d4x := w3jDbl (w3jDbl d)
  Option.map w3jToSJet (evalWt2AW3JBody m4 m5 sub016 w y4 y5 y6 x4 x5 x6 d d4x)

/-- Pure-kernel `FlatCoreV2` cover tree verifier for Cell3 (`wt0sqrt8`, `wt2A`). -/
noncomputable def checkWt2ATreeFlat56 (m4 m5 sub016 : Bool)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → MatanTree → Bool
  | cur, .k2t =>
      if boxValidB cur.lo cur.hi then
        let sb := mkSBox56 (cbox3dOf6 cur)
        match evalWt2AFlat56 m4 m5 sub016 sb with
        | some root => sSlackOk56 sb root
        | none => false
      else false
  | cur, .dualChol lam =>
      if boxValidB cur.lo cur.hi then
        let sb := mkSBox56 (cbox3dOf6 cur)
        match evalWt2AFlat56 m4 m5 sub016 sb with
        | some root => sCheckDualChol56 sb root (lam3dOf6 lam)
        | none => false
      else false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkWt2ATreeFlat56 m4 m5 sub016 symPairs (boxSplitLeft cur dim cut) l &&
      checkWt2ATreeFlat56 m4 m5 sub016 symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi child =>
      if boxValidB cur.lo cur.hi then
        match dim3dOf6 dim with
        | none => false
        | some d3 =>
            let sb := mkSBox56 (cbox3dOf6 cur)
            match evalWt2AFlat56 m4 m5 sub016 sb with
            | some root =>
                if sCheckMonoDir56 sb root d3 toHi then
                  let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
                  checkWt2ATreeFlat56 m4 m5 sub016 nsp (boxPinFace cur dim toHi) child
                else false
            | none => false
      else false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

theorem checkWt2ATreeFlat56_bisect_eq
    {m4 m5 sub016 : Bool} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : MatanTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkWt2ATreeFlat56 m4 m5 sub016 symPairs bL l = true)
    (hr : checkWt2ATreeFlat56 m4 m5 sub016 symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkWt2ATreeFlat56 m4 m5 sub016 symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkWt2ATreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

/-- Single-leaf simultaneous positivity check for `∂F/∂y4, ∂F/∂y5, ∂F/∂y6 ≥ 0` on a 3D box. -/
noncomputable def checkWt2AAll3MonoFlat56 (m4 m5 sub016 : Bool) (cur : CBox6) : Bool :=
  if boxValidB cur.lo cur.hi then
    let sb := mkSBox56 (cbox3dOf6 cur)
    match evalWt2AFlat56 m4 m5 sub016 sb with
    | some root =>
        sCheckMonoDir56 sb root 0 false &&
        sCheckMonoDir56 sb root 1 false &&
        sCheckMonoDir56 sb root 2 false
    | none => false
  else false

end Kepler.Nli.Tier1Diet.W64b5b
