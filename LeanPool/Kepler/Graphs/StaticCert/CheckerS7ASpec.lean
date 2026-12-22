/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Extended `StaticPeel` S7A Iso-DAG Certificate Checker Spec (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7ASpec`).

  Extends `CheckerS7Spec` with strong split-time pre-pruning and uncommitted splits:
  - `A1a`: Intermediate contact pre-pruning (`checkContactsKilledS7A`)
  - `A1b`: Single non-`C` witness `veff` clamping `effMaxF` via `outKill`
  - `A1d`: Single closed non-`C` witness `vcl` (`hOcc = 0`) boosting `outKill` and `c0`/`c1`/`C[ci]` pair pre-prune
  - `A1e`: Optional disjoint non-`C` witness pair `(veff, veff2 - 1)` clamping `effMaxF` via `outKill`
  - `A3c`: Uncommitted `tag 0` split (skips `.commit` / `StaticCertMap.set` for unreferenced nodes)
  - Tags `2..7`: Delegated directly to `CheckerS7Spec.checkPackedStaticStepS7`.

  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Spec
public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Azim

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Auxiliary Scans for `CheckerS7A` -/

/-- Check that no listed boundary contains both vertices. -/
def noListContainsBoth (u v : Nat) : List (List Nat) → Bool
  | [] => true
  | l :: ls =>
    if natContains u l && natContains v l then false
    else noListContainsBoth u v ls

/-- Accumulate closed-face data and adjacency information. -/
def scanFinalsGmpAdjAux (vcl : Nat) : List (List Nat) → Nat → Nat → Nat → Nat × Nat × Nat
  | [], fsq, acc, adj => (fsq, acc, adj)
  | [a, b, c] :: fs, fsq, acc, adj =>
    let adj' :=
      if Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c then
        Nat.lor adj (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (vertexMaskBit c)))
      else adj
    scanFinalsGmpAdjAux vcl fs fsq (acc + pow16v a + pow16v b + pow16v c) adj'
  | [a, b, c, d] :: fs, fsq, acc, adj =>
    let adj' :=
      if Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d then
        Nat.lor adj (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b)
          (Nat.lor (vertexMaskBit c) (vertexMaskBit d))))
      else adj
    scanFinalsGmpAdjAux vcl fs (fsq + 2058) (acc + 16 * (pow16v a + pow16v b + pow16v c + pow16v d)) adj'
  | [a, b, c, d, e] :: fs, fsq, acc, adj =>
    let adj' :=
      if Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d || Nat.beq vcl e then
        Nat.lor adj (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (Nat.lor (vertexMaskBit c) (Nat.lor (vertexMaskBit d) (vertexMaskBit e)))))
      else adj
    scanFinalsGmpAdjAux vcl fs (fsq + 4819) (acc + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e)) adj'
  | [a, b, c, d, e, g] :: fs, fsq, acc, adj =>
    let adj' :=
      if Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d || Nat.beq vcl e || Nat.beq vcl g then
        Nat.lor adj (Nat.lor (vertexMaskBit a) (Nat.lor (vertexMaskBit b) (Nat.lor (vertexMaskBit c) (Nat.lor (vertexMaskBit d) (Nat.lor (vertexMaskBit e) (vertexMaskBit g))))))
      else adj
    scanFinalsGmpAdjAux vcl fs (fsq + 7120) (acc + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g)) adj'
  | f :: fs, fsq, acc, adj =>
    scanFinalsGmpAdjAux vcl fs (fsq + squanderFaceFast (listLenAux f 0)) acc adj

/-- Accumulate closed-face data and adjacency information. -/
def scanFinalsGmpAdj (vcl : Nat) (fs : List (List Nat)) : Nat × Nat × Nat :=
  if Nat.ble 16 vcl then
    let (fsq, vc) := scanFinalsGmp fs 0 0
    (fsq, vc, 0)
  else
    scanFinalsGmpAdjAux vcl fs 0 0 0

/-- Accumulate incidences along a single open face. -/
def scanHole1Gmp : List Nat → Nat → Nat
  | [], acc => acc
  | v :: vs, acc => scanHole1Gmp vs (acc + pow4v v)

/-- Accumulate incident-open-face counts. -/
def scanHolesGmp : List (List Nat) → Nat → Nat
  | [], acc => acc
  | [a, b, c] :: hs, acc => scanHolesGmp hs (acc + pow4v a + pow4v b + pow4v c)
  | [a, b, c, d] :: hs, acc => scanHolesGmp hs (acc + pow4v a + pow4v b + pow4v c + pow4v d)
  | [a, b, c, d, e] :: hs, acc => scanHolesGmp hs (acc + pow4v a + pow4v b + pow4v c + pow4v d + pow4v e)
  | [a, b, c, d, e, g] :: hs, acc => scanHolesGmp hs (acc + pow4v a + pow4v b + pow4v c + pow4v d + pow4v e + pow4v g)
  | h :: hs, acc => scanHolesGmp hs (scanHole1Gmp h acc)

/-! ## §2 Pre-Extracted Contact Vertex Info & Contact Pre-Pruner -/

/-- Face incidence and weight information for a potential contact vertex. -/
structure CVertInfo where
  /-- Whether the vertex can supply the score obstruction. -/
  ok : Bool
  /-- Counts of closed incident faces by size. -/
  cnt : VCountP
  /-- Number of incidences in the other open faces. -/
  hRest : Nat
  /-- Additional lower-bound contribution for the classified vertex. -/
  boost : Nat

/-- Test whether the vertex is absent from the packed adjacency row. -/
def adjBitZero (adj v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight adj v) 1) 0

/-- Collect incidence counts and weight data for the listed contact vertices. -/
def buildCInfoList (nv vc hRestGmp vclExc adjVcl : Nat) (vclOk : Bool) : List Nat → List CVertInfo
  | [] => []
  | v :: vs =>
    let info : CVertInfo :=
      if Nat.blt v nv then
        let b := if vclOk && adjBitZero adjVcl v then vclExc else 0
        ⟨true, getVCGmp vc v, permBitsGet hRestGmp v, b⟩
      else ⟨false, ⟨0, 0, 0, 0⟩, 0, 0⟩
    info :: buildCInfoList nv vc hRestGmp vclExc adjVcl vclOk vs

/-- Retrieve the incidence record for a contact vertex. -/
def getCInfo : List CVertInfo → Nat → CVertInfo
  | [], _ => ⟨false, ⟨0, 0, 0, 0⟩, 0, 0⟩
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getCInfo xs n

/-- Increment the incident face count for the given size. -/
def addFaceToVCount (k : Nat) (c : VCountP) : VCountP :=
  match k with
  | 3 => ⟨c.t + 1, c.q, c.r5, c.r6⟩
  | 4 => ⟨c.t, c.q + 1, c.r5, c.r6⟩
  | 5 => ⟨c.t, c.q, c.r5 + 1, c.r6⟩
  | _ => ⟨c.t, c.q, c.r5, c.r6 + 1⟩

/-- Check that all proposed contacts are ruled out by the weight bounds. -/
def checkContactsKilledS7A (cInfos : List CVertInfo) (m pClose k fsqk effk : Nat) :
    Nat → List (Nat × Nat) → Bool
  | _, [] => false
  | prevCi, (ci, p) :: rest =>
    let leftOpen := !(Nat.beq p 0 && Nat.beq ci (prevCi + 1))
    let rightOpen :=
      match rest with
      | [] => !(Nat.beq pClose 0 && Nat.beq m (ci + 1))
      | (nextCi, nextP) :: _ => !(Nat.beq nextP 0 && Nat.beq nextCi (ci + 1))
    let info := getCInfo cInfos (ci - 2)
    if info.ok then
      let cnt := addFaceToVCount k info.cnt
      let newH := info.hRest + (if leftOpen then 1 else 0) + (if rightOpen then 1 else 0)
      if checkPruneKnownS7 effk (fsqk + info.boost) cnt newH then true
      else checkContactsKilledS7A cInfos m pClose k fsqk effk ci rest
    else
      checkContactsKilledS7A cInfos m pClose k fsqk effk ci rest

/-- Add peeling options after discarding the contacts already ruled out. -/
def pushSpecsPrePrunedS7A (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 fsqP : Nat) (cInfos : List CVertInfo)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool) :
    List PeelSpec → List StaticDagFrame → List StaticDagFrame
  | [], st => st
  | sp :: sps, st =>
    let (lastCi, extraLen) := specInfo sp.contacts 1 0
    let k := 2 + extraLen + sp.pClose
    let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
    let c1Open := specC1Open m sp
    let killed01 :=
      match k with
      | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
      | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
      | 5 => (if c0Open then k5_0o else k5_0c) || (if c1Open then k5_1o else k5_1c)
      | 6 => (if c0Open then k6_0o else k6_0c) || (if c1Open then k6_1o else k6_1c)
      | _ => false
    if killed01 then
      pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
        k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st
    else
      let killedCt :=
        match sp.contacts with
        | [] => false
        | _ =>
          let fsqk := fsqP + squanderFaceFast k
          let effk := effSplitMaxFaceS7 maxFace fsqk
          checkContactsKilledS7A cInfos m sp.pClose k fsqk effk 1 sp.contacts
      if killedCt then
        pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
          k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
          k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st
      else
        let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
        let closedBad :=
          match child.holes with
          | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv
          | _ => false
        if closedBad then
          pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
            k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
            k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st
        else
          StaticDagFrame.todo child ::
            pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
              k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
              k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st

/-! ## §3 Extended Split Engine & Main Loop (`CheckerS7ASpec`) -/

/-- Test whether a completed split is ruled out by one- or two-vertex score bounds. -/
def outKillS7A (maxFace fsqP : Nat) (vclOk : Bool) (vclExc : Nat)
    (veffOk : Bool) (veffCnt : VCountP) (veffH veffPl : Nat)
    (pairOk : Bool) (veff2Cnt : VCountP) (veff2H veff2Pl : Nat) (k : Nat) : Bool :=
  let fsqk := fsqP + squanderFaceFast k
  let effk := effSplitMaxFaceS7 maxFace fsqk
  let w1 := if veffOk then minVertexWeightS7 effk veffCnt veffH else 0
  (vclOk && Nat.ble squanderTarget (fsqk + vclExc)) ||
  (veffOk && Nat.ble (squanderTarget + veffPl) (fsqk + w1)) ||
  (pairOk && Nat.ble (squanderTarget + veffPl + veff2Pl) (fsqk + w1 + minVertexWeightS7 effk veff2Cnt veff2H))

/-- Finish the split check using the computed face, adjacency, and contact data. -/
def runSplitS7ABody (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp : Nat)
    (vclOk veffOk pairOk : Bool) (tailFrames : List StaticDagFrame) :
    Option (List StaticDagFrame) :=
  let vclExc :=
    if vclOk then
      let cv := getVCGmp vc vcl
      squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 - placedFaceSq cv
    else 0
  let veffCnt := if veffOk then getVCGmp vc veff else ⟨0, 0, 0, 0⟩
  let veffH := if veffOk then permBitsGet hRestGmp veff else 0
  let veffPl := if veffOk then placedFaceSq veffCnt else 0
  let u2 := veff2 - 1
  let veff2Cnt := if pairOk then getVCGmp vc u2 else ⟨0, 0, 0, 0⟩
  let veff2H := if pairOk then permBitsGet hRestGmp u2 else 0
  let veff2Pl := if pairOk then placedFaceSq veff2Cnt else 0
  let c0Ok := Nat.blt c0 P.nv
  let c1Ok := Nat.blt c1 P.nv
  let cnt0 := getVCGmp vc c0
  let cnt1 := getVCGmp vc c1
  let hRest0 := permBitsGet hRestGmp c0
  let hRest1 := permBitsGet hRestGmp c1
  let b0 := if vclOk && adjBitZero adjVcl c0 then vclExc else 0
  let b1 := if vclOk && adjBitZero adjVcl c1 then vclExc else 0
  let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5, cnt0.r6⟩ hRest0
  let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5, cnt0.r6⟩ (hRest0 + 1)
  let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5, cnt1.r6⟩ hRest1
  let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5, cnt1.r6⟩ (hRest1 + 1)
  let row4 :=
    if Nat.ble 4 effMaxF then
      if outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl 4 then
        (true, true, true, true, true)
      else
        let fsq4 := fsqP + 2058
        let eff4 := effSplitMaxFaceS7 maxFace fsq4
        (c0Ok && checkPruneKnownS7 eff4 (fsq4 + b0) ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ hRest0,
         c0Ok && checkPruneKnownS7 eff4 (fsq4 + b0) ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ (hRest0 + 1),
         c1Ok && checkPruneKnownS7 eff4 (fsq4 + b1) ⟨cnt1.t, cnt1.q + 1, cnt1.r5, cnt1.r6⟩ hRest1,
         c1Ok && checkPruneKnownS7 eff4 (fsq4 + b1) ⟨cnt1.t, cnt1.q + 1, cnt1.r5, cnt1.r6⟩ (hRest1 + 1), false)
    else (false, false, false, false, false)
  let row5 :=
    if Nat.ble 5 effMaxF then
      if outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl 5 then
        (true, true, true, true, true)
      else
        let fsq5 := fsqP + 4819
        let eff5 := effSplitMaxFaceS7 maxFace fsq5
        (c0Ok && checkPruneKnownS7 eff5 (fsq5 + b0) ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ hRest0,
         c0Ok && checkPruneKnownS7 eff5 (fsq5 + b0) ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ (hRest0 + 1),
         c1Ok && checkPruneKnownS7 eff5 (fsq5 + b1) ⟨cnt1.t, cnt1.q, cnt1.r5 + 1, cnt1.r6⟩ hRest1,
         c1Ok && checkPruneKnownS7 eff5 (fsq5 + b1) ⟨cnt1.t, cnt1.q, cnt1.r5 + 1, cnt1.r6⟩ (hRest1 + 1), false)
    else (false, false, false, false, false)
  let row6 :=
    if Nat.ble 6 effMaxF then
      if outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H veff2Pl 6 then
        (true, true, true, true, true)
      else
        let fsq6 := fsqP + 7120
        let eff6 := effSplitMaxFaceS7 maxFace fsq6
        (c0Ok && checkPruneKnownS7 eff6 (fsq6 + b0) ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ hRest0,
         c0Ok && checkPruneKnownS7 eff6 (fsq6 + b0) ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ (hRest0 + 1),
         c1Ok && checkPruneKnownS7 eff6 (fsq6 + b1) ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6 + 1⟩ hRest1,
         c1Ok && checkPruneKnownS7 eff6 (fsq6 + b1) ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6 + 1⟩ (hRest1 + 1), false)
    else (false, false, false, false, false)
  let eff1 := if Nat.beq effMaxF 6 && (row6.2.2.2.2 || (row6.1 && row6.2.1) || (row6.2.2.1 && row6.2.2.2.1)) then 5 else effMaxF
  let eff2 := if Nat.beq eff1 5 && (row5.2.2.2.2 || (row5.1 && row5.2.1) || (row5.2.2.1 && row5.2.2.2.1)) then 4 else eff1
  let eff3 := if Nat.beq eff2 4 && (row4.2.2.2.2 || (row4.1 && row4.2.1) || (row4.2.2.1 && row4.2.2.2.1)) then 3 else eff2
  if Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o)) then
    some tailFrames
  else
    let adj := buildAdjGmp P.finals 0
    let specs := validSpecsGmp eff3 15 P.nv adj C m eff3 1 2 0 []
    let cInfos := buildCInfoList P.nv vc hRestGmp vclExc adjVcl vclOk (dropFast 2 C)
    some (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
      k3_0c k3_0o k3_1c k3_1o row4.1 row4.2.1 row4.2.2.1 row4.2.2.2.1
      row5.1 row5.2.1 row5.2.2.1 row5.2.2.2.1 row6.1 row6.2.1 row6.2.2.1 row6.2.2.2.1 specs tailFrames)

/-- Replay the proposed split of an open face and update the certificate state. -/
def runSplitS7A (maxFace : Nat) (P : PeelState) (holeIdx rot vcl veff veff2 : Nat)
    (tailFrames : List StaticDagFrame) : Option (List StaticDagFrame) :=
  if Nat.blt holeIdx (listLenAux P.holes 0) then
    let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
    let C := rotateFast h0 rot
    let m := listLenAux C 0
    let c0 := natGet C 0
    let c1 := natGet C 1
    let holesRest := eraseIdxFast P.holes holeIdx
    let scanned := scanFinalsGmpAdj vcl P.finals
    let fsqP := scanned.1
    let vc := scanned.2.1
    let adjVcl := scanned.2.2
    let effMaxF := effSplitMaxFaceS7 maxFace fsqP
    let hRestGmp := scanHolesGmp holesRest 0
    let vclOk := Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    let u2 := veff2 - 1
    let pairOk :=
      if Nat.beq veff2 0 then false
      else veffOk && Nat.blt u2 P.nv && !Nat.beq veff u2 && !natContains u2 C &&
           noListContainsBoth veff u2 P.finals && noListContainsBoth veff u2 holesRest
    runSplitS7ABody maxFace P C m holesRest c0 c1 vcl veff veff2 fsqP vc adjVcl effMaxF hRestGmp
      vclOk veffOk pairOk tailFrames
  else none

/-- Check one packed peeling instruction and advance the current state. -/
def checkPackedStaticStepS7A (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (P : PeelState) (rest : List StaticDagFrame) (tbl : StaticCertMap)
    (cont : List StaticDagFrame → StaticCertMap → Bool) : Bool :=
  let tag := Nat.mod w 8
  let body := Nat.div w 8
  if Nat.beq tag 0 then
    let holeIdx := Nat.mod body 16
    let r1 := Nat.div body 16
    let rot := Nat.mod r1 16
    let r2 := Nat.div r1 16
    let vcl := Nat.mod r2 32
    let r3 := Nat.div r2 32
    let veff := Nat.mod r3 32
    let veff2 := Nat.div r3 32
    match runSplitS7A maxFace P holeIdx rot vcl veff veff2 rest with
    | some st' => cont st' tbl
    | none => false
  else if Nat.beq tag 1 then
    let holeIdx := Nat.mod body 16
    let r1 := Nat.div body 16
    let rot := Nat.mod r1 16
    let r2 := Nat.div r1 16
    let vcl := Nat.mod r2 32
    let r3 := Nat.div r2 32
    let veff := Nat.mod r3 32
    let r4 := Nat.div r3 32
    let veff2 := Nat.mod r4 32
    let slot := Nat.div r4 32
    match runSplitS7A maxFace P holeIdx rot vcl veff veff2 (.commit slot P :: rest) with
    | some st' => cont st' tbl
    | none => false
  else if Nat.beq tag 5 && Nat.beq (Nat.mod body 4294967296) 0 then
    if pruneAzimTauS7A maxFace P (Nat.div body 4294967296) then
      cont rest tbl
    else false
  else
    checkPackedStaticStepS7 maxFace arch archDepth w P rest tbl cont

/-- Replay a bounded sequence of packed peeling instructions. -/
def checkPackedStaticLoopS7A (maxFace : Nat) (arch : ArchTree) (archDepth : Nat) :
    List Nat → List StaticDagFrame → StaticCertMap → Bool
  | [], st, tbl =>
    match drainCommits st tbl with
    | ([], _) => true
    | _ => false
  | w :: ws, .todo P :: rest, tbl =>
    checkPackedStaticStepS7A maxFace arch archDepth w P rest tbl
      (checkPackedStaticLoopS7A maxFace arch archDepth ws)
  | w :: ws, .commit slot P :: rest, tbl =>
    let (st, tbl') := drainCommits rest (tbl.set slot P)
    match st with
    | .todo Q :: rest' =>
      checkPackedStaticStepS7A maxFace arch archDepth w Q rest' tbl'
        (checkPackedStaticLoopS7A maxFace arch archDepth ws)
    | _ => false
  | _ :: _, [], _ => false

/-- Replay the packed peeling proof against the indexed graph archive. -/
def checkPackedStaticDagS7ASpec (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticLoopS7A maxFace arch archDepth ps [.todo root] (StaticCertMap.ofList seedEntries)

end Kepler.Graphs.StaticCert
