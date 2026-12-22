/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib `StaticPeel` S7 Iso-DAG Certificate Checker (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7Spec`).

  Pure-additive companion to `Kepler.Graphs.StaticCert.Checker` (ZERO edits to `Defs`,
  `Checker`, `Sound`, `TriCert*`, or `QuadCert*`):
  - Exact `squanderVertexS7Exact` matching `Defs.squanderVertexS7` 1-to-1 for ALL `(t, q, r5, r6)`
  - Cascading `effSplitMaxFaceS7` (`6 → 5 → 4 → 3` via `faceSqSum`)
  - Unified Open-Hole + Closed-Vertex (`All` + `Tri` + `TQ`) S7 Farkas LP checker (`pruneFarkasS7`)
  - 14-bit archive index (`archIdx < 16384`) supporting `HexData` (`2,373`) and `PentData` (`16,080`)

  ZERO Mathlib, ZERO `PlaneGraphs`, ZERO `Graph`, ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerSpec

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Exact `S7` Vertex Weight & Cascading `effSplitMaxFaceS7` -/

/-- Largest permitted split face after excluding sizes whose minimum score already exhausts the
remaining budget. -/
def effSplitMaxFaceS7 (maxFace fsq : Nat) : Nat :=
  if Nat.ble 4 maxFace && Nat.ble squanderTarget (fsq + 2058) then 3
  else if Nat.ble 5 maxFace && Nat.ble squanderTarget (fsq + 4819) then 4
  else if Nat.ble 6 maxFace && Nat.ble squanderTarget (fsq + 7120) then 5
  else maxFace

/-- Lower bound on the vertex score for given counts of incident triangles, quadrilaterals,
pentagons and hexagons. -/
def squanderVertexS7Exact (t q r5 r6 : Nat) : Nat :=
  match r5, r6 with
  | 0, 0 => squanderVertexFast t q
  | _, _ =>
    let r := r5 + r6
    let deg := t + q + r
    if Nat.blt deg 3 || Nat.blt 6 deg then 15410
    else if Nat.beq deg 6 then
      match t, q, r5, r6 with
      | 5, 0, 1, 0 => 12160
      | 5, 0, 0, 1 => 13415
      | _, _, _, _ => 15410
    else
      match t, q, r5, r6 with
      | 2, 0, 1, 0 => 6553
      | 2, 0, 0, 1 => 8854
      | 3, 1, 1, 0 => 8963
      | 3, 1, 0, 1 => 10284
      | 2, 2, 1, 0 => 13466
      | 2, 2, 0, 1 => 14787
      | 2, 1, 2, 0 => 14392
      | 2, 1, 1, 1 => 15410
      | 2, 1, 0, 2 => 15410
      | 1, 3, 1, 0 => 15410
      | 1, 3, 0, 1 => 15410
      | 4, 0, 1, 0 => 5915
      | 4, 0, 0, 1 => 7655
      | 3, 0, 2, 0 => 11819
      | 2, 0, 2, 0 => 9916
      | 2, 0, 3, 0 => 15410
      | 3, 0, 1, 1 => 12714
      | 0, 3, 1, 0 => 11555
      | _, _, _, _ => 2058 * q + 4819 * r5 + 7120 * r6

/-- Extra vertex score for triangle-heavy profiles with one pentagon or hexagon and no
quadrilaterals. -/
def triExcessS7 (c : VCountP) : Nat :=
  let r := c.r5 + c.r6
  if Nat.beq c.q 0 && Nat.beq r 1 then
    match c.t with
    | 5 => 6295
    | 2 => 1734
    | 4 => 535
    | _ => 0
  else 0

/-- Extra vertex score for the designated mixed triangle, quadrilateral and larger-face
profiles. -/
def tqExcessS7 (c : VCountP) : Nat :=
  let r := c.r5 + c.r6
  match c.t, c.q, r with
  | 3, 1, 1 => 3164
  | 2, 2, 1 => 7667
  | 2, 1, 2 => 2664
  | _, _, _ => 0

/-! ## §2 Exact `minVertexWeightS7` Over Valid Unplaced Completions -/

/-- Minimize the vertex score over possible final triangle counts, subject to the degree bounds. -/
def minVWeightS7_T (q' r5' r6' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t', best =>
    let d := t' + q' + r5' + r6'
    let best' :=
      if Nat.ble 3 d && Nat.ble d 7 && Nat.ble minDeg d then
        natMin best (squanderVertexS7Exact t' q' r5' r6')
      else best
    minVWeightS7_T q' r5' r6' minDeg fuel (t' + 1) best'

/-- Minimize the vertex score over possible quadrilateral counts and compatible triangle counts. -/
def minVWeightS7_Q (t r5' r6' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, q', best =>
    let used := t + q' + r5' + r6'
    let best' :=
      if Nat.ble used 7 then
        minVWeightS7_T q' r5' r6' minDeg (8 - used) t best
      else best
    minVWeightS7_Q t r5' r6' minDeg fuel (q' + 1) best'

/-- Minimize the vertex score over pentagon counts and compatible triangle and quadrilateral
counts. -/
def minVWeightS7_R5 (t q r6' minDeg qMax : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r5', best =>
    let used := t + q + r5' + r6'
    let best' :=
      if Nat.ble used 7 && Nat.ble q qMax then
        minVWeightS7_Q t r5' r6' minDeg (natMin (7 - used) (qMax - q) + 1) q best
      else best
    minVWeightS7_R5 t q r6' minDeg qMax fuel (r5' + 1) best'

/-- Minimize the vertex score over hexagon counts and compatible smaller-face counts. -/
def minVWeightS7_R6 (t q r5 minDeg qMax r5Max : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r6', best =>
    let used := t + q + r5 + r6'
    let best' :=
      if Nat.ble used 7 && Nat.ble r5 r5Max then
        minVWeightS7_R5 t q r6' minDeg qMax (natMin (7 - used) (r5Max - r5) + 1) r5 best
      else best
    minVWeightS7_R6 t q r5 minDeg qMax r5Max fuel (r6' + 1) best'

/-- Enumerate the permitted completions of a vertex profile and take the smallest score bound. -/
def minVertexWeightS7Loop (effMaxFace : Nat) (c : VCountP) (hOcc : Nat) : Nat :=
  let deg0 := c.t + c.q + c.r5 + c.r6
  if Nat.blt 7 (deg0 + hOcc) then squanderTarget
  else if Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (deg0 + hOcc) then squanderTarget
  else if Nat.beq hOcc 0 then
    squanderVertexS7Exact c.t c.q c.r5 c.r6
  else
    let minDeg := deg0 + hOcc
    if Nat.ble effMaxFace 3 then
      minVWeightS7_T c.q c.r5 c.r6 minDeg (8 - deg0) c.t squanderTarget
    else if Nat.ble effMaxFace 4 then
      if Nat.beq c.r5 0 && Nat.beq c.r6 0 then
        minVWeightTQ_Q c.t minDeg (8 - deg0) c.q squanderTarget
      else
        minVWeightS7_Q c.t c.r5 c.r6 minDeg (8 - deg0) c.q squanderTarget
    else
      let r5Max := if Nat.ble 5 effMaxFace then 3 else c.r5
      let r6Max := if Nat.ble 6 effMaxFace then 2 else c.r6
      if Nat.blt r6Max c.r6 || Nat.blt r5Max c.r5 then squanderTarget
      else minVWeightS7_R6 c.t c.q c.r5 minDeg 7 r5Max (natMin (7 - deg0) (r6Max - c.r6) + 1) c.r6 squanderTarget

/-- O(1) exact lookup table for `minVertexWeightS7` when `hOcc > 0` and `minDeg ≤ 7` (`≤ 6` if `r5 + r6 > 0`).
Proved bit-for-bit equal to `minVertexWeightS7Loop` in `SoundS7Base.lean` via `by decide +kernel`. -/
def minVWeightS7Open (effMaxFace t q r5 r6 minDeg : Nat) : Nat :=
  match r5, r6 with
  | 0, 0 =>
    if Nat.beq q 4 && Nat.beq t 0 && Nat.beq minDeg 5 && Nat.ble 5 effMaxFace then 13051
    else minVWeightTQFast q minDeg
  | 1, 0 =>
    match q with
    | 0 => if Nat.ble minDeg 4 then 4819 else if Nat.beq minDeg 5 then 5915 else 12160
    | 1 => if Nat.ble minDeg 4 then 6877 else if Nat.beq minDeg 5 then 8963 else 15410
    | 2 => if Nat.ble minDeg 4 then 8935 else if Nat.beq minDeg 5 then (if Nat.beq t 0 && Nat.ble 4 effMaxFace then 13051 else 13466) else 15410
    | 3 => if Nat.beq minDeg 5 && Nat.ble 4 effMaxFace then 13051 else 15410
    | _ => 15410
  | 0, 1 =>
    match q with
    | 0 => if Nat.ble minDeg 4 then 7120 else if Nat.beq minDeg 5 then 7655 else 13415
    | 1 => if Nat.ble minDeg 4 then 9178 else if Nat.beq minDeg 5 then 10284 else 15410
    | 2 => if Nat.ble minDeg 4 then 11236 else if Nat.beq minDeg 5 then 14787 else 15410
    | 3 => if Nat.beq minDeg 5 && Nat.ble 4 effMaxFace then 15352 else 15410
    | _ => 15410
  | 2, 0 =>
    match q with
    | 0 => if Nat.ble minDeg 3 then 9638 else if Nat.beq minDeg 4 then 9916 else if Nat.beq minDeg 5 then 11819 else 15410
    | 1 => if Nat.ble minDeg 4 then 11696 else if Nat.beq minDeg 5 then (if Nat.ble 4 effMaxFace then 13754 else 14392) else 15410
    | 2 => if Nat.beq minDeg 5 then 13754 else 15410
    | _ => 15410
  | 1, 1 =>
    match q with
    | 0 => if Nat.ble minDeg 4 then 11939 else if Nat.beq minDeg 5 then 12714 else 15410
    | 1 => if Nat.ble minDeg 4 then 13997 else 15410
    | _ => 15410
  | 0, 2 =>
    if Nat.beq q 0 && Nat.ble minDeg 5 then 14240 else 15410
  | 3, 0 =>
    if Nat.beq q 0 && Nat.ble minDeg 4 then 14457 else 15410
  | _, _ => 15410

/-- Lower bound on the weight forced by the vertex's present incidences. -/
def minVertexWeightS7 (effMaxFace : Nat) (c : VCountP) (hOcc : Nat) : Nat :=
  let deg0 := c.t + c.q + c.r5 + c.r6
  let minDeg := deg0 + hOcc
  if Nat.blt 7 minDeg then squanderTarget
  else if Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 minDeg then squanderTarget
  else if Nat.beq hOcc 0 then
    squanderVertexS7Exact c.t c.q c.r5 c.r6
  else
    minVWeightS7Open effMaxFace c.t c.q c.r5 c.r6 minDeg

/-! ## §3 `S7` Single-Vertex, Disjoint-Pair, and Multi-Kind Farkas LP Pruners -/

/-- Discard a state when the minimum additional score around one vertex reaches the global
cutoff. -/
def pruneSingleVS7 (maxFace : Nat) (P : PeelState) (v : Nat) : Bool :=
  if Nat.ble P.nv v then false
  else
    let (fsq, c) := singleVScanFinals v P.finals 0 0 0 0 0
    let effMaxF := effSplitMaxFaceS7 maxFace fsq
    let hOcc := vCountHoles P v
    let minW := minVertexWeightS7 effMaxF c hOcc
    Nat.ble (squanderTarget + placedFaceSq c) (fsq + minW)

/-- Discard a state using the combined minimum additional scores of two vertices with disjoint
incident faces. -/
def prunePairVS7 (maxFace : Nat) (P : PeelState) (u v : Nat) : Bool :=
  if Nat.ble P.nv u || Nat.ble P.nv v || Nat.beq u v then false
  else
    match pairVScanHoles u v P.holes 0 0 with
    | none => false
    | some (hu, hv) =>
      match pairVScanFinals u v P.finals 0 0 0 0 0 0 0 0 0 with
      | none => false
      | some (fsq, cu, cv) =>
        let effMaxF := effSplitMaxFaceS7 maxFace fsq
        let wu := minVertexWeightS7 effMaxF cu hu
        let wv := minVertexWeightS7 effMaxF cv hv
        Nat.ble (squanderTarget + placedFaceSq cu + placedFaceSq cv) (fsq + wu + wv)

/-- Multi-kind Farkas dual entry `(kind, v, y)`:
- `kind = 0`: all faces + holes incident to `v` (`minVertexWeightS7`)
- `kind = 1`: triangles (`|f| = 3`) incident to CLOSED vertex `v` (`triExcessS7`)
- `kind = 2`: tri/quads (`|f| ≤ 4`) incident to CLOSED vertex `v` (`tqExcessS7`) -/
def dualSumOnFaceS7 (f : List Nat) (flen : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (kind, v, y) :: rest, acc =>
    let active :=
      if Nat.beq kind 0 then true
      else if Nat.beq kind 1 then Nat.beq flen 3
      else Nat.ble flen 4
    if active && natContains v f then dualSumOnFaceS7 f flen rest (acc + y)
    else dualSumOnFaceS7 f flen rest acc

/-- Add the dual weights of the hole vertices coming from constraints active on every face size. -/
def dualSumOnHoleS7 (h : List Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (kind, v, y) :: rest, acc =>
    if Nat.beq kind 0 && natContains v h then dualSumOnHoleS7 h rest (acc + y)
    else dualSumOnHoleS7 h rest acc

/-- Verify the dual coefficient bound on each closed face and add its residual score
contribution. -/
def checkFinalsDualS7 (D : Nat) (duals : List (Nat × Nat × Nat)) : List (List Nat) → Nat → Option Nat
  | [], acc => some acc
  | f :: fs, acc =>
    let flen := listLenAux f 0
    let cs := dualSumOnFaceS7 f flen duals 0
    if Nat.blt D cs then none
    else checkFinalsDualS7 D duals fs (acc + (D - cs) * squanderFaceFast flen)

/-- Verify dual certificates for bounds on the remaining unfilled faces. -/
def checkHolesDualS7 (D : Nat) (duals : List (Nat × Nat × Nat)) : List (List Nat) → Bool
  | [] => true
  | h :: hs =>
    let cs := dualSumOnHoleS7 h duals 0
    if Nat.blt D cs then false
    else checkHolesDualS7 D duals hs

/-- Accumulate the weighted vertex bounds after checking the dual row kinds and vertex indices. -/
def sumDualRhsS7 (effMaxF : Nat) (P : PeelState) :
    List (Nat × Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (kind, v, y) :: rest, acc =>
    if Nat.ble P.nv v then none
    else if Nat.beq kind 0 then
      let wv := minVertexWeightS7 effMaxF (vCountFinals P v) (vCountHoles P v)
      sumDualRhsS7 effMaxF P rest (acc + y * wv)
    else if Nat.beq kind 1 then
      if Nat.beq (vCountHoles P v) 0 then
        let wv := triExcessS7 (vCountFinals P v)
        sumDualRhsS7 effMaxF P rest (acc + y * wv)
      else none
    else if Nat.beq kind 2 then
      if Nat.beq (vCountHoles P v) 0 then
        let wv := tqExcessS7 (vCountFinals P v)
        sumDualRhsS7 effMaxF P rest (acc + y * wv)
      else none
    else none

/-- Use a verified dual contradiction to discard the current graph case. -/
def pruneFarkasS7 (maxFace : Nat) (P : PeelState) (D : Nat) (duals : List (Nat × Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSqSum P.finals
    let effMaxF := effSplitMaxFaceS7 maxFace fsq
    match sumDualRhsS7 effMaxF P duals 0 with
    | none => false
    | some rhs0 =>
      match checkFinalsDualS7 D duals P.finals rhs0 with
      | none => false
      | some rhs =>
        if checkHolesDualS7 D duals P.holes then
          Nat.ble (squanderTarget * D) rhs
        else false

/-! ## §4 Packed S7 Instruction Stream & Tail-Recursive Stack Machine -/

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
def unpackMaskDualsS7 (v : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, mask =>
    if Nat.beq mask 0 then []
    else if Nat.beq (Nat.mod mask 2) 1 then
      (0, v, 1) :: unpackMaskDualsS7 (v + 1) fuel (Nat.div mask 2)
    else
      unpackMaskDualsS7 (v + 1) fuel (Nat.div mask 2)

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
def unpackSmallDualsS7 : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, code =>
    if Nat.beq code 0 then []
    else
      let e := Nat.mod code 16384
      let vk := Nat.mod e 64
      let y := Nat.div e 64
      (Nat.div vk 16, Nat.mod vk 16, y) :: unpackSmallDualsS7 fuel (Nat.div code 16384)

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
def unpackLargeDualsS7 : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, code =>
    if Nat.beq code 0 then []
    else
      let e := Nat.mod code 274877906944
      let vk := Nat.mod e 64
      let y := Nat.div e 64
      (Nat.div vk 16, Nat.mod vk 16, y) :: unpackLargeDualsS7 fuel (Nat.div code 274877906944)

/-- Pack the per-vertex dual weights separately for triangles, quadrilaterals and larger faces. -/
def buildDualGmpS7 : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat × Nat × Nat
  | [], y3, y4, yA => (y3, y4, yA)
  | (kind, v, y) :: rest, y3, y4, yA =>
    let dy := y * pow16v v
    if Nat.beq kind 0 then buildDualGmpS7 rest (y3 + dy) (y4 + dy) (yA + dy)
    else if Nat.beq kind 1 then buildDualGmpS7 rest (y3 + dy) y4 yA
    else buildDualGmpS7 rest (y3 + dy) (y4 + dy) yA

/-- Check dual bounds associated with the closed faces. -/
def checkFinalsDualGmpS7 (D y3 y4 yA : Nat) : List (List Nat) → Nat → Option Nat
  | [], acc => some acc
  | [a, b, c] :: fs, acc =>
    let cs := getDual16 y3 a + getDual16 y3 b + getDual16 y3 c
    if Nat.blt D cs then none else checkFinalsDualGmpS7 D y3 y4 yA fs acc
  | [a, b, c, d] :: fs, acc =>
    let cs := getDual16 y4 a + getDual16 y4 b + getDual16 y4 c + getDual16 y4 d
    if Nat.blt D cs then none else checkFinalsDualGmpS7 D y3 y4 yA fs (acc + (D - cs) * 2058)
  | [a, b, c, d, e] :: fs, acc =>
    let cs := getDual16 yA a + getDual16 yA b + getDual16 yA c + getDual16 yA d + getDual16 yA e
    if Nat.blt D cs then none else checkFinalsDualGmpS7 D y3 y4 yA fs (acc + (D - cs) * 4819)
  | [a, b, c, d, e, g] :: fs, acc =>
    let cs := getDual16 yA a + getDual16 yA b + getDual16 yA c + getDual16 yA d + getDual16 yA e + getDual16 yA g
    if Nat.blt D cs then none else checkFinalsDualGmpS7 D y3 y4 yA fs (acc + (D - cs) * 7120)
  | f :: fs, acc =>
    let flen := listLenAux f 0
    let cs := dualSumOnFaceS7 f flen [] 0
    if Nat.blt D cs then none else checkFinalsDualGmpS7 D y3 y4 yA fs (acc + (D - cs) * squanderFaceFast flen)

/-- Accumulate weighted vertex bounds from packed face counts and reject invalid dual rows. -/
def sumDualRhsGmpS7 (effMaxF : Nat) (P : PeelState) (vc : Nat) :
    List (Nat × Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (kind, v, y) :: rest, acc =>
    if Nat.ble P.nv v then none
    else
      let c := getVCGmp vc v
      let h := vCountHoles P v
      if Nat.beq kind 0 then
        sumDualRhsGmpS7 effMaxF P vc rest (acc + y * minVertexWeightS7 effMaxF c h)
      else if Nat.beq kind 1 then
        if Nat.beq h 0 then sumDualRhsGmpS7 effMaxF P vc rest (acc + y * triExcessS7 c) else none
      else if Nat.beq kind 2 then
        if Nat.beq h 0 then sumDualRhsGmpS7 effMaxF P vc rest (acc + y * tqExcessS7 c) else none
      else none

/-- Check a dual score contradiction using packed vertex counts and packed face coefficients. -/
def pruneFarkasGmpS7 (maxFace : Nat) (P : PeelState) (D : Nat) (duals : List (Nat × Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let (fsq, vc) := scanFinalsGmp P.finals 0 0
    let effMaxF := effSplitMaxFaceS7 maxFace fsq
    match sumDualRhsGmpS7 effMaxF P vc duals 0 with
    | none => false
    | some rhs0 =>
      let (y3, y4, yA) := buildDualGmpS7 duals 0 0 0
      match checkFinalsDualGmpS7 D y3 y4 yA P.finals rhs0 with
      | none => false
      | some rhs =>
        if checkHolesDualS7 D duals P.holes then
          Nat.ble (squanderTarget * D) rhs
        else false

/-- Check the single-vertex contradiction from a known incident face profile and open-incidence
count. -/
def checkPruneKnownS7 (effMaxF fsq : Nat) (c : VCountP) (hOcc : Nat) : Bool :=
  let minW := minVertexWeightS7 effMaxF c hOcc
  Nat.ble (squanderTarget + placedFaceSq c) (fsq + minW)

/-- Check one packed peeling instruction and advance the current state. -/
def checkPackedStaticStepS7 (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (P : PeelState) (rest : List StaticDagFrame) (tbl : StaticCertMap)
    (cont : List StaticDagFrame → StaticCertMap → Bool) : Bool :=
  let tag := Nat.mod w 8
  let body := Nat.div w 8
  if Nat.beq tag 0 || Nat.beq tag 1 then false
  else if Nat.beq tag 2 then
    let sub := Nat.mod body 4
    let r := Nat.div body 4
    if Nat.beq sub 0 then
      if Nat.ble squanderTarget (faceSqSum P.finals) then cont rest tbl else false
    else if Nat.beq sub 1 then
      match P.holes with
      | [] => if Nat.blt P.nv 13 || Nat.blt 15 P.nv then cont rest tbl else false
      | _ => false
    else if Nat.beq sub 2 then
      if pruneSingleVS7 maxFace P (Nat.mod r 16) then cont rest tbl else false
    else
      if prunePairVS7 maxFace P (Nat.mod r 16) (Nat.mod (Nat.div r 16) 16) then cont rest tbl else false
  else if Nat.beq tag 3 then
    if pruneFarkasGmpS7 maxFace P 1 (unpackMaskDualsS7 0 16 body) then cont rest tbl else false
  else if Nat.beq tag 4 then
    if pruneFarkasGmpS7 maxFace P (Nat.mod body 64) (unpackSmallDualsS7 32 (Nat.div body 64)) then cont rest tbl else false
  else if Nat.beq tag 5 then
    if pruneFarkasS7 maxFace P (Nat.mod body 4294967296) (unpackLargeDualsS7 32 (Nat.div body 4294967296)) then
      cont rest tbl
    else false
  else if Nat.beq tag 6 then
    let mir := Nat.beq (Nat.mod body 2) 1
    let slot := Nat.mod (Nat.div body 2) 1048576
    match tbl.get slot with
    | none => false
    | some target =>
      let r0 := Nat.div body 2097152
      let powPerm := pow4v P.nv
      let permBits := Nat.mod r0 powPerm
      let r1 := Nat.div r0 powPerm
      let nh := listLenAux P.holes 0
      let powH := pow4v nh
      let fmH := unpackNibbles4 nh (Nat.mod r1 powH)
      let r2 := Nat.div r1 powH
      let fmF := unpackBits5 (listLenAux P.finals 0) r2
      if checkPeelIsoBits P target permBits fmF fmH mir then cont rest tbl else false
  else
    let mir := Nat.beq (Nat.mod body 2) 1
    let archIdx := Nat.mod (Nat.div body 2) 16384
    let r0 := Nat.div body 32768
    let powPerm := pow4v P.nv
    let perm := unpackNibbles4 P.nv (Nat.mod r0 powPerm)
    let r1 := Nat.div r0 powPerm
    let fmF := unpackBits5 (listLenAux P.finals 0) r1
    if checkArchLeaf arch archDepth P archIdx perm fmF mir then cont rest tbl else false

end Kepler.Graphs.StaticCert
