/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler 2.0 Route B2 — Zero-Mathlib Shared Definitions (`Kepler.Graphs.StaticCert.Defs`).

Zero imports (pure Lean 4 core): shared cleanly between:
- `Kepler.Text.Tame.Static.JordanPeel` (Stage M3.2 topological completeness),
- `Kepler.Text.Tame.Static.TameFgraphBridge` (Stage M3.3 tame-predicate bridge),
- `Kepler.Graphs.StaticCert.Checker` (Stage M3.4 zero-Mathlib pure-kernel Iso-DAG checker).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

module

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Minimal `StaticPeel` State & Stepper -/

/-- Minimal static face-peeling state: vertex counter `nv`, placed final faces `finals`,
and open boundary holes `holes` (each a simple cyclic vertex list of length `≥ 3`). -/
structure PeelState where
  /-- Number of vertices. -/
  nv : Nat
  /-- Boundary cycles of faces that have already been closed. -/
  finals : List (List Nat)
  /-- Boundary cycles of faces still to be filled. -/
  holes : List (List Nat)
  deriving DecidableEq, Repr

/-- Root state for maximum face length `m`: one face `[0, ..., m-1]` and one opposite hole
`[m-1, ..., 1, 0]`. -/
def seedState (m : Nat) : PeelState :=
  { nv := m
    finals := [List.range m]
    holes := [(List.range m).reverse] }

/-- Cyclic rotation of a list by `r` positions. -/
def rotateList (l : List Nat) (r : Nat) : List Nat :=
  let m := l.length
  if m == 0 then [] else
    let k := r % m
    l.drop k ++ l.take k

/-- Consecutive cyclic vertex pairs of a face/hole list (definitionally equal to `listPairs`). -/
def listPairsNat (l : List Nat) : List (Nat × Nat) :=
  l.zip (l.drop 1 ++ l.take 1)

/-- Whether undirected edge `{u, v}` appears as a consecutive cyclic pair in `f`. -/
def faceHasEdge (f : List Nat) (u v : Nat) : Bool :=
  (listPairsNat f).any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Whether undirected edge `{u, v}` already exists in `P.finals`. -/
def hasEdge (P : PeelState) (u v : Nat) : Bool :=
  P.finals.any fun f => faceHasEdge f u v

/-- Cyclic arc `[C[iStart], C[iStart+1], ..., C[iEnd % m]]` for `0 ≤ iStart ≤ iEnd ≤ C.length`. -/
def arcSlice (C : List Nat) (iStart iEnd : Nat) : List Nat :=
  ((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1)

/-- `count` fresh vertex IDs starting at `start`: `[start, start+1, ..., start+count-1]`. -/
def freshRange (start count : Nat) : List Nat :=
  (List.range count).map (· + start)

/-- Specification of how a newly peeled face attaches along rotated hole `C`:
- `contacts`: intermediate `(nextCi, p)` pairs with `1 < i_2 < ... < i_s < m`,
- `pClose`: fresh vertices between the last contact and `m` (wrapping to `C[0]`). -/
structure PeelSpec where
  /-- Boundary positions and fresh-vertex counts for the successive contacts. -/
  contacts : List (Nat × Nat)
  /-- Number of fresh vertices used when closing the peeled face. -/
  pClose : Nat
  deriving DecidableEq, Repr

/-- Fold intermediate contacts of a `PeelSpec` to accumulate the face vertices and sub-holes. -/
def applyContacts (C : List Nat) :
    List (Nat × Nat) → Nat → Nat → List Nat → List (List Nat) →
    (Nat × Nat × List Nat × List (List Nat))
  | [], lastCi, nextV, faceAcc, holesAcc => (lastCi, nextV, faceAcc, holesAcc)
  | (nextCi, p) :: rest, lastCi, nextV, faceAcc, holesAcc =>
    let fresh := freshRange nextV p
    let faceAcc' := faceAcc ++ fresh ++ [C.getD nextCi 0]
    let holesAcc' :=
      if p == 0 && nextCi == lastCi + 1 then holesAcc
      else holesAcc ++ [arcSlice C lastCi nextCi ++ fresh.reverse]
    applyContacts C rest nextCi (nextV + p) faceAcc' holesAcc'

/-- Apply a `PeelSpec` to hole `holeIdx` rotated by `rot`. -/
def applyPeelSpec (P : PeelState) (holeIdx rot : Nat) (sp : PeelSpec) : PeelState :=
  let C := rotateList (P.holes.getD holeIdx []) rot
  let m := C.length
  let (lastCi, nextV, faceAcc, holesAcc) :=
    applyContacts C sp.contacts 1 P.nv [C.getD 0 0, C.getD 1 0] []
  let freshClose := freshRange nextV sp.pClose
  let newFace := faceAcc ++ freshClose
  let subHoles :=
    if sp.pClose == 0 && m == lastCi + 1 then holesAcc
    else holesAcc ++ [arcSlice C lastCi m ++ freshClose.reverse]
  { nv := nextV + sp.pClose
    finals := newFace :: P.finals
    holes := P.holes.eraseIdx holeIdx ++ subHoles }

/-- Recursive enumeration of all valid `PeelSpec`s along rotated hole `C`. -/
def validPeelSpecsAux (maxFace maxVerts : Nat) (P : PeelState) (C : List Nat) (m : Nat) :
    Nat → Nat → Nat → Nat → List PeelSpec
  | 0, _, _, _ => []
  | fuel + 1, lastCi, curLen, curFresh =>
    let closeSpecs : List PeelSpec :=
      if curLen ≤ maxFace && P.nv + curFresh ≤ maxVerts then
        let minP := if curLen < 3 then 3 - curLen else 0
        let remF := maxFace - curLen
        let remV := maxVerts - (P.nv + curFresh)
        let maxP := if remF ≤ remV then remF else remV
        if minP ≤ maxP then
          (List.range (maxP - minP + 1)).filterMap fun dp =>
            let p := minP + dp
            if p == 0 && lastCi + 1 < m && hasEdge P (C.getD lastCi 0) (C.getD 0 0) then
              none
            else
              some ⟨[], p⟩
        else []
      else []
    let contSpecs : List PeelSpec :=
      if curLen + 1 ≤ maxFace && P.nv + curFresh ≤ maxVerts && lastCi + 1 < m then
        (List.range (m - (lastCi + 1))).flatMap fun dci =>
          let nextCi := lastCi + 1 + dci
          let remF2 := maxFace - (curLen + 1)
          let remV2 := maxVerts - (P.nv + curFresh)
          let maxP2 := if remF2 ≤ remV2 then remF2 else remV2
          (List.range (maxP2 + 1)).flatMap fun p =>
            if p == 0 && lastCi + 1 < nextCi && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then
              []
            else
              (validPeelSpecsAux maxFace maxVerts P C m fuel nextCi (curLen + p + 1) (curFresh + p)).map
                fun sp => ⟨(nextCi, p) :: sp.contacts, sp.pClose⟩
      else []
    closeSpecs ++ contSpecs

/-- All valid `PeelSpec`s for peeling along `C` with face length `≤ maxFace` and vertices `≤ maxVerts`. -/
def validPeelSpecs (maxFace maxVerts : Nat) (P : PeelState) (C : List Nat) : List PeelSpec :=
  validPeelSpecsAux maxFace maxVerts P C C.length maxFace 1 2 0

/-- All `StaticPeel` successor states of `P` at `(holeIdx, rot)`. -/
def staticPeelSuccs (maxFace maxVerts : Nat) (P : PeelState) (holeIdx rot : Nat) : List PeelState :=
  let C := rotateList (P.holes.getD holeIdx []) rot
  (validPeelSpecs maxFace maxVerts P C).map (applyPeelSpec P holeIdx rot)

/-! ## §2 Pure `fgraph`-Level `S7` Tameness Predicates (Zero `Graph`, Zero `PlaneGraphs`) -/

/-- Scaled strict threshold for the total weight of a tame graph. -/
def squanderTarget : Nat := 15410
/-- Required triangle weight at a vertex of type five triangles and one exceptional face. -/
def excessTCount : Nat := 6295

/-- Lower bound for the weight of a face, indexed by its number of sides. -/
def squanderFace (n : Nat) : Nat :=
  if Nat.beq n 3 then 0
  else if Nat.beq n 4 then 2058
  else if Nat.beq n 5 then 4819
  else if Nat.beq n 6 then 7120
  else squanderTarget

/-- Lower bound for the total incident weight at triangle-quadrilateral vertices. -/
def squanderVertex (p q : Nat) : Nat :=
  if Nat.beq p 0 && Nat.beq q 3 then 6177
  else if Nat.beq p 0 && Nat.beq q 4 then 9696
  else if Nat.beq p 1 && Nat.beq q 2 then 6557
  else if Nat.beq p 1 && Nat.beq q 3 then 6176
  else if Nat.beq p 2 && Nat.beq q 1 then 7967
  else if Nat.beq p 2 && Nat.beq q 2 then 4116
  else if Nat.beq p 2 && Nat.beq q 3 then 12846
  else if Nat.beq p 3 && Nat.beq q 1 then 3106
  else if Nat.beq p 3 && Nat.beq q 2 then 8165
  else if Nat.beq p 4 && Nat.beq q 0 then 3466
  else if Nat.beq p 4 && Nat.beq q 1 then 3655
  else if Nat.beq p 5 && Nat.beq q 0 then 395
  else if Nat.beq p 5 && Nat.beq q 1 then 11354
  else if Nat.beq p 6 && Nat.beq q 0 then 6854
  else if Nat.beq p 7 && Nat.beq q 0 then 14493
  else squanderTarget

/-- Lower bound for incident weight at a vertex with the four permitted face sizes. -/
def squanderVertexS7 (t q r5 r6 : Nat) : Nat :=
  let r := r5 + r6
  let deg := t + q + r
  if Nat.beq r 0 then squanderVertex t q
  else if Nat.blt deg 3 || Nat.blt 6 deg then squanderTarget
  else if Nat.beq deg 6 && !(Nat.beq t 5 && Nat.beq q 0 && Nat.beq r 1) then squanderTarget
  else if Nat.beq t 5 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 0 then 12160
  else if Nat.beq t 5 && Nat.beq q 0 && Nat.beq r5 0 && Nat.beq r6 1 then 13415
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 0 then 6553
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 0 && Nat.beq r6 1 then 8854
  else if Nat.beq t 3 && Nat.beq q 1 && Nat.beq r5 1 && Nat.beq r6 0 then 8963
  else if Nat.beq t 3 && Nat.beq q 1 && Nat.beq r5 0 && Nat.beq r6 1 then 10284
  else if Nat.beq t 2 && Nat.beq q 2 && Nat.beq r5 1 && Nat.beq r6 0 then 13466
  else if Nat.beq t 2 && Nat.beq q 2 && Nat.beq r5 0 && Nat.beq r6 1 then 14787
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r5 2 && Nat.beq r6 0 then 14392
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r5 1 && Nat.beq r6 1 then squanderTarget
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r5 0 && Nat.beq r6 2 then squanderTarget
  else if Nat.beq t 1 && Nat.beq q 3 && Nat.beq r 1 then squanderTarget
  else if Nat.beq t 4 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 0 then 5915
  else if Nat.beq t 4 && Nat.beq q 0 && Nat.beq r5 0 && Nat.beq r6 1 then 7655
  else if Nat.beq t 3 && Nat.beq q 0 && Nat.beq r5 2 && Nat.beq r6 0 then 11819
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 2 && Nat.beq r6 0 then 9916
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 3 && Nat.beq r6 0 then squanderTarget
  else if Nat.beq t 3 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 1 then 12714
  else if Nat.beq t 0 && Nat.beq q 3 && Nat.beq r5 1 && Nat.beq r6 0 then 11555
  else 2058 * q + 4819 * r5 + 7120 * r6

/-- Distinct vertices appearing in an `fgraph ℕ`. -/
def vertsF (L : List (List Nat)) : List Nat := L.flatten.eraseDups

/-- Faces of `L` incident to vertex `v`. -/
def facesAtF (L : List (List Nat)) (v : Nat) : List (List Nat) :=
  L.filter fun f => f.contains v

/-- Number of triangular faces incident to the vertex. -/
def triF (L : List (List Nat)) (v : Nat) : Nat :=
  ((facesAtF L v).filter fun f => Nat.beq f.length 3).length

/-- Number of quadrilateral faces incident to the vertex. -/
def quadF (L : List (List Nat)) (v : Nat) : Nat :=
  ((facesAtF L v).filter fun f => Nat.beq f.length 4).length

/-- Number of pentagonal faces incident to the vertex. -/
def pentF (L : List (List Nat)) (v : Nat) : Nat :=
  ((facesAtF L v).filter fun f => Nat.beq f.length 5).length

/-- Number of hexagonal faces incident to the vertex. -/
def hexF (L : List (List Nat)) (v : Nat) : Nat :=
  ((facesAtF L v).filter fun f => Nat.beq f.length 6).length

/-- Number of incident faces with at least five sides. -/
def exceptF (L : List (List Nat)) (v : Nat) : Nat :=
  ((facesAtF L v).filter fun f => Nat.ble 5 f.length).length

/-- Number of faces incident to the selected vertex. -/
def degF (L : List (List Nat)) (v : Nat) : Nat :=
  (facesAtF L v).length

/-- Counts of triangles, quadrilaterals and exceptional faces at the vertex. -/
def vertextypeF (L : List (List Nat)) (v : Nat) : Nat × Nat × Nat :=
  (triF L v, quadF L v, exceptF L v)

/-- Require every face to have between three and six sides. -/
def tame9aF (L : List (List Nat)) : Prop :=
  ∀ f ∈ L, 3 ≤ f.length ∧ f.length ≤ 6

/-- Require between thirteen and fifteen vertices. -/
def tame10F (L : List (List Nat)) : Prop :=
  13 ≤ (vertsF L).length ∧ (vertsF L).length ≤ 15

/-- Require a minimum incident-face degree of three. -/
def tame11aF (L : List (List Nat)) : Prop :=
  ∀ v ∈ vertsF L, 3 ≤ degF L v

/-- Require a maximum incident-face degree of seven. -/
def tame11bF (L : List (List Nat)) : Prop :=
  ∀ v ∈ vertsF L, degF L v ≤ 7

/-- Restrict the degree and type of vertices incident to an exceptional face. -/
def tame12oF (L : List (List Nat)) : Prop :=
  ∀ v ∈ vertsF L, exceptF L v ≠ 0 →
    degF L v ≤ 6 ∧ (degF L v = 6 → vertextypeF L v = (5, 0, 1))

/-- Require each face weight to dominate the bound for its size. -/
def admissible1F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  ∀ f ∈ L, squanderFace f.length ≤ w f

/-- Require the incident weight bound at triangle-quadrilateral vertices. -/
def admissible2F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  ∀ v ∈ vertsF L, exceptF L v = 0 →
    squanderVertex (triF L v) (quadF L v) ≤ ((facesAtF L v).map w).sum

/-- Require the excess triangle weight at the vertex type with five triangles. -/
def admissible3F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  ∀ v ∈ vertsF L, vertextypeF L v = (5, 0, 1) →
    excessTCount ≤ (((facesAtF L v).filter fun f => Nat.beq f.length 3).map w).sum

/-- Require the additional triangle weight bounds for two exceptional vertex types. -/
def admissibleTriS7F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  (∀ v ∈ vertsF L, vertextypeF L v = (2, 0, 1) →
    1734 ≤ (((facesAtF L v).filter fun f => Nat.beq f.length 3).map w).sum) ∧
  (∀ v ∈ vertsF L, vertextypeF L v = (4, 0, 1) →
    535 ≤ (((facesAtF L v).filter fun f => Nat.beq f.length 3).map w).sum)

/-- Require the additional triangle-quadrilateral weights for three exceptional types. -/
def admissibleTQS7F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  (∀ v ∈ vertsF L, vertextypeF L v = (3, 1, 1) →
    3164 ≤ (((facesAtF L v).filter fun f => Nat.ble f.length 4).map w).sum) ∧
  (∀ v ∈ vertsF L, vertextypeF L v = (2, 2, 1) →
    7667 ≤ (((facesAtF L v).filter fun f => Nat.ble f.length 4).map w).sum) ∧
  (∀ v ∈ vertsF L, vertextypeF L v = (2, 1, 2) →
    2664 ≤ (((facesAtF L v).filter fun f => Nat.ble f.length 4).map w).sum)

/-- Require the total incident weight bound for every permitted vertex type. -/
def admissibleTotS7F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  ∀ v ∈ vertsF L,
    squanderVertexS7 (triF L v) (quadF L v) (pentF L v) (hexF L v) ≤ ((facesAtF L v).map w).sum

/-- Conjunction of the face and vertex constraints on a tame weight assignment. -/
def admissibleS7F (w : List Nat → Nat) (L : List (List Nat)) : Prop :=
  admissible1F w L ∧ admissible2F w L ∧ admissible3F w L ∧
    admissibleTriS7F w L ∧ admissibleTQS7F w L ∧ admissibleTotS7F w L

/-- Existence of an admissible weight assignment below the tame threshold. -/
def tame13aS7F (L : List (List Nat)) : Prop :=
  ∃ w : List Nat → Nat, admissibleS7F w L ∧ (L.map w).sum < squanderTarget

/-- Pure `fgraph`-level `S7` tameness predicate (zero `Graph`, zero `GoodGraphV4`,
zero `PlaneGraphs`). -/
def tameTightS7_fgraph (L : List (List Nat)) : Prop :=
  tame9aF L ∧ tame10F L ∧ tame11aF L ∧ tame11bF L ∧ tame12oF L ∧ tame13aS7F L

end Kepler.Graphs.StaticCert
