/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Stage M3.4: Pure-Kernel Zero-Mathlib `StaticPeel` Iso-DAG Certificate Checker
  (`Kepler.Graphs.StaticCert.CheckerSpec`).
  Imports ONLY `Kepler.Graphs.StaticCert.Defs`.
  ZERO Mathlib, ZERO `PlaneGraphs`, ZERO `Graph`, ZERO `sorry`, ZERO `native_decide`.
  Every hot path uses raw primitive recursion, `Nat.beq`/`Nat.ble`/`Nat.blt`, and
  zero `Option`/tuple allocation in the main streaming loop for maximum kernel WHNF speed.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.Defs

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Balanced Binary Archive Tree (`ArchTree`) & O(log N) `StaticCertMap` -/

/-- Binary search tree storing indexed lists of graph face cycles. -/
inductive ArchTree where
  | empty
  | leaf (g : List (List Nat))
  | node (l r : ArchTree)

/-- Traverse the archive tree into a list while retaining the supplied suffix. -/
def ArchTree.toListAux : ArchTree → List (List (List Nat)) → List (List (List Nat))
  | .empty, acc => acc
  | .leaf g, acc => g :: acc
  | .node l r, acc => l.toListAux (r.toListAux acc)

/-- Read a graph's face list by its archive index. -/
def ArchTree.getAt : Nat → ArchTree → Nat → Option (List (List Nat))
  | 0, .leaf g, _ => some g
  | d + 1, .node l r, idx =>
    let half := Nat.pow 2 d
    if Nat.blt idx half then ArchTree.getAt d l idx
    else ArchTree.getAt d r (idx - half)
  | _, _, _ => none

/-- O(log N) persistent binary trie mapping `slot : Nat` → `PeelState`. -/
inductive StaticCertMap where
  | empty
  | node (val : Option PeelState) (left right : StaticCertMap)

/-- Maximum recursion depth for the certificate's peeling-state map. -/
def staticCertMapFuel : Nat := 20

/-- Read a stored peeling state with an explicit depth bound. -/
def StaticCertMap.getAux : Nat → StaticCertMap → Nat → Option PeelState
  | 0, _, _ => none
  | _, .empty, _ => none
  | fuel + 1, .node v l r, k =>
    if Nat.beq k 0 then v
    else
      let k' := Nat.div (k - 1) 2
      if Nat.beq (Nat.mod k 2) 1 then l.getAux fuel k' else r.getAux fuel k'

/-- Update a peeling state under its key with an explicit depth bound. -/
def StaticCertMap.setAux : Nat → StaticCertMap → Nat → PeelState → StaticCertMap
  | 0, m, _, _ => m
  | fuel + 1, .empty, k, P =>
    if Nat.beq k 0 then .node (some P) .empty .empty
    else
      let k' := Nat.div (k - 1) 2
      if Nat.beq (Nat.mod k 2) 1 then .node none (StaticCertMap.setAux fuel .empty k' P) .empty
      else .node none .empty (StaticCertMap.setAux fuel .empty k' P)
  | fuel + 1, .node v l r, k, P =>
    if Nat.beq k 0 then .node (some P) l r
    else
      let k' := Nat.div (k - 1) 2
      if Nat.beq (Nat.mod k 2) 1 then .node v (l.setAux fuel k' P) r
      else .node v l (r.setAux fuel k' P)

/-- Retrieve the peeling state associated with the stored key. -/
def StaticCertMap.get (m : StaticCertMap) (k : Nat) : Option PeelState :=
  m.getAux staticCertMapFuel k

/-- Insert or replace the peeling state associated with the key. -/
def StaticCertMap.set (m : StaticCertMap) (k : Nat) (P : PeelState) : StaticCertMap :=
  m.setAux staticCertMapFuel k P

/-- Construct a peeling-state map from the listed key-value entries. -/
def StaticCertMap.ofList : List (Nat × PeelState) → StaticCertMap
  | [] => .empty
  | (k, P) :: rest => (StaticCertMap.ofList rest).set k P

/-! ## §2 Fast Kernel-Friendly List & `StaticPeel` Primitives -/

/-- Read a list entry using zero outside the list bounds. -/
def natGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => natGet xs n

/-- Test whether the list contains the natural number. -/
def natContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else natContains x ys

/-- Return the indexed entry if present. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Smaller of two natural numbers. -/
def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b

/-- Compare lists of natural numbers entry by entry. -/
def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => if Nat.beq x y then listEqNat xs ys else false
  | _, _ => false

/-- Compute the length of the list from the supplied accumulator. -/
def listLenAux {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => listLenAux xs (acc + 1)

/-- Reverse a list onto the accumulating suffix. -/
def revAcc {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

/-- Reverse a list using an accumulator. -/
def revFast : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | [a, b] => [b, a]
  | [a, b, c] => [c, b, a]
  | [a, b, c, d] => [d, c, b, a]
  | [a, b, c, d, e] => [e, d, c, b, a]
  | [a, b, c, d, e, f] => [f, e, d, c, b, a]
  | xs => revAcc xs []

/-- Remove leading entries up to the requested count. -/
def dropFast {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: xs => dropFast n xs

/-- Retain leading entries up to the requested count. -/
def takeFast {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeFast n xs

/-- Concatenate the lists preserving the order of each. -/
def appendFast {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendFast xs ys

/-- Remove the indexed entry from the list. -/
def eraseIdxFast {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: eraseIdxFast xs n

/-- Cyclically rotate the list by the supplied offset. -/
def rotateFast (l : List Nat) (r : Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
    let m := listLenAux l 0
    let k := Nat.mod r m
    if Nat.beq k 0 then l
    else appendFast (dropFast k l) (takeFast k l)

/-- Fast undirected edge scan on a single face `f`, zero `zip` / `drop` / `take` allocation! -/
def faceHasEdgeAux (first u v : Nat) : List Nat → Bool
  | [] => false
  | [a] => (Nat.beq a u && Nat.beq first v) || (Nat.beq a v && Nat.beq first u)
  | a :: b :: rest =>
    if (Nat.beq a u && Nat.beq b v) || (Nat.beq a v && Nat.beq b u) then true
    else faceHasEdgeAux first u v (b :: rest)

/-- Test whether the endpoints are consecutive along a face cycle. -/
def faceHasEdgeFast (f : List Nat) (u v : Nat) : Bool :=
  match f with
  | [a, b, c] =>
    (Nat.beq a u && (Nat.beq b v || Nat.beq c v)) ||
    (Nat.beq b u && (Nat.beq a v || Nat.beq c v)) ||
    (Nat.beq c u && (Nat.beq a v || Nat.beq b v))
  | [a, b, c, d] =>
    (Nat.beq a u && (Nat.beq b v || Nat.beq d v)) ||
    (Nat.beq b u && (Nat.beq a v || Nat.beq c v)) ||
    (Nat.beq c u && (Nat.beq b v || Nat.beq d v)) ||
    (Nat.beq d u && (Nat.beq c v || Nat.beq a v))
  | [a, b, c, d, e] =>
    (Nat.beq a u && (Nat.beq b v || Nat.beq e v)) ||
    (Nat.beq b u && (Nat.beq a v || Nat.beq c v)) ||
    (Nat.beq c u && (Nat.beq b v || Nat.beq d v)) ||
    (Nat.beq d u && (Nat.beq c v || Nat.beq e v)) ||
    (Nat.beq e u && (Nat.beq d v || Nat.beq a v))
  | [a, b, c, d, e, g] =>
    (Nat.beq a u && (Nat.beq b v || Nat.beq g v)) ||
    (Nat.beq b u && (Nat.beq a v || Nat.beq c v)) ||
    (Nat.beq c u && (Nat.beq b v || Nat.beq d v)) ||
    (Nat.beq d u && (Nat.beq c v || Nat.beq e v)) ||
    (Nat.beq e u && (Nat.beq d v || Nat.beq g v)) ||
    (Nat.beq g u && (Nat.beq e v || Nat.beq a v))
  | [] => false
  | a :: _ => faceHasEdgeAux a u v f

/-- Search the face cycles for an edge between the supplied endpoints. -/
def hasEdgeFastAux (u v : Nat) : List (List Nat) → Bool
  | [] => false
  | f :: fs => if faceHasEdgeFast f u v then true else hasEdgeFastAux u v fs

/-- Check whether the pair of vertices is an edge of the face lists. -/
def hasEdgeFast (P : PeelState) (u v : Nat) : Bool :=
  hasEdgeFastAux u v P.finals

/-- Read the directed arc of the active boundary cycle. -/
def arcSliceFast (C : List Nat) (iStart iEnd : Nat) : List Nat :=
  let ext := match C with | [] => [] | a :: _ => appendFast C [a]
  takeFast (iEnd - iStart + 1) (dropFast iStart ext)

/-- Allocate consecutive fresh vertex labels beginning at the supplied index. -/
def freshRangeFastAux (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: freshRangeFastAux (start + 1) n

/-- Allocate consecutive fresh vertex labels onto a reversed accumulator. -/
def freshRangeRevAux (start : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => freshRangeRevAux (start + 1) n (start :: acc)

/-- Direct kernel-fast `applyPeelSpec` matching `Defs.applyPeelSpec` element-for-element! -/
def applyContactsFast (C : List Nat) :
    List (Nat × Nat) → Nat → Nat → List Nat → List (List Nat) →
    (Nat × Nat × List Nat × List (List Nat))
  | [], lastCi, nextV, faceAcc, holesAcc => (lastCi, nextV, faceAcc, holesAcc)
  | (nextCi, p) :: rest, lastCi, nextV, faceAcc, holesAcc =>
    let fresh := freshRangeFastAux nextV p
    let faceAcc' := appendFast (appendFast faceAcc fresh) [natGet C nextCi]
    let holesAcc' :=
      if Nat.beq p 0 && Nat.beq nextCi (lastCi + 1) then holesAcc
      else appendFast holesAcc [appendFast (arcSliceFast C lastCi nextCi) (freshRangeRevAux nextV p [])]
    applyContactsFast C rest nextCi (nextV + p) faceAcc' holesAcc'

/-- Apply the peeling option using the provided active boundary cycle. -/
def applyPeelSpecFastC (P : PeelState) (C : List Nat) (m : Nat) (holesRest : List (List Nat))
    (c0 c1 : Nat) (sp : PeelSpec) : PeelState :=
  let (lastCi, nextV, faceAcc, holesAcc) :=
    applyContactsFast C sp.contacts 1 P.nv [c0, c1] []
  let freshClose := freshRangeFastAux nextV sp.pClose
  let newFace := appendFast faceAcc freshClose
  let subHoles :=
    if Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1) then holesAcc
    else appendFast holesAcc [appendFast (arcSliceFast C lastCi m) (freshRangeRevAux nextV sp.pClose [])]
  { nv := nextV + sp.pClose
    finals := newFace :: P.finals
    holes := appendFast holesRest subHoles }

/-- Execute a peeling option and update the face lists and vertex count. -/
def applyPeelSpecFast (P : PeelState) (holeIdx rot : Nat) (sp : PeelSpec) : PeelState :=
  let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
  let C := rotateFast h0 rot
  let m := listLenAux C 0
  let holesRest := eraseIdxFast P.holes holeIdx
  applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp

/-- Direct kernel-fast `validPeelSpecsAux` producing the EXACT same list as `Defs.validPeelSpecsAux`! -/
def closeLoopFast (P : PeelState) (C : List Nat) (m lastCi : Nat) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, acc => acc
  | count + 1, p, acc =>
    let tail := closeLoopFast P C m lastCi count (p + 1) acc
    if Nat.beq p 0 && Nat.blt (lastCi + 1) m && hasEdgeFast P (natGet C lastCi) (natGet C 0) then
      tail
    else
      ⟨[], p⟩ :: tail

/-- Extend the remaining peeling options with the supplied contact. -/
def prependContact (c : Nat × Nat) : List PeelSpec → List PeelSpec → List PeelSpec
  | [], tail => tail
  | sp :: sps, tail => ⟨c :: sp.contacts, sp.pClose⟩ :: prependContact c sps tail

/-- Enumerate the admissible fresh-vertex counts for the next contact. -/
def contPLoopFast (P : PeelState) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, tail => tail
  | count + 1, p, tail =>
    let tail1 := contPLoopFast P C lastCi nextCi curLen curFresh rec count (p + 1) tail
    if Nat.beq p 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeFast P (natGet C lastCi) (natGet C nextCi) then
      tail1
    else
      let subs := rec nextCi (curLen + p + 1) (curFresh + p) []
      prependContact (nextCi, p) subs tail1

/-- Enumerate the admissible next contact positions along the active face. -/
def contCiLoopFast (P : PeelState) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, tail => tail
  | count + 1, nextCi, tail =>
    let tail1 := contCiLoopFast P C lastCi curLen curFresh maxP2 rec count (nextCi + 1) tail
    contPLoopFast P C lastCi nextCi curLen curFresh rec (maxP2 + 1) 0 tail1

/-- Enumerate the legal peeling options under the face and vertex bounds. -/
def validPeelSpecsFast (maxFace maxVerts : Nat) (P : PeelState) (C : List Nat) (m : Nat) :
    Nat → Nat → Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, _, _, tail => tail
  | fuel + 1, lastCi, curLen, curFresh, tail =>
    let tail1 :=
      if Nat.ble (curLen + 1) maxFace && Nat.ble (P.nv + curFresh) maxVerts && Nat.blt (lastCi + 1) m then
        let remF2 := maxFace - (curLen + 1)
        let remV2 := maxVerts - (P.nv + curFresh)
        let maxP2 := natMin remF2 remV2
        contCiLoopFast P C lastCi curLen curFresh maxP2
          (validPeelSpecsFast maxFace maxVerts P C m fuel)
          (m - (lastCi + 1)) (lastCi + 1) tail
      else tail
    if Nat.ble curLen maxFace && Nat.ble (P.nv + curFresh) maxVerts then
      let minP := if Nat.blt curLen 3 then 3 - curLen else 0
      let remF := maxFace - curLen
      let remV := maxVerts - (P.nv + curFresh)
      let maxP := natMin remF remV
      if Nat.ble minP maxP then
        closeLoopFast P C m lastCi (maxP - minP + 1) minP tail1
      else tail1
    else tail1

/-- Power of two at the bit offset for a sixteen-bit packed vertex entry. -/
def pow16v : Nat → Nat
  | 0 => 1
  | 1 => 65536
  | 2 => 4294967296
  | 3 => 281474976710656
  | 4 => 18446744073709551616
  | 5 => 1208925819614629174706176
  | 6 => 79228162514264337593543950336
  | 7 => 5192296858534827628530496329220096
  | 8 => 340282366920938463463374607431768211456
  | 9 => 22300745198530623141535718272648361505980416
  | 10 => 1461501637330902918203684832716283019655932542976
  | 11 => 95780971304118053647396689196894323976171195136475136
  | 12 => 6277101735386680763835789423207666416102355444464034512896
  | 13 => 411376139330301510538742295639337626245683966408394965837152256
  | 14 => 26959946667150639794667015087019630673637144422540572481103610249216
  | 15 => 1766847064778384329583297500742918515827483896875618958121606201292619776
  | n => Nat.pow 65536 n

/-- Power of two at the bit offset for a four-bit packed vertex entry. -/
def pow4v : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536
  | 5 => 1048576 | 6 => 16777216 | 7 => 268435456 | 8 => 4294967296
  | 9 => 68719476736 | 10 => 1099511627776 | 11 => 17592186044416
  | 12 => 281474976710656 | 13 => 4503599627370496 | 14 => 72057594037927936
  | 15 => 1152921504606846976 | 16 => 18446744073709551616
  | n => Nat.pow 16 n

/-- Bit for the ordered pair in the sixteen-by-sixteen adjacency table. -/
def adjacencyPairBit (u v : Nat) : Nat := Nat.pow 2 (16 * u + v)

/-- Pack the adjacency relation of the closed faces into a natural number. -/
def buildAdjGmp : List (List Nat) → Nat → Nat
  | [], m => m
  | [a, b, c] :: fs, m =>
    buildAdjGmp fs (Nat.lor m (Nat.lor (adjacencyPairBit a b) (Nat.lor (adjacencyPairBit b a)
      (Nat.lor (adjacencyPairBit b c) (Nat.lor (adjacencyPairBit c b)
        (Nat.lor (adjacencyPairBit c a) (adjacencyPairBit a c)))))))
  | [a, b, c, d] :: fs, m =>
    buildAdjGmp fs (Nat.lor m (Nat.lor (adjacencyPairBit a b) (Nat.lor (adjacencyPairBit b a)
      (Nat.lor (adjacencyPairBit b c) (Nat.lor (adjacencyPairBit c b)
      (Nat.lor (adjacencyPairBit c d) (Nat.lor (adjacencyPairBit d c)
        (Nat.lor (adjacencyPairBit d a) (adjacencyPairBit a d)))))))))
  | [a, b, c, d, e] :: fs, m =>
    buildAdjGmp fs (Nat.lor m (Nat.lor (adjacencyPairBit a b) (Nat.lor (adjacencyPairBit b a)
      (Nat.lor (adjacencyPairBit b c) (Nat.lor (adjacencyPairBit c b)
      (Nat.lor (adjacencyPairBit c d) (Nat.lor (adjacencyPairBit d c)
      (Nat.lor (adjacencyPairBit d e) (Nat.lor (adjacencyPairBit e d) (Nat.lor (adjacencyPairBit e a) (adjacencyPairBit a e)))))))))))
  | [a, b, c, d, e, g] :: fs, m =>
    buildAdjGmp fs (Nat.lor m (Nat.lor (adjacencyPairBit a b) (Nat.lor (adjacencyPairBit b a)
      (Nat.lor (adjacencyPairBit b c) (Nat.lor (adjacencyPairBit c b)
      (Nat.lor (adjacencyPairBit c d) (Nat.lor (adjacencyPairBit d c)
      (Nat.lor (adjacencyPairBit d e) (Nat.lor (adjacencyPairBit e d)
      (Nat.lor (adjacencyPairBit e g) (Nat.lor (adjacencyPairBit g e) (Nat.lor (adjacencyPairBit g a) (adjacencyPairBit a g)))))))))))))
  | _ :: fs, m => buildAdjGmp fs m

/-- Check for an edge in the packed adjacency relation. -/
def hasEdgeGmp (adj u v : Nat) : Bool :=
  Nat.testBit adj (16 * u + v)

/-- Enumerate closing choices using the packed adjacency relation. -/
def closeLoopGmp (adj : Nat) (C : List Nat) (m lastCi : Nat) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, acc => acc
  | count + 1, p, acc =>
    let tail := closeLoopGmp adj C m lastCi count (p + 1) acc
    if Nat.beq p 0 && Nat.blt (lastCi + 1) m && hasEdgeGmp adj (natGet C lastCi) (natGet C 0) then
      tail
    else
      ⟨[], p⟩ :: tail

/-- Enumerate fresh-vertex counts for the next contact using packed adjacency. -/
def contPLoopGmp (adj : Nat) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, tail => tail
  | count + 1, p, tail =>
    let tail1 := contPLoopGmp adj C lastCi nextCi curLen curFresh rec count (p + 1) tail
    if Nat.beq p 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeGmp adj (natGet C lastCi) (natGet C nextCi) then
      tail1
    else
      let subs := rec nextCi (curLen + p + 1) (curFresh + p) []
      prependContact (nextCi, p) subs tail1

/-- Enumerate next contact positions using packed adjacency. -/
def contCiLoopGmp (adj : Nat) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, tail => tail
  | count + 1, nextCi, tail =>
    let tail1 := contCiLoopGmp adj C lastCi curLen curFresh maxP2 rec count (nextCi + 1) tail
    contPLoopGmp adj C lastCi nextCi curLen curFresh rec (maxP2 + 1) 0 tail1

/-- Enumerate legal peeling options with the packed adjacency relation. -/
def validSpecsGmp (maxFace maxVerts nv adj : Nat) (C : List Nat) (m : Nat) :
    Nat → Nat → Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, _, _, tail => tail
  | fuel + 1, lastCi, curLen, curFresh, tail =>
    let tail1 :=
      if Nat.ble (curLen + 1) maxFace && Nat.ble (nv + curFresh) maxVerts && Nat.blt (lastCi + 1) m then
        let remF2 := maxFace - (curLen + 1)
        let remV2 := maxVerts - (nv + curFresh)
        let maxP2 := natMin remF2 remV2
        contCiLoopGmp adj C lastCi curLen curFresh maxP2
          (validSpecsGmp maxFace maxVerts nv adj C m fuel)
          (m - (lastCi + 1)) (lastCi + 1) tail
      else tail
    if Nat.ble curLen maxFace && Nat.ble (nv + curFresh) maxVerts then
      let minP := if Nat.blt curLen 3 then 3 - curLen else 0
      let remF := maxFace - curLen
      let remV := maxVerts - (nv + curFresh)
      let maxP := natMin remF remV
      if Nat.ble minP maxP then
        closeLoopGmp adj C m lastCi (maxP - minP + 1) minP tail1
      else tail1
    else tail1

/-- Apply each permitted peeling option to the same active boundary. -/
def mapApplyPeelFastC (P : PeelState) (C : List Nat) (m : Nat) (holesRest : List (List Nat))
    (c0 c1 : Nat) : List PeelSpec → List PeelState
  | [] => []
  | sp :: sps => applyPeelSpecFastC P C m holesRest c0 c1 sp :: mapApplyPeelFastC P C m holesRest c0 c1 sps

/-- Enumerate successor peeling states within the face and vertex bounds. -/
def staticPeelSuccsFast (maxFace maxVerts : Nat) (P : PeelState) (holeIdx rot : Nat) : List PeelState :=
  let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
  let C := rotateFast h0 rot
  let m := listLenAux C 0
  let holesRest := eraseIdxFast P.holes holeIdx
  let specs := validPeelSpecsFast maxFace maxVerts P C m maxFace 1 2 0 []
  mapApplyPeelFastC P C m holesRest (natGet C 0) (natGet C 1) specs

/-! ## §3 Fast Permutation, Rotation & Isomorphism Checkers -/

/-- Bit associated with the vertex in a sixteen-slot membership mask. -/
def vertexMaskBit : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768
  | n => Nat.pow 2 n

/-- Single-pass GMP bitmask check: every `x ∈ xs` satisfies `x < bound` and `xs.Nodup`. -/
def natNodupMaskLt (bound mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if Nat.ble bound x then false
    else
      let b := vertexMaskBit x
      if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
      else natNodupMaskLt bound (mask + b) xs

/-- Check that the list permutes the natural numbers below the bound. -/
def isPermOfRange (xs : List Nat) (n : Nat) : Bool :=
  Nat.beq (listLenAux xs 0) n && natNodupMaskLt n 0 xs

/-- Check that the list of natural numbers has distinct entries. -/
def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => if natContains x xs then false else listNodupNat xs

/-- Rotate the entries of a list by a specified number of positions. -/
def rotListFast : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | k + 1, x :: xs => rotListFast k (appendFast xs [x])

/-- Cyclic rotation of the face list used by the isomorphism check. -/
def rotFast (rot : Nat) (xs : List Nat) : List Nat :=
  match rot, xs with
  | 0, xs => xs
  | 1, [a, b, c] => [b, c, a]
  | 2, [a, b, c] => [c, a, b]
  | 1, [a, b, c, d] => [b, c, d, a]
  | 2, [a, b, c, d] => [c, d, a, b]
  | 3, [a, b, c, d] => [d, a, b, c]
  | 1, [a, b, c, d, e] => [b, c, d, e, a]
  | 2, [a, b, c, d, e] => [c, d, e, a, b]
  | 3, [a, b, c, d, e] => [d, e, a, b, c]
  | 4, [a, b, c, d, e] => [e, a, b, c, d]
  | 1, [a, b, c, d, e, f] => [b, c, d, e, f, a]
  | 2, [a, b, c, d, e, f] => [c, d, e, f, a, b]
  | 3, [a, b, c, d, e, f] => [d, e, f, a, b, c]
  | 4, [a, b, c, d, e, f] => [e, f, a, b, c, d]
  | 5, [a, b, c, d, e, f] => [f, a, b, c, d, e]
  | k, xs => rotListFast k xs

/-- Check equality of face cycles up to cyclic rotation. -/
def isRotEqAux (a b : List Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if listEqNat a (rotFast fuel b) then true
    else isRotEqAux a b fuel

/-- True iff `a` is a cyclic rotation of `b`. -/
def isRotEq (a b : List Nat) : Bool :=
  let la := listLenAux a 0
  if Nat.beq la (listLenAux b 0) then
    if Nat.beq la 0 then true else isRotEqAux a b la
  else false

/-- Zero-allocation direct cyclic rotation check for 3/4/5/6-gons, falling back to `isRotEq`. -/
def isRotEqFast : List Nat → List Nat → Bool
  | [a, b, c], [x, y, z] =>
    (Nat.beq a x && Nat.beq b y && Nat.beq c z) ||
    (Nat.beq a y && Nat.beq b z && Nat.beq c x) ||
    (Nat.beq a z && Nat.beq b x && Nat.beq c y)
  | [a, b, c, d], [x, y, z, w] =>
    (Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w) ||
    (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d x) ||
    (Nat.beq a z && Nat.beq b w && Nat.beq c x && Nat.beq d y) ||
    (Nat.beq a w && Nat.beq b x && Nat.beq c y && Nat.beq d z)
  | [a, b, c, d, e], [x, y, z, w, u] =>
    (Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w && Nat.beq e u) ||
    (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d u && Nat.beq e x) ||
    (Nat.beq a z && Nat.beq b w && Nat.beq c u && Nat.beq d x && Nat.beq e y) ||
    (Nat.beq a w && Nat.beq b u && Nat.beq c x && Nat.beq d y && Nat.beq e z) ||
    (Nat.beq a u && Nat.beq b x && Nat.beq c y && Nat.beq d z && Nat.beq e w)
  | [a, b, c, d, e, g], [x, y, z, w, u, q] =>
    (Nat.beq a x && Nat.beq b y && Nat.beq c z && Nat.beq d w && Nat.beq e u && Nat.beq g q) ||
    (Nat.beq a y && Nat.beq b z && Nat.beq c w && Nat.beq d u && Nat.beq e q && Nat.beq g x) ||
    (Nat.beq a z && Nat.beq b w && Nat.beq c u && Nat.beq d q && Nat.beq e x && Nat.beq g y) ||
    (Nat.beq a w && Nat.beq b u && Nat.beq c q && Nat.beq d x && Nat.beq e y && Nat.beq g z) ||
    (Nat.beq a u && Nat.beq b q && Nat.beq c x && Nat.beq d y && Nat.beq e z && Nat.beq g w) ||
    (Nat.beq a q && Nat.beq b x && Nat.beq c y && Nat.beq d z && Nat.beq e w && Nat.beq g u)
  | a, b => isRotEq a b

/-- Read the four-bit image of a vertex in the packed permutation. -/
def permBitsGet (permBits v : Nat) : Nat :=
  Nat.mod (Nat.div permBits (pow4v v)) 16

/-- Check range membership and distinctness of the remaining packed images. -/
def isPermBitsAux (bound mask : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, code =>
    let x := Nat.mod code 16
    if Nat.ble bound x then false
    else
      let b := vertexMaskBit x
      if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
      else isPermBitsAux bound (mask + b) n (Nat.div code 16)

/-- Apply the packed vertex permutation to the face cycle. -/
def mapPermBits (permBits : Nat) : List Nat → List Nat
  | [a, b, c] => [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c]
  | [a, b, c, d] => [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c, permBitsGet permBits d]
  | [a, b, c, d, e] => [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c, permBitsGet permBits d, permBitsGet permBits e]
  | [a, b, c, d, e, g] => [permBitsGet permBits a, permBitsGet permBits b, permBitsGet permBits c, permBitsGet permBits d, permBitsGet permBits e, permBitsGet permBits g]
  | [] => []
  | v :: vs => permBitsGet permBits v :: mapPermBits permBits vs

/-- Check that the vertex map sends the source face cycles to the target cycles. -/
def checkFacesMapBits (permBits : Nat) (fs₂ : List (List Nat)) (mir : Bool) :
    List (List Nat) → List Nat → Bool
  | [], [] => true
  | f₁ :: rest₁, idx :: restIdx =>
    match listGetOpt fs₂ idx with
    | none => false
    | some f₂ =>
      let target := if mir then revFast f₂ else f₂
      if isRotEqFast (mapPermBits permBits f₁) target then
        checkFacesMapBits permBits fs₂ mir rest₁ restIdx
      else false
  | _, _ => false

/-- Verify the recorded isomorphism from the current peeling state. -/
def checkPeelIsoBits (P₁ P₂ : PeelState) (permBits : Nat) (fmF fmH : List Nat) (mir : Bool) : Bool :=
  let nf := listLenAux P₁.finals 0
  let nh := listLenAux P₁.holes 0
  Nat.beq P₁.nv P₂.nv &&
  isPermBitsAux P₁.nv 0 P₁.nv permBits &&
  Nat.beq nf (listLenAux P₂.finals 0) &&
  isPermOfRange fmF nf &&
  Nat.beq nh (listLenAux P₂.holes 0) &&
  isPermOfRange fmH nh &&
  checkFacesMapBits permBits P₂.finals mir P₁.finals fmF &&
  checkFacesMapBits permBits P₂.holes mir P₁.holes fmH

/-- Apply the vertex image table to a face boundary. -/
def mapNatGet (perm : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => natGet perm v :: mapNatGet perm vs

/-- Check that the vertex map sends the source face cycles to the target cycles. -/
def checkFacesMap (perm : List Nat) (fs₂ : List (List Nat)) (mir : Bool) :
    List (List Nat) → List Nat → Bool
  | [], [] => true
  | f₁ :: rest₁, idx :: restIdx =>
    match listGetOpt fs₂ idx with
    | none => false
    | some f₂ =>
      let target := if mir then revFast f₂ else f₂
      if isRotEq (mapNatGet perm f₁) target then
        checkFacesMap perm fs₂ mir rest₁ restIdx
      else false
  | _, _ => false

/-- Verify the recorded isomorphism from the current peeling state. -/
def checkPeelIso (P₁ P₂ : PeelState) (perm fmF fmH : List Nat) (mir : Bool) : Bool :=
  let nf := listLenAux P₁.finals 0
  let nh := listLenAux P₁.holes 0
  Nat.beq P₁.nv P₂.nv &&
  isPermOfRange perm P₁.nv &&
  Nat.beq nf (listLenAux P₂.finals 0) &&
  isPermOfRange fmF nf &&
  Nat.beq nh (listLenAux P₂.holes 0) &&
  isPermOfRange fmH nh &&
  checkFacesMap perm P₂.finals mir P₁.finals fmF &&
  checkFacesMap perm P₂.holes mir P₁.holes fmH

/-- Check that the terminal face list matches the indexed archive graph. -/
def checkArchLeaf (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx : Nat) (perm fmF : List Nat) (mir : Bool) : Bool :=
  match P.holes with
  | _ :: _ => false
  | [] =>
    match arch.getAt archDepth archIdx with
    | none => false
    | some a =>
      let nf := listLenAux P.finals 0
      Nat.beq (listLenAux perm 0) P.nv &&
      listNodupNat perm &&
      Nat.beq nf (listLenAux a 0) &&
      isPermOfRange fmF nf &&
      checkFacesMap perm a mir P.finals fmF

/-! ## §4 Fast Unified `S7` Vertex & Farkas LP Pruning Checkers on `PeelState` -/

/-- Lower bound on the face score determined by its size. -/
def squanderFaceFast : Nat → Nat
  | 3 => 0
  | 4 => 2058
  | 5 => 4819
  | 6 => 7120
  | _ => 15410

/-- Lower bound on the vertex score for the given incident-face type. -/
def squanderVertexFast : Nat → Nat → Nat
  | 0, 3 => 6177
  | 0, 4 => 9696
  | 1, 2 => 6557
  | 1, 3 => 6176
  | 2, 1 => 7967
  | 2, 2 => 4116
  | 2, 3 => 12846
  | 3, 1 => 3106
  | 3, 2 => 8165
  | 4, 0 => 3466
  | 4, 1 => 3655
  | 5, 0 => 395
  | 5, 1 => 11354
  | 6, 0 => 6854
  | 7, 0 => 14493
  | _, _ => 15410

/-- Vertex score lower bound for the tame graph of maximal face size seven. -/
def squanderVertexS7Fast (t q r5 r6 : Nat) : Nat :=
  match r5, r6 with
  | 0, 0 => squanderVertexFast t q
  | 1, 0 =>
    match t, q with
    | 2, 0 => 6553
    | 4, 0 => 5354
    | 5, 0 => 11119
    | 3, 1 => 7983
    | 2, 2 => 12486
    | _, _ => 2058 * q + 4819
  | 0, 1 =>
    match t, q with
    | 2, 0 => 8854
    | 4, 0 => 7655
    | 5, 0 => 13420
    | 3, 1 => 10284
    | 2, 2 => 14787
    | _, _ => 2058 * q + 7120
  | 2, 0 =>
    if Nat.beq t 2 && Nat.beq q 1 then 12302 else 2058 * q + 9638
  | 1, 1 =>
    if Nat.beq t 2 && Nat.beq q 1 then 14603 else 2058 * q + 11939
  | 0, 2 =>
    if Nat.beq t 2 && Nat.beq q 1 then 15410 else 2058 * q + 14240
  | _, _ => 2058 * q + 4819 * r5 + 7120 * r6

/-- Accumulate the face-score lower bounds of the given cycles. -/
def faceSqSumAux : List (List Nat) → Nat → Nat
  | [], acc => acc
  | [_, _, _] :: fs, acc => faceSqSumAux fs acc
  | [_, _, _, _] :: fs, acc => faceSqSumAux fs (acc + 2058)
  | [_, _, _, _, _] :: fs, acc => faceSqSumAux fs (acc + 4819)
  | [_, _, _, _, _, _] :: fs, acc => faceSqSumAux fs (acc + 7120)
  | f :: fs, acc => faceSqSumAux fs (acc + squanderFaceFast (listLenAux f 0))

/-- Sum the face-score lower bounds for the closed faces. -/
def faceSqSum (fs : List (List Nat)) : Nat := faceSqSumAux fs 0

/-- Counts of closed incident faces by size for one vertex. -/
structure VCountP where
  /-- Number of incident triangles. -/
  t : Nat
  /-- Number of incident quadrilaterals. -/
  q : Nat
  /-- Number of incident pentagons. -/
  r5 : Nat
  /-- Number of incident hexagons. -/
  r6 : Nat

/-- Accumulate the closed incident-face counts at the selected vertex. -/
def vCountFinalsAux (v : Nat) : List (List Nat) → Nat → Nat → Nat → Nat → VCountP
  | [], t, q, r5, r6 => ⟨t, q, r5, r6⟩
  | [a, b, c] :: fs, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c then
      vCountFinalsAux v fs (t + 1) q r5 r6
    else vCountFinalsAux v fs t q r5 r6
  | [a, b, c, d] :: fs, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d then
      vCountFinalsAux v fs t (q + 1) r5 r6
    else vCountFinalsAux v fs t q r5 r6
  | [a, b, c, d, e] :: fs, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e then
      vCountFinalsAux v fs t q (r5 + 1) r6
    else vCountFinalsAux v fs t q r5 r6
  | [a, b, c, d, e, g] :: fs, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g then
      vCountFinalsAux v fs t q r5 (r6 + 1)
    else vCountFinalsAux v fs t q r5 r6
  | f :: fs, t, q, r5, r6 =>
    if natContains v f then
      match listLenAux f 0 with
      | 3 => vCountFinalsAux v fs (t + 1) q r5 r6
      | 4 => vCountFinalsAux v fs t (q + 1) r5 r6
      | 5 => vCountFinalsAux v fs t q (r5 + 1) r6
      | 6 => vCountFinalsAux v fs t q r5 (r6 + 1)
      | _ => vCountFinalsAux v fs t q r5 r6
    else vCountFinalsAux v fs t q r5 r6

/-- Count the closed incident faces of each size at the vertex. -/
def vCountFinals (P : PeelState) (v : Nat) : VCountP :=
  vCountFinalsAux v P.finals 0 0 0 0

/-- Accumulate open face incidences at the selected vertex. -/
def vCountHolesAux (v : Nat) : List (List Nat) → Nat → Nat
  | [], acc => acc
  | [a, b, c] :: hs, acc =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c then vCountHolesAux v hs (acc + 1)
    else vCountHolesAux v hs acc
  | [a, b, c, d] :: hs, acc =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d then vCountHolesAux v hs (acc + 1)
    else vCountHolesAux v hs acc
  | [a, b, c, d, e] :: hs, acc =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e then vCountHolesAux v hs (acc + 1)
    else vCountHolesAux v hs acc
  | [a, b, c, d, e, g] :: hs, acc =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g then vCountHolesAux v hs (acc + 1)
    else vCountHolesAux v hs acc
  | h :: hs, acc =>
    if natContains v h then vCountHolesAux v hs (acc + 1)
    else vCountHolesAux v hs acc

/-- Count the open faces incident to the selected vertex. -/
def vCountHoles (P : PeelState) (v : Nat) : Nat :=
  vCountHolesAux v P.holes 0

/-- Contribution of the already closed incident faces to the score bound. -/
def placedFaceSq (c : VCountP) : Nat :=
  2058 * c.q + 4819 * c.r5 + 7120 * c.r6

/-- Fast 1D loop over `t'` when `r5' = r6' = 0` (`maxFace ≤ 4`). -/
def minVWeightTQT (q' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t', best =>
    let d := t' + q'
    let best' :=
      if Nat.ble 3 d && Nat.ble d 7 && Nat.ble minDeg d then
        natMin best (squanderVertexFast t' q')
      else best
    minVWeightTQT q' minDeg fuel (t' + 1) best'

/-- Search the allowable quadrilateral counts to bound the completed vertex score. -/
def minVWeightTQQ (t minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, q', best =>
    let used := t + q'
    let best' :=
      if Nat.ble used 7 then
        minVWeightTQT q' minDeg (8 - used) t best
      else best
    minVWeightTQQ t minDeg fuel (q' + 1) best'

/-- Minimize the vertex bound over admissible triangle counts. -/
def minVWeightLoopT (q' r5' r6' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t', best =>
    let d := t' + q' + r5' + r6'
    let best' :=
      if Nat.ble 3 d && Nat.ble d 7 && Nat.ble minDeg d then
        natMin best (squanderVertexS7Fast t' q' r5' r6')
      else best
    minVWeightLoopT q' r5' r6' minDeg fuel (t' + 1) best'

/-- Minimize the vertex bound over admissible quadrilateral counts. -/
def minVWeightLoopQ (t r5' r6' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, q', best =>
    let used := t + q' + r5' + r6'
    let best' :=
      if Nat.ble used 7 then
        minVWeightLoopT q' r5' r6' minDeg (8 - used) t best
      else best
    minVWeightLoopQ t r5' r6' minDeg fuel (q' + 1) best'

/-- Minimize the vertex bound over admissible pentagonal counts. -/
def minVWeightLoopR5 (t q r6' minDeg qMax : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r5', best =>
    let used := t + q + r5' + r6'
    let best' :=
      if Nat.ble used 7 && Nat.ble q qMax then
        minVWeightLoopQ t r5' r6' minDeg (natMin (7 - used) (qMax - q) + 1) q best
      else best
    minVWeightLoopR5 t q r6' minDeg qMax fuel (r5' + 1) best'

/-- Minimize the vertex bound over admissible hexagonal counts. -/
def minVWeightLoopR6 (t q r5 minDeg qMax r5Max : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r6', best =>
    let used := t + q + r5 + r6'
    let best' :=
      if Nat.ble used 7 && Nat.ble r5 r5Max then
        minVWeightLoopR5 t q r6' minDeg qMax (natMin (7 - used) (r5Max - r5) + 1) r5 best
      else best
    minVWeightLoopR6 t q r5 minDeg qMax r5Max fuel (r6' + 1) best'

/-- O(1) lookup table for `minVWeightTQ_T` / `minVWeightTQ_Q` (`r5 = r6 = 0, hOcc > 0, minDeg ≤ 7`). -/
def minVWeightTQFast (q minDeg : Nat) : Nat :=
  match q with
  | 0 => if Nat.ble minDeg 5 then 395 else if Nat.beq minDeg 6 then 6854 else 14493
  | 1 => if Nat.ble minDeg 4 then 3106 else if Nat.beq minDeg 5 then 3655 else if Nat.beq minDeg 6 then 11354 else 15410
  | 2 => if Nat.ble minDeg 4 then 4116 else if Nat.beq minDeg 5 then 8165 else 15410
  | 3 => if Nat.ble minDeg 4 then 6176 else if Nat.beq minDeg 5 then 12846 else 15410
  | _ => 15410

/-- Lower bound on the weight forced by the vertex's present incidences. -/
def minVertexWeight (maxFace : Nat) (c : VCountP) (hOcc : Nat) (noMoreQuads : Bool) : Nat :=
  let deg0 := c.t + c.q + c.r5 + c.r6
  if Nat.blt 7 (deg0 + hOcc) then squanderTarget
  else if Nat.beq hOcc 0 then
    squanderVertexS7Fast c.t c.q c.r5 c.r6
  else if Nat.ble maxFace 4 && Nat.beq c.r5 0 && Nat.beq c.r6 0 then
    minVWeightTQFast c.q (deg0 + hOcc)
  else if noMoreQuads then
    let minDeg := deg0 + hOcc
    minVWeightLoopT c.q c.r5 c.r6 minDeg (8 - deg0) c.t squanderTarget
  else
    let minDeg := deg0 + hOcc
    let qMax := if Nat.ble 4 maxFace then 7 else c.q
    let r5Max := if Nat.ble 5 maxFace then 3 else c.r5
    let r6Max := if Nat.ble 6 maxFace then 2 else c.r6
    if Nat.blt r6Max c.r6 then squanderTarget
    else minVWeightLoopR6 c.t c.q c.r5 minDeg qMax r5Max (natMin (7 - deg0) (r6Max - c.r6) + 1) c.r6 squanderTarget

/-- Single-pass accumulation of `(fsq, t, q, r5, r6)` for `pruneSingleV`! -/
def singleVScanFinals (v : Nat) : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat × VCountP
  | [], fsq, t, q, r5, r6 => (fsq, ⟨t, q, r5, r6⟩)
  | [a, b, c] :: fs, fsq, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c then
      singleVScanFinals v fs fsq (t + 1) q r5 r6
    else singleVScanFinals v fs fsq t q r5 r6
  | [a, b, c, d] :: fs, fsq, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d then
      singleVScanFinals v fs (fsq + 2058) t (q + 1) r5 r6
    else singleVScanFinals v fs (fsq + 2058) t q r5 r6
  | [a, b, c, d, e] :: fs, fsq, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e then
      singleVScanFinals v fs (fsq + 4819) t q (r5 + 1) r6
    else singleVScanFinals v fs (fsq + 4819) t q r5 r6
  | [a, b, c, d, e, g] :: fs, fsq, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g then
      singleVScanFinals v fs (fsq + 7120) t q r5 (r6 + 1)
    else singleVScanFinals v fs (fsq + 7120) t q r5 r6
  | f :: fs, fsq, t, q, r5, r6 =>
    let k := listLenAux f 0
    let fsq' := fsq + squanderFaceFast k
    if natContains v f then
      match k with
      | 3 => singleVScanFinals v fs fsq' (t + 1) q r5 r6
      | 4 => singleVScanFinals v fs fsq' t (q + 1) r5 r6
      | 5 => singleVScanFinals v fs fsq' t q (r5 + 1) r6
      | 6 => singleVScanFinals v fs fsq' t q r5 (r6 + 1)
      | _ => singleVScanFinals v fs fsq' t q r5 r6
    else singleVScanFinals v fs fsq' t q r5 r6

/-- Single-pass accumulation of `(fsq, cnt_u, cnt_v)` over `P.finals` for fused `tag 1` pruning! -/
def twoVScanFinals (u v : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × VCountP × VCountP)
  | [], fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    (fsq, ⟨tu, qu, r5u, r6u⟩, ⟨tv, qv, r5v, r6v⟩)
  | [a, b, c] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let tu' := if Nat.beq u a || Nat.beq u b || Nat.beq u c then tu + 1 else tu
    let tv' := if Nat.beq v a || Nat.beq v b || Nat.beq v c then tv + 1 else tv
    twoVScanFinals u v fs fsq tu' qu r5u r6u tv' qv r5v r6v
  | [a, b, c, d] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let qu' := if Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d then qu + 1 else qu
    let qv' := if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d then qv + 1 else qv
    twoVScanFinals u v fs (fsq + 2058) tu qu' r5u r6u tv qv' r5v r6v
  | [a, b, c, d, e] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let r5u' := if Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e then r5u + 1 else r5u
    let r5v' := if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e then r5v + 1 else r5v
    twoVScanFinals u v fs (fsq + 4819) tu qu r5u' r6u tv qv r5v' r6v
  | [a, b, c, d, e, g] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let r6u' := if Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e || Nat.beq u g then r6u + 1 else r6u
    let r6v' := if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g then r6v + 1 else r6v
    twoVScanFinals u v fs (fsq + 7120) tu qu r5u r6u' tv qv r5v r6v'
  | f :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let k := listLenAux f 0
    let fsq' := fsq + squanderFaceFast k
    let bu := natContains u f
    let bv := natContains v f
    let tu' := if bu && Nat.beq k 3 then tu + 1 else tu
    let qu' := if bu && Nat.beq k 4 then qu + 1 else qu
    let r5u' := if bu && Nat.beq k 5 then r5u + 1 else r5u
    let r6u' := if bu && Nat.beq k 6 then r6u + 1 else r6u
    let tv' := if bv && Nat.beq k 3 then tv + 1 else tv
    let qv' := if bv && Nat.beq k 4 then qv + 1 else qv
    let r5v' := if bv && Nat.beq k 5 then r5v + 1 else r5v
    let r6v' := if bv && Nat.beq k 6 then r6v + 1 else r6v
    twoVScanFinals u v fs fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v'

/-- Rule out a peeling state whose single-vertex lower bound exceeds the target. -/
def pruneSingleV (maxFace : Nat) (P : PeelState) (v : Nat) : Bool :=
  if Nat.ble P.nv v then false
  else
    let (fsq, c) := singleVScanFinals v P.finals 0 0 0 0 0
    let noMoreQuads := Nat.ble squanderTarget (fsq + 2058)
    let hOcc := vCountHoles P v
    let minW := minVertexWeight maxFace c hOcc noMoreQuads
    Nat.ble (squanderTarget + placedFaceSq c) (fsq + minW)

/-- Test whether a face contains both specified vertices. -/
def anyListContainsBoth (u v : Nat) : List (List Nat) → Bool
  | [] => false
  | l :: ls =>
    if natContains u l && natContains v l then true
    else anyListContainsBoth u v ls

/-- Single-pass scan of `P.finals` for `prunePairV`: rejects if any face contains both `u` and `v`,
otherwise accumulates `(fsq, cu, cv)` in ONE traversal! -/
def pairVScanFinals (u v : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (Nat × VCountP × VCountP)
  | [], fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    some (fsq, ⟨tu, qu, r5u, r6u⟩, ⟨tv, qv, r5v, r6v⟩)
  | [a, b, c] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := Nat.beq u a || Nat.beq u b || Nat.beq u c
    let hv := Nat.beq v a || Nat.beq v b || Nat.beq v c
    if hu && hv then none
    else if hu then pairVScanFinals u v fs fsq (tu + 1) qu r5u r6u tv qv r5v r6v
    else if hv then pairVScanFinals u v fs fsq tu qu r5u r6u (tv + 1) qv r5v r6v
    else pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v
  | [a, b, c, d] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d
    let hv := Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d
    if hu && hv then none
    else if hu then pairVScanFinals u v fs (fsq + 2058) tu (qu + 1) r5u r6u tv qv r5v r6v
    else if hv then pairVScanFinals u v fs (fsq + 2058) tu qu r5u r6u tv (qv + 1) r5v r6v
    else pairVScanFinals u v fs (fsq + 2058) tu qu r5u r6u tv qv r5v r6v
  | [a, b, c, d, e] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e
    let hv := Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e
    if hu && hv then none
    else if hu then pairVScanFinals u v fs (fsq + 4819) tu qu (r5u + 1) r6u tv qv r5v r6v
    else if hv then pairVScanFinals u v fs (fsq + 4819) tu qu r5u r6u tv qv (r5v + 1) r6v
    else pairVScanFinals u v fs (fsq + 4819) tu qu r5u r6u tv qv r5v r6v
  | [a, b, c, d, e, g] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e || Nat.beq u g
    let hv := Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g
    if hu && hv then none
    else if hu then pairVScanFinals u v fs (fsq + 7120) tu qu r5u (r6u + 1) tv qv r5v r6v
    else if hv then pairVScanFinals u v fs (fsq + 7120) tu qu r5u r6u tv qv r5v (r6v + 1)
    else pairVScanFinals u v fs (fsq + 7120) tu qu r5u r6u tv qv r5v r6v
  | f :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := natContains u f
    let hv := natContains v f
    if hu && hv then none
    else
      let k := listLenAux f 0
      let fsq' := fsq + squanderFaceFast k
      if hu then
        match k with
        | 3 => pairVScanFinals u v fs fsq' (tu + 1) qu r5u r6u tv qv r5v r6v
        | 4 => pairVScanFinals u v fs fsq' tu (qu + 1) r5u r6u tv qv r5v r6v
        | 5 => pairVScanFinals u v fs fsq' tu qu (r5u + 1) r6u tv qv r5v r6v
        | 6 => pairVScanFinals u v fs fsq' tu qu r5u (r6u + 1) tv qv r5v r6v
        | _ => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v r6v
      else if hv then
        match k with
        | 3 => pairVScanFinals u v fs fsq' tu qu r5u r6u (tv + 1) qv r5v r6v
        | 4 => pairVScanFinals u v fs fsq' tu qu r5u r6u tv (qv + 1) r5v r6v
        | 5 => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv (r5v + 1) r6v
        | 6 => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v (r6v + 1)
        | _ => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v r6v
      else
        pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v r6v

/-- Single-pass scan of `P.holes` for `prunePairV`: rejects if any hole contains both `u` and `v`,
otherwise accumulates `(hu, hv)` in ONE traversal! -/
def pairVScanHoles (u v : Nat) : List (List Nat) → Nat → Nat → Option (Nat × Nat)
  | [], hu, hv => some (hu, hv)
  | h :: hs, hu, hv =>
    let bu := natContains u h
    let bv := natContains v h
    if bu && bv then none
    else if bu then pairVScanHoles u v hs (hu + 1) hv
    else if bv then pairVScanHoles u v hs hu (hv + 1)
    else pairVScanHoles u v hs hu hv

/-- Rule out a peeling state using the lower bound supplied by two vertices. -/
def prunePairV (maxFace : Nat) (P : PeelState) (u v : Nat) : Bool :=
  if Nat.ble P.nv u || Nat.ble P.nv v || Nat.beq u v then false
  else
    match pairVScanHoles u v P.holes 0 0 with
    | none => false
    | some (hu, hv) =>
      match pairVScanFinals u v P.finals 0 0 0 0 0 0 0 0 0 with
      | none => false
      | some (fsq, cu, cv) =>
        let noMoreQuads := Nat.ble squanderTarget (fsq + 2058)
        let wu := minVertexWeight maxFace cu hu noMoreQuads
        let wv := minVertexWeight maxFace cv hv noMoreQuads
        Nat.ble (squanderTarget + placedFaceSq cu + placedFaceSq cv) (fsq + wu + wv)

/-- Accumulate dual coefficients belonging to vertices of the face. -/
def dualSumOnList (l : List Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (v, y) :: rest, acc =>
    if natContains v l then dualSumOnList l rest (acc + y)
    else dualSumOnList l rest acc

/-- Check the dual inequalities for closed faces and accumulate their contributions. -/
def checkFinalsDual (D : Nat) (duals : List (Nat × Nat)) : List (List Nat) → Nat → Option Nat
  | [], acc => some acc
  | f :: fs, acc =>
    let cs := dualSumOnList f duals 0
    if Nat.blt D cs then none
    else checkFinalsDual D duals fs (acc + (D - cs) * squanderFaceFast (listLenAux f 0))

/-- Verify dual certificates for bounds on the remaining unfilled faces. -/
def checkHolesDual (D : Nat) (duals : List (Nat × Nat)) : List (List Nat) → Bool
  | [] => true
  | h :: hs =>
    let cs := dualSumOnList h duals 0
    if Nat.blt D cs then false
    else checkHolesDual D duals hs

/-! ## §5 Packed Instruction Stream & Zero-Allocation Tail-Recursive Stack Machine -/

/-- A peeling proof state and its pending branches during certificate replay. -/
inductive StaticDagFrame where
  | todo (P : PeelState)
  | commit (slot : Nat) (P : PeelState)

/-- Queue the unprocessed peeling obligations on the certificate work list. -/
def pushTodos : List PeelState → List StaticDagFrame → List StaticDagFrame
  | [], st => st
  | P :: Ps, st => StaticDagFrame.todo P :: pushTodos Ps st

/-- Commit completed branches and resume the remaining pending branches. -/
def drainCommits : List StaticDagFrame → StaticCertMap → List StaticDagFrame × StaticCertMap
  | .commit slot P :: rest, tbl => drainCommits rest (tbl.set slot P)
  | st, tbl => (st, tbl)

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
def unpackMaskDuals (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, mask =>
    if Nat.beq mask 0 then []
    else if Nat.beq (Nat.mod mask 2) 1 then
      (v, 1) :: unpackMaskDuals (v + 1) fuel (Nat.div mask 2)
    else
      unpackMaskDuals (v + 1) fuel (Nat.div mask 2)

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
def unpackSmallDuals : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, code =>
    if Nat.beq code 0 then []
    else
      let e := Nat.mod code 4096
      (Nat.mod e 16, Nat.div e 16) :: unpackSmallDuals fuel (Nat.div code 4096)

/-- Decode the dual coefficient rows from the packed peeling certificate. -/
def unpackLargeDuals : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, code =>
    if Nat.beq code 0 then []
    else
      let e := Nat.mod code 68719476736
      (Nat.mod e 16, Nat.div e 16) :: unpackLargeDuals fuel (Nat.div code 68719476736)

/-- Read the successive four-bit entries of the packed word. -/
def unpackNibbles4 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, code => Nat.mod code 16 :: unpackNibbles4 n (Nat.div code 16)

/-- Read the successive five-bit entries of the packed word. -/
def unpackBits5 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, code => Nat.mod code 32 :: unpackBits5 n (Nat.div code 32)

/-- Pack the incidence and adjacency information from the closed faces. -/
def scanFinalsGmp : List (List Nat) → Nat → Nat → Nat × Nat
  | [], fsq, acc => (fsq, acc)
  | [a, b, c] :: fs, fsq, acc =>
    scanFinalsGmp fs fsq (acc + pow16v a + pow16v b + pow16v c)
  | [a, b, c, d] :: fs, fsq, acc =>
    scanFinalsGmp fs (fsq + 2058) (acc + 16 * (pow16v a + pow16v b + pow16v c + pow16v d))
  | [a, b, c, d, e] :: fs, fsq, acc =>
    scanFinalsGmp fs (fsq + 4819) (acc + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e))
  | [a, b, c, d, e, g] :: fs, fsq, acc =>
    scanFinalsGmp fs (fsq + 7120) (acc + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g))
  | f :: fs, fsq, acc =>
    scanFinalsGmp fs (fsq + squanderFaceFast (listLenAux f 0)) acc

/-- Read the packed incident-face counters for a vertex. -/
def getVCGmp (acc v : Nat) : VCountP :=
  let x := Nat.mod (Nat.div acc (pow16v v)) 65536
  ⟨Nat.mod x 16, Nat.mod (Nat.div x 16) 16, Nat.mod (Nat.div x 256) 16, Nat.div x 4096⟩

/-- Retrieve a sixteen-bit coefficient from the packed dual table. -/
def getDual16 (tbl v : Nat) : Nat :=
  Nat.mod (Nat.div tbl (pow16v v)) 65536

/-- Retrieve the last contact index and accumulated face length from the contact list. -/
def specInfo : List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], lastCi, acc => (lastCi, acc)
  | (ci, p) :: rest, _, acc => specInfo rest ci (acc + p + 1)

/-- Determine whether the peeling option leaves the designated color-one side open. -/
def specC1Open (m : Nat) (sp : PeelSpec) : Bool :=
  match sp.contacts with
  | (2, 0) :: _ => false
  | [] => !(Nat.beq sp.pClose 0 && Nat.beq m 2)
  | _ => true

end Kepler.Graphs.StaticCert
