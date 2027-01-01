/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Specialized `StaticPeel` Iso-DAG Checker Primitives & TQ Engine
  (`Kepler.Graphs.StaticCert.CheckerKernel`).

  Kernel-specialized twin of `Kepler.Graphs.StaticCert.CheckerSpec`:
  - Raw `List.rec`/`Nat.rec`/`Bool.casesOn`/`List.casesOn`/`Option.casesOn` (zero `ite`/`dite`/`brecOn`/`.match_1`)
  - Direct `Nat.add`/`Nat.mul`/`Nat.sub`/`Nat.shiftLeft`/`Nat.shiftRight`/`Nat.land`/`Nat.lor` (zero `HAdd`/`HMul`/`Nat.decEq`)
  - Direct `Prod.1`/`Prod.2` projections, unboxed vertex counts, head-filtered cyclic rotation check,
    and binary tag dispatch.

  Proved sound against `CheckerSpec.checkPackedStaticDagSpec` in `SoundKernel.lean`.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerSpec

@[expose] public section

namespace Kepler.Graphs.StaticCert


/-! ## §1 Raw `List.rec` / `Nat.rec` / `Bool.casesOn` Primitives -/

/-- Tail-recursive list length starting from the supplied accumulator. -/
noncomputable def listLenK {α : Type} (xs : List α) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun _ _ ih acc => ih (Nat.add acc 1)) xs

/-- Read a natural-number list entry, using zero outside its bounds. -/
noncomputable def natGetK (xs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun _ => 0)
    (fun x _ ih n =>
      Bool.casesOn (Nat.beq n 0) (ih (Nat.sub n 1)) x) xs

/-- Return the list element at the index, or none when it is out of range. -/
noncomputable def listGetOptK {α : Type} (xs : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α)
    (fun _ => none)
    (fun x _ ih n =>
      Bool.casesOn (Nat.beq n 0) (ih (Nat.sub n 1)) (some x)) xs

/-- Test membership in a list of natural numbers. -/
noncomputable def natContainsK (x : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool)
    false
    (fun y _ ih => Bool.casesOn (Nat.beq x y) ih true) xs

/-- Compare two lists of natural numbers in order. -/
noncomputable def listEqNatK (xs : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.casesOn ys true (fun _ _ => false))
    (fun x _ ih ys =>
      List.casesOn ys false (fun y ys' =>
        Bool.casesOn (Nat.beq x y) false (ih ys'))) xs

/-- Append the second list to the first in the same order. -/
noncomputable def appendK {α : Type} (xs : List α) (ys : List α) : List α :=
  List.rec (motive := fun _ => List α)
    ys
    (fun x _ ih => x :: ih) xs

/-- Reverse the first list onto the accumulated suffix. -/
noncomputable def revAccK {α : Type} (xs : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α)
    (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc)) xs

/-- Reverse the list using an accumulator. -/
noncomputable def revFastK (xs : List Nat) : List Nat :=
  List.casesOn xs [] fun a l1 =>
  List.casesOn l1 [a] fun b l2 =>
  List.casesOn l2 [b, a] fun c l3 =>
  List.casesOn l3 [c, b, a] fun d l4 =>
  List.casesOn l4 [d, c, b, a] fun e l5 =>
  List.casesOn l5 [e, d, c, b, a] fun f l6 =>
  List.casesOn l6 [f, e, d, c, b, a] fun _ _ => revAccK xs []

/-- Remove the specified number of leading elements. -/
noncomputable def dropK {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α)
    (fun xs => xs)
    (fun _ ih xs => List.casesOn xs [] (fun _ xs' => ih xs')) n

/-- Read the specified number of leading elements. -/
noncomputable def takeK {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α)
    (fun _ => [])
    (fun _ ih xs => List.casesOn xs [] (fun x xs' => x :: ih xs')) n

/-- Remove the entry at the natural-number index. -/
noncomputable def eraseIdxK {α : Type} (xs : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α)
    (fun _ => [])
    (fun x xs' ih n =>
      Bool.casesOn (Nat.beq n 0) (x :: ih (Nat.sub n 1)) xs') xs

/-- Rotate the entries by the specified offset. -/
noncomputable def rotateFastK (l : List Nat) (r : Nat) : List Nat :=
  List.casesOn l [] fun _ _ =>
    let m := listLenK l 0
    let k := Nat.mod r m
    Bool.casesOn (Nat.beq k 0) (appendK (dropK k l) (takeK k l)) l

/-- Smaller of two natural numbers. -/
noncomputable def natMinK (a b : Nat) : Nat :=
  Bool.casesOn (Nat.ble a b) b a

/-- Lower bound on the face score determined by its size. -/
noncomputable def squanderFaceFastK (k : Nat) : Nat :=
  Bool.casesOn (Nat.beq k 3)
    (Bool.casesOn (Nat.beq k 4)
      (Bool.casesOn (Nat.beq k 5)
        (Bool.casesOn (Nat.beq k 6) 15410 7120)
        4819)
      2058)
    0

/-! ## §2 Archive Tree & CertMap (`Nat.rec` + Bit Shifts + `casesOn`) -/

/-- Read a graph from the archive tree with the supplied depth bound. -/
noncomputable def archGetAtK (d : Nat) : ArchTree → Nat → Option (List (List Nat)) :=
  Nat.rec (motive := fun _ => ArchTree → Nat → Option (List (List Nat)))
    (fun t _ => ArchTree.casesOn t none (fun g => some g) (fun _ _ => none))
    (fun d ih t idx =>
      ArchTree.casesOn t none (fun _ => none) (fun l r =>
        let half := Nat.shiftLeft 1 d
        Bool.casesOn (Nat.ble half idx) (ih l idx) (ih r (Nat.sub idx half)))) d

/-- Look up a peeling state with a bound on the search depth. -/
noncomputable def mapGetAuxK (fuel : Nat) : StaticCertMap → Nat → Option PeelState :=
  Nat.rec (motive := fun _ => StaticCertMap → Nat → Option PeelState)
    (fun _ _ => none)
    (fun _ ih m k =>
      StaticCertMap.casesOn m none fun v l r =>
        Bool.casesOn (Nat.beq k 0)
          (let k' := Nat.shiftRight (Nat.sub k 1) 1
           Bool.casesOn (Nat.beq (Nat.land k 1) 1) (ih r k') (ih l k'))
          v) fuel

/-- Insert or replace a peeling state with a bound on the search depth. -/
noncomputable def mapSetAuxK (fuel : Nat) : StaticCertMap → Nat → PeelState → StaticCertMap :=
  Nat.rec (motive := fun _ => StaticCertMap → Nat → PeelState → StaticCertMap)
    (fun m _ _ => m)
    (fun _ ih m k P =>
      StaticCertMap.casesOn m
        (Bool.casesOn (Nat.beq k 0)
          (let k' := Nat.shiftRight (Nat.sub k 1) 1
           Bool.casesOn (Nat.beq (Nat.land k 1) 1)
             (.node none .empty (ih .empty k' P))
             (.node none (ih .empty k' P) .empty))
          (.node (some P) .empty .empty))
        (fun v l r =>
          Bool.casesOn (Nat.beq k 0)
            (let k' := Nat.shiftRight (Nat.sub k 1) 1
             Bool.casesOn (Nat.beq (Nat.land k 1) 1)
               (.node v l (ih r k' P))
               (.node v (ih l k' P) r))
            (.node (some P) l r))) fuel

/-- Insert the listed keys and peeling states into the certificate map. -/
noncomputable def mapOfListK (xs : List (Nat × PeelState)) : StaticCertMap :=
  List.rec (motive := fun _ => StaticCertMap)
    .empty
    (fun p _ ih => mapSetAuxK 20 ih p.1 p.2) xs

/-- Commit completed branches and resume the remaining pending branches. -/
noncomputable def drainCommitsK (st : List StaticDagFrame) :
    StaticCertMap → List StaticDagFrame × StaticCertMap :=
  List.rec (motive := fun _ => StaticCertMap → List StaticDagFrame × StaticCertMap)
    (fun tbl => ([], tbl))
    (fun fr rest ih tbl =>
      StaticDagFrame.casesOn fr
        (fun _ => (fr :: rest, tbl))
        (fun slot P => ih (mapSetAuxK 20 tbl slot P))) st

/-! ## §3 Adjacency, Valid Specs, & Peel Application -/

/-- Pack the adjacency relation of the closed faces into a natural number. -/
noncomputable def buildAdjGmpK (fs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun m => m)
    (fun f _ ih m =>
      List.casesOn f (ih m) fun a f1 =>
      List.casesOn f1 (ih m) fun b f2 =>
      List.casesOn f2 (ih m) fun c f3 =>
      List.casesOn f3
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) c))
         ih (Nat.lor m (Nat.lor e1 (Nat.lor e2 e3))))
      fun d f4 =>
      List.casesOn f4
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) d)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) c))
         let e4 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) d))
         ih (Nat.lor m (Nat.lor (Nat.lor e1 e2) (Nat.lor e3 e4))))
      fun e f5 =>
      List.casesOn f5
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) d)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) c))
         let e4 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) e)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) d))
         let e5 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) e))
         ih (Nat.lor m (Nat.lor (Nat.lor e1 e2) (Nat.lor e3 (Nat.lor e4 e5)))))
      fun g f6 =>
      List.casesOn f6
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) d)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) c))
         let e4 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) e)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) d))
         let e5 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) g)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 g) e))
         let e6 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 g) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) g))
         ih (Nat.lor m (Nat.lor (Nat.lor e1 e2) (Nat.lor (Nat.lor e3 e4) (Nat.lor e5 e6)))))
      fun _ _ => ih m) fs

/-- Check for an edge in the packed adjacency relation. -/
@[inline] def hasEdgeGmpK (adj u v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight adj (Nat.add (Nat.mul 16 u) v)) 1) 1

/-- Extend the remaining peeling options with the supplied contact. -/
noncomputable def prependContactK (c : Nat × Nat) (sps : List PeelSpec) (tail : List PeelSpec) : List PeelSpec :=
  List.rec (motive := fun _ => List PeelSpec)
    tail
    (fun sp _ ih => ⟨c :: sp.contacts, sp.pClose⟩ :: ih) sps

/-- Enumerate closing choices using the packed adjacency relation. -/
noncomputable def closeLoopGmpK (adj : Nat) (C : List Nat) (m lastCi : Nat) (count : Nat) :
    Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → List PeelSpec → List PeelSpec)
    (fun _ acc => acc)
    (fun _ ih p acc =>
      let tail := ih (Nat.add p 1) acc
      Bool.casesOn (Nat.beq p 0)
        (⟨[], p⟩ :: tail)
        (Bool.casesOn (Nat.ble m (Nat.add lastCi 1))
          (Bool.casesOn (hasEdgeGmpK adj (natGetK C lastCi) (natGetK C 0))
            (⟨[], p⟩ :: tail)
            tail)
          (⟨[], p⟩ :: tail))) count

/-- Enumerate fresh-vertex counts for the next contact using packed adjacency. -/
noncomputable def contPLoopGmpK (adj : Nat) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count : Nat) :
    Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → List PeelSpec → List PeelSpec)
    (fun _ tail => tail)
    (fun _ ih p tail =>
      let tail1 := ih (Nat.add p 1) tail
      Bool.casesOn (Nat.beq p 0)
        (let subs := rec nextCi (Nat.add (Nat.add curLen p) 1) (Nat.add curFresh p) []
         prependContactK (nextCi, p) subs tail1)
        (Bool.casesOn (Nat.ble nextCi (Nat.add lastCi 1))
          (Bool.casesOn (hasEdgeGmpK adj (natGetK C lastCi) (natGetK C nextCi))
            (let subs := rec nextCi (Nat.add curLen 1) curFresh []
             prependContactK (nextCi, 0) subs tail1)
            tail1)
          (let subs := rec nextCi (Nat.add curLen 1) curFresh []
           prependContactK (nextCi, 0) subs tail1))) count

/-- Enumerate next contact positions using packed adjacency. -/
noncomputable def contCiLoopGmpK (adj : Nat) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count : Nat) :
    Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → List PeelSpec → List PeelSpec)
    (fun _ tail => tail)
    (fun _ ih nextCi tail =>
      let tail1 := ih (Nat.add nextCi 1) tail
      contPLoopGmpK adj C lastCi nextCi curLen curFresh rec (Nat.add maxP2 1) 0 tail1) count

/-- Enumerate legal peeling options with the packed adjacency relation. -/
noncomputable def validSpecsGmpK (maxFace maxVerts nv adj : Nat) (C : List Nat) (m : Nat) (fuel : Nat) :
    Nat → Nat → Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List PeelSpec → List PeelSpec)
    (fun _ _ _ tail => tail)
    (fun _ ih lastCi curLen curFresh tail =>
      let tail1 :=
        Bool.casesOn (Nat.ble (Nat.add curLen 1) maxFace) tail
          (Bool.casesOn (Nat.ble (Nat.add nv curFresh) maxVerts) tail
            (let next0 := Nat.add lastCi 1
             Bool.casesOn (Nat.ble m next0)
               (let remF2 := Nat.sub maxFace (Nat.add curLen 1)
                let remV2 := Nat.sub maxVerts (Nat.add nv curFresh)
                let maxP2 := natMinK remF2 remV2
                contCiLoopGmpK adj C lastCi curLen curFresh maxP2 ih (Nat.sub m next0) next0 tail)
               tail))
      Bool.casesOn (Nat.ble curLen maxFace) tail1
        (Bool.casesOn (Nat.ble (Nat.add nv curFresh) maxVerts) tail1
          (let minP := Bool.casesOn (Nat.ble 3 curLen) (Nat.sub 3 curLen) 0
           let remF := Nat.sub maxFace curLen
           let remV := Nat.sub maxVerts (Nat.add nv curFresh)
           let maxP := natMinK remF remV
           Bool.casesOn (Nat.ble minP maxP) tail1
             (closeLoopGmpK adj C m lastCi (Nat.add (Nat.sub maxP minP) 1) minP tail1)))) fuel

/-- Produce the requested number of consecutive unused vertex labels. -/
noncomputable def freshRangeK (count : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih start => start :: ih (Nat.add start 1)) count

/-- Append fresh vertex labels to the accumulator in reverse order. -/
noncomputable def freshRangeRevK (count : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat)
    (fun _ acc => acc)
    (fun _ ih start acc => ih (Nat.add start 1) (start :: acc)) count

/-- Read the directed boundary arc between two positions of the active cycle. -/
noncomputable def arcSliceK (C : List Nat) (iStart iEnd : Nat) : List Nat :=
  let ext := List.casesOn C [] (fun a _ => appendK C [a])
  takeK (Nat.add (Nat.sub iEnd iStart) 1) (dropK iStart ext)

/-- Apply the contact positions and fresh vertices of a peeling choice. -/
noncomputable def applyContactsK (C : List Nat) (cs : List (Nat × Nat)) :
    Nat → Nat → List Nat → List (List Nat) → (Nat × Nat × List Nat × List (List Nat)) :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List (List Nat) → (Nat × Nat × List Nat × List (List Nat)))
    (fun lastCi nextV faceAcc holesAcc => (lastCi, nextV, faceAcc, holesAcc))
    (fun pair _ ih lastCi nextV faceAcc holesAcc =>
      let nextCi := pair.1
      let p := pair.2
      let fresh := freshRangeK p nextV
      let faceAcc' := appendK (appendK faceAcc fresh) [natGetK C nextCi]
      let holesAcc' :=
        Bool.casesOn (Nat.beq p 0)
          (appendK holesAcc [appendK (arcSliceK C lastCi nextCi) (freshRangeRevK p nextV [])])
          (Bool.casesOn (Nat.beq nextCi (Nat.add lastCi 1))
            (appendK holesAcc [arcSliceK C lastCi nextCi])
            holesAcc)
      ih nextCi (Nat.add nextV p) faceAcc' holesAcc') cs

/-- Apply the peeling option using the provided active boundary cycle. -/
noncomputable def applyPeelSpecFastCK (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (sp : PeelSpec) : PeelState :=
  let r := applyContactsK C sp.contacts 1 P.nv [c0, c1] []
  let lastCi := r.1
  let nextV := r.2.1
  let faceAcc := r.2.2.1
  let holesAcc := r.2.2.2
  let freshClose := freshRangeK sp.pClose nextV
  let newFace := appendK faceAcc freshClose
  let subHoles :=
    Bool.casesOn (Nat.beq sp.pClose 0)
      (appendK holesAcc [appendK (arcSliceK C lastCi m) (freshRangeRevK sp.pClose nextV [])])
      (Bool.casesOn (Nat.beq m (Nat.add lastCi 1))
        (appendK holesAcc [arcSliceK C lastCi m])
        holesAcc)
  { nv := Nat.add nextV sp.pClose
    finals := newFace :: P.finals
    holes := appendK holesRest subHoles }

/-! ## §4 Permutation, Rotation & Isomorphism Checkers -/

/-- Check vertex bounds and distinctness using a seen-vertex bit mask. -/
noncomputable def natNodupMaskLtK (bound : Nat) (xs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun x _ ih mask =>
      Bool.casesOn (Nat.ble bound x)
        (let b := Nat.shiftLeft 1 x
         Bool.casesOn (Nat.beq (Nat.land mask b) 0) false (ih (Nat.add mask b)))
        false) xs

/-- Check that the list permutes the natural numbers below the bound. -/
noncomputable def isPermOfRangeK (xs : List Nat) (n : Nat) : Bool :=
  Bool.casesOn (Nat.beq (listLenK xs 0) n) false (natNodupMaskLtK n xs 0)

/-- Check that the list of natural numbers has distinct entries. -/
noncomputable def listNodupNatK (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun x xs' ih => Bool.casesOn (natContainsK x xs') ih false) xs

/-- Scan the candidate starts of a cyclic rotation of a face. -/
noncomputable def isRotEqScanK (a0 : Nat) (a b : List Nat) (suf : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => false)
    (fun x suf' ih k =>
      Bool.casesOn (Nat.beq a0 x)
        (ih (Nat.add k 1))
        (Bool.casesOn (listEqNatK a (appendK (x :: suf') (takeK k b))) (ih (Nat.add k 1)) true)) suf

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEqK (a b : List Nat) : Bool :=
  List.casesOn a
    (List.casesOn b true (fun _ _ => false))
    (fun a0 _ =>
      Bool.casesOn (Nat.beq (listLenK a 0) (listLenK b 0)) false (isRotEqScanK a0 a b b 0))

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEq3K (a b c x y z : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z) false (Bool.casesOn (Nat.beq b x) false (Nat.beq c y)))
      (Bool.casesOn (Nat.beq b z) false (Nat.beq c x)))
    (Bool.casesOn (Nat.beq b y) false (Nat.beq c z))

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEq4K (a b c d x y z w : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z)
        (Bool.casesOn (Nat.beq a w) false
          (Bool.casesOn (Nat.beq b x) false (Bool.casesOn (Nat.beq c y) false (Nat.beq d z))))
        (Bool.casesOn (Nat.beq b w) false (Bool.casesOn (Nat.beq c x) false (Nat.beq d y))))
      (Bool.casesOn (Nat.beq b z) false (Bool.casesOn (Nat.beq c w) false (Nat.beq d x))))
    (Bool.casesOn (Nat.beq b y) false (Bool.casesOn (Nat.beq c z) false (Nat.beq d w)))

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEq5K (a b c d e x y z w u : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z)
        (Bool.casesOn (Nat.beq a w)
          (Bool.casesOn (Nat.beq a u) false
            (Bool.casesOn (Nat.beq b x) false (Bool.casesOn (Nat.beq c y) false (Bool.casesOn (Nat.beq d z) false (Nat.beq e w)))))
          (Bool.casesOn (Nat.beq b u) false (Bool.casesOn (Nat.beq c x) false (Bool.casesOn (Nat.beq d y) false (Nat.beq e z)))))
        (Bool.casesOn (Nat.beq b w) false (Bool.casesOn (Nat.beq c u) false (Bool.casesOn (Nat.beq d x) false (Nat.beq e y)))))
      (Bool.casesOn (Nat.beq b z) false (Bool.casesOn (Nat.beq c w) false (Bool.casesOn (Nat.beq d u) false (Nat.beq e x)))))
    (Bool.casesOn (Nat.beq b y) false (Bool.casesOn (Nat.beq c z) false (Bool.casesOn (Nat.beq d w) false (Nat.beq e u))))

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEq6K (a b c d e g x y z w u q : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z)
        (Bool.casesOn (Nat.beq a w)
          (Bool.casesOn (Nat.beq a u)
            (Bool.casesOn (Nat.beq a q) false
              (Bool.casesOn (Nat.beq b x) false (Bool.casesOn (Nat.beq c y) false (Bool.casesOn (Nat.beq d z) false (Bool.casesOn (Nat.beq e w) false (Nat.beq g u))))))
            (Bool.casesOn (Nat.beq b q) false (Bool.casesOn (Nat.beq c x) false (Bool.casesOn (Nat.beq d y) false (Bool.casesOn (Nat.beq e z) false (Nat.beq g w))))))
          (Bool.casesOn (Nat.beq b u) false (Bool.casesOn (Nat.beq c q) false (Bool.casesOn (Nat.beq d x) false (Bool.casesOn (Nat.beq e y) false (Nat.beq g z))))))
        (Bool.casesOn (Nat.beq b w) false (Bool.casesOn (Nat.beq c u) false (Bool.casesOn (Nat.beq d q) false (Bool.casesOn (Nat.beq e x) false (Nat.beq g y))))))
      (Bool.casesOn (Nat.beq b z) false (Bool.casesOn (Nat.beq c w) false (Bool.casesOn (Nat.beq d u) false (Bool.casesOn (Nat.beq e q) false (Nat.beq g x))))))
    (Bool.casesOn (Nat.beq b y) false (Bool.casesOn (Nat.beq c z) false (Bool.casesOn (Nat.beq d w) false (Bool.casesOn (Nat.beq e u) false (Nat.beq g q)))))

/-- Check equality of face cycles up to cyclic rotation. -/
noncomputable def isRotEqFastK (l1 l2 : List Nat) : Bool :=
  List.casesOn l1 (isRotEqK l1 l2) fun a r1 =>
  List.casesOn r1 (isRotEqK l1 l2) fun b r2 =>
  List.casesOn r2 (isRotEqK l1 l2) fun c r3 =>
  List.casesOn r3
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 (isRotEq3K a b c x y z) fun _ _ => false)
  fun d r4 =>
  List.casesOn r4
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 false fun w s4 =>
     List.casesOn s4 (isRotEq4K a b c d x y z w) fun _ _ => false)
  fun e r5 =>
  List.casesOn r5
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 false fun w s4 =>
     List.casesOn s4 false fun u s5 =>
     List.casesOn s5 (isRotEq5K a b c d e x y z w u) fun _ _ => false)
  fun g r6 =>
  List.casesOn r6
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 false fun w s4 =>
     List.casesOn s4 false fun u s5 =>
     List.casesOn s5 false fun q s6 =>
     List.casesOn s6 (isRotEq6K a b c d e g x y z w u q) fun _ _ => false)
  fun _ _ => isRotEqK l1 l2

/-- Read the four-bit image of a vertex in the packed permutation. -/
@[inline] def permBitsGetK (permBits v : Nat) : Nat :=
  Nat.land (Nat.shiftRight permBits (Nat.mul 4 v)) 15

/-- Check each packed permutation entry for bounds and distinctness. -/
noncomputable def isPermBitsK (bound : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ _ => true)
    (fun _ ih mask code =>
      let x := Nat.land code 15
      Bool.casesOn (Nat.ble bound x)
        (let b := Nat.shiftLeft 1 x
         Bool.casesOn (Nat.beq (Nat.land mask b) 0) false
           (ih (Nat.add mask b) (Nat.shiftRight code 4)))
        false) n

/-- Apply the packed vertex permutation to all labels of the cycle. -/
noncomputable def mapPermBitsRecK (permBits : Nat) (vs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat)
    []
    (fun v _ ih => permBitsGetK permBits v :: ih) vs

/-- Apply the packed vertex permutation to the face cycle. -/
noncomputable def mapPermBitsK (permBits : Nat) (xs : List Nat) : List Nat :=
  List.casesOn xs [] fun a r1 =>
  List.casesOn r1 (mapPermBitsRecK permBits xs) fun b r2 =>
  List.casesOn r2 (mapPermBitsRecK permBits xs) fun c r3 =>
  List.casesOn r3
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c]
  fun d r4 =>
  List.casesOn r4
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c, permBitsGetK permBits d]
  fun e r5 =>
  List.casesOn r5
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c, permBitsGetK permBits d, permBitsGetK permBits e]
  fun g r6 =>
  List.casesOn r6
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c, permBitsGetK permBits d, permBitsGetK permBits e, permBitsGetK permBits g]
  fun _ _ => mapPermBitsRecK permBits xs

/-- Check that the vertex map sends the source face cycles to the target cycles. -/
noncomputable def checkFacesMapBitsK (permBits : Nat) (fs₂ : List (List Nat)) (mir : Bool)
    (fs₁ : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun idxs => List.casesOn idxs true (fun _ _ => false))
    (fun f₁ _ ih idxs =>
      List.casesOn idxs false fun idx restIdx =>
        Option.casesOn (listGetOptK fs₂ idx) false fun f₂ =>
          let target := Bool.casesOn mir f₂ (revFastK f₂)
          Bool.casesOn (isRotEqFastK (mapPermBitsK permBits f₁) target) false (ih restIdx)) fs₁

/-- Verify the recorded isomorphism from the current peeling state. -/
noncomputable def checkPeelIsoBitsK (P₁ P₂ : PeelState) (permBits : Nat) (fmF fmH : List Nat) (mir : Bool) : Bool :=
  Bool.casesOn (Nat.beq P₁.nv P₂.nv) false
    (Bool.casesOn (isPermBitsK P₁.nv P₁.nv 0 permBits) false
      (let nf := listLenK P₁.finals 0
       Bool.casesOn (Nat.beq nf (listLenK P₂.finals 0)) false
         (Bool.casesOn (isPermOfRangeK fmF nf) false
           (let nh := listLenK P₁.holes 0
            Bool.casesOn (Nat.beq nh (listLenK P₂.holes 0)) false
              (Bool.casesOn (isPermOfRangeK fmH nh) false
                (Bool.casesOn (checkFacesMapBitsK permBits P₂.finals mir P₁.finals fmF) false
                  (checkFacesMapBitsK permBits P₂.holes mir P₁.holes fmH)))))))

/-- Apply the vertex image table to a face boundary. -/
noncomputable def mapNatGetK (perm : List Nat) (vs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat)
    []
    (fun v _ ih => natGetK perm v :: ih) vs

/-- Check that the vertex map sends the source face cycles to the target cycles. -/
noncomputable def checkFacesMapK (perm : List Nat) (fs₂ : List (List Nat)) (mir : Bool)
    (fs₁ : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun idxs => List.casesOn idxs true (fun _ _ => false))
    (fun f₁ _ ih idxs =>
      List.casesOn idxs false fun idx restIdx =>
        Option.casesOn (listGetOptK fs₂ idx) false fun f₂ =>
          let target := Bool.casesOn mir f₂ (revFastK f₂)
          Bool.casesOn (isRotEqFastK (mapNatGetK perm f₁) target) false (ih restIdx)) fs₁

/-- Check that the terminal face list matches the indexed archive graph. -/
noncomputable def checkArchLeafK (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx : Nat) (perm fmF : List Nat) (mir : Bool) : Bool :=
  List.casesOn P.holes
    (Option.casesOn (archGetAtK archDepth arch archIdx) false fun a =>
      Bool.casesOn (Nat.beq (listLenK perm 0) P.nv) false
        (Bool.casesOn (listNodupNatK perm) false
          (let nf := listLenK P.finals 0
           Bool.casesOn (Nat.beq nf (listLenK a 0)) false
             (Bool.casesOn (isPermOfRangeK fmF nf) false
               (checkFacesMapK perm a mir P.finals fmF)))))
    (fun _ _ => false)

/-! ## §5 Shared Unboxed Scans Over Finals & Holes -/

/-- Accumulate open face incidences at the selected vertex. -/
noncomputable def vCountHolesAuxK (v : Nat) (hs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun h _ ih acc =>
      let fb := Bool.casesOn (natContainsK v h) (ih acc) (ih (Nat.add acc 1))
      List.casesOn h fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c) (ih acc) (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun d r4 =>
      List.casesOn r4
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c)
              (Bool.casesOn (Nat.beq v d) (ih acc) (ih (Nat.add acc 1)))
              (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun e r5 =>
      List.casesOn r5
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c)
              (Bool.casesOn (Nat.beq v d)
                (Bool.casesOn (Nat.beq v e) (ih acc) (ih (Nat.add acc 1)))
                (ih (Nat.add acc 1)))
              (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun g r6 =>
      List.casesOn r6
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c)
              (Bool.casesOn (Nat.beq v d)
                (Bool.casesOn (Nat.beq v e)
                  (Bool.casesOn (Nat.beq v g) (ih acc) (ih (Nat.add acc 1)))
                  (ih (Nat.add acc 1)))
                (ih (Nat.add acc 1)))
              (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun _ _ => fb) hs

/-- Accumulate the face-score lower bounds of the given cycles. -/
noncomputable def faceSqSumAuxK (fs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (squanderFaceFastK (listLenK f 0)))
      List.casesOn f fb fun _ r1 =>
      List.casesOn r1 fb fun _ r2 =>
      List.casesOn r2 fb fun _ r3 =>
      List.casesOn r3 (ih acc) fun _ r4 =>
      List.casesOn r4 (ih (Nat.add acc 2058)) fun _ r5 =>
      List.casesOn r5 (ih (Nat.add acc 4819)) fun _ r6 =>
      List.casesOn r6 (ih (Nat.add acc 7120)) fun _ _ => fb) fs

/-- Accumulate closed-face incidences and score for one vertex. -/
noncomputable def singleVScanFinalsK (v : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat))
    (fun fsq t q r5 r6 => (fsq, t, q, r5, r6))
    (fun f _ ih fsq t q r5 r6 =>
      let fb :=
        let k := listLenK f 0
        let fsq' := Nat.add fsq (squanderFaceFastK k)
        Bool.casesOn (natContainsK v f) (ih fsq' t q r5 r6)
          (Bool.casesOn (Nat.beq k 3)
            (Bool.casesOn (Nat.beq k 4)
              (Bool.casesOn (Nat.beq k 5)
                (Bool.casesOn (Nat.beq k 6) (ih fsq' t q r5 r6) (ih fsq' t q r5 (Nat.add r6 1)))
                (ih fsq' t q (Nat.add r5 1) r6))
              (ih fsq' t (Nat.add q 1) r5 r6))
            (ih fsq' (Nat.add t 1) q r5 r6))
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c) (ih fsq t q r5 r6) (ih fsq (Nat.add t 1) q r5 r6))
            (ih fsq (Nat.add t 1) q r5 r6))
          (ih fsq (Nat.add t 1) q r5 r6))
      fun d r4 =>
      List.casesOn r4
        (let fsq' := Nat.add fsq 2058
         Bool.casesOn (Nat.beq v a)
           (Bool.casesOn (Nat.beq v b)
             (Bool.casesOn (Nat.beq v c)
               (Bool.casesOn (Nat.beq v d) (ih fsq' t q r5 r6) (ih fsq' t (Nat.add q 1) r5 r6))
               (ih fsq' t (Nat.add q 1) r5 r6))
             (ih fsq' t (Nat.add q 1) r5 r6))
           (ih fsq' t (Nat.add q 1) r5 r6))
      fun e r5l =>
      List.casesOn r5l
        (let fsq' := Nat.add fsq 4819
         Bool.casesOn (Nat.beq v a)
           (Bool.casesOn (Nat.beq v b)
             (Bool.casesOn (Nat.beq v c)
               (Bool.casesOn (Nat.beq v d)
                 (Bool.casesOn (Nat.beq v e) (ih fsq' t q r5 r6) (ih fsq' t q (Nat.add r5 1) r6))
                 (ih fsq' t q (Nat.add r5 1) r6))
               (ih fsq' t q (Nat.add r5 1) r6))
             (ih fsq' t q (Nat.add r5 1) r6))
           (ih fsq' t q (Nat.add r5 1) r6))
      fun g r6l =>
      List.casesOn r6l
        (let fsq' := Nat.add fsq 7120
         Bool.casesOn (Nat.beq v a)
           (Bool.casesOn (Nat.beq v b)
             (Bool.casesOn (Nat.beq v c)
               (Bool.casesOn (Nat.beq v d)
                 (Bool.casesOn (Nat.beq v e)
                   (Bool.casesOn (Nat.beq v g) (ih fsq' t q r5 r6) (ih fsq' t q r5 (Nat.add r6 1)))
                   (ih fsq' t q r5 (Nat.add r6 1)))
                 (ih fsq' t q r5 (Nat.add r6 1)))
               (ih fsq' t q r5 (Nat.add r6 1)))
             (ih fsq' t q r5 (Nat.add r6 1)))
           (ih fsq' t q r5 (Nat.add r6 1)))
      fun _ _ => fb) fs

/-- Accumulate the closed-face counts for the two selected vertices. -/
noncomputable def twoVScanFinalsK (u v : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ =>
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (fun fsq tu qu r5u r6u tv qv r5v r6v => (fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v))
    (fun f _ ih fsq tu qu r5u r6u tv qv r5v r6v =>
      let fb :=
        let k := listLenK f 0
        let fsq' := Nat.add fsq (squanderFaceFastK k)
        let bu := natContainsK u f
        let bv := natContainsK v f
        let tu' := Bool.casesOn bu tu (Bool.casesOn (Nat.beq k 3) tu (Nat.add tu 1))
        let qu' := Bool.casesOn bu qu (Bool.casesOn (Nat.beq k 4) qu (Nat.add qu 1))
        let r5u' := Bool.casesOn bu r5u (Bool.casesOn (Nat.beq k 5) r5u (Nat.add r5u 1))
        let r6u' := Bool.casesOn bu r6u (Bool.casesOn (Nat.beq k 6) r6u (Nat.add r6u 1))
        let tv' := Bool.casesOn bv tv (Bool.casesOn (Nat.beq k 3) tv (Nat.add tv 1))
        let qv' := Bool.casesOn bv qv (Bool.casesOn (Nat.beq k 4) qv (Nat.add qv 1))
        let r5v' := Bool.casesOn bv r5v (Bool.casesOn (Nat.beq k 5) r5v (Nat.add r5v 1))
        let r6v' := Bool.casesOn bv r6v (Bool.casesOn (Nat.beq k 6) r6v (Nat.add r6v 1))
        ih fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v'
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let tu' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) tu (Nat.add tu 1)) (Nat.add tu 1)) (Nat.add tu 1)
         let tv' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) tv (Nat.add tv 1)) (Nat.add tv 1)) (Nat.add tv 1)
         ih fsq tu' qu r5u r6u tv' qv r5v r6v)
      fun d r4 =>
      List.casesOn r4
        (let qu' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) (Bool.casesOn (Nat.beq u d) qu (Nat.add qu 1)) (Nat.add qu 1)) (Nat.add qu 1)) (Nat.add qu 1)
         let qv' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) (Bool.casesOn (Nat.beq v d) qv (Nat.add qv 1)) (Nat.add qv 1)) (Nat.add qv 1)) (Nat.add qv 1)
         ih (Nat.add fsq 2058) tu qu' r5u r6u tv qv' r5v r6v)
      fun e r5l =>
      List.casesOn r5l
        (let r5u' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) (Bool.casesOn (Nat.beq u d) (Bool.casesOn (Nat.beq u e) r5u (Nat.add r5u 1)) (Nat.add r5u 1)) (Nat.add r5u 1)) (Nat.add r5u 1)) (Nat.add r5u 1)
         let r5v' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) (Bool.casesOn (Nat.beq v d) (Bool.casesOn (Nat.beq v e) r5v (Nat.add r5v 1)) (Nat.add r5v 1)) (Nat.add r5v 1)) (Nat.add r5v 1)) (Nat.add r5v 1)
         ih (Nat.add fsq 4819) tu qu r5u' r6u tv qv r5v' r6v)
      fun g r6l =>
      List.casesOn r6l
        (let r6u' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) (Bool.casesOn (Nat.beq u d) (Bool.casesOn (Nat.beq u e) (Bool.casesOn (Nat.beq u g) r6u (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)
         let r6v' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) (Bool.casesOn (Nat.beq v d) (Bool.casesOn (Nat.beq v e) (Bool.casesOn (Nat.beq v g) r6v (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)
         ih (Nat.add fsq 7120) tu qu r5u r6u' tv qv r5v r6v')
      fun _ _ => fb) fs

/-- Count open incidences of two vertices while excluding a shared boundary. -/
noncomputable def pairVScanHolesK (u v : Nat) (hs : List (List Nat)) : Nat → Nat → Option (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat))
    (fun hu hv => some (hu, hv))
    (fun h _ ih hu hv =>
      Bool.casesOn (natContainsK u h)
        (Bool.casesOn (natContainsK v h) (ih hu hv) (ih hu (Nat.add hv 1)))
        (Bool.casesOn (natContainsK v h) (ih (Nat.add hu 1) hv) none)) hs

/-- Count closed incidences of two vertices while excluding a shared face. -/
noncomputable def pairVScanFinalsK (u v : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ =>
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (fun fsq tu qu r5u r6u tv qv r5v r6v => some (fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v))
    (fun f _ ih fsq tu qu r5u r6u tv qv r5v r6v =>
      let hu := natContainsK u f
      let hv := natContainsK v f
      Bool.casesOn hu
        (Bool.casesOn hv
          (let fb := ih (Nat.add fsq (squanderFaceFastK (listLenK f 0))) tu qu r5u r6u tv qv r5v r6v
           List.casesOn f fb fun _ r1 =>
           List.casesOn r1 fb fun _ r2 =>
           List.casesOn r2 fb fun _ r3 =>
           List.casesOn r3 (ih fsq tu qu r5u r6u tv qv r5v r6v) fun _ r4 =>
           List.casesOn r4 (ih (Nat.add fsq 2058) tu qu r5u r6u tv qv r5v r6v) fun _ r5 =>
           List.casesOn r5 (ih (Nat.add fsq 4819) tu qu r5u r6u tv qv r5v r6v) fun _ r6 =>
           List.casesOn r6 (ih (Nat.add fsq 7120) tu qu r5u r6u tv qv r5v r6v) fun _ _ => fb)
          (let fb :=
             let k := listLenK f 0
             let fsq' := Nat.add fsq (squanderFaceFastK k)
             Bool.casesOn (Nat.beq k 3)
               (Bool.casesOn (Nat.beq k 4)
                 (Bool.casesOn (Nat.beq k 5)
                   (Bool.casesOn (Nat.beq k 6) (ih fsq' tu qu r5u r6u tv qv r5v r6v) (ih fsq' tu qu r5u r6u tv qv r5v (Nat.add r6v 1)))
                   (ih fsq' tu qu r5u r6u tv qv (Nat.add r5v 1) r6v))
                 (ih fsq' tu qu r5u r6u tv (Nat.add qv 1) r5v r6v))
               (ih fsq' tu qu r5u r6u (Nat.add tv 1) qv r5v r6v)
           List.casesOn f fb fun _ r1 =>
           List.casesOn r1 fb fun _ r2 =>
           List.casesOn r2 fb fun _ r3 =>
           List.casesOn r3 (ih fsq tu qu r5u r6u (Nat.add tv 1) qv r5v r6v) fun _ r4 =>
           List.casesOn r4 (ih (Nat.add fsq 2058) tu qu r5u r6u tv (Nat.add qv 1) r5v r6v) fun _ r5 =>
           List.casesOn r5 (ih (Nat.add fsq 4819) tu qu r5u r6u tv qv (Nat.add r5v 1) r6v) fun _ r6 =>
           List.casesOn r6 (ih (Nat.add fsq 7120) tu qu r5u r6u tv qv r5v (Nat.add r6v 1)) fun _ _ => fb))
        (Bool.casesOn hv
          (let fb :=
             let k := listLenK f 0
             let fsq' := Nat.add fsq (squanderFaceFastK k)
             Bool.casesOn (Nat.beq k 3)
               (Bool.casesOn (Nat.beq k 4)
                 (Bool.casesOn (Nat.beq k 5)
                   (Bool.casesOn (Nat.beq k 6) (ih fsq' tu qu r5u r6u tv qv r5v r6v) (ih fsq' tu qu r5u (Nat.add r6u 1) tv qv r5v r6v))
                   (ih fsq' tu qu (Nat.add r5u 1) r6u tv qv r5v r6v))
                 (ih fsq' tu (Nat.add qu 1) r5u r6u tv qv r5v r6v))
               (ih fsq' (Nat.add tu 1) qu r5u r6u tv qv r5v r6v)
           List.casesOn f fb fun _ r1 =>
           List.casesOn r1 fb fun _ r2 =>
           List.casesOn r2 fb fun _ r3 =>
           List.casesOn r3 (ih fsq (Nat.add tu 1) qu r5u r6u tv qv r5v r6v) fun _ r4 =>
           List.casesOn r4 (ih (Nat.add fsq 2058) tu (Nat.add qu 1) r5u r6u tv qv r5v r6v) fun _ r5 =>
           List.casesOn r5 (ih (Nat.add fsq 4819) tu qu (Nat.add r5u 1) r6u tv qv r5v r6v) fun _ r6 =>
           List.casesOn r6 (ih (Nat.add fsq 7120) tu qu r5u (Nat.add r6u 1) tv qv r5v r6v) fun _ _ => fb)
          none)) fs

/-- Pack the incidence and adjacency information from the closed faces. -/
noncomputable def scanFinalsGmpK (fs : List (List Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat)
    (fun fsq acc => (fsq, acc))
    (fun f _ ih fsq acc =>
      let fb := ih (Nat.add fsq (squanderFaceFastK (listLenK f 0))) acc
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (ih fsq (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 16 a)))
          (Nat.shiftLeft 1 (Nat.mul 16 b))) (Nat.shiftLeft 1 (Nat.mul 16 c))))
      fun d r4 =>
      List.casesOn r4
        (let s := Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
          (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d)))
         ih (Nat.add fsq 2058) (Nat.add acc (Nat.shiftLeft s 4)))
      fun e r5 =>
      List.casesOn r5
        (let s := Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
          (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d)))
            (Nat.shiftLeft 1 (Nat.mul 16 e)))
         ih (Nat.add fsq 4819) (Nat.add acc (Nat.shiftLeft s 8)))
      fun g r6 =>
      List.casesOn r6
        (let s := Nat.add (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
            (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d))))
          (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 e)) (Nat.shiftLeft 1 (Nat.mul 16 g)))
         ih (Nat.add fsq 7120) (Nat.add acc (Nat.shiftLeft s 12)))
      fun _ _ => fb) fs

/-- Retrieve a sixteen-bit coefficient from the packed dual table. -/
@[inline] def getDual16K (tbl v : Nat) : Nat :=
  Nat.land (Nat.shiftRight tbl (Nat.mul 16 v)) 65535

/-- Read the successive four-bit entries of the packed word. -/
noncomputable def unpackNibbles4K (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih code => Nat.land code 15 :: ih (Nat.shiftRight code 4)) n

/-- Read the successive five-bit entries of the packed word. -/
noncomputable def unpackBits5K (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih code => Nat.land code 31 :: ih (Nat.shiftRight code 5)) n

/-- Retrieve the last contact index and accumulated face length from the contact list. -/
noncomputable def specInfoK (cs : List (Nat × Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat)
    (fun lastCi acc => (lastCi, acc))
    (fun p _ ih _ acc => ih p.1 (Nat.add (Nat.add acc p.2) 1)) cs

/-- Determine whether the peeling option leaves the designated color-one side open. -/
noncomputable def specC1OpenK (m : Nat) (sp : PeelSpec) : Bool :=
  List.casesOn sp.contacts
    (Bool.casesOn (Nat.beq sp.pClose 0) true (Bool.casesOn (Nat.beq m 2) true false))
    (fun p _ => Bool.casesOn (Nat.beq p.1 2) true (Bool.casesOn (Nat.beq p.2 0) true false))

/-! ## §6 TQ (`maxFace ≤ 4`) Weights, Pruners, & Main Loop -/

/-- Lower bound on the vertex score for the given incident-face type. -/
noncomputable def squanderVertexFastK (t q : Nat) : Nat :=
  Bool.casesOn (Nat.beq q 0)
    (Bool.casesOn (Nat.beq q 1)
      (Bool.casesOn (Nat.beq q 2)
        (Bool.casesOn (Nat.beq q 3)
          (Bool.casesOn (Nat.beq q 4) 15410 (Bool.casesOn (Nat.beq t 0) 15410 9696))
          (Bool.casesOn (Nat.beq t 1)
            (Bool.casesOn (Nat.beq t 0) (Bool.casesOn (Nat.beq t 2) 15410 12846) 6177)
            6176))
        (Bool.casesOn (Nat.beq t 2)
          (Bool.casesOn (Nat.beq t 3) (Bool.casesOn (Nat.beq t 1) 15410 6557) 8165)
          4116))
      (Bool.casesOn (Nat.beq t 3)
        (Bool.casesOn (Nat.beq t 4)
          (Bool.casesOn (Nat.beq t 2) (Bool.casesOn (Nat.beq t 5) 15410 11354) 7967)
          3655)
        3106))
    (Bool.casesOn (Nat.beq t 5)
      (Bool.casesOn (Nat.beq t 4)
        (Bool.casesOn (Nat.beq t 6) (Bool.casesOn (Nat.beq t 7) 15410 14493) 6854)
        3466)
      395)

/-- Vertex score lower bound for the tame graph of maximal face size seven. -/
noncomputable def squanderVertexS7FastK (t q r5 r6 : Nat) : Nat :=
  Bool.casesOn (Nat.beq r5 0) (squanderVertexS7Fast t q r5 r6)
    (Bool.casesOn (Nat.beq r6 0) (squanderVertexS7Fast t q r5 r6) (squanderVertexFastK t q))

/-- Minimize the vertex score bound over the admissible number of triangular faces. -/
noncomputable def minVWeightTQFastK (q minDeg : Nat) : Nat :=
  Bool.casesOn (Nat.beq q 0)
    (Bool.casesOn (Nat.beq q 1)
      (Bool.casesOn (Nat.beq q 2)
        (Bool.casesOn (Nat.beq q 3)
          15410
          (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 12846) 6176))
        (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 8165) 4116))
      (Bool.casesOn (Nat.ble minDeg 4)
        (Bool.casesOn (Nat.beq minDeg 5) (Bool.casesOn (Nat.beq minDeg 6) 15410 11354) 3655)
        3106))
    (Bool.casesOn (Nat.ble minDeg 5) (Bool.casesOn (Nat.beq minDeg 6) 14493 6854) 395)

/-- Lower bound on the weight forced by the vertex's present incidences. -/
noncomputable def minVertexWeightK (maxFace t q r5 r6 hOcc : Nat) (noMoreQuads : Bool) : Nat :=
  let deg0 := Nat.add (Nat.add (Nat.add t q) r5) r6
  let minDeg := Nat.add deg0 hOcc
  Bool.casesOn (Nat.ble 8 minDeg)
    (Bool.casesOn (Nat.beq hOcc 0)
      (Bool.casesOn (Nat.ble maxFace 4)
        (minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc noMoreQuads)
        (Bool.casesOn (Nat.beq r5 0)
          (minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc noMoreQuads)
          (Bool.casesOn (Nat.beq r6 0)
            (minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc noMoreQuads)
            (minVWeightTQFastK q minDeg))))
      (squanderVertexS7FastK t q r5 r6))
    15410

end Kepler.Graphs.StaticCert
