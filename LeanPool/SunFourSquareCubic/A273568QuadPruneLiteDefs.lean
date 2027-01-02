/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568BTree
public import LeanPool.SunFourSquareCubic.A273568Mark0
public import LeanPool.SunFourSquareCubic.A273568QuadSparse

/-! # Quad Prune Lite Defs -/

@[expose] public section

namespace Sun273568.Quad.Lite
open Geo Mark Sun273568.Field Sun273568.Quad

/-- The bitset of live four-prime positions, indexed by representative and cell. -/
abbrev QuadLayer := BTree Nat

/-- Index a pair of distinct ordered direction indices. -/
def pairIdx (a b : Nat) : Nat := b * (b - 1) / 2 + a

/-- Index the unordered pair after putting its two directions in order. -/
def sortPair (a b : Nat) : Nat :=
  if a < b then pairIdx a b else pairIdx b a

/-- The number of unordered pairs of distinct directions. -/
def qPairs (Q : Nat) : Nat := Q * (Q - 1) / 2

/-- The bit index for two pairs of projective directions. -/
def bitPos (Q d c f e : Nat) : Nat :=
  qPairs Q * pairIdx d c + pairIdx f e

/-- The rep at data for the quad prune lite defs construction. -/
def repAt (ix : Nat) : Vec := book0.reps[ix]?.getD (0, 0, 0)
/-- The dir3at data for the quad prune lite defs construction. -/
def dir3At (a : Nat) : Vec := dirs3[a]?.getD (0, 0, 0)
/-- The dir5at data for the quad prune lite defs construction. -/
def dir5At (b : Nat) : Vec := dirs5[b]?.getD (0, 0, 0)
/-- The dir at data for the quad prune lite defs construction. -/
def dirAt (D : List Vec) (i : Nat) : Vec := D[i]?.getD (0, 0, 0)

/-- Check the live at condition in the quad prune lite defs reduction. -/
def LiveAt (L : QuadLayer) (ix t Q d c f e : Nat) : Bool :=
  (L.get 9 (ix * 24 + t)).testBit (bitPos Q d c f e)

/-- Check the check bucket condition in the quad prune lite defs reduction. -/
def checkBucket (P Q a b : Nat) (L : QuadLayer) (ix : Nat) (rs : List Nat) : Bool :=
  rs.all fun r =>
    let t := r % 24
    let d := (r / 24) % P
    let f := r / (24 * P)
    let c := d + a
    let e := f + b
    decide (d < c) && decide (c < P) && decide (f < e) && decide (e < Q) &&
    LiveAt L ix t Q d c f e

/-- Check the check exceptions row condition in the quad prune lite defs reduction. -/
def checkExceptionsRow (P Q : Nat) (B : Exceptions) (L : QuadLayer) (ix : Nat) : Bool :=
  (List.range (P - 1)).all fun a0 =>
    (List.range (Q - 1)).all fun b0 =>
      checkBucket P Q (a0 + 1) (b0 + 1) L ix (bucket B (a0 + 1) (b0 + 1))

/-- Check the check initial condition in the quad prune lite defs reduction. -/
def checkInitial (P Q : Nat) (B : Vec → Exceptions) (L : QuadLayer) : Bool :=
  (List.range 12).all fun ix =>
    checkExceptionsRow P Q (B (repAt ix)) L ix

/-- A rotation and four packed maps on the direction indices. -/
structure MoveRec where
  /-- The index of the destination representative. -/
  yIdx : Nat
  /-- The index of the output direction. -/
  bIdx : Nat
  /-- The auxiliary direction used in the local check. -/
  c : Vec
  /-- The integer matrix implementing the rotation. -/
  mat : Mat
  /-- The packed direction images for the first index set. -/
  img0 : Nat
  /-- The packed direction images for the second index set. -/
  img1 : Nat
  /-- The packed direction images for the third index set. -/
  img2 : Nat
  /-- The packed direction images for the fourth index set. -/
  img3 : Nat

/-- The position-indexed tree of checked rotation records. -/
abbrev MoveTable := BTree MoveRec

/-- The numerical unpack img parameter for the quad prune lite defs construction. -/
def unpackImg (bits packed u : Nat) : Nat :=
  match bits with
  | 2 => (packed >>> (2 * u)) &&& 3
  | 3 => (packed >>> (3 * u)) &&& 7
  | _ => (packed >>> (5 * u)) &&& 31

/-- Check the check img condition in the quad prune lite defs reduction. -/
def checkImg (q : Int) (M : Mat) (r : Int) (Dr : List Vec) (bits packed : Nat) : Bool :=
  let len := Dr.length
  (List.range len).all fun u =>
    let img := unpackImg bits packed u
    decide (img < len) &&
    pushed q M [(r, dirAt Dr u)] (r, dirAt Dr img)

/-- The check injective go data for the quad prune lite defs construction. -/
def checkInjectiveGo (bits packed : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, u, mask =>
    let v := unpackImg bits packed u
    !mask.testBit v && checkInjectiveGo bits packed n (u + 1) (mask ||| (1 <<< v))

/-- Check the check injective condition in the quad prune lite defs reduction. -/
def checkInjective (len bits packed : Nat) : Bool :=
  checkInjectiveGo bits packed len 0 0

/-- The prime of data for the quad prune lite defs construction. -/
def primeOf (p q : Nat) : Nat → Nat
  | 0 => 3
  | 1 => 5
  | 2 => p
  | _ => q

/-- The dirs of data for the quad prune lite defs construction. -/
def dirsOf (D E : List Vec) : Nat → List Vec
  | 0 => dirs3
  | 1 => dirs5
  | 2 => D
  | _ => E

/-- Check the valid move condition in the quad prune lite defs reduction. -/
def validMove (p q : Nat) (D E : List Vec) (ix k l : Nat) (m : MoveRec) : Bool :=
  let qk : Int := (primeOf p q k : Int)
  let Dk := dirsOf D E k
  let d := dirAt Dk l
  let b := dirAt Dk m.bIdx
  decide (m.yIdx < 12) &&
  decide (m.bIdx < Dk.length) &&
  orth m.mat qk &&
  aligned qk m.mat.1 d && aligned qk m.mat.2.1 d && aligned qk m.mat.2.2 d &&
  (cut 11 (act m.mat (repAt ix)) == cut 11 (scale qk (repAt m.yIdx))) &&
  (cut 2 (act m.mat (0, 1, 1)) == cut 2 (scale qk (0, 1, 1))) &&
  (cut qk b == cut qk (act m.mat m.c)) &&
  (k == 0 || checkImg qk m.mat 3 dirs3 2 m.img0) &&
  (k == 1 || checkImg qk m.mat 5 dirs5 3 m.img1) &&
  (k == 2 || (checkImg qk m.mat p D 5 m.img2 && checkInjective D.length 5 m.img2)) &&
  (k == 3 || (checkImg qk m.mat q E 5 m.img3 && checkInjective E.length 5 m.img3))

/-- Check each indexed rotation and its action on the direction tables. -/
def validMoveTable (p q : Nat) (D E : List Vec) (mt : MoveTable) : Bool :=
  (List.range 12).all fun ix =>
    (List.range 4).all fun k =>
      let Dk := dirsOf D E k
      (List.range Dk.length).all fun l =>
        validMove p q D E ix k l (mt.get 11 (ix * 128 + k * 32 + l))

/-- Check the all off p condition in the quad prune lite defs reduction. -/
def allOffP (P Q : Nat) (mask bIdx qIdx : Nat) : Bool :=
  (List.range P).all fun g =>
    (g == bIdx) || !mask.testBit (qPairs Q * sortPair bIdx g + qIdx)

/-- Check the all off q condition in the quad prune lite defs reduction. -/
def allOffQ (Q : Nat) (mask bIdx pBase : Nat) : Bool :=
  (List.range Q).all fun g =>
    (g == bIdx) || !mask.testBit (pBase + sortPair bIdx g)

/-- Check the can cut condition in the quad prune lite defs reduction. -/
def canCut (P Q : Nat) (mt : MoveTable) (Lold : QuadLayer) (ix t d c f e kind : Nat) : Bool :=
  if !(d < c && c < P && f < e && e < Q) then false
  else if kind == 0 then
    let m := mt.get 11 (ix * 128 + (t % 4))
    let b' := (m.img1 >>> (3 * (t / 4))) &&& 7
    let t' := b' * 4 + m.bIdx
    let d' := (m.img2 >>> (5 * d)) &&& 31
    let c' := (m.img2 >>> (5 * c)) &&& 31
    let f' := (m.img3 >>> (5 * f)) &&& 31
    let e' := (m.img3 >>> (5 * e)) &&& 31
    !(Lold.get 9 (m.yIdx * 24 + t')).testBit (qPairs Q * sortPair d' c' + sortPair f' e')
  else if kind == 1 then
    let m := mt.get 11 (ix * 128 + 32 + (t / 4))
    let a' := (m.img0 >>> (2 * (t % 4))) &&& 3
    let t' := m.bIdx * 4 + a'
    let d' := (m.img2 >>> (5 * d)) &&& 31
    let c' := (m.img2 >>> (5 * c)) &&& 31
    let f' := (m.img3 >>> (5 * f)) &&& 31
    let e' := (m.img3 >>> (5 * e)) &&& 31
    !(Lold.get 9 (m.yIdx * 24 + t')).testBit (qPairs Q * sortPair d' c' + sortPair f' e')
  else if kind == 2 || kind == 3 then
    let l := if kind == 2 then d else c
    let m := mt.get 11 (ix * 128 + 64 + l)
    let a' := (m.img0 >>> (2 * (t % 4))) &&& 3
    let b' := (m.img1 >>> (3 * (t / 4))) &&& 7
    let t' := b' * 4 + a'
    let f' := (m.img3 >>> (5 * f)) &&& 31
    let e' := (m.img3 >>> (5 * e)) &&& 31
    let mask := Lold.get 9 (m.yIdx * 24 + t')
    allOffP P Q mask m.bIdx (sortPair f' e')
  else if kind == 4 || kind == 5 then
    let l := if kind == 4 then f else e
    let m := mt.get 11 (ix * 128 + 96 + l)
    let a' := (m.img0 >>> (2 * (t % 4))) &&& 3
    let b' := (m.img1 >>> (3 * (t / 4))) &&& 7
    let t' := b' * 4 + a'
    let d' := (m.img2 >>> (5 * d)) &&& 31
    let c' := (m.img2 >>> (5 * c)) &&& 31
    let mask := Lold.get 9 (m.yIdx * 24 + t')
    allOffQ Q mask m.bIdx (qPairs Q * sortPair d' c')
  else false

/-- Collect the bit positions certified for removal by a list of cuts. -/
def removedCell (P Q : Nat) (mt : MoveTable) (Lold : QuadLayer) (ix t : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs =>
    let d := v &&& 31
    let c := (v >>> 5) &&& 31
    let f := (v >>> 10) &&& 31
    let e := (v >>> 15) &&& 31
    let kind := v >>> 20
    (if canCut P Q mt Lold ix t d c f e kind then 1 <<< bitPos Q d c f e else 0) |||
      removedCell P Q mt Lold ix t vs

/-- Check that every old live position is preserved or covered by a valid cut. -/
def validCell (P Q : Nat) (mt : MoveTable) (Lold Lnew : QuadLayer) (ix t : Nat)
    (cuts : List Nat) : Bool :=
  let o := Lold.get 9 (ix * 24 + t)
  let n := Lnew.get 9 (ix * 24 + t)
  (o &&& (n ||| removedCell P Q mt Lold ix t cuts)) == o

lemma removedCell_append (P Q : Nat) (mt : MoveTable) (Lold : QuadLayer) (ix t : Nat)
    (a b : List Nat) :
    removedCell P Q mt Lold ix t (a ++ b) =
      removedCell P Q mt Lold ix t a ||| removedCell P Q mt Lold ix t b := by
  induction a with
  | nil => simp [removedCell]
  | cons v vs ih =>
    simp only [List.cons_append, removedCell, ih, Nat.or_assoc]

/-- Small cut lists grouped into a balanced tree for efficient kernel checks. -/
inductive CutBatch where
  | leaf (cuts : List Nat)
  | branch (left right : CutBatch)

/-- Read the ordered cuts from a balanced batch. -/
def CutBatch.toList : CutBatch → List Nat
  | .leaf cuts => cuts
  | .branch left right => left.toList ++ right.toList

/-- Evaluate each cut batch and combine their removed positions. -/
def removedBatch (P Q : Nat) (mt : MoveTable) (layer : QuadLayer) (ix t : Nat) : CutBatch → Nat
  | .leaf cuts => removedCell P Q mt layer ix t cuts
  | .branch left right =>
    removedBatch P Q mt layer ix t left ||| removedBatch P Q mt layer ix t right

theorem removedBatch_eq (P Q : Nat) (mt : MoveTable) (layer : QuadLayer) (ix t : Nat)
    (batch : CutBatch) :
    removedBatch P Q mt layer ix t batch = removedCell P Q mt layer ix t batch.toList := by
  induction batch with
  | leaf cuts => rfl
  | branch left right hl hr =>
    simp only [removedBatch, CutBatch.toList, removedCell_append, hl, hr]

theorem validCell_of_batch (P Q : Nat) (mt : MoveTable) (old next : QuadLayer) (ix t : Nat)
    (batch : CutBatch)
    (checked :
      ((old.get 9 (ix * 24 + t) &&&
        (next.get 9 (ix * 24 + t) ||| removedBatch P Q mt old ix t batch)) ==
        old.get 9 (ix * 24 + t)) = true) :
    validCell P Q mt old next ix t batch.toList = true := by
  simpa only [validCell, removedBatch_eq] using checked

/-- Check the cell transitions for one representative in a pruning round. -/
def validRepRound (P Q : Nat) (mt : MoveTable) (Lold Lnew : QuadLayer) (ix : Nat)
    (repCuts : List (List Nat)) : Bool :=
  (List.range 24).all fun t =>
    validCell P Q mt Lold Lnew ix t (repCuts[t]?.getD [])

/-- The round ok condition used in the quad prune lite defs argument. -/
def RoundOk (P Q : Nat) (mt : MoveTable) (Lold Lnew : QuadLayer) : Prop :=
  ∀ ix < 12, ∃ repCuts, validRepRound P Q mt Lold Lnew ix repCuts = true

end Sun273568.Quad.Lite
