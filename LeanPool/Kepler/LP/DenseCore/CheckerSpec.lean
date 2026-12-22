/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- DERIVED FROM: codegen/lp_densecore/gen_dense_core.py output (Wave 4a hot-loop v2); Wave 3A split: clean spec half
-- NOTE: `buildDenseCacheSpec` / `checkDenseLeafSpec` are the proof-facing specs; the public checker routes through CheckerKernel
-- NOTE: Unified zero-Mathlib pure-Init DenseCore checker v2 (128-bit BigNat PNTree8, bottom-up L8, bit-packed DenseGraphCache, linear autoCloseBounds)
module

/-!
  Kepler.Text.LP.DenseCore.Checker — Unified ZERO-Mathlib pure-Init kernel checker
  for ALL THREE Kepler 2.0 hLP fleets (`M3 S7` + `M2.5 S7` + `Mixed16 Track 2A`).

  Zero imports (pure Lean 4 Init). Wave 4a kernel hot-loop upgrades:
  1. 128-bit limb-aligned `BigNat` accumulator (`PNTree8`) replacing 3-level tree updates.
  2. Single-pass bit-packed `DenseGraphCache` (`Nat` bitmasks + packed `nodeIdxNat`/
     `edgeIdxNat`/`rawPairNat`, specialized 3/4/5-gon dart builder, direct face ranges).
  3. Non-recursive bottom-up MSB-first `L8` (`take8`/`take64`, zero `Option` allocation).
  4. Non-recursive 2-level `decodeDenseFam` + hoisted per-row `mult * selP` coefficients.
  5. Contiguous linear `shiftRight 128` `autoCloseBounds` sweep with inline `ln` subtraction.
-/


@[expose] public section


namespace Kepler.Text.LP.DenseCore.Core

/-! ## §1 Pure-Init Bit Helpers & Precision Selector -/

/-- Test whether the indexed bit is set in the mask. -/
@[inline] noncomputable def bitTest (mask i : Nat) : Bool :=
  !Nat.beq (Nat.land mask (Nat.shiftLeft 1 i)) 0

/-- Set the indexed bit of a natural-number mask. -/
@[inline] noncomputable def setBit (mask i : Nat) : Nat :=
  Nat.lor mask (Nat.shiftLeft 1 i)

/-- Clear one bit in a 32-slot mask. -/
@[inline] noncomputable def clearBit32 (mask v : Nat) : Nat :=
  Nat.land mask (Nat.xor 4294967295 (Nat.shiftLeft 1 v))

/-- Select a coefficient word for the requested precision. -/
@[inline] noncomputable def selP (p v3 v4 v5 v6 v7 : Nat) : Nat :=
  if Nat.beq p 3 then v3
  else if Nat.beq p 4 then v4
  else if Nat.beq p 5 then v5
  else if Nat.beq p 6 then v6
  else v7

/-- Encode a pair of vertex labels as a lookup index. -/
@[inline] def pairKey (u v : Nat) : Nat :=
  Nat.add u (Nat.mul 32 v)

/-- Order the endpoints to represent an undirected edge. -/
@[inline] noncomputable def canonPair (d : Nat × Nat) : Nat × Nat :=
  if Nat.ble d.1 d.2 then d else (d.2, d.1)

/-- Reverse the orientation of the dart. -/
@[inline] noncomputable def oppDart (d : Nat × Nat) : Nat × Nat := (d.2, d.1)

/-- Test equality of ordered endpoint pairs. -/
@[inline] noncomputable def pairEq (a b : Nat × Nat) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

/-- Test equality of endpoint pairs as undirected edges. -/
@[inline] noncomputable def uPairEq (a b : Nat × Nat) : Bool :=
  (Nat.beq a.1 b.1 && Nat.beq a.2 b.2) || (Nat.beq a.1 b.2 && Nat.beq a.2 b.1)

/-! ## §2 128-Bit Limb-Aligned `BigNat` Accumulator (`PNTree8`, 512 × 128-bit slots) -/

/-- Mask selecting the low 128 bits of one packed coefficient slot. -/
def PN_MASK : Nat := 340282366920938463463374607431768211455
/-- Exclusive upper bound for values stored in a 128-bit coefficient slot. -/
def PN_LIMIT : Nat := 340282366920938463463374607431768211456

/-- Packed positive and negative coefficient rows with separate total magnitudes. -/
structure PNTree8 where
  /-- Packed positive coefficient magnitudes. -/
  accP : Nat
  /-- Packed negative coefficient magnitudes. -/
  accN : Nat
  /-- Sum of positive magnitudes before subtraction. -/
  totP : Nat
  /-- Sum of negative magnitudes before subtraction. -/
  totN : Nat

/-- Coefficient accumulator with all slots and totals zero. -/
noncomputable def PNTree8.e : PNTree8 := ⟨0, 0, 0, 0⟩

/-- Add a positive coefficient to the indexed slot and update the positive total. -/
@[inline] noncomputable def PNTree8.addP (k d : Nat) (t : PNTree8) : PNTree8 :=
  ⟨Nat.add t.accP (Nat.shiftLeft d (Nat.shiftLeft k 7)), t.accN, Nat.add t.totP d, t.totN⟩

/-- Add a negative coefficient's magnitude and update the negative total. -/
@[inline] noncomputable def PNTree8.addN (k d : Nat) (t : PNTree8) : PNTree8 :=
  ⟨t.accP, Nat.add t.accN (Nat.shiftLeft d (Nat.shiftLeft k 7)), t.totP, Nat.add t.totN d⟩

/-- Read the positive and negative magnitudes at one coefficient index. -/
@[inline] noncomputable def PNTree8.get3 (k : Nat) (t : PNTree8) : Nat × Nat :=
  let sh := Nat.shiftLeft k 7
  (Nat.land (Nat.shiftRight t.accP sh) PN_MASK, Nat.land (Nat.shiftRight t.accN sh) PN_MASK)

/-- Add the same magnitude at each slot in the supplied list. -/
noncomputable def addAccList : List Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, acc, tot => (acc, tot)
  | k :: ks, d, acc, tot =>
      addAccList ks d (Nat.add acc (Nat.shiftLeft d (Nat.shiftLeft k 7))) (Nat.add tot d)

/-- Add a positive coefficient to every listed slot. -/
@[inline] noncomputable def addPList (ks : List Nat) (d : Nat) (t : PNTree8) : PNTree8 :=
  let pr := addAccList ks d t.accP t.totP
  ⟨pr.1, t.accN, pr.2, t.totN⟩

/-- Add the same negative coefficient magnitude to every listed slot. -/
@[inline] noncomputable def addNList (ks : List Nat) (d : Nat) (t : PNTree8) : PNTree8 :=
  let pr := addAccList ks d t.accN t.totN
  ⟨t.accP, pr.1, t.totP, pr.2⟩

/-! ## §3 Non-Recursive Bottom-Up Base-8 Lookup Tree (`L8`) -/

/-- Eight-way tree for indexing the certificate's fixed-depth lookup tables. -/
inductive L8 (α : Type) where
  | e : L8 α
  | l (v : α) : L8 α
  | n (c0 c1 c2 c3 c4 c5 c6 c7 : L8 α) : L8 α

/-- Pack the first eight entries and return the remaining list. -/
noncomputable def L8.take8 {α : Type} : List α → L8 α × List α
  | [] => (.e, [])
  | [a0] => (.n (.l a0) .e .e .e .e .e .e .e, [])
  | [a0, a1] => (.n (.l a0) (.l a1) .e .e .e .e .e .e, [])
  | [a0, a1, a2] => (.n (.l a0) (.l a1) (.l a2) .e .e .e .e .e, [])
  | [a0, a1, a2, a3] => (.n (.l a0) (.l a1) (.l a2) (.l a3) .e .e .e .e, [])
  | [a0, a1, a2, a3, a4] => (.n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) .e .e .e, [])
  | [a0, a1, a2, a3, a4, a5] => (.n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) .e .e, [])
  | [a0, a1, a2, a3, a4, a5, a6] => (.n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) .e, [])
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      (.n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7), rest)

/-- Pack the first 64 entries into eight-entry blocks and return the remainder. -/
noncomputable def L8.take64 {α : Type} (xs : List α) : L8 α × List α :=
  match xs with
  | [] => (.e, [])
  | _ =>
    let (c0, r0) := take8 xs
    match r0 with
    | [] => (.n c0 .e .e .e .e .e .e .e, [])
    | _ =>
      let (c1, r1) := take8 r0
      match r1 with
      | [] => (.n c0 c1 .e .e .e .e .e .e, [])
      | _ =>
        let (c2, r2) := take8 r1
        match r2 with
        | [] => (.n c0 c1 c2 .e .e .e .e .e, [])
        | _ =>
          let (c3, r3) := take8 r2
          match r3 with
          | [] => (.n c0 c1 c2 c3 .e .e .e .e, [])
          | _ =>
            let (c4, r4) := take8 r3
            match r4 with
            | [] => (.n c0 c1 c2 c3 c4 .e .e .e, [])
            | _ =>
              let (c5, r5) := take8 r4
              match r5 with
              | [] => (.n c0 c1 c2 c3 c4 c5 .e .e, [])
              | _ =>
                let (c6, r6) := take8 r5
                match r6 with
                | [] => (.n c0 c1 c2 c3 c4 c5 c6 .e, [])
                | _ =>
                  let (c7, r7) := take8 r6
                  (.n c0 c1 c2 c3 c4 c5 c6 c7, r7)

/-- Construct a lookup tree from an ordered list at the requested depth. -/
noncomputable def L8.ofList {α : Type} (d : Nat) (l : List α) : L8 α :=
  match d with
  | 2 => (take64 l).1
  | 3 =>
      match l with
      | [] => .e
      | _ =>
        let (c0, r0) := take64 l
        match r0 with
        | [] => .n c0 .e .e .e .e .e .e .e
        | _ =>
          let (c1, r1) := take64 r0
          match r1 with
          | [] => .n c0 c1 .e .e .e .e .e .e
          | _ =>
            let (c2, r2) := take64 r1
            match r2 with
            | [] => .n c0 c1 c2 .e .e .e .e .e
            | _ =>
              let (c3, r3) := take64 r2
              match r3 with
              | [] => .n c0 c1 c2 c3 .e .e .e .e
              | _ =>
                let (c4, r4) := take64 r3
                match r4 with
                | [] => .n c0 c1 c2 c3 c4 .e .e .e
                | _ =>
                  let (c5, r5) := take64 r4
                  match r5 with
                  | [] => .n c0 c1 c2 c3 c4 c5 .e .e
                  | _ =>
                    let (c6, r6) := take64 r5
                    match r6 with
                    | [] => .n c0 c1 c2 c3 c4 c5 c6 .e
                    | _ =>
                      let (c7, _) := take64 r6
                      .n c0 c1 c2 c3 c4 c5 c6 c7
  | _ => .e

/-- Read one entry of an eight-way node or return the supplied default. -/
@[inline] noncomputable def L8.get1D {α : Type} (i : Nat) (defv : α) : L8 α → α
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match (match i with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
        | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) with
      | .l v => v
      | _ => defv
  | _ => defv

/-- Use two successive eight-way indices to retrieve an entry. -/
@[inline] noncomputable def L8.get2D {α : Type} (i1 i2 : Nat) (defv : α) : L8 α → α
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      (match i1 with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
        | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7).get1D i2 defv
  | _ => defv

/-- Decode an index at the supplied depth and read the corresponding entry. -/
@[inline] noncomputable def L8.getD {α : Type} (d k : Nat) (defv : α) (t : L8 α) : α :=
  match d with
  | 2 => t.get2D (Nat.shiftRight k 3) (Nat.land k 7) defv
  | 3 =>
      match t with
      | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
          let i1 := Nat.land (Nat.shiftRight k 3) 7
          let i2 := Nat.land k 7
          (match Nat.shiftRight k 6 with
            | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
            | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7).get2D i1 i2 defv
      | _ => defv
  | _ => defv

/-! ## §4 Pure-Init Face-Split State (`DenseFaceState`, mirrors `M25.PathState` field-for-field) -/

/-- Rotate the face cycle forward by one vertex. -/
noncomputable def rot1 : List Nat → List Nat
  | [] => []
  | x :: t => t ++ [x]

/-- Pair each vertex in the cycle with its successor. -/
noncomputable def listPairs (f : List Nat) : List (Nat × Nat) := f.zip (rot1 f)

/-- Remove duplicate vertex labels while retaining their last occurrences. -/
noncomputable def elementsGo : List Nat → List Nat
  | [] => []
  | x :: t => if t.contains x then elementsGo t else x :: elementsGo t

/-- List the distinct vertices appearing on the face boundaries. -/
noncomputable def elementsOfFaces (faces : List (List Nat)) : List Nat :=
  elementsGo faces.flatten

/-- Test whether the oriented pair occurs in the dart list. -/
noncomputable def inDarts (ds : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ds.any (fun p => pairEq p d)

/-- Test whether the pair occurs in the pair list. -/
noncomputable def inPairs (ps : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ps.any (fun p => uPairEq p d)

/-- List the oriented edges along the face cycles. -/
noncomputable def listOfDartsCore (L : List (List Nat)) : List (Nat × Nat) :=
  (L.map listPairs).flatten

/-- Rotate the boundary by the supplied index modulo its length. -/
noncomputable def u2rotLCore (l : List Nat) (k : Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
      let m := Nat.mod k l.length
      l.drop m ++ l.take m

/-- Read the first index of the dart, offset by the starting index. -/
noncomputable def idxOfDartAux (d : Nat × Nat) : Nat → List (Nat × Nat) → Nat
  | i, [] => i
  | i, x :: xs => if pairEq x d then i else idxOfDartAux d (Nat.add i 1) xs

/-- Return the boundary darts of the face containing the given dart. -/
noncomputable def findFaceDartsCore (L : List (List Nat)) (d : Nat × Nat) : List (Nat × Nat) :=
  listPairs ((L.find? fun l => inDarts (listPairs l) d).getD [])

/-- Read the predecessor of an entry in its cyclic list. -/
noncomputable def prevElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  if !inDarts s x then x
  else
    let i := idxOfDartAux x 0 s
    if Nat.beq i 0 then s.getLastD x else s.getD (Nat.sub i 1) x

/-- Read the successor of an entry in its cyclic list. -/
noncomputable def nextElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  let i := idxOfDartAux x 0 s
  if Nat.beq i (Nat.sub s.length 1) then s.headD x else s.getD (Nat.add i 1) x

/-- Read the successor of the given dart in its incident face. -/
noncomputable def fListCore (L : List (List Nat)) (d : Nat × Nat) : Nat × Nat :=
  nextElCore (findFaceDartsCore L d) d

/-- Cut the incident face along the diagonal determined by the dart. -/
noncomputable def u2splitFacesAtCore : List (List Nat) → Nat × Nat → List (List Nat)
  | [], _ => []
  | f :: rest, d =>
      let prs := listPairs f
      if inDarts prs d then
        let rf0 := u2rotLCore f (idxOfDartAux d 0 prs)
        let rf := rf0.getLastD 0 :: rf0.dropLast
        if Nat.ble rf.length 3 then rf :: rest
        else rf.take 3 :: (rf.headD 0 :: rf.drop 2) :: rest
      else f :: u2splitFacesAtCore rest d

/-- Mark the face or faces produced by the cut as new. -/
noncomputable def splitOldFlagsCore : List (List Nat) → List Bool → Nat × Nat → List Bool
  | [], _, _ => []
  | f :: rest, b :: bs, d =>
      let prs := listPairs f
      if inDarts prs d then
        if Nat.ble f.length 3 then false :: bs
        else false :: false :: bs
      else b :: splitOldFlagsCore rest bs d
  | _, [], _ => []

/-- Faces and diagonal constraints after graph splitting. -/
structure DenseFaceState where
  /-- Boundary cycles in their current split order. -/
  faces     : List (List Nat)
  /-- Flags recording the old faces in face-list order. -/
  oldFlags  : List Bool
  /-- Pairs of vertices carrying a flat edge constraint. -/
  flatEdges : List (Nat × Nat)
  /-- Pairs of vertices carrying a superflat edge constraint. -/
  supEdges  : List (Nat × Nat)
  /-- Pairs with a distance lower bound of three. -/
  ge3Pairs  : List (Nat × Nat)
  /-- Pairs with a distance lower bound of the square root of eight. -/
  geS8Pairs : List (Nat × Nat)
  /-- Quadrilaterals recorded in the type-two and type-three split branches. -/
  quad23s   : List (Nat × Nat × Nat × Nat)

/-- Initial face state with every face original and no added edge constraints. -/
noncomputable def DenseFaceState.root (faces : List (List Nat)) : DenseFaceState :=
  ⟨faces, faces.map (fun _ => true), [], [], [], [], []⟩

/-- Encode a pair as ordinary, flat or superflat using the current split constraints. -/
noncomputable def edgeClass (fs : DenseFaceState) (d : Nat × Nat) : Nat :=
  if inPairs fs.supEdges d then 2
  else if inPairs fs.flatEdges d then 1
  else 0

/-- Check whether the dart belongs to a face unchanged by splitting. -/
noncomputable def isOldFaceAtDart (fs : DenseFaceState) (d : Nat × Nat) : Bool :=
  let rec
    /-- Walk the face and old-flag lists together until the specified dart is found. -/
    go : List (List Nat) → List Bool → Bool
    | [], _ => false
    | f :: fs', b :: bs => if inDarts (listPairs f) d then b else go fs' bs
    | _, [] => false
  go fs.faces fs.oldFlags

/-- Test whether the given pair is the diagonal of a type-two or type-three quadrilateral split. -/
noncomputable def isQuad23Diag (fs : DenseFaceState) (d : Nat × Nat) : Bool :=
  fs.quad23s.any (fun q => uPairEq (q.1, q.2.2.1) d)

/-- Test whether the two darts form the distinguished corner of a quadrilateral split. -/
noncomputable def isQuad23Apex (fs : DenseFaceState) (d nextD : Nat × Nat) : Bool :=
  fs.quad23s.any (fun q =>
    (pairEq d (q.2.1, q.2.2.1) && pairEq nextD (q.2.2.1, q.1)) ||
    (pairEq d (q.2.2.2, q.1) && pairEq nextD (q.1, q.2.2.1)))

/-- Recognize an ordinary-edge quadrilateral with both diagonals at least three. -/
noncomputable def isQuad4Face (fs : DenseFaceState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      Nat.beq (edgeClass fs (a, b)) 0 &&
      Nat.beq (edgeClass fs (b, c)) 0 &&
      Nat.beq (edgeClass fs (c, e)) 0 &&
      Nat.beq (edgeClass fs (e, a)) 0 &&
      inPairs fs.ge3Pairs (a, c) &&
      inPairs fs.ge3Pairs (b, e)
  | _ => false

/-- Recognize the quadrilateral left by the specified one-diagonal pentagon branch. -/
noncomputable def isPent1Face (fs : DenseFaceState) (d prevD nextD : Nat × Nat) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      inPairs fs.geS8Pairs (a, c) &&
      inPairs fs.geS8Pairs (b, e) &&
      Nat.beq (edgeClass fs prevD) 0 &&
      Nat.beq (edgeClass fs d) 0 &&
      Nat.beq (edgeClass fs nextD) 1 &&
      Nat.beq (edgeClass fs (nextD.2, prevD.1)) 0
  | _ => false

/-- Recognize a pentagon with ordinary edges and diagonals at least the square root of eight. -/
noncomputable def isPent0Face (fs : DenseFaceState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e, g] =>
      Nat.beq (edgeClass fs (a, b)) 0 &&
      Nat.beq (edgeClass fs (b, c)) 0 &&
      Nat.beq (edgeClass fs (c, e)) 0 &&
      Nat.beq (edgeClass fs (e, g)) 0 &&
      Nat.beq (edgeClass fs (g, a)) 0 &&
      inPairs fs.geS8Pairs (a, c) &&
      inPairs fs.geS8Pairs (b, e) &&
      inPairs fs.geS8Pairs (c, g) &&
      inPairs fs.geS8Pairs (e, a) &&
      inPairs fs.geS8Pairs (g, b)
  | _ => false

/-- Apply the quadrilateral branch's face update and distance constraints. -/
noncomputable def DenseFaceState.stepQuad (fs : DenseFaceState) (v0 v1 v2 v3 kid : Nat) : DenseFaceState :=
  match kid with
  | 0 => { fs with
      faces := u2splitFacesAtCore fs.faces (v1, v2)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: fs.flatEdges }
  | 1 => { fs with
      faces := u2splitFacesAtCore fs.faces (v0, v1)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      flatEdges := (v1, v3) :: fs.flatEdges }
  | 2 => { fs with
      faces := u2splitFacesAtCore fs.faces (v1, v2)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      supEdges := (v0, v2) :: fs.supEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: fs.geS8Pairs
      quad23s := (v0, v1, v2, v3) :: fs.quad23s }
  | 3 => { fs with
      faces := u2splitFacesAtCore fs.faces (v0, v1)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      supEdges := (v1, v3) :: fs.supEdges
      geS8Pairs := (v1, v3) :: (v0, v2) :: fs.geS8Pairs
      quad23s := (v3, v0, v1, v2) :: fs.quad23s }
  | _ => { fs with
      ge3Pairs := (v0, v2) :: (v1, v3) :: fs.ge3Pairs
      geS8Pairs := (v0, v2) :: (v1, v3) :: fs.geS8Pairs }

/-- Apply the pentagon branch's face update and distance constraints. -/
noncomputable def DenseFaceState.stepPent (fs : DenseFaceState) (v0 v1 v2 v3 v4 kid : Nat) : DenseFaceState :=
  match kid with
  | 0 => { fs with
      geS8Pairs := (v0, v2) :: (v1, v3) :: (v2, v4) :: (v3, v0) :: (v4, v1) :: fs.geS8Pairs }
  | 1 => { fs with
      faces := u2splitFacesAtCore fs.faces (v1, v2)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: fs.flatEdges
      geS8Pairs := (v2, v4) :: (v3, v0) :: fs.geS8Pairs }
  | 2 => { fs with
      faces := u2splitFacesAtCore fs.faces (v2, v3)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v2, v3)
      flatEdges := (v1, v3) :: fs.flatEdges
      geS8Pairs := (v3, v0) :: (v4, v1) :: fs.geS8Pairs }
  | 3 => { fs with
      faces := u2splitFacesAtCore fs.faces (v3, v4)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v3, v4)
      flatEdges := (v2, v4) :: fs.flatEdges
      geS8Pairs := (v4, v1) :: (v0, v2) :: fs.geS8Pairs }
  | 4 => { fs with
      faces := u2splitFacesAtCore fs.faces (v4, v0)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v4, v0)
      flatEdges := (v3, v0) :: fs.flatEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: fs.geS8Pairs }
  | 5 => { fs with
      faces := u2splitFacesAtCore fs.faces (v0, v1)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      flatEdges := (v4, v1) :: fs.flatEdges
      geS8Pairs := (v1, v3) :: (v2, v4) :: fs.geS8Pairs }
  | 6 =>
      let f1 := u2splitFacesAtCore fs.faces (v1, v2)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      { fs with
        faces := u2splitFacesAtCore f1 (v3, v4)
        oldFlags := splitOldFlagsCore f1 o1 (v3, v4)
        flatEdges := (v0, v2) :: (v2, v4) :: fs.flatEdges }
  | 7 =>
      let f1 := u2splitFacesAtCore fs.faces (v2, v3)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v2, v3)
      { fs with
        faces := u2splitFacesAtCore f1 (v4, v0)
        oldFlags := splitOldFlagsCore f1 o1 (v4, v0)
        flatEdges := (v1, v3) :: (v3, v0) :: fs.flatEdges }
  | 8 =>
      let f1 := u2splitFacesAtCore fs.faces (v3, v4)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v3, v4)
      { fs with
        faces := u2splitFacesAtCore f1 (v0, v1)
        oldFlags := splitOldFlagsCore f1 o1 (v0, v1)
        flatEdges := (v2, v4) :: (v4, v1) :: fs.flatEdges }
  | 9 =>
      let f1 := u2splitFacesAtCore fs.faces (v4, v0)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v4, v0)
      { fs with
        faces := u2splitFacesAtCore f1 (v1, v2)
        oldFlags := splitOldFlagsCore f1 o1 (v1, v2)
        flatEdges := (v3, v0) :: (v0, v2) :: fs.flatEdges }
  | _ =>
      let f1 := u2splitFacesAtCore fs.faces (v0, v1)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      { fs with
        faces := u2splitFacesAtCore f1 (v2, v3)
        oldFlags := splitOldFlagsCore f1 o1 (v2, v3)
        flatEdges := (v4, v1) :: (v1, v3) :: fs.flatEdges }

/-- Check dart order and unchanged face status for a quadrilateral split. -/
noncomputable def checkQuadNode (fs : DenseFaceState) (v0 v1 v2 v3 : Nat) : Bool :=
  let L := fs.faces
  let ds := listOfDartsCore L
  let f01 := findFaceDartsCore L (v0, v1)
  let f12 := findFaceDartsCore L (v1, v2)
  let f30 := findFaceDartsCore L (v3, v0)
  inDarts ds (v0, v1) && inDarts ds (v1, v2) && inDarts ds (v2, v3) && inDarts ds (v3, v0) &&
  Nat.beq f12.length 4 && Nat.beq f01.length 4 &&
  pairEq (prevElCore f12 (v1, v2)) (v0, v1) &&
  pairEq (prevElCore f01 (v0, v1)) (v3, v0) &&
  pairEq (prevElCore f30 (v3, v0)) (v2, v3) &&
  pairEq (fListCore L (v1, v2)) (v2, v3) &&
  pairEq (fListCore L (v0, v1)) (v1, v2) &&
  isOldFaceAtDart fs (v1, v2) &&
  isOldFaceAtDart fs (v0, v1) &&
  isOldFaceAtDart fs (v2, v3) &&
  isOldFaceAtDart fs (v3, v0)

/-- Check that the first cut exposes the four-cycle for the second pentagon cut. -/
noncomputable def checkPentCut2 (L : List (List Nat)) (d1 d2 p1 p2 p3 : Nat × Nat) : Bool :=
  let L1 := u2splitFacesAtCore L d1
  let f2 := findFaceDartsCore L1 d2
  let fp1 := findFaceDartsCore L1 p1
  let fp2 := findFaceDartsCore L1 p2
  inDarts (listOfDartsCore L1) d2 &&
  Nat.beq f2.length 4 &&
  pairEq (prevElCore f2 d2) p1 &&
  pairEq (prevElCore fp1 p1) p2 &&
  pairEq (prevElCore fp2 p2) p3

/-- Check dart order and the recorded secondary cuts for a pentagon split. -/
noncomputable def checkPentNode (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat) : Bool :=
  let L := fs.faces
  let ds := listOfDartsCore L
  let f01 := findFaceDartsCore L (v0, v1)
  let f12 := findFaceDartsCore L (v1, v2)
  let f23 := findFaceDartsCore L (v2, v3)
  let f34 := findFaceDartsCore L (v3, v4)
  let f40 := findFaceDartsCore L (v4, v0)
  inDarts ds (v0, v1) && inDarts ds (v1, v2) && inDarts ds (v2, v3) &&
  inDarts ds (v3, v4) && inDarts ds (v4, v0) &&
  Nat.beq f12.length 5 && Nat.beq f23.length 5 && Nat.beq f34.length 5 &&
  Nat.beq f40.length 5 && Nat.beq f01.length 5 &&
  pairEq (prevElCore f12 (v1, v2)) (v0, v1) &&
  pairEq (prevElCore f01 (v0, v1)) (v4, v0) &&
  pairEq (prevElCore f40 (v4, v0)) (v3, v4) &&
  pairEq (prevElCore f34 (v3, v4)) (v2, v3) &&
  pairEq (prevElCore f23 (v2, v3)) (v1, v2) &&
  checkPentCut2 L (v1, v2) (v3, v4) (v2, v3) (v0, v2) (v4, v0) &&
  checkPentCut2 L (v2, v3) (v4, v0) (v3, v4) (v1, v3) (v0, v1) &&
  checkPentCut2 L (v3, v4) (v0, v1) (v4, v0) (v2, v4) (v1, v2) &&
  checkPentCut2 L (v4, v0) (v1, v2) (v0, v1) (v3, v0) (v2, v3) &&
  checkPentCut2 L (v0, v1) (v2, v3) (v1, v2) (v4, v1) (v3, v4) &&
  isOldFaceAtDart fs (v0, v1) && isOldFaceAtDart fs (v1, v2) &&
  isOldFaceAtDart fs (v2, v3) && isOldFaceAtDart fs (v3, v4) &&
  isOldFaceAtDart fs (v4, v0)

/-! ## §5 8-Bitmask Dynamic State (`DenseDynState`, O(1) Guards & Updates) -/

/-- Bit masks recording the bounds introduced along the current proof branch. -/
structure DenseDynState where
  /-- Bit mask of entries with vertex radius at least 2.18. -/
  ynGe218  : Nat
  /-- Bit mask of entries with vertex radius at most 2.18. -/
  ynLe218  : Nat
  /-- Bit mask of entries with vertex radius at least 2.36. -/
  ynGe236  : Nat
  /-- Bit mask of entries with vertex radius at most 2.36. -/
  ynLe236  : Nat
  /-- Bit mask of entries with edge length at least 2.25. -/
  yeGe225  : Nat
  /-- Bit mask of entries with edge length at most 2.25. -/
  yeLe225  : Nat
  /-- Bit mask of triangles classified as large. -/
  triBig   : Nat
  /-- Bit mask of triangles classified as small. -/
  triSmall : Nat

/-- Dynamic bound state with none of its refinement bits set. -/
noncomputable def DenseDynState.empty : DenseDynState := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Check that all refinement masks are clear. -/
noncomputable def DenseDynState.isEmpty (s : DenseDynState) : Bool :=
  Nat.beq s.ynGe218 0 && Nat.beq s.ynLe218 0 &&
  Nat.beq s.ynGe236 0 && Nat.beq s.ynLe236 0 &&
  Nat.beq s.yeGe225 0 && Nat.beq s.yeLe225 0 &&
  Nat.beq s.triBig 0 && Nat.beq s.triSmall 0

/-- Record the vertex radius lower bound 2.18 in the branch state. -/
noncomputable def DenseDynState.addYnGe218 (s : DenseDynState) (v : Nat) : DenseDynState :=
  { s with ynGe218 := setBit s.ynGe218 v }

/-- Record the vertex radius upper bound 2.18 in the branch state. -/
noncomputable def DenseDynState.addYnLe218 (s : DenseDynState) (v : Nat) : DenseDynState :=
  { s with ynLe218 := setBit s.ynLe218 v, ynLe236 := setBit s.ynLe236 v }

/-- Record the vertex radius upper bound 2.36 in the branch state. -/
noncomputable def DenseDynState.addYnLe236 (s : DenseDynState) (v : Nat) : DenseDynState :=
  { s with ynLe236 := setBit s.ynLe236 v }

/-- Record the vertex radius lower bound 2.36 in the branch state. -/
noncomputable def DenseDynState.addYnGe236 (s : DenseDynState) (v : Nat) : DenseDynState :=
  { s with ynGe236 := setBit s.ynGe236 v, ynGe218 := setBit s.ynGe218 v }

/-- Record the edge length lower bound 2.25 in the branch state. -/
noncomputable def DenseDynState.addYeGe225 (s : DenseDynState) (ei : Nat) : DenseDynState :=
  { s with yeGe225 := setBit s.yeGe225 ei }

/-- Record the edge length upper bound 2.25 in the branch state. -/
noncomputable def DenseDynState.addYeLe225 (s : DenseDynState) (ei : Nat) : DenseDynState :=
  { s with yeLe225 := setBit s.yeLe225 ei }

/-- Set the bit for a triangle in the large-edge branch. -/
noncomputable def DenseDynState.addTriBig (s : DenseDynState) (fi : Nat) : DenseDynState :=
  { s with triBig := setBit s.triBig fi }

/-- Set the small-triangle bit and tighten its three edge upper bounds. -/
noncomputable def DenseDynState.addTriSmall (s : DenseDynState) (fi e01 e12 e20 : Nat) : DenseDynState :=
  { s with
    triSmall := setBit s.triSmall fi
    yeLe225 := setBit (setBit (setBit s.yeLe225 e01) e12) e20 }

/-- Cap all vertex lengths at 2.36 and the remaining vertices at 2.18. -/
noncomputable def DenseDynState.addMid (s : DenseDynState) (elemMask vi vj : Nat) : DenseDynState :=
  let others := clearBit32 (clearBit32 elemMask vi) vj
  { s with
    ynLe236 := Nat.lor s.ynLe236 elemMask
    ynLe218 := Nat.lor s.ynLe218 others }

/-- Cap every vertex other than the selected one at 2.18. -/
noncomputable def DenseDynState.addHigh (s : DenseDynState) (elemMask vi : Nat) : DenseDynState :=
  let others := clearBit32 elemMask vi
  { s with
    ynLe218 := Nat.lor s.ynLe218 others
    ynLe236 := Nat.lor s.ynLe236 others }

/-! ## §6 Shared `DenseGraphCache` (Single-Pass Bit-Packed Precomputation) -/

/-- Oriented edge with its face index and boundary neighbors. -/
structure RawDart where
  /-- Starting and ending vertices of the oriented dart. -/
  d      : Nat × Nat
  /-- Index of the oriented dart. -/
  di     : Nat
  /-- Index of the incident face. -/
  fi     : Nat
  /-- Length of the face boundary cycle. -/
  flen   : Nat
  /-- Next oriented dart in the face cycle. -/
  nextD  : Nat × Nat
  /-- Previous oriented dart in the face cycle. -/
  prevD  : Nat × Nat
  /-- Index of the next dart on the face boundary. -/
  nextDi : Nat
  /-- Index of the previous dart on the face boundary. -/
  prevDi : Nat

/-- Fallback dart entry for an absent index in a packed table. -/
noncomputable def defaultRawDart : RawDart := ⟨(0, 0), 0, 0, 0, (0, 0), (0, 0), 0, 0⟩

/-- Variable indices for the linear rows at a graph vertex. -/
structure DenseNodeInfo where
  /-- Vertex label in the face lists. -/
  v         : Nat
  /-- Linear-program variable for the radius at this vertex. -/
  ynId      : Nat
  /-- Linear-program variable for the cutoff value at this vertex. -/
  lnId      : Nat
  /-- Linear-program variable for the radial weight at this vertex. -/
  rhoId     : Nat
  /-- Azimuth variable indices of the incident darts. -/
  azimIds   : List Nat
  /-- Weighted azimuth variable indices of the incident darts. -/
  rhazimIds : List Nat

/-- Fallback record for an absent node entry in the graph index. -/
noncomputable def defaultNodeInfo : DenseNodeInfo := ⟨0, 0, 0, 0, [], []⟩

/-- Variable indices and flags for the linear rows at a graph face. -/
structure DenseFaceInfo where
  /-- Length of the face boundary cycle. -/
  flen      : Nat
  /-- Whether the incident face is marked old in the splitting history. -/
  isOld     : Bool
  /-- Linear-program variable for the solid angle of this face. -/
  solId     : Nat
  /-- Linear-program variable for the score of this face. -/
  tauId     : Nat
  /-- Azimuth variable indices of the incident darts. -/
  azimIds   : List Nat
  /-- Weighted azimuth variable indices of the incident darts. -/
  rhazimIds : List Nat

/-- Fallback record for an absent face entry in the graph index. -/
noncomputable def defaultFaceInfo : DenseFaceInfo := ⟨0, false, 0, 0, [], []⟩

/-- Variables and edge classes in the local configuration of a dart. -/
structure DenseDartInfo where
  /-- Starting and ending vertices of the oriented dart. -/
  d        : Nat × Nat
  /-- Index of the incident face. -/
  fi       : Nat
  /-- Length of the face boundary cycle. -/
  flen     : Nat
  /-- Whether the incident face is marked old in the splitting history. -/
  isOld    : Bool
  /-- Vertex index at position 1 in the local configuration. -/
  v1       : Nat
  /-- Linear-program variable for edge-length slot 1. -/
  y1Id     : Nat
  /-- Linear-program variable for edge-length slot 2. -/
  y2Id     : Nat
  /-- Linear-program variable for edge-length slot 3. -/
  y3Id     : Nat
  /-- Linear-program variable for edge-length slot 5. -/
  y5Id     : Nat
  /-- Linear-program variable for edge-length slot 6. -/
  y6Id     : Nat
  /-- The edge class for edge-length slot 5. -/
  e5Cls    : Nat
  /-- The edge class for edge-length slot 6. -/
  e6Cls    : Nat
  /-- Linear-program variable for the azimuth. -/
  azId     : Nat
  /-- Linear-program variable for the weighted azimuth. -/
  rhId     : Nat
  /-- Whether the splitting path requires diagonal length at least the square root of eight. -/
  diagGeS8 : Bool

/-- Fallback record for an absent dart entry in the graph index. -/
noncomputable def defaultDartInfo : DenseDartInfo := ⟨(0, 0), 0, 0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩

/-- Variable indices and graph flags for a dart on a face of size 3. -/
structure DenseD3Info where
  /-- Index of the incident face. -/
  fi           : Nat
  /-- Whether the incident face is marked old in the splitting history. -/
  isOld        : Bool
  /-- Vertex index at position 1 in the local configuration. -/
  v1           : Nat
  /-- Vertex index at position 2 in the local configuration. -/
  v2           : Nat
  /-- Vertex index at position 3 in the local configuration. -/
  v3           : Nat
  /-- Linear-program variable for edge-length slot 1. -/
  y1Id         : Nat
  /-- Linear-program variable for edge-length slot 2. -/
  y2Id         : Nat
  /-- Linear-program variable for edge-length slot 3. -/
  y3Id         : Nat
  /-- Linear-program variable for edge-length slot 4. -/
  y4Id         : Nat
  /-- Linear-program variable for edge-length slot 5. -/
  y5Id         : Nat
  /-- Linear-program variable for edge-length slot 6. -/
  y6Id         : Nat
  /-- The graph edge index for edge-length slot 4. -/
  e4i          : Nat
  /-- The graph edge index for edge-length slot 5. -/
  e5i          : Nat
  /-- The graph edge index for edge-length slot 6. -/
  e6i          : Nat
  /-- The edge class for edge-length slot 4. -/
  e4Cls        : Nat
  /-- The edge class for edge-length slot 5. -/
  e5Cls        : Nat
  /-- The edge class for edge-length slot 6. -/
  e6Cls        : Nat
  /-- Linear-program variable for the azimuth at slot 1. -/
  az1Id        : Nat
  /-- Linear-program variable for the azimuth at slot 2. -/
  az2Id        : Nat
  /-- Linear-program variable for the azimuth at slot 3. -/
  az3Id        : Nat
  /-- Linear-program variable for the weighted azimuth at slot 1. -/
  rh1Id        : Nat
  /-- Linear-program variable for the weighted azimuth at slot 2. -/
  rh2Id        : Nat
  /-- Linear-program variable for the weighted azimuth at slot 3. -/
  rh3Id        : Nat
  /-- Linear-program variable for the solid angle of this face. -/
  solId        : Nat
  /-- Linear-program variable for the score of this face. -/
  tauId        : Nat
  /-- Linear-program variable at length position y₂ of the opposite successor dart. -/
  oppNextY2Id  : Nat
  /-- Linear-program variable at length position y₆ of the opposite successor dart. -/
  oppNextY6Id  : Nat
  /-- Azimuth variable index for the opposite successor dart. -/
  oppNextAzId  : Nat
  /-- Length variable y₅ at the distinguished corner of the quadrilateral split. -/
  yapexY5Id    : Nat
  /-- Length variable y₆ at the distinguished corner of the quadrilateral split. -/
  yapexY6Id    : Nat
  /-- Whether this dart represents a recorded quadrilateral split diagonal. -/
  isQuad23Diag : Bool
  /-- Whether the successor pair of darts forms a recorded split corner. -/
  isQuad23Apex : Bool

/-- Fallback record for an absent d3 entry in the graph index. -/
noncomputable def defaultD3Info : DenseD3Info :=
  ⟨0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, false⟩

/-- Variable indices and graph flags for a dart on a face of size 4. -/
structure DenseD4Info where
  /-- Index of the incident face. -/
  fi       : Nat
  /-- Whether the incident face is marked old in the splitting history. -/
  isOld    : Bool
  /-- Linear-program variable for edge-length slot 1. -/
  y1Id     : Nat
  /-- Linear-program variable for edge-length slot 2. -/
  y2Id     : Nat
  /-- Linear-program variable for edge-length slot 3. -/
  y3Id     : Nat
  /-- Linear-program variable for edge-length slot 5. -/
  y5Id     : Nat
  /-- Linear-program variable for edge-length slot 6. -/
  y6Id     : Nat
  /-- Linear-program variable for edge-length slot 5 at the previous dart. -/
  y5PrevId : Nat
  /-- Linear-program variable for edge-length slot 6 at the previous dart. -/
  y6PrevId : Nat
  /-- Linear-program variable for edge-length slot 5 at the next dart. -/
  y5NextId : Nat
  /-- Linear-program variable for edge-length slot 6 at the next dart. -/
  y6NextId : Nat
  /-- Linear-program variable for the azimuth. -/
  azId     : Nat
  /-- Linear-program variable for the score of this face. -/
  tauId    : Nat
  /-- The edge class for edge-length slot 5. -/
  e5Cls    : Nat
  /-- The edge class for edge-length slot 6. -/
  e6Cls    : Nat
  /-- Whether the splitting path requires diagonal length at least three. -/
  diagGe3  : Bool
  /-- Whether the splitting path requires diagonal length at least the square root of eight. -/
  diagGeS8 : Bool
  /-- Whether the quadrilateral lies in the branch with both diagonals at least three. -/
  isQuad4  : Bool
  /-- Whether the quadrilateral is the recorded remnant of a pentagon split. -/
  isPent1  : Bool

/-- Fallback record for an absent d4 entry in the graph index. -/
noncomputable def defaultD4Info : DenseD4Info :=
  ⟨0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, false, false⟩

/-- Variable indices and graph flags for a dart on a face of size 5. -/
structure DenseD5Info where
  /-- Index of the incident face. -/
  fi      : Nat
  /-- Whether the incident face is marked old in the splitting history. -/
  isOld   : Bool
  /-- Linear-program variable for the score of this face. -/
  tauId   : Nat
  /-- Whether the pentagon is in the branch with all five diagonals at least √8. -/
  isPent0 : Bool

/-- Fallback record for an absent d5 entry in the graph index. -/
noncomputable def defaultD5Info : DenseD5Info := ⟨0, false, 0, false⟩

/-- Variable indices and graph flags for a dart on a face of size 6. -/
structure DenseD6Info where
  /-- Index of the incident face. -/
  fi    : Nat
  /-- Whether the incident face is marked old in the splitting history. -/
  isOld : Bool
  /-- Linear-program variable for the score of this face. -/
  tauId : Nat

/-- Fallback record for an absent d6 entry in the graph index. -/
noncomputable def defaultD6Info : DenseD6Info := ⟨0, false, 0⟩

/-- Indexed graph and variable data reused across linear-programming steps. -/
structure DenseGraphCache where
  /-- Number of vertices in the element list. -/
  nE           : Nat
  /-- Number of undirected edges. -/
  nEd          : Nat
  /-- Number of faces. -/
  nF           : Nat
  /-- Number of oriented darts. -/
  nD           : Nat
  /-- Number of darts belonging to triangular faces. -/
  nD3          : Nat
  /-- Number of darts belonging to quadrilateral faces. -/
  nD4          : Nat
  /-- Number of darts belonging to pentagonal faces. -/
  nD5          : Nat
  /-- Number of darts belonging to hexagonal faces. -/
  nD6          : Nat
  /-- Number of variables in the indexed linear program. -/
  nVars        : Nat
  /-- First variable index reserved for linear cutoff entries. -/
  baseLn       : Nat
  /-- First variable index reserved for radial weight entries. -/
  baseRho      : Nat
  /-- First variable index reserved for edge length entries. -/
  baseYe       : Nat
  /-- First variable index reserved for solid angle entries. -/
  baseSol      : Nat
  /-- First variable index reserved for face score entries. -/
  baseTau      : Nat
  /-- First variable index reserved for azimuth entries. -/
  baseAz       : Nat
  /-- First variable index reserved for weighted azimuth entries. -/
  baseRh       : Nat
  /-- Bit mask of vertices present in the graph. -/
  elemMask     : Nat
  /-- Vertices present in the graph, in the order used by the checker. -/
  elems        : List Nat
  /-- Undirected graph edges represented by pairs of vertex indices. -/
  edges        : List (Nat × Nat)
  /-- Edge classes in the order used by the linear program. -/
  edgeClasses  : List Nat
  /-- Packed pairs of endpoints for the oriented darts. -/
  rawPairNat   : Nat
  /-- Packed lookup from dart endpoint pairs to edge indices. -/
  edgeIdxNat   : Nat
  /-- Indexed vertex information for the linear program. -/
  nodeInfoTree : L8 DenseNodeInfo
  /-- Indexed face information for the linear program. -/
  faceInfoTree : L8 DenseFaceInfo
  /-- Indexed oriented-dart information for the linear program. -/
  dartInfoTree : L8 DenseDartInfo
  /-- Indexed data for darts incident to faces of size 3. -/
  dk3Tree      : L8 DenseD3Info
  /-- Indexed data for darts incident to faces of size 4. -/
  dk4Tree      : L8 DenseD4Info
  /-- Indexed data for darts incident to faces of size 5. -/
  dk5Tree      : L8 DenseD5Info
  /-- Indexed data for darts incident to faces of size 6. -/
  dk6Tree      : L8 DenseD6Info

/-- Check the face-size and vertex-label bounds of the dense representation. -/
noncomputable def facesBoundOk (faces : List (List Nat)) : Bool :=
  Nat.blt faces.length 32 &&
  faces.all (fun f => Nat.blt 0 f.length && f.all (fun x => Nat.blt x 32))

/-- Check that no oriented dart occurs twice using a bit mask of seen darts. -/
noncomputable def checkNodupDartsNat : List RawDart → Nat → Bool
  | [], _ => true
  | rd :: rds, seen =>
      let b := Nat.shiftLeft 1 (pairKey rd.d.1 rd.d.2)
      if !Nat.beq (Nat.land seen b) 0 then false
      else checkNodupDartsNat rds (Nat.lor seen b)

/-- Assign indices and cyclic neighbors to the oriented darts of one face. -/
noncomputable def buildRawDartsFace (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    List RawDart :=
  match prs with
  | [] => []
  | first :: _ =>
      let last := prs.getLastD first
      let lastDi := Nat.sub (Nat.add startIdx flen) 1
      let rec
        /-- Build each indexed dart with its cyclic neighbors and advance the previous-dart state. -/
        go (prev : Nat × Nat) (prevDi di : Nat) : List (Nat × Nat) → List RawDart
        | [] => []
        | [d] => [⟨d, di, fi, flen, first, prev, startIdx, prevDi⟩]
        | d :: nxt :: rest =>
            let nextDi := Nat.add di 1
            ⟨d, di, fi, flen, nxt, prev, nextDi, prevDi⟩ :: go d di nextDi (nxt :: rest)
      go last lastDi startIdx prs

/-- Index the oriented darts across all face boundary cycles. -/
noncomputable def buildRawDartsAll : Nat → Nat → List (List Nat) → List RawDart
  | _, _, [] => []
  | fi, di, [a, b, c] :: fs =>
      let di1 := Nat.add di 1
      let di2 := Nat.add di 2
      ⟨(a, b), di, fi, 3, (b, c), (c, a), di1, di2⟩ ::
      ⟨(b, c), di1, fi, 3, (c, a), (a, b), di2, di⟩ ::
      ⟨(c, a), di2, fi, 3, (a, b), (b, c), di, di1⟩ ::
      buildRawDartsAll (Nat.add fi 1) (Nat.add di 3) fs
  | fi, di, [a, b, c, d] :: fs =>
      let di1 := Nat.add di 1
      let di2 := Nat.add di 2
      let di3 := Nat.add di 3
      ⟨(a, b), di, fi, 4, (b, c), (d, a), di1, di3⟩ ::
      ⟨(b, c), di1, fi, 4, (c, d), (a, b), di2, di⟩ ::
      ⟨(c, d), di2, fi, 4, (d, a), (b, c), di3, di1⟩ ::
      ⟨(d, a), di3, fi, 4, (a, b), (c, d), di, di2⟩ ::
      buildRawDartsAll (Nat.add fi 1) (Nat.add di 4) fs
  | fi, di, [a, b, c, d, e] :: fs =>
      let di1 := Nat.add di 1
      let di2 := Nat.add di 2
      let di3 := Nat.add di 3
      let di4 := Nat.add di 4
      ⟨(a, b), di, fi, 5, (b, c), (e, a), di1, di4⟩ ::
      ⟨(b, c), di1, fi, 5, (c, d), (a, b), di2, di⟩ ::
      ⟨(c, d), di2, fi, 5, (d, e), (b, c), di3, di1⟩ ::
      ⟨(d, e), di3, fi, 5, (e, a), (c, d), di4, di2⟩ ::
      ⟨(e, a), di4, fi, 5, (a, b), (d, e), di, di3⟩ ::
      buildRawDartsAll (Nat.add fi 1) (Nat.add di 5) fs
  | fi, di, f :: fs =>
      let prs := listPairs f
      let rds := buildRawDartsFace fi f.length prs di
      rds ++ buildRawDartsAll (Nat.add fi 1) (Nat.add di prs.length) fs

/-- Accumulate distinct vertices using the packed mask of labels already seen. -/
noncomputable def elementsGoFast : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | x :: xs, seen, acc =>
      let b := Nat.shiftLeft 1 x
      if !Nat.beq (Nat.land seen b) 0 then elementsGoFast xs seen acc
      else elementsGoFast xs (Nat.lor seen b) (x :: acc)

/-- Flatten the boundary cycles in reverse order onto the accumulator. -/
noncomputable def flattenRev : List (List Nat) → List Nat → List Nat
  | [], acc => acc
  | f :: fs, acc => flattenRev fs (f.reverseAux acc)

/-- List face vertices in the same last-occurrence order using a bit mask. -/
noncomputable def elementsOfFacesFast (faces : List (List Nat)) : List Nat :=
  elementsGoFast (flattenRev faces []) 0 []

/-- Enumerate undirected edges and build their lookup by canonical vertex pair. -/
noncomputable def dedupEdgesAndIdx : List RawDart → Nat → Nat → Nat → List (Nat × Nat) × Nat × Nat
  | [], _, ei, idxNat => ([], ei, idxNat)
  | rd :: rds, seen, ei, idxNat =>
      let e := canonPair rd.d
      let k := pairKey e.1 e.2
      let b := Nat.shiftLeft 1 k
      if !Nat.beq (Nat.land seen b) 0 then
        dedupEdgesAndIdx rds seen ei idxNat
      else
        let v := Nat.add ei 1
        let idx1 := Nat.lor idxNat (Nat.shiftLeft v (Nat.shiftLeft k 3))
        let k2 := pairKey e.2 e.1
        let idx2 := Nat.lor idx1 (Nat.shiftLeft v (Nat.shiftLeft k2 3))
        let res := dedupEdgesAndIdx rds (Nat.lor seen b) v idx2
        (e :: res.1, res.2.1, res.2.2)

/-- Build the vertex lookup and mask of vertices appearing in the graph. -/
noncomputable def buildNodeIdxAndMask : Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], idxNat, m => (idxNat, m)
  | ni, v :: vs, idxNat, m =>
      buildNodeIdxAndMask (Nat.add ni 1) vs
        (Nat.lor idxNat (Nat.shiftLeft ni (Nat.shiftLeft v 3)))
        (setBit m v)

/-- Encode a list of vertex pairs as a membership mask. -/
noncomputable def buildPairListMask : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | p :: ps, m =>
      if Nat.blt p.1 32 && Nat.blt p.2 32 then
        let m1 := setBit m (pairKey p.1 p.2)
        buildPairListMask ps (setBit m1 (pairKey p.2 p.1))
      else buildPairListMask ps m

/-- Pack Boolean flags as a natural-number bit mask. -/
noncomputable def buildBoolMask : Nat → List Bool → Nat → Nat
  | _, [], m => m
  | i, b :: bs, m =>
      buildBoolMask (Nat.add i 1) bs (if b then setBit m i else m)

/-- Pack the two endpoint labels of an oriented dart into one word. -/
@[inline] noncomputable def packRawDart (rd : RawDart) : Nat :=
  Nat.add 1
    (Nat.add (Nat.shiftLeft rd.di 1)
      (Nat.add (Nat.shiftLeft rd.fi 8)
        (Nat.add (Nat.shiftLeft rd.flen 13)
          (Nat.add (Nat.shiftLeft rd.nextD.2 20)
                   (Nat.shiftLeft rd.prevD.1 25)))))

/-- Pack the oriented endpoint words in dart-index order. -/
noncomputable def buildRawPairNat : List RawDart → Nat → Nat
  | [], acc => acc
  | rd :: rds, acc =>
      let sh := Nat.shiftLeft (pairKey rd.d.1 rd.d.2) 5
      buildRawPairNat rds (Nat.add acc (Nat.shiftLeft (packRawDart rd) sh))

/-- Read the packed pair of endpoints at one dart index. -/
@[inline] def getRawPairWord (rawPairNat u v : Nat) : Nat :=
  Nat.land (Nat.shiftRight rawPairNat (Nat.shiftLeft (pairKey u v) 5)) 4294967295

/-- Add a common coefficient to the indicated range of slots. -/
noncomputable def rangeAdd (base : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => base :: rangeAdd (Nat.add base 1) k

/-- Build the indexed face records for the row checker. -/
noncomputable def buildFaceInfosAux (oldMask baseSol baseTau baseAz baseRh : Nat) :
    Nat → Nat → List (List Nat) → List DenseFaceInfo
  | _, _, [] => []
  | fi, di, f :: fs =>
      let fl := f.length
      let isOld := bitTest oldMask fi
      let az0 := Nat.add baseAz di
      let rh0 := Nat.add baseRh di
      let azs :=
        match fl with
        | 3 => [az0, Nat.add az0 1, Nat.add az0 2]
        | 4 => [az0, Nat.add az0 1, Nat.add az0 2, Nat.add az0 3]
        | 5 => [az0, Nat.add az0 1, Nat.add az0 2, Nat.add az0 3, Nat.add az0 4]
        | _ => rangeAdd az0 fl
      let rhs :=
        match fl with
        | 3 => [rh0, Nat.add rh0 1, Nat.add rh0 2]
        | 4 => [rh0, Nat.add rh0 1, Nat.add rh0 2, Nat.add rh0 3]
        | 5 => [rh0, Nat.add rh0 1, Nat.add rh0 2, Nat.add rh0 3, Nat.add rh0 4]
        | _ => rangeAdd rh0 fl
      ⟨fl, isOld, Nat.add baseSol fi, Nat.add baseTau fi, azs, rhs⟩ ::
        buildFaceInfosAux oldMask baseSol baseTau baseAz baseRh (Nat.add fi 1) (Nat.add di fl) fs

/-- Collect incoming and outgoing oriented darts at one vertex. -/
noncomputable def collectNodeDarts (v baseAz baseRh : Nat) : List RawDart → List Nat × List Nat
  | [] => ([], [])
  | rd :: rds =>
      let pr := collectNodeDarts v baseAz baseRh rds
      if Nat.beq rd.d.1 v then
        (Nat.add baseAz rd.di :: pr.1, Nat.add baseRh rd.di :: pr.2)
      else pr

/-- Build the indexed vertex records from the incident darts. -/
noncomputable def buildNodeInfosAux (rawDarts : List RawDart) (baseLn baseRho baseAz baseRh : Nat) :
    Nat → List Nat → List DenseNodeInfo
  | _, [] => []
  | ni, v :: vs =>
      let pr := collectNodeDarts v baseAz baseRh rawDarts
      ⟨v, ni, Nat.add baseLn ni, Nat.add baseRho ni, pr.1, pr.2⟩ ::
        buildNodeInfosAux rawDarts baseLn baseRho baseAz baseRh (Nat.add ni 1) vs

/-- Pack the accepted face state, darts, vertices, and undirected-edge index into the
lookup tables used by the dense LP checker. -/
noncomputable abbrev assembleDenseCache (fs : DenseFaceState) (rawDarts : List RawDart)
    (elems : List Nat) (edRes : List (Nat × Nat) × Nat × Nat) : DenseGraphCache :=
  let edges := edRes.1
  let nEd := edRes.2.1
  let edgeIdxNat := edRes.2.2
  let nE := elems.length
  let nF := fs.faces.length
  let nD := rawDarts.length
  let baseLn := nE
  let baseRho := Nat.add baseLn nE
  let baseYe := Nat.add baseRho nE
  let baseSol := Nat.add baseYe nEd
  let baseTau := Nat.add baseSol nF
  let baseAz := Nat.add baseTau nF
  let baseRh := Nat.add baseAz nD
  let nVars := Nat.add baseRh nD
  let nmRes := buildNodeIdxAndMask 0 elems 0 0
  let nodeIdxNat := nmRes.1
  let elemMask := nmRes.2
  let rawPairNat := buildRawPairNat rawDarts 0
  let oldMask := buildBoolMask 0 fs.oldFlags 0
  let supMask := buildPairListMask fs.supEdges 0
  let flatMask := buildPairListMask fs.flatEdges 0
  let ge3Mask := buildPairListMask fs.ge3Pairs 0
  let geS8Mask := buildPairListMask fs.geS8Pairs 0
  let hasEdgeCls := !Nat.beq supMask 0 || !Nat.beq flatMask 0
  let hasGeS8 := !Nat.beq geS8Mask 0
  let hasGe3 := !Nat.beq ge3Mask 0
  let hasQuad23 := !fs.quad23s.isEmpty
  let faceTree := L8.ofList 2 fs.faces
  let ynOf (v : Nat) : Nat := Nat.land (Nat.shiftRight nodeIdxNat (Nat.shiftLeft v 3)) 255
  let eiOf (d : Nat × Nat) : Nat :=
    Nat.sub (Nat.land (Nat.shiftRight edgeIdxNat (Nat.shiftLeft (pairKey d.1 d.2) 3)) 255) 1
  let yeOf (d : Nat × Nat) : Nat := Nat.add baseYe (eiOf d)
  let eClsOf (d : Nat × Nat) : Nat :=
    if !hasEdgeCls then 0
    else
      let k := pairKey d.1 d.2
      if bitTest supMask k then 2
      else if bitTest flatMask k then 1
      else 0
  let edgeClasses :=
    if !hasEdgeCls then edges.map (fun _ => 0)
    else edges.map eClsOf
  let nodeInfos : List DenseNodeInfo :=
    buildNodeInfosAux rawDarts baseLn baseRho baseAz baseRh 0 elems
  let faceInfos : List DenseFaceInfo :=
    buildFaceInfosAux oldMask baseSol baseTau baseAz baseRh 0 0 fs.faces
  let dartInfos : List DenseDartInfo :=
    rawDarts.map (fun rd =>
      ⟨rd.d, rd.fi, rd.flen, bitTest oldMask rd.fi, rd.d.1,
       ynOf rd.d.1, ynOf rd.d.2, ynOf rd.prevD.1,
       yeOf rd.prevD, yeOf rd.d,
       eClsOf rd.prevD, eClsOf rd.d,
       Nat.add baseAz rd.di, Nat.add baseRh rd.di,
       if hasGeS8 then bitTest geS8Mask (pairKey rd.d.2 rd.prevD.1) else false⟩)
  let d3Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 3)
  let d4Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 4)
  let d5Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 5)
  let d6Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 6)
  let d3Infos : List DenseD3Info :=
    d3Raws.map (fun rd =>
      let e4i := eiOf rd.nextD
      let e5i := eiOf rd.prevD
      let e6i := eiOf rd.d
      let oppW := getRawPairWord rawPairNat rd.d.2 rd.d.1
      let oppNextV2 := Nat.land (Nat.shiftRight oppW 20) 31
      let oppNextD := (rd.d.1, oppNextV2)
      let oppNextW := getRawPairWord rawPairNat oppNextD.1 oppNextD.2
      let oppNextDi := Nat.land (Nat.shiftRight oppNextW 1) 127
      let oppNxtW := getRawPairWord rawPairNat rd.nextD.2 rd.nextD.1
      let yapexV1 := Nat.land (Nat.shiftRight oppNxtW 25) 31
      let yapexD2 := (yapexV1, rd.nextD.2)
      let yapexW := getRawPairWord rawPairNat yapexD2.1 yapexD2.2
      let yapexPrevV1 := Nat.land (Nat.shiftRight yapexW 25) 31
      ⟨rd.fi, bitTest oldMask rd.fi,
       rd.d.1, rd.d.2, rd.prevD.1,
       ynOf rd.d.1, ynOf rd.d.2, ynOf rd.prevD.1,
       Nat.add baseYe e4i, Nat.add baseYe e5i, Nat.add baseYe e6i,
       e4i, e5i, e6i,
       eClsOf rd.nextD, eClsOf rd.prevD, eClsOf rd.d,
       Nat.add baseAz rd.di, Nat.add baseAz rd.nextDi, Nat.add baseAz rd.prevDi,
       Nat.add baseRh rd.di, Nat.add baseRh rd.nextDi, Nat.add baseRh rd.prevDi,
       Nat.add baseSol rd.fi, Nat.add baseTau rd.fi,
       ynOf oppNextV2, yeOf oppNextD, Nat.add baseAz oppNextDi,
       yeOf (yapexPrevV1, yapexV1), yeOf yapexD2,
       if hasQuad23 then isQuad23Diag fs rd.d else false,
       if hasQuad23 then isQuad23Apex fs rd.d rd.nextD else false⟩)
  let d4Infos : List DenseD4Info :=
    d4Raws.map (fun rd =>
      let prevW := getRawPairWord rawPairNat rd.prevD.1 rd.prevD.2
      let prevPrevV1 := Nat.land (Nat.shiftRight prevW 25) 31
      let nextW := getRawPairWord rawPairNat rd.nextD.1 rd.nextD.2
      let nextPrevV1 := Nat.land (Nat.shiftRight nextW 25) 31
      let f := faceTree.getD 2 rd.fi []
      ⟨rd.fi, bitTest oldMask rd.fi,
       ynOf rd.d.1, ynOf rd.d.2, ynOf rd.prevD.1,
       yeOf rd.prevD, yeOf rd.d,
       yeOf (prevPrevV1, rd.prevD.1), yeOf rd.prevD,
       yeOf (nextPrevV1, rd.nextD.1), yeOf rd.nextD,
       Nat.add baseAz rd.di, Nat.add baseTau rd.fi,
       eClsOf rd.prevD, eClsOf rd.d,
       if hasGe3 then bitTest ge3Mask (pairKey rd.d.2 rd.prevD.1) else false,
       if hasGeS8 then bitTest geS8Mask (pairKey rd.d.2 rd.prevD.1) else false,
       isQuad4Face fs f,
       isPent1Face fs rd.d rd.prevD rd.nextD f⟩)
  let d5Infos : List DenseD5Info :=
    d5Raws.map (fun rd =>
      ⟨rd.fi, bitTest oldMask rd.fi, Nat.add baseTau rd.fi,
       isPent0Face fs (faceTree.getD 2 rd.fi [])⟩)
  let d6Infos : List DenseD6Info :=
    d6Raws.map (fun rd =>
      ⟨rd.fi, bitTest oldMask rd.fi, Nat.add baseTau rd.fi⟩)
  ⟨nE, nEd, nF, nD, d3Infos.length, d4Infos.length, d5Infos.length, d6Infos.length,
        nVars, baseLn, baseRho, baseYe, baseSol, baseTau, baseAz, baseRh,
        elemMask, elems, edges, edgeClasses, rawPairNat, edgeIdxNat,
        L8.ofList 2 nodeInfos, L8.ofList 2 faceInfos, L8.ofList 3 dartInfos,
        L8.ofList 3 d3Infos, L8.ofList 3 d4Infos, L8.ofList 3 d5Infos, L8.ofList 3 d6Infos⟩

/-- Construct the reference graph indices for dense row evaluation. -/
noncomputable def buildDenseCacheSpec (fs : DenseFaceState) : Option DenseGraphCache :=
  if !facesBoundOk fs.faces then none
  else
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    if !checkNodupDartsNat rawDarts 0 then none
    else
      let elems := elementsOfFacesFast fs.faces
      let edRes := dedupEdgesAndIdx rawDarts 0 0 0
      let nEd := edRes.2.1
      let nE := elems.length
      let nF := fs.faces.length
      let nD := rawDarts.length
      let baseLn := nE
      let baseRho := Nat.add baseLn nE
      let baseYe := Nat.add baseRho nE
      let baseSol := Nat.add baseYe nEd
      let baseTau := Nat.add baseSol nF
      let baseAz := Nat.add baseTau nF
      let baseRh := Nat.add baseAz nD
      let nVars := Nat.add baseRh nD
      if Nat.blt 31 nE || Nat.blt 63 nEd || Nat.blt 127 nD || Nat.blt 512 nVars then none
      else
        some (assembleDenseCache fs rawDarts elems edRes)

/-! ## §7 The 156 Kept Non-Alias Non-Bound Families & Direct-Accumulate Row Dispatch -/

/-- Tags for rows belonging to the dense M3 graph-level certificate. -/
inductive DenseFamM3 where
  | RHA
  | RHB
  | azim_sum
  | azim_sum_neg
  | ineq106
  | ineq107
  | ineq108
  | ineq109
  | ineq111
  | ineq112
  | ineq113
  | ineq114
  | ineq115
  | ineq117
  | ineq119
  | ineq120
  | ln_def
  | ln_def_neg
  | rhazim_sum
  | rhazim_sum_neg
  | rho_def
  | rho_def_neg
  | sol_sum3_neg
  | tau4
  | tau5
  | tau6
  | tau_sum3_neg
  | tau_sum4_neg
  | tau_sum5_neg
  | tau_sum6_neg

/-- Tags for rows belonging to the dense M2 face-level certificate. -/
inductive DenseFamM2 where
  | crossdiag
  | ineq100
  | ineq101
  | ineq102
  | ineq103
  | ineq104
  | ineq105
  | ineq118
  | ineq17
  | ineq21
  | ineq3
  | ineq31
  | ineq35
  | ineq38
  | ineq49
  | ineq53
  | ineq6
  | ineq73
  | ineq74
  | ineq75
  | ineq76
  | ineq82
  | ineq85
  | ineq86
  | ineq95
  | ineq96
  | ineq98
  | ineq99
  | perimZ
  | tau5h
  | tauB4h

/-- Tags for rows shared by the mixed dense certificate. -/
inductive DenseFamMX where
  | RHBHI
  | RHBLO
  | ineq0
  | ineq1
  | ineq10
  | ineq11
  | ineq13
  | ineq15
  | ineq16
  | ineq18
  | ineq22
  | ineq23
  | ineq25
  | ineq27
  | ineq32
  | ineq33
  | ineq40
  | ineq42
  | ineq43
  | ineq45
  | ineq47
  | ineq48
  | ineq50
  | ineq54
  | ineq55
  | ineq57
  | ineq61
  | ineq63
  | ineq68
  | ineq69
  | ineq79
  | ineq8
  | ineq80
  | ineq81
  | yy1
  | yy2

/-- Certificate row family used to interpret a row opcode. -/
inductive DenseFam where
  | m3 (f : DenseFamM3)
  | m2 (f : DenseFamM2)
  | mx (f : DenseFamMX)

/-- Decode the packed instruction to its linear-row family. -/
noncomputable def decodeDenseFam (code : Nat) : Option DenseFam :=
  if Nat.blt code 156 then
    let lo := Nat.land code 15
    match Nat.shiftRight code 4 with
    | 0 => match lo with | 0 => some (DenseFam.m3 DenseFamM3.RHA) | 1 => some (DenseFam.m3 DenseFamM3.RHB) | 2 => some (DenseFam.m3 DenseFamM3.azim_sum) | 3 => some (DenseFam.m3 DenseFamM3.azim_sum_neg) | 4 => some (DenseFam.m3 DenseFamM3.ineq106) | 5 => some (DenseFam.m3 DenseFamM3.ineq107) | 6 => some (DenseFam.m3 DenseFamM3.ineq108) | 7 => some (DenseFam.m3 DenseFamM3.ineq109) | 8 => none | 9 => some (DenseFam.m3 DenseFamM3.ineq111) | 10 => some (DenseFam.m3 DenseFamM3.ineq112) | 11 => some (DenseFam.m3 DenseFamM3.ineq113) | 12 => some (DenseFam.m3 DenseFamM3.ineq114) | 13 => some (DenseFam.m3 DenseFamM3.ineq115) | 14 => none | _ => some (DenseFam.m3 DenseFamM3.ineq117)
    | 1 => match lo with | 0 => some (DenseFam.m3 DenseFamM3.ineq119) | 1 => some (DenseFam.m3 DenseFamM3.ineq120) | 2 => some (DenseFam.m3 DenseFamM3.ln_def) | 3 => some (DenseFam.m3 DenseFamM3.ln_def_neg) | 4 => some (DenseFam.m3 DenseFamM3.rhazim_sum) | 5 => some (DenseFam.m3 DenseFamM3.rhazim_sum_neg) | 6 => some (DenseFam.m3 DenseFamM3.rho_def) | 7 => some (DenseFam.m3 DenseFamM3.rho_def_neg) | 8 => none | 9 => some (DenseFam.m3 DenseFamM3.sol_sum3_neg) | 10 => none | 11 => none | 12 => none | 13 => none | 14 => none | _ => none
    | 2 => match lo with | 0 => some (DenseFam.m3 DenseFamM3.tau4) | 1 => some (DenseFam.m3 DenseFamM3.tau5) | 2 => some (DenseFam.m3 DenseFamM3.tau6) | 3 => none | 4 => some (DenseFam.m3 DenseFamM3.tau_sum3_neg) | 5 => none | 6 => some (DenseFam.m3 DenseFamM3.tau_sum4_neg) | 7 => none | 8 => some (DenseFam.m3 DenseFamM3.tau_sum5_neg) | 9 => none | 10 => some (DenseFam.m3 DenseFamM3.tau_sum6_neg) | 11 => some (DenseFam.m2 DenseFamM2.crossdiag) | 12 => some (DenseFam.m2 DenseFamM2.ineq100) | 13 => some (DenseFam.m2 DenseFamM2.ineq101) | 14 => some (DenseFam.m2 DenseFamM2.ineq102) | _ => some (DenseFam.m2 DenseFamM2.ineq103)
    | 3 => match lo with | 0 => some (DenseFam.m2 DenseFamM2.ineq104) | 1 => some (DenseFam.m2 DenseFamM2.ineq105) | 2 => some (DenseFam.m2 DenseFamM2.ineq118) | 3 => none | 4 => some (DenseFam.m2 DenseFamM2.ineq17) | 5 => none | 6 => some (DenseFam.m2 DenseFamM2.ineq21) | 7 => some (DenseFam.m2 DenseFamM2.ineq3) | 8 => none | 9 => some (DenseFam.m2 DenseFamM2.ineq31) | 10 => some (DenseFam.m2 DenseFamM2.ineq35) | 11 => some (DenseFam.m2 DenseFamM2.ineq38) | 12 => none | 13 => none | 14 => some (DenseFam.m2 DenseFamM2.ineq49) | _ => none
    | 4 => match lo with | 0 => some (DenseFam.m2 DenseFamM2.ineq53) | 1 => some (DenseFam.m2 DenseFamM2.ineq6) | 2 => none | 3 => some (DenseFam.m2 DenseFamM2.ineq73) | 4 => some (DenseFam.m2 DenseFamM2.ineq74) | 5 => some (DenseFam.m2 DenseFamM2.ineq75) | 6 => some (DenseFam.m2 DenseFamM2.ineq76) | 7 => some (DenseFam.m2 DenseFamM2.ineq82) | 8 => none | 9 => none | 10 => some (DenseFam.m2 DenseFamM2.ineq85) | 11 => some (DenseFam.m2 DenseFamM2.ineq86) | 12 => none | 13 => none | 14 => none | _ => some (DenseFam.m2 DenseFamM2.ineq95)
    | 5 => match lo with | 0 => some (DenseFam.m2 DenseFamM2.ineq96) | 1 => none | 2 => some (DenseFam.m2 DenseFamM2.ineq98) | 3 => some (DenseFam.m2 DenseFamM2.ineq99) | 4 => some (DenseFam.m2 DenseFamM2.perimZ) | 5 => some (DenseFam.m2 DenseFamM2.tau5h) | 6 => some (DenseFam.m2 DenseFamM2.tauB4h) | 7 => none | 8 => some (DenseFam.mx DenseFamMX.RHBHI) | 9 => some (DenseFam.mx DenseFamMX.RHBLO) | 10 => some (DenseFam.mx DenseFamMX.ineq0) | 11 => some (DenseFam.mx DenseFamMX.ineq1) | 12 => some (DenseFam.mx DenseFamMX.ineq10) | 13 => some (DenseFam.mx DenseFamMX.ineq11) | 14 => some (DenseFam.mx DenseFamMX.ineq13) | _ => none
    | 6 => match lo with | 0 => some (DenseFam.mx DenseFamMX.ineq15) | 1 => some (DenseFam.mx DenseFamMX.ineq16) | 2 => some (DenseFam.mx DenseFamMX.ineq18) | 3 => none | 4 => none | 5 => some (DenseFam.mx DenseFamMX.ineq22) | 6 => some (DenseFam.mx DenseFamMX.ineq23) | 7 => none | 8 => some (DenseFam.mx DenseFamMX.ineq25) | 9 => none | 10 => some (DenseFam.mx DenseFamMX.ineq27) | 11 => none | 12 => none | 13 => some (DenseFam.mx DenseFamMX.ineq32) | 14 => some (DenseFam.mx DenseFamMX.ineq33) | _ => none
    | 7 => match lo with | 0 => none | 1 => none | 2 => none | 3 => some (DenseFam.mx DenseFamMX.ineq40) | 4 => none | 5 => some (DenseFam.mx DenseFamMX.ineq42) | 6 => some (DenseFam.mx DenseFamMX.ineq43) | 7 => some (DenseFam.mx DenseFamMX.ineq45) | 8 => none | 9 => some (DenseFam.mx DenseFamMX.ineq47) | 10 => some (DenseFam.mx DenseFamMX.ineq48) | 11 => none | 12 => some (DenseFam.mx DenseFamMX.ineq50) | 13 => none | 14 => some (DenseFam.mx DenseFamMX.ineq54) | _ => some (DenseFam.mx DenseFamMX.ineq55)
    | 8 => match lo with | 0 => none | 1 => some (DenseFam.mx DenseFamMX.ineq57) | 2 => none | 3 => none | 4 => none | 5 => some (DenseFam.mx DenseFamMX.ineq61) | 6 => none | 7 => some (DenseFam.mx DenseFamMX.ineq63) | 8 => none | 9 => none | 10 => none | 11 => none | 12 => some (DenseFam.mx DenseFamMX.ineq68) | 13 => some (DenseFam.mx DenseFamMX.ineq69) | 14 => none | _ => none
    | _ => match lo with | 0 => none | 1 => some (DenseFam.mx DenseFamMX.ineq79) | 2 => some (DenseFam.mx DenseFamMX.ineq8) | 3 => some (DenseFam.mx DenseFamMX.ineq80) | 4 => some (DenseFam.mx DenseFamMX.ineq81) | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => some (DenseFam.mx DenseFamMX.yy1) | 11 => some (DenseFam.mx DenseFamMX.yy2) | 12 => none | 13 => none | 14 => none | _ => none
  else none

/-- Replay one packed row of the M3 dense certificate. -/
noncomputable def denseRowStepM3 (dgc : DenseGraphCache) (_dps : DenseDynState) (p : Nat)
    (fam : DenseFamM3) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
  | .RHA => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := PNTree8.addN di.rhId _c0 (PNTree8.addP di.azId _c0 (t)); some (t', gp, gn) else none
  | .RHB => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; let t' := PNTree8.addN di.azId (Nat.mul mult (selP p 1176 11755 117548 1175480 11754797)) (PNTree8.addP di.rhId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', gp, gn) else none
  | .azim_sum => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t' := addPList ni.azimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; some (t', Nat.add gp (Nat.mul mult (selP p 6283186 628318531 62831853072 6283185307180 628318530717959)), gn) else none
  | .azim_sum_neg => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t' := addNList ni.azimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; some (t', gp, Nat.add gn (Nat.mul mult (selP p 6283185 628318530 62831853071 6283185307179 628318530717958))) else none
  | .ineq106 => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; if di.isOld && Nat.blt 3 di.flen then let _c0 := Nat.mul mult (selP p 402 4020 40200 402000 4020000); let t' := PNTree8.addN di.y6Id _c0 (PNTree8.addN di.y5Id _c0 (PNTree8.addN di.y3Id _c0 (PNTree8.addN di.y2Id _c0 (PNTree8.addP di.y1Id (Nat.mul mult (selP p 315 3150 31500 315000 3150000)) (PNTree8.addN di.azId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4215000 421500000 42150000000 4215000000000 421500000000000))) else none else none
  | .ineq107 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let _c0 := Nat.mul mult (selP p 364 3639 36390 363900 3639000); let t' := PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addN d3.y3Id _c0 (PNTree8.addN d3.y2Id _c0 (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 685 6850 68500 685000 6850000)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 600 6000 60000 600000 6000000)) (PNTree8.addN d3.rh1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1572000 157200000 15720000000 1572000000000 157200000000000))) else none else none
  | .ineq108 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let _c0 := Nat.mul mult (selP p 152 1520 15200 152000 1520000); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y3Id _c0 (PNTree8.addP d3.y2Id _c0 (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 773 7730 77300 773000 7730000)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 500 5000 50000 500000 5000000)) (PNTree8.addP d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 99000 9900000 990000000 99000000000 9900000000000))) else none else none
  | .ineq109 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let _c0 := Nat.mul mult (selP p 364 3639 36390 363900 3639000); let t' := PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addN d3.y3Id _c0 (PNTree8.addN d3.y2Id _c0 (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 685 6850 68500 685000 6850000)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 235 2350 23500 235000 2350000)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2302000 230200000 23020000000 2302000000000 230200000000000))) else none else none
  | .ineq111 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let _c0 := Nat.mul mult (selP p 196 1960 19600 196000 1960000); let _c1 := Nat.mul mult (selP p 380 3800 38000 380000 3800000); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y4Id _c0 (PNTree8.addN d3.y3Id _c1 (PNTree8.addN d3.y2Id _c1 (PNTree8.addN d3.y1Id _c1 (PNTree8.addN d3.solId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1655250 165525000 16552500000 1655250000000 165525000000000))) else none else none
  | .ineq112 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let _c0 := Nat.mul mult (selP p 125 1250 12500 125000 1250000); let _c1 := Nat.mul mult (selP p 180 1800 18000 180000 1800000); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y4Id _c0 (PNTree8.addP d3.y3Id _c1 (PNTree8.addP d3.y2Id _c1 (PNTree8.addP d3.y1Id _c1 (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 1831000 183100000 18310000000 1831000000000 183100000000000)), gn) else none else none
  | .ineq113 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let t' := PNTree8.addP d3.az1Id (Nat.mul mult (selP p 507 5070 50700 507000 5070000)) (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', Nat.add gp (Nat.mul mult (selP p 724000 72400000 7240000000 724000000000 72400000000000)), gn) else none else none
  | .ineq114 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let t' := PNTree8.addP d3.az1Id (Nat.mul mult (selP p 259 2590 25900 259000 2590000)) (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', Nat.add gp (Nat.mul mult (selP p 320000 32000000 3200000000 320000000000 32000000000000)), gn) else none else none
  | .ineq115 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let t' := PNTree8.addN d3.az1Id (Nat.mul mult (selP p 626 6260 62600 626000 6260000)) (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', gp, Nat.add gn (Nat.mul mult (selP p 770000 77000000 7700000000 770000000000 77000000000000))) else none else none
  | .ineq117 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isOld then let t' := PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 852000 85200000 8520000000 852000000000 85200000000000))) else none else none
  | .ineq119 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if d4.isOld then let t' := PNTree8.addP d4.azId (Nat.mul mult (selP p 453 4530 45300 453000 4530000)) (PNTree8.addN d4.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', Nat.add gp (Nat.mul mult (selP p 777000 77700000 7770000000 777000000000 77700000000000)), gn) else none else none
  | .ineq120 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if d4.isOld then let t' := PNTree8.addN d4.azId (Nat.mul mult (selP p 758 7573 75730 757300 7573000)) (PNTree8.addN d4.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1433000 143300000 14330000000 1433000000000 143300000000000))) else none else none
  | .ln_def => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t' := PNTree8.addP ni.ynId (Nat.mul mult (selP p 1923 19230 192307 1923076 19230769)) (PNTree8.addP ni.lnId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', Nat.add gp (Nat.mul mult (selP p 4846154 484615385 48461538462 4846153846154 484615384615385)), gn) else none
  | .ln_def_neg => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t' := PNTree8.addN ni.ynId (Nat.mul mult (selP p 1924 19231 192308 1923077 19230770)) (PNTree8.addN ni.lnId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4846153 484615384 48461538461 4846153846153 484615384615384))) else none
  | .rhazim_sum => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t1 := PNTree8.addN ni.rhoId (Nat.mul mult (selP p 6284 62832 628319 6283186 62831854)) t; let t' := addPList ni.rhazimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t1; some (t', gp, gn) else none
  | .rhazim_sum_neg => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t1 := PNTree8.addP ni.rhoId (Nat.mul mult (selP p 6283 62831 628318 6283185 62831853)) t; let t' := addNList ni.rhazimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t1; some (t', gp, gn) else none
  | .rho_def => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t' := PNTree8.addP ni.lnId (Nat.mul mult (selP p 175 1754 17547 175479 1754796)) (PNTree8.addP ni.rhoId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', Nat.add gp (Nat.mul mult (selP p 1175480 117547966 11754796561 1175479656092 117547965609183)), gn) else none
  | .rho_def_neg => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; let t' := PNTree8.addN ni.lnId (Nat.mul mult (selP p 176 1755 17548 175480 1754797)) (PNTree8.addN ni.rhoId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1175479 117547965 11754796560 1175479656091 117547965609182))) else none
  | .sol_sum3_neg => if Nat.blt i dgc.nF then let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo; if Nat.beq fi.flen 3 then let t1 := PNTree8.addP fi.solId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := addNList fi.azimIds _c0 t1; some (t', gp, Nat.add gn (Nat.mul mult (selP p 3141592 314159265 31415926535 3141592653589 314159265358979))) else none else none
  | .tau4 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if d4.isOld then let t' := PNTree8.addN d4.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 206000 20600000 2060000000 206000000000 20600000000000))) else none else none
  | .tau5 => if Nat.blt i dgc.nD5 then let d5 := dgc.dk5Tree.getD 3 i defaultD5Info; if d5.isOld then let t' := PNTree8.addN d5.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 481900 48190000 4819000000 481900000000 48190000000000))) else none else none
  | .tau6 => if Nat.blt i dgc.nD6 then let d6 := dgc.dk6Tree.getD 3 i defaultD6Info; if d6.isOld then let t' := PNTree8.addN d6.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 712000 71200000 7120000000 712000000000 71200000000000))) else none else none
  | .tau_sum3_neg => if Nat.blt i dgc.nF then let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo; if Nat.beq fi.flen 3 then let t1 := PNTree8.addP fi.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := addNList fi.rhazimIds _c0 t1; some (t', gp, Nat.add gn (Nat.mul mult (selP p 3692878 369287825 36928782520 3692878252022 369287825202232))) else none else none
  | .tau_sum4_neg => if Nat.blt i dgc.nF then let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo; if Nat.beq fi.flen 4 then let t1 := PNTree8.addP fi.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := addNList fi.rhazimIds _c0 t1; some (t', gp, Nat.add gn (Nat.mul mult (selP p 7385756 738575650 73857565040 7385756504044 738575650404464))) else none else none
  | .tau_sum5_neg => if Nat.blt i dgc.nF then let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo; if Nat.beq fi.flen 5 then let t1 := PNTree8.addP fi.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := addNList fi.rhazimIds _c0 t1; some (t', gp, Nat.add gn (Nat.mul mult (selP p 11078634 1107863475 110786347560 11078634756066 1107863475606697))) else none else none
  | .tau_sum6_neg => if Nat.blt i dgc.nF then let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo; if Nat.beq fi.flen 6 then let t1 := PNTree8.addP fi.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t; let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := addNList fi.rhazimIds _c0 t1; some (t', gp, Nat.add gn (Nat.mul mult (selP p 14771513 1477151300 147715130080 14771513008089 1477151300808929))) else none else none

/-- Replay one packed row of the M2 dense certificate. -/
noncomputable def denseRowStepM2 (dgc : DenseGraphCache) (_dps : DenseDynState) (p : Nat)
    (fam : DenseFamM2) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
  | .crossdiag => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if d3.isQuad23Diag then let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let _c1 := Nat.mul mult (selP p 497 4969 49688 496880 4968800); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addN d3.oppNextY6Id _c1 (PNTree8.addN d3.y5Id _c1 (PNTree8.addN d3.y3Id _c1 (PNTree8.addN d3.oppNextY2Id _c1 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 400 4000 40000 400000 4000000)) (PNTree8.addN d3.oppNextAzId _c0 (PNTree8.addN d3.az1Id _c0 (t)))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2249612 224961287 22496128752 2249612875253 224961287525380))) else none else none
  | .ineq100 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 221 2213 22130 221300 2213000); let t' := PNTree8.addN d3.y1Id (Nat.mul mult (selP p 728 7280 72800 728000 7280000)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 913 9130 91300 913000 9130000)) (PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y3Id _c0 (PNTree8.addP d3.y2Id _c0 (PNTree8.addP d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 356960 35696000 3569600000 356960000000 35696000000000))) else none else none
  | .ineq101 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 414 4140 41400 414000 4140000); let t' := PNTree8.addP d3.y1Id (Nat.mul mult (selP p 315 3150 31500 315000 3150000)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 763 7630 76300 763000 7630000)) (PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addN d3.y3Id _c0 (PNTree8.addN d3.y2Id _c0 (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2388240 238824000 23882400000 2388240000000 238824000000000))) else none else none
  | .ineq102 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 115 1150 11500 115000 1150000); let _c1 := Nat.mul mult (selP p 265 2650 26500 265000 2650000); let t' := PNTree8.addP d3.y3Id _c0 (PNTree8.addP d3.y2Id _c0 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 160 1600 16000 160000 1600000)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 60 600 6000 60000 600000)) (PNTree8.addP d3.y6Id _c1 (PNTree8.addP d3.y5Id _c1 (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 1891200 189120000 18912000000 1891200000000 189120000000000)), gn) else none else none
  | .ineq103 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 103000 10300000 1030000000 103000000000 10300000000000))) else none else none
  | .ineq104 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if Nat.beq d4.e5Cls 0 && Nat.beq d4.e6Cls 0 && d4.diagGe3 then let _c0 := Nat.mul mult (selP p 578 5780 57800 578000 5780000); let t' := PNTree8.addP d4.y1Id (Nat.mul mult (selP p 540 5400 54000 540000 5400000)) (PNTree8.addN d4.y6Id _c0 (PNTree8.addN d4.y5Id _c0 (PNTree8.addN d4.y3Id _c0 (PNTree8.addN d4.y2Id _c0 (PNTree8.addN d4.azId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 5634000 563400000 56340000000 5634000000000 563400000000000))) else none else none
  | .ineq105 => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; if Nat.beq di.e5Cls 0 && Nat.beq di.e6Cls 0 && di.diagGeS8 then let _c0 := Nat.mul mult (selP p 458 4580 45800 458000 4580000); let t' := PNTree8.addP di.y1Id (Nat.mul mult (selP p 342 3420 34200 342000 3420000)) (PNTree8.addN di.y6Id _c0 (PNTree8.addN di.y5Id _c0 (PNTree8.addN di.y3Id _c0 (PNTree8.addN di.y2Id _c0 (PNTree8.addN di.azId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4890000 489000000 48900000000 4890000000000 489000000000000))) else none else none
  | .ineq118 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if d4.isQuad4 then let t' := PNTree8.addN d4.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 467000 46700000 4670000000 467000000000 46700000000000))) else none else none
  | .ineq17 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 158 1578 15775 157745 1577450)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 547 5473 54735 547359 5473590)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 303 3030 30296 302956 3029560)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 101 1009 10082 100814 1008140)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 120 1200 12000 120003 1200030)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 638 6374 63740 637397 6373970)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2268305 226830560 22683056000 2268305600000 226830560000000))) else none else none
  | .ineq21 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 113 1127 11268 112679 1126790)) (PNTree8.addN d3.y6Id (Nat.mul mult (selP p 763 7627 76261 762602 7626020)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 348 3487 34879 348796 3487960)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 36 364 3645 36457 364570)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 293 2929 29283 292829 2928290)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 288 2887 28879 288794 2887940)) (PNTree8.addP d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 279808 27980792 2798079200 279807920000 27980792000000)), gn) else none else none
  | .ineq3 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y5Id (Nat.mul mult (selP p 615 6158 61582 615820 6158200)) (PNTree8.addN d3.y6Id (Nat.mul mult (selP p 128 1272 12720 127198 1271980)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 740 7392 73913 739126 7391260)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 205 2055 20559 205592 2055920)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 245 2448 24472 244711 2447110)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 444 4440 44395 443946 4439460)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2930239 293023956 29302395600 2930239560000 293023956000000))) else none else none
  | .ineq31 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 71 710 7100 71000 710000)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 660 6600 66000 660000 6600000)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 416 4160 41600 416000 4160000)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 352 3520 35200 352000 3520000)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 198 1980 19800 198000 1980000)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 637 6365 63650 636500 6365000)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2534320 253432000 25343200000 2534320000000 253432000000000))) else none else none
  | .ineq35 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 615 6158 61582 615820 6158200)) (PNTree8.addN d3.y5Id (Nat.mul mult (selP p 128 1272 12720 127198 1271980)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 740 7392 73913 739126 7391260)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 205 2055 20559 205592 2055920)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 245 2448 24472 244711 2447110)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 444 4440 44395 443946 4439460)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2930239 293023956 29302395600 2930239560000 293023956000000))) else none else none
  | .ineq38 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 53 522 5218 52178 521775)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 591 5913 59132 591328 5913280)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 1291 12907 129068 1290680 12906800)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 78 772 7718 77174 771734)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 140 1407 14075 140759 1407590)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 637 6362 63612 636113 6361130)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4667968 466796820 46679682024 4667968202400 466796820240000))) else none else none
  | .ineq49 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 158 1578 15775 157745 1577450)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 547 5473 54735 547359 5473590)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 303 3030 30296 302956 3029560)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 101 1009 10082 100814 1008140)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 120 1200 12000 120003 1200030)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 638 6374 63740 637397 6373970)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2268305 226830560 22683056000 2268305600000 226830560000000))) else none else none
  | .ineq53 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 113 1127 11268 112679 1126790)) (PNTree8.addN d3.y5Id (Nat.mul mult (selP p 763 7627 76261 762602 7626020)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 348 3487 34879 348796 3487960)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 36 364 3645 36457 364570)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 293 2929 29283 292829 2928290)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 288 2887 28879 288794 2887940)) (PNTree8.addP d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 279808 27980792 2798079200 279807920000 27980792000000)), gn) else none else none
  | .ineq6 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 53 522 5218 52178 521775)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 591 5913 59132 591328 5913280)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 1291 12907 129068 1290680 12906800)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 78 772 7718 77174 771734)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 140 1407 14075 140759 1407590)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 637 6362 63612 636113 6361130)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4667968 466796820 46679682024 4667968202400 466796820240000))) else none else none
  | .ineq73 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if Nat.beq d4.e5Cls 1 && Nat.beq d4.e6Cls 0 && d4.diagGeS8 then let t' := PNTree8.addN d4.y5Id (Nat.mul mult (selP p 385 3850 38500 385000 3850000)) (PNTree8.addN d4.y6Id (Nat.mul mult (selP p 268 2680 26800 268000 2680000)) (PNTree8.addN d4.y2Id (Nat.mul mult (selP p 570 5700 57000 570000 5700000)) (PNTree8.addN d4.y3Id (Nat.mul mult (selP p 295 2950 29500 295000 2950000)) (PNTree8.addP d4.y1Id (Nat.mul mult (selP p 266 2660 26600 266000 2660000)) (PNTree8.addN d4.azId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4381978 438197820 43819782079 4381978207935 438197820793591))) else none else none
  | .ineq74 => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if Nat.beq d4.e5Cls 0 && Nat.beq d4.e6Cls 1 && d4.diagGeS8 then let t' := PNTree8.addN d4.y6Id (Nat.mul mult (selP p 385 3850 38500 385000 3850000)) (PNTree8.addN d4.y5Id (Nat.mul mult (selP p 268 2680 26800 268000 2680000)) (PNTree8.addN d4.y3Id (Nat.mul mult (selP p 570 5700 57000 570000 5700000)) (PNTree8.addN d4.y2Id (Nat.mul mult (selP p 295 2950 29500 295000 2950000)) (PNTree8.addP d4.y1Id (Nat.mul mult (selP p 266 2660 26600 266000 2660000)) (PNTree8.addN d4.azId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 4381978 438197820 43819782079 4381978207935 438197820793591))) else none else none
  | .ineq75 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 385 3850 38500 385000 3850000)) (PNTree8.addN d3.y6Id (Nat.mul mult (selP p 268 2680 26800 268000 2680000)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 745 7450 74500 745000 7450000)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 570 5700 57000 570000 5700000)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 295 2950 29500 295000 2950000)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 266 2660 26600 266000 2660000)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2274800 227480000 22748000000 2274800000000 227480000000000))) else none else none
  | .ineq76 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 1 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 385 3850 38500 385000 3850000)) (PNTree8.addN d3.y5Id (Nat.mul mult (selP p 268 2680 26800 268000 2680000)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 745 7450 74500 745000 7450000)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 570 5700 57000 570000 5700000)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 295 2950 29500 295000 2950000)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 266 2660 26600 266000 2660000)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2274800 227480000 22748000000 2274800000000 227480000000000))) else none else none
  | .ineq82 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let _c1 := Nat.mul mult (selP p 497 4969 49688 496880 4968800); let t' := PNTree8.addP d3.y4Id _c0 (PNTree8.addN d3.y6Id _c1 (PNTree8.addN d3.y5Id _c1 (PNTree8.addN d3.y3Id _c1 (PNTree8.addN d3.y2Id _c1 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 400 4000 40000 400000 4000000)) (PNTree8.addN d3.az1Id _c0 (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2249612 224961287 22496128752 2249612875253 224961287525380))) else none else none
  | .ineq85 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 70 706 7066 70660 706600); let _c1 := Nat.mul mult (selP p 381 3810 38100 381000 3810000); let t' := PNTree8.addP d3.y3Id _c0 (PNTree8.addP d3.y2Id _c0 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 141 1413 14132 141320 1413200)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 73 729 7288 72875 728750)) (PNTree8.addP d3.y6Id _c1 (PNTree8.addP d3.y5Id _c1 (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 1763159 176315838 17631583733 1763158373285 176315837328413)), gn) else none else none
  | .ineq86 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 53 530 5300 53000 530000); let t' := PNTree8.addN d3.y4Id (Nat.mul mult (selP p 73 729 7288 72875 728750)) (PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 122121 12212162 1221216267 122121626715 12212162671587))) else none else none
  | .ineq95 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 1 then let _c0 := Nat.mul mult (selP p 124 1240 12400 124000 1240000); let _c1 := Nat.mul mult (selP p 424 4240 42400 424000 4240000); let t' := PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 594 5940 59400 594000 5940000)) (PNTree8.addN d3.y3Id _c1 (PNTree8.addN d3.y2Id _c1 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 100 1000 10000 100000 1000000)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2003460 200346000 20034600000 2003460000000 200346000000000))) else none else none
  | .ineq96 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 1 then let t' := PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 275900 27590000 2759000000 275900000000 27590000000000))) else none else none
  | .ineq98 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 501 5010 50100 501000 5010000); let _c1 := Nat.mul mult (selP p 381 3805 38050 380500 3805000); let t' := PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 841 8410 84100 841000 8410000)) (PNTree8.addN d3.y3Id _c1 (PNTree8.addN d3.y2Id _c1 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 866 8660 86600 866000 8660000)) (PNTree8.addN d3.rh1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1303680 130368000 13036800000 1303680000000 130368000000000))) else none else none
  | .ineq99 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 71 710 7100 71000 710000)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 660 6600 66000 660000 6600000)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 416 4160 41600 416000 4160000)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 352 3520 35200 352000 3520000)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 198 1980 19800 198000 1980000)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 637 6365 63650 636500 6365000)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2534320 253432000 25343200000 2534320000000 253432000000000))) else none else none
  | .perimZ => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if d4.isQuad4 then let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := PNTree8.addN d4.y6NextId _c0 (PNTree8.addN d4.y5NextId _c0 (PNTree8.addN d4.y6PrevId _c0 (PNTree8.addN d4.y5PrevId _c0 (t)))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 8472000 847200000 84720000000 8472000000000 847200000000000))) else none else none
  | .tau5h => if Nat.blt i dgc.nD5 then let d5 := dgc.dk5Tree.getD 3 i defaultD5Info; if d5.isPent0 then let t' := PNTree8.addN d5.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 616000 61600000 6160000000 616000000000 61600000000000))) else none else none
  | .tauB4h => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; if d4.isPent1 then let t' := PNTree8.addN d4.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t); some (t', gp, Nat.add gn (Nat.mul mult (selP p 477000 47700000 4770000000 477000000000 47700000000000))) else none else none

/-- Replay one packed row of the mixed dense certificate. -/
noncomputable def denseRowStepMX (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (fam : DenseFamMX) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
  | .RHBHI => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; if bitTest dps.ynGe218 di.v1 then let t' := PNTree8.addN di.rhId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (PNTree8.addP di.azId (Nat.mul mult (selP p 1060 10607 106074 1060742 10607429)) (t)); some (t', gp, gn) else none else none
  | .RHBLO => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; if bitTest dps.ynLe218 di.v1 then let t' := PNTree8.addN di.azId (Nat.mul mult (selP p 1061 10608 106075 1060743 10607430)) (PNTree8.addP di.rhId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t)); some (t', gp, gn) else none else none
  | .ineq0 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y5Id (Nat.mul mult (selP p 18 187 1876 18767 187672)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 537 5373 53738 537385 5373850)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 494 4934 49338 493373 4933730)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 210 2093 20924 209239 2092390)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 136 1365 13651 136514 1365140)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 702 7020 70191 701906 7019060)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2817756 281775613 28177561300 2817756130000 281775613000000))) else none else none
  | .ineq1 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y5Id (Nat.mul mult (selP p 118 1188 11881 118819 1188190)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 527 5275 52750 527500 5275000)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 39 385 3845 38445 384445)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 55 550 5494 54938 549376)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 145 1451 14511 145114 1451140)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 251 2506 25051 250506 2505060)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 106467 10646719 1064671950 106467195000 10646719500000))) else none else none
  | .ineq10 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 684 6834 68335 683341 6833410)) (PNTree8.addN d3.y6Id (Nat.mul mult (selP p 22 211 2103 21029 210289)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 397 3970 39705 397053 3970530)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 290 2897 28963 289629 2896290)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 32 322 3225 32258 322580)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 436 4366 43664 436647 4366470)) (PNTree8.addP d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 1053007 105300697 10530069700 1053006970000 105300697000000)), gn) else none else none
  | .ineq11 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 257 2565 25650 256494 2564940); let t' := PNTree8.addP d3.y5Id (Nat.mul mult (selP p 18 187 1876 18767 187672)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 598 5982 59823 598233 5982330)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 12 117 1169 11687 116869)) (PNTree8.addN d3.y2Id _c0 (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 121 1214 12149 121497 1214970)) (PNTree8.addN d3.y1Id _c0 (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 634959 63495970 6349597080 634959708000 63495970800000))) else none else none
  | .ineq13 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 219 2181 21807 218063 2180630)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 652 6528 65286 652861 6528610)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 361 3606 36058 360575 3605750)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 197 1964 19632 196313 1963130)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 208 2089 20893 208935 2089350)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 297 2968 29678 296776 2967760)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1673635 167363575 16736357500 1673635750000 167363575000000))) else none else none
  | .ineq15 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y5Id (Nat.mul mult (selP p 143 1436 14366 143669 1436690)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 581 5815 58155 581552 5815520)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 283 2828 28280 282792 2827920)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 313 3127 31269 312683 3126830)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 149 1493 14930 149308 1493080)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 265 2641 26410 264094 2640940)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1107975 110797558 11079755800 1107975580000 110797558000000))) else none else none
  | .ineq16 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 89 882 8819 88185 881846)) (PNTree8.addN d3.y6Id (Nat.mul mult (selP p 89 889 8882 88812 888111)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 590 5900 59008 590083 5900830)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 200 1994 19931 199306 1993060)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 199 1985 19850 198496 1984960)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 159 1591 15914 159149 1591490)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 820230 82023052 8202305250 820230525000 82023052500000))) else none else none
  | .ineq18 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y5Id (Nat.mul mult (selP p 65 656 6566 65661 656612)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 580 5801 58015 580152 5801520)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 84 832 8318 83177 831764)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 169 1688 16873 168729 1687290)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 130 1306 13060 130607 1306070)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 269 2689 26884 268837 2688370)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 560744 56074414 5607441480 560744148000 56074414800000))) else none else none
  | .ineq22 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 157 1564 15639 156385 1563850)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 605 6054 60545 605453 6054530)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 495 4950 49496 494954 4949540)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 30 295 2943 29423 294227)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 207 2075 20755 207551 2075510)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 402 4016 40155 401543 4015430)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1856295 185629538 18562953800 1856295380000 185629538000000))) else none else none
  | .ineq23 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 267 2662 26612 266118 2661180)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 643 6432 64327 643273 6432730)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 300 2991 29905 299046 2990460)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 41 403 4029 40283 402827)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 212 2121 21211 212119 2121190)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 405 4042 40414 404131 4041310)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1578020 157802006 15780200600 1578020060000 157802006000000))) else none else none
  | .ineq25 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 208 2076 20757 207561 2075610)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 647 6474 64741 647416 6474160)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 423 4227 42268 422674 4226740)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 80 793 7925 79244 792439)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 215 2153 21532 215328 2153280)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 298 2979 29783 297823 2978230)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1551400 155140058 15514005800 1551400580000 155140058000000))) else none else none
  | .ineq27 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 268 2672 26716 267157 2671570)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 656 6561 65617 656172 6561720)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 294 2936 29351 293508 2935080)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 164 1638 16378 163775 1637750)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 214 2148 21484 214849 2148490)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 373 3723 37227 372262 3722620)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1703369 170336916 17033691600 1703369160000 170336916000000))) else none else none
  | .ineq32 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 18 187 1876 18767 187672)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 537 5373 53738 537385 5373850)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 494 4934 49338 493373 4933730)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 210 2093 20924 209239 2092390)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 136 1365 13651 136514 1365140)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 702 7020 70191 701906 7019060)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 2817756 281775613 28177561300 2817756130000 281775613000000))) else none else none
  | .ineq33 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 118 1188 11881 118819 1188190)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 527 5275 52750 527500 5275000)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 39 385 3845 38445 384445)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 55 550 5494 54938 549376)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 145 1451 14511 145114 1451140)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 251 2506 25051 250506 2505060)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 106467 10646719 1064671950 106467195000 10646719500000))) else none else none
  | .ineq40 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 78 772 7716 77158 771574)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 590 5909 59096 590960 5909600)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 5 56 563 5634 56342)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 220 2193 21929 219284 2192840)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 132 1326 13262 132628 1326280)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 223 2222 22218 222178 2221780)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 704359 70435958 7043595805 704359580500 70435958050000))) else none else none
  | .ineq42 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 684 6834 68335 683341 6833410)) (PNTree8.addN d3.y5Id (Nat.mul mult (selP p 22 211 2103 21029 210289)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 397 3970 39705 397053 3970530)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 290 2897 28963 289629 2896290)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 32 322 3225 32258 322580)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 436 4366 43664 436647 4366470)) (PNTree8.addP d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 1053007 105300697 10530069700 1053006970000 105300697000000)), gn) else none else none
  | .ineq43 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 257 2565 25650 256494 2564940); let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 18 187 1876 18767 187672)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 598 5982 59823 598233 5982330)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 12 117 1169 11687 116869)) (PNTree8.addN d3.y3Id _c0 (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 121 1214 12149 121497 1214970)) (PNTree8.addN d3.y1Id _c0 (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 634959 63495970 6349597080 634959708000 63495970800000))) else none else none
  | .ineq45 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 219 2181 21807 218063 2180630)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 652 6528 65286 652861 6528610)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 361 3606 36058 360575 3605750)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 197 1964 19632 196313 1963130)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 208 2089 20893 208935 2089350)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 297 2968 29678 296776 2967760)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1673635 167363575 16736357500 1673635750000 167363575000000))) else none else none
  | .ineq47 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 143 1436 14366 143669 1436690)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 581 5815 58155 581552 5815520)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 283 2828 28280 282792 2827920)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 313 3127 31269 312683 3126830)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 149 1493 14930 149308 1493080)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 265 2641 26410 264094 2640940)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1107975 110797558 11079755800 1107975580000 110797558000000))) else none else none
  | .ineq48 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 89 882 8819 88185 881846)) (PNTree8.addN d3.y5Id (Nat.mul mult (selP p 89 889 8882 88812 888111)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 590 5900 59008 590083 5900830)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 200 1994 19931 199306 1993060)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 199 1985 19850 198496 1984960)) (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 159 1591 15914 159149 1591490)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 820230 82023052 8202305250 820230525000 82023052500000))) else none else none
  | .ineq50 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 65 656 6566 65661 656612)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 580 5801 58015 580152 5801520)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 84 832 8318 83177 831764)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 169 1688 16873 168729 1687290)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 130 1306 13060 130607 1306070)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 269 2689 26884 268837 2688370)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 560744 56074414 5607441480 560744148000 56074414800000))) else none else none
  | .ineq54 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 157 1564 15639 156385 1563850)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 605 6054 60545 605453 6054530)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 495 4950 49496 494954 4949540)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 30 295 2943 29423 294227)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 207 2075 20755 207551 2075510)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 402 4016 40155 401543 4015430)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1856295 185629538 18562953800 1856295380000 185629538000000))) else none else none
  | .ineq55 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 267 2662 26612 266118 2661180)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 643 6432 64327 643273 6432730)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 300 2991 29905 299046 2990460)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 41 403 4029 40283 402827)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 212 2121 21211 212119 2121190)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 405 4042 40414 404131 4041310)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1578020 157802006 15780200600 1578020060000 157802006000000))) else none else none
  | .ineq57 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 208 2076 20757 207561 2075610)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 647 6474 64741 647416 6474160)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 423 4227 42268 422674 4226740)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 80 793 7925 79244 792439)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 215 2153 21532 215328 2153280)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 298 2979 29783 297823 2978230)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1551400 155140058 15514005800 1551400580000 155140058000000))) else none else none
  | .ineq61 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addP d3.y6Id (Nat.mul mult (selP p 219 2191 21913 219132 2191320)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 190 1909 19091 190917 1909170)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 921 9208 92079 920785 9207850)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 287 2870 28706 287065 2870650)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 298 2986 29869 298691 2986910)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 363 3626 36252 362519 3625190)) (PNTree8.addP d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 606299 60629891 6062989100 606298910000 60629891000000)), gn) else none else none
  | .ineq63 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let t' := PNTree8.addN d3.y6Id (Nat.mul mult (selP p 268 2672 26716 267157 2671570)) (PNTree8.addP d3.y5Id (Nat.mul mult (selP p 656 6561 65617 656172 6561720)) (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 294 2936 29351 293508 2935080)) (PNTree8.addN d3.y3Id (Nat.mul mult (selP p 164 1638 16378 163775 1637750)) (PNTree8.addP d3.y2Id (Nat.mul mult (selP p 214 2148 21484 214849 2148490)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 373 3723 37227 372262 3722620)) (PNTree8.addN d3.az2Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1703369 170336916 17033691600 1703369160000 170336916000000))) else none else none
  | .ineq68 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 131 1319 13195 131950 1319500); let _c1 := Nat.mul mult (selP p 193 1931 19313 193139 1931390); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 170 1701 17014 170148 1701480)) (PNTree8.addP d3.y3Id _c1 (PNTree8.addP d3.y2Id _c1 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 185 1855 18554 185545 1855450)) (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 2010641 201064010 20106401000 2010640100000 201064010000000)), gn) else none else none
  | .ineq69 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let _c0 := Nat.mul mult (selP p 172 1727 17272 172726 1727260); let _c1 := Nat.mul mult (selP p 229 2294 22946 229466 2294660); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 950 9491 94907 949067 9490670)) (PNTree8.addP d3.y3Id _c1 (PNTree8.addP d3.y2Id _c1 (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 357 3563 35622 356217 3562170)) (PNTree8.addP d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 212071 21207094 2120709400 212070940000 21207094000000)), gn) else none else none
  | .ineq79 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let _c0 := Nat.mul mult (selP p 212 2127 21270 212700 2127000); let _c1 := Nat.mul mult (selP p 163 1631 16310 163100 1631000); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y4Id _c0 (PNTree8.addP d3.y3Id _c1 (PNTree8.addP d3.y2Id _c1 (PNTree8.addP d3.y1Id _c1 (PNTree8.addN d3.tauId (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 2255600 225560000 22556000000 2255600000000 225560000000000)), gn) else none else none
  | .ineq8 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 then let t' := PNTree8.addN d3.y5Id (Nat.mul mult (selP p 78 772 7716 77158 771574)) (PNTree8.addP d3.y6Id (Nat.mul mult (selP p 590 5909 59096 590960 5909600)) (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 5 56 563 5634 56342)) (PNTree8.addN d3.y2Id (Nat.mul mult (selP p 220 2193 21929 219284 2192840)) (PNTree8.addP d3.y3Id (Nat.mul mult (selP p 132 1326 13262 132628 1326280)) (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 223 2222 22218 222178 2221780)) (PNTree8.addN d3.az3Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 704359 70435958 7043595805 704359580500 70435958050000))) else none else none
  | .ineq80 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let _c0 := Nat.mul mult (selP p 191 1910 19100 191000 1910000); let _c1 := Nat.mul mult (selP p 203 2030 20300 203000 2030000); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addN d3.y4Id (Nat.mul mult (selP p 772 7720 77200 772000 7720000)) (PNTree8.addP d3.y3Id _c1 (PNTree8.addP d3.y2Id _c1 (PNTree8.addN d3.y1Id (Nat.mul mult (selP p 261 2610 26100 261000 2610000)) (PNTree8.addP d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', Nat.add gp (Nat.mul mult (selP p 742000 74200000 7420000000 742000000000 74200000000000)), gn) else none else none
  | .ineq81 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i then let _c0 := Nat.mul mult (selP p 304 3035 30350 303500 3035000); let _c1 := Nat.mul mult (selP p 250 2493 24930 249300 2493000); let t' := PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addP d3.y4Id (Nat.mul mult (selP p 682 6820 68200 682000 6820000)) (PNTree8.addN d3.y3Id _c1 (PNTree8.addN d3.y2Id _c1 (PNTree8.addP d3.y1Id (Nat.mul mult (selP p 235 2357 23570 235700 2357000)) (PNTree8.addN d3.az1Id (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) (t))))))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 1605800 160580000 16058000000 1605800000000 160580000000000))) else none else none
  | .yy1 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.triBig d3.fi then let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := PNTree8.addN d3.y6Id _c0 (PNTree8.addN d3.y5Id _c0 (PNTree8.addN d3.y4Id _c0 (t))); some (t', gp, Nat.add gn (Nat.mul mult (selP p 6250000 625000000 62500000000 6250000000000 625000000000000))) else none else none
  | .yy2 => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; if bitTest dps.triSmall d3.fi then let _c0 := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000); let t' := PNTree8.addP d3.y6Id _c0 (PNTree8.addP d3.y5Id _c0 (PNTree8.addP d3.y4Id _c0 (t))); some (t', Nat.add gp (Nat.mul mult (selP p 6250000 625000000 62500000000 6250000000000 625000000000000)), gn) else none else none

/-- Dispatch one packed row to the selected family checker. -/
noncomputable def denseRowStep (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (fam : DenseFam) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
  | .m3 f => denseRowStepM3 dgc dps p f i mult t gp gn
  | .m2 f => denseRowStepM2 dgc dps p f i mult t gp gn
  | .mx f => denseRowStepMX dgc dps p f i mult t gp gn

/-- Evaluate and accumulate the listed dense linear-programming rows. -/
noncomputable def runDenseRows (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat) :
    List Nat → PNTree8 → Nat → Nat → Option (PNTree8 × Nat × Nat)
  | [], t, gp, gn => some (t, gp, gn)
  | word :: rest, t, gp, gn =>
      let fcode := Nat.land word 255
      let idx := Nat.land (Nat.shiftRight word 8) 127
      let mult := Nat.shiftRight word 15
      match decodeDenseFam fcode with
      | none => none
      | some fam =>
          match denseRowStep dgc dps p fam idx mult t gp gn with
          | none => none
          | some (t', gp', gn') => runDenseRows dgc dps p rest t' gp' gn'

/-! ## §8 Zero-Certificate Linear-Sweep `autoCloseBounds` + Leaf Checker -/

/-- Eliminate one signed coefficient with the bound selected by its sign. -/
@[inline] noncomputable def closeSlot (pos neg lo hi gp gn : Nat) : Nat × Nat :=
  if Nat.ble neg pos then
    (gp, Nat.add gn (Nat.mul (Nat.sub pos neg) lo))
  else
    (Nat.add gp (Nat.mul (Nat.sub neg pos) hi), gn)

/-- Eliminate vertex length coefficients using the current refined bounds. -/
noncomputable def closeSeqYn (dps : DenseDynState) (c200 c218 c236 c252 : Nat) :
    List Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], p, n, gp, gn => (p, n, gp, gn)
  | v :: vs, p, n, gp, gn =>
      let pos := Nat.land p PN_MASK
      let neg := Nat.land n PN_MASK
      let loYn := if bitTest dps.ynGe236 v then c236 else if bitTest dps.ynGe218 v then c218 else c200
      let hiYn := if bitTest dps.ynLe218 v then c218 else if bitTest dps.ynLe236 v then c236 else c252
      let pr := closeSlot pos neg loYn hiYn gp gn
      closeSeqYn dps c200 c218 c236 c252 vs (Nat.shiftRight p 128) (Nat.shiftRight n 128) pr.1 pr.2

/-- Eliminate normalized length columns after subtracting the target row coefficient. -/
noncomputable def closeSeqLn (sBnd sRowSub : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, p, n, gp => (p, n, gp)
  | k + 1, p, n, gp =>
      let pos := Nat.land p PN_MASK
      let neg := Nat.add (Nat.land n PN_MASK) sRowSub
      let gp' := if Nat.blt pos neg then Nat.add gp (Nat.mul (Nat.sub neg pos) sBnd) else gp
      closeSeqLn sBnd sRowSub k (Nat.shiftRight p 128) (Nat.shiftRight n 128) gp'

/-- Eliminate consecutive coefficients with one common lower and upper bound. -/
noncomputable def closeSeqConst (lo hi : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, p, n, gp, gn => (p, n, gp, gn)
  | k + 1, p, n, gp, gn =>
      let pos := Nat.land p PN_MASK
      let neg := Nat.land n PN_MASK
      let pr := closeSlot pos neg lo hi gp gn
      closeSeqConst lo hi k (Nat.shiftRight p 128) (Nat.shiftRight n 128) pr.1 pr.2

/-- Eliminate edge length coefficients using edge classes and branch refinements. -/
noncomputable def closeSeqYe (dps : DenseDynState) (c200 c225 c252 c300 s8Lo s8Hi : Nat) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | _, [], p, n, gp, gn => (p, n, gp, gn)
  | ei, ec :: ecs, p, n, gp, gn =>
      let pos := Nat.land p PN_MASK
      let neg := Nat.land n PN_MASK
      let (lo, hi) :=
        if Nat.beq ec 2 then (s8Lo, c300)
        else if Nat.beq ec 1 then (c252, s8Hi)
        else
          let lo0 := if bitTest dps.yeGe225 ei then c225 else c200
          let hi0 := if bitTest dps.yeLe225 ei then c225 else c252
          (lo0, hi0)
      let pr := closeSlot pos neg lo hi gp gn
      closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi (Nat.add ei 1) ecs
        (Nat.shiftRight p 128) (Nat.shiftRight n 128) pr.1 pr.2

/-- Eliminate a block of coefficients with zero lower bound. -/
noncomputable def closeSeqZeroLo (hi : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, p, n, gp => (p, n, gp)
  | k + 1, p, n, gp =>
      if Nat.beq p 0 && Nat.beq n 0 then (0, 0, gp)
      else
        let pos := Nat.land p PN_MASK
        let neg := Nat.land n PN_MASK
        let gp' := if Nat.blt pos neg then Nat.add gp (Nat.mul (Nat.sub neg pos) hi) else gp
        closeSeqZeroLo hi k (Nat.shiftRight p 128) (Nat.shiftRight n 128) gp'

/-- Close the dense tableau by applying bounds to the remaining variable blocks. -/
noncomputable def autoCloseBounds (dgc : DenseGraphCache) (dps : DenseDynState) (p sRowSub : Nat)
    (t : PNTree8) (gp gn : Nat) : Nat × Nat :=
  let sBnd := selP p 1000 10000 100000 1000000 10000000
  let c200 := selP p 2000 20000 200000 2000000 20000000
  let c218 := selP p 2180 21800 218000 2180000 21800000
  let c225 := selP p 2250 22500 225000 2250000 22500000
  let c236 := selP p 2360 23600 236000 2360000 23600000
  let c252 := selP p 2520 25200 252000 2520000 25200000
  let c300 := selP p 3000 30000 300000 3000000 30000000
  let s8Lo := selP p 2828 28284 282842 2828427 28284271
  let s8Hi := selP p 2829 28285 282843 2828428 28284272
  let rhoHi := selP p 1176 11755 117548 1175480 11754797
  let piHi := selP p 3142 31416 314160 3141593 31415927
  let fourPiHi := selP p 12567 125664 1256638 12566371 125663707
  let rhazimHi := selP p 3693 36929 369288 3692879 36928783
  let tauHi := selP p 1541 15410 154100 1541000 15410000
  let (p1, n1, gp1, gn1) := closeSeqYn dps c200 c218 c236 c252 dgc.elems t.accP t.accN gp gn
  let (p2, n2, gp2) := closeSeqLn sBnd sRowSub dgc.nE p1 n1 gp1
  let (p3, n3, gp3, gn3) := closeSeqConst sBnd rhoHi dgc.nE p2 n2 gp2 gn1
  let (p4, n4, gp4, gn4) := closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi 0 dgc.edgeClasses p3 n3 gp3 gn3
  let (p5, n5, gp5) := closeSeqZeroLo fourPiHi dgc.nF p4 n4 gp4
  let (p6, n6, gp6) := closeSeqZeroLo tauHi dgc.nF p5 n5 gp5
  let (p7, n7, gp7) := closeSeqZeroLo piHi dgc.nD p6 n6 gp6
  let (_, _, gp8) := closeSeqZeroLo rhazimHi dgc.nD p7 n7 gp7
  (gp8, gn4)

/-- Check the exact contradiction certified at a dense proof leaf. -/
noncomputable def checkDenseLeafSpec (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List Nat) : Bool :=
  if Nat.blt p 3 || Nat.blt 7 p then false
  else
    match runDenseRows dgc dps p rows .e 0 0 with
    | none => false
    | some (t1, gp1, gn1) =>
        if Nat.blt t1.totP PN_LIMIT && Nat.blt t1.totN PN_LIMIT then
          if infeas then
            let (gp2, gn2) := autoCloseBounds dgc dps p 0 t1 gp1 gn1
            Nat.blt gp2 gn2
          else
            let sRow := selP p 1000000 100000000 10000000000 1000000000000 100000000000000
            let D := selP p 1000000000 1000000000000 1000000000000000 1000000000000000000 1000000000000000000000
            let (gp2, gn2) := autoCloseBounds dgc dps p sRow t1 gp1 gn1
            Nat.blt gp2 (Nat.add gn2 (Nat.mul 12 D))
        else false

end Kepler.Text.LP.DenseCore.Core
