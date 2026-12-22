/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpSplitTauPent
public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanAzim

/-!
# M25Path State Sound

Kepler.Text.LP.M25.Fleet.M25PathStateSound — General-`E` `PathStateValid`
  invariant + untouched-face invariance across `lpCondTrans1` + ALL 100 M3
  general-`E` real-row supplies (80 universal + 20 untouched-root-face via `st0`),
  lane `hlp-h2b-m25-close-w1`, 2026-12-10 (PURE ADDITION).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

/-! ## §0 Inlined minimal pure-Init helpers (from retired M3CheckCore / M3CheckSoundBase /
M25CheckCore) -/

namespace Kepler.Text.LP.M3.Core

/-- Rotate the face cycle by one position. -/
def rot1 : List Nat → List Nat
  | [] => []
  | x :: t => t ++ [x]

/-- List the oriented darts joining consecutive vertices of a face cycle. -/
def listPairs (f : List Nat) : List (Nat × Nat) := f.zip (rot1 f)

/-- An oriented edge, its face and its neighbors in the face cycle. -/
structure DartInfo where
  /-- Oriented dart at the current face position. -/
  d : Nat × Nat
  /-- Index of the incident face. -/
  fi : Nat
  /-- Length of the face boundary cycle. -/
  flen : Nat
  /-- Next oriented dart in the face cycle. -/
  nextD : Nat × Nat
  /-- Previous oriented dart in the face cycle. -/
  prevD : Nat × Nat

end Kepler.Text.LP.M3.Core

namespace Kepler.Text.LP.M3.Sound

open Kepler.Text.LP.G5
open Kepler.Text.LP.M3.Core

theorem rot1_eq (f : List Nat) : Core.rot1 f = GraphData.rot1 f := by cases f <;> rfl
theorem listPairs_eq (f : List Nat) : Core.listPairs f = GraphData.listPairs f := by
  unfold Core.listPairs GraphData.listPairs; rw [rot1_eq]
@[simp] theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

end Kepler.Text.LP.M3.Sound

namespace Kepler.Text.LP.M25.Fleet.Core

open Kepler.Text.LP.M3.Core

/-- Compare labeled darts with their direction preserved. -/
@[inline] def pairEq (a b : Nat × Nat) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

/-- Compare endpoint pairs in either orientation. -/
@[inline] def upairEq (a b : Nat × Nat) : Bool :=
  (Nat.beq a.1 b.1 && Nat.beq a.2 b.2) || (Nat.beq a.1 b.2 && Nat.beq a.2 b.1)

/-- Test membership in a list of undirected endpoint pairs. -/
def inPairs (ps : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ps.any (fun p => upairEq p d)

/-- Test membership in a list of oriented darts. -/
def inDarts (ds : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ds.any (fun x => pairEq x d)

/-- Concatenate the oriented darts of all faces. -/
def listOfDartsCore (L : List (List Nat)) : List (Nat × Nat) :=
  (L.map listPairs).flatten

/-- Read the oriented dart cycle of the face containing the given dart. -/
def findFaceDartsCore (L : List (List Nat)) (d : Nat × Nat) : List (Nat × Nat) :=
  listPairs ((L.find? fun l => inDarts (listPairs l) d).getD [])

/-- Search for the dart from the supplied offset in the cycle. -/
def idxOfDartAux (d : Nat × Nat) : Nat → List (Nat × Nat) → Nat
  | i, [] => i
  | i, x :: xs => if pairEq x d then i else idxOfDartAux d (Nat.add i 1) xs

/-- Find the preceding dart in cyclic order. -/
def prevElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  if !inDarts s x then x
  else
    let i := idxOfDartAux x 0 s
    if Nat.beq i 0 then s.getLastD x else s.getD (Nat.sub i 1) x

/-- Find the succeeding dart in cyclic order. -/
def nextElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  let i := idxOfDartAux x 0 s
  if Nat.beq i (Nat.sub s.length 1) then s.headD x else s.getD (Nat.add i 1) x

/-- Find a dart's successor in its face. -/
def fListCore (L : List (List Nat)) (d : Nat × Nat) : Nat × Nat :=
  nextElCore (findFaceDartsCore L d) d

/-- Rotate a list to start at the specified offset. -/
def u2rotLCore (l : List Nat) (k : Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
      let m := Nat.mod k l.length
      l.drop m ++ l.take m

/-- Replace the face at a dart by the two cycles cut off by its diagonal. -/
def u2splitFacesAtCore : List (List Nat) → Nat × Nat → List (List Nat)
  | [], _ => []
  | f :: rest, d =>
      let prs := listPairs f
      if inDarts prs d then
        let rf0 := u2rotLCore f (idxOfDartAux d 0 prs)
        let rf := rf0.getLastD 0 :: rf0.dropLast
        if Nat.ble rf.length 3 then rf :: rest
        else rf.take 3 :: (rf.headD 0 :: rf.drop 2) :: rest
      else f :: u2splitFacesAtCore rest d

/-- Update the face flags when a split introduces two new faces. -/
def splitOldFlagsCore : List (List Nat) → List Bool → Nat × Nat → List Bool
  | [], _, _ => []
  | f :: rest, b :: bs, d =>
      let prs := listPairs f
      if inDarts prs d then
        if Nat.ble f.length 3 then false :: bs
        else false :: false :: bs
      else b :: splitOldFlagsCore rest bs d
  | _, [], _ => []

/-- Face cycles and constraints accumulated along a graph splitting path. -/
structure PathState where
  /-- Face cycles at the current certificate branch. -/
  faces : List (List Nat)
  /-- Flags recording the old faces in face-list order. -/
  oldFlags : List Bool
  /-- Pairs of vertices carrying a flat edge constraint. -/
  flatEdges : List (Nat × Nat)
  /-- Pairs of vertices carrying a superflat edge constraint. -/
  supEdges : List (Nat × Nat)
  /-- Pairs with a distance lower bound of three. -/
  ge3Pairs : List (Nat × Nat)
  /-- Pairs with a distance lower bound of the square root of eight. -/
  geS8Pairs : List (Nat × Nat)
  /-- Quadrilateral configurations retained for diagonal and apex guards. -/
  quad23s : List (Nat × Nat × Nat × Nat)

/-- Initialize the branch state from the original face list. -/
def PathState.root (faces : List (List Nat)) : PathState :=
  ⟨faces, faces.map (fun _ => true), [], [], [], [], []⟩

/-- Return the superflat, flat, or standard class code of an edge. -/
@[inline] def edgeClass (ps : PathState) (d : Nat × Nat) : Nat :=
  if inPairs ps.supEdges d then 2
  else if inPairs ps.flatEdges d then 1
  else 0

/-- Check that the dart belongs to a face left unchanged by splits. -/
def isOldFaceAtDart (ps : PathState) (d : Nat × Nat) : Bool :=
  let rec
    /-- Read the old-face flag at the first face containing the specified dart. -/
    go : List (List Nat) → List Bool → Bool
    | [], _ => false
    | f :: fs, b :: bs => if inDarts (listPairs f) d then b else go fs bs
    | _, [] => false
  go ps.faces ps.oldFlags

/-- Check whether a dart's edge is a recorded quadrilateral diagonal. -/
def isQuad23Diag (ps : PathState) (d : Nat × Nat) : Bool :=
  ps.quad23s.any (fun q => upairEq (q.1, q.2.2.1) d)

/-- Check the two successive darts for a recorded quadrilateral apex. -/
def isQuad23Apex (ps : PathState) (d nextD : Nat × Nat) : Bool :=
  ps.quad23s.any (fun q =>
    (pairEq d (q.2.1, q.2.2.1) && pairEq nextD (q.2.2.1, q.1)) ||
    (pairEq d (q.2.2.2, q.1) && pairEq nextD (q.1, q.2.2.1)))

/-- Check standard edges and the lower length bound of three on both diagonals. -/
def isQuad4Face (ps : PathState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      Nat.beq (edgeClass ps (a, b)) 0 &&
      Nat.beq (edgeClass ps (b, c)) 0 &&
      Nat.beq (edgeClass ps (c, e)) 0 &&
      Nat.beq (edgeClass ps (e, a)) 0 &&
      inPairs ps.ge3Pairs (a, c) &&
      inPairs ps.ge3Pairs (b, e)
  | _ => false

/-- Check the quadrilateral length and edge-class guards from the pentagon split. -/
def isPent1Face (ps : PathState) (d : Nat × Nat) (dinfo : DartInfo) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      inPairs ps.geS8Pairs (a, c) &&
      inPairs ps.geS8Pairs (b, e) &&
      Nat.beq (edgeClass ps dinfo.prevD) 0 &&
      Nat.beq (edgeClass ps d) 0 &&
      Nat.beq (edgeClass ps dinfo.nextD) 1 &&
      Nat.beq (edgeClass ps (dinfo.nextD.2, dinfo.prevD.1)) 0
  | _ => false

/-- Check a pentagon with standard edges and all diagonals bounded below by square root of
eight. -/
def isPent0Face (ps : PathState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e, g] =>
      Nat.beq (edgeClass ps (a, b)) 0 &&
      Nat.beq (edgeClass ps (b, c)) 0 &&
      Nat.beq (edgeClass ps (c, e)) 0 &&
      Nat.beq (edgeClass ps (e, g)) 0 &&
      Nat.beq (edgeClass ps (g, a)) 0 &&
      inPairs ps.geS8Pairs (a, c) &&
      inPairs ps.geS8Pairs (b, e) &&
      inPairs ps.geS8Pairs (c, g) &&
      inPairs ps.geS8Pairs (e, a) &&
      inPairs ps.geS8Pairs (g, b)
  | _ => false

/-- Update the face cycles and edge information for the selected quadrilateral child. -/
def PathState.stepQuad (ps : PathState) (v0 v1 v2 v3 kid : Nat) : PathState :=
  match kid with
  | 0 => { ps with
      faces := u2splitFacesAtCore ps.faces (v1, v2)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: ps.flatEdges }
  | 1 => { ps with
      faces := u2splitFacesAtCore ps.faces (v0, v1)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      flatEdges := (v1, v3) :: ps.flatEdges }
  | 2 => { ps with
      faces := u2splitFacesAtCore ps.faces (v1, v2)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      supEdges := (v0, v2) :: ps.supEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: ps.geS8Pairs
      quad23s := (v0, v1, v2, v3) :: ps.quad23s }
  | 3 => { ps with
      faces := u2splitFacesAtCore ps.faces (v0, v1)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      supEdges := (v1, v3) :: ps.supEdges
      geS8Pairs := (v1, v3) :: (v0, v2) :: ps.geS8Pairs
      quad23s := (v3, v0, v1, v2) :: ps.quad23s }
  | _ => { ps with
      ge3Pairs := (v0, v2) :: (v1, v3) :: ps.ge3Pairs
      geS8Pairs := (v0, v2) :: (v1, v3) :: ps.geS8Pairs }

/-- Update the face cycles and edge information for the selected pentagonal child. -/
def PathState.stepPent (ps : PathState) (v0 v1 v2 v3 v4 kid : Nat) : PathState :=
  match kid with
  | 0 => { ps with
      geS8Pairs := (v0, v2) :: (v1, v3) :: (v2, v4) :: (v3, v0) :: (v4, v1) :: ps.geS8Pairs }
  | 1 => { ps with
      faces := u2splitFacesAtCore ps.faces (v1, v2)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: ps.flatEdges
      geS8Pairs := (v2, v4) :: (v3, v0) :: ps.geS8Pairs }
  | 2 => { ps with
      faces := u2splitFacesAtCore ps.faces (v2, v3)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v2, v3)
      flatEdges := (v1, v3) :: ps.flatEdges
      geS8Pairs := (v3, v0) :: (v4, v1) :: ps.geS8Pairs }
  | 3 => { ps with
      faces := u2splitFacesAtCore ps.faces (v3, v4)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v3, v4)
      flatEdges := (v2, v4) :: ps.flatEdges
      geS8Pairs := (v4, v1) :: (v0, v2) :: ps.geS8Pairs }
  | 4 => { ps with
      faces := u2splitFacesAtCore ps.faces (v4, v0)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v4, v0)
      flatEdges := (v3, v0) :: ps.flatEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: ps.geS8Pairs }
  | 5 => { ps with
      faces := u2splitFacesAtCore ps.faces (v0, v1)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      flatEdges := (v4, v1) :: ps.flatEdges
      geS8Pairs := (v1, v3) :: (v2, v4) :: ps.geS8Pairs }
  | 6 =>
      let f1 := u2splitFacesAtCore ps.faces (v1, v2)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      { ps with
        faces := u2splitFacesAtCore f1 (v3, v4)
        oldFlags := splitOldFlagsCore f1 o1 (v3, v4)
        flatEdges := (v0, v2) :: (v2, v4) :: ps.flatEdges }
  | 7 =>
      let f1 := u2splitFacesAtCore ps.faces (v2, v3)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v2, v3)
      { ps with
        faces := u2splitFacesAtCore f1 (v4, v0)
        oldFlags := splitOldFlagsCore f1 o1 (v4, v0)
        flatEdges := (v1, v3) :: (v3, v0) :: ps.flatEdges }
  | 8 =>
      let f1 := u2splitFacesAtCore ps.faces (v3, v4)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v3, v4)
      { ps with
        faces := u2splitFacesAtCore f1 (v0, v1)
        oldFlags := splitOldFlagsCore f1 o1 (v0, v1)
        flatEdges := (v2, v4) :: (v4, v1) :: ps.flatEdges }
  | 9 =>
      let f1 := u2splitFacesAtCore ps.faces (v4, v0)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v4, v0)
      { ps with
        faces := u2splitFacesAtCore f1 (v1, v2)
        oldFlags := splitOldFlagsCore f1 o1 (v1, v2)
        flatEdges := (v3, v0) :: (v0, v2) :: ps.flatEdges }
  | _ =>
      let f1 := u2splitFacesAtCore ps.faces (v0, v1)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      { ps with
        faces := u2splitFacesAtCore f1 (v2, v3)
        oldFlags := splitOldFlagsCore f1 o1 (v2, v3)
        flatEdges := (v4, v1) :: (v1, v3) :: ps.flatEdges }

/-- Check the vertex order, incidence data, and guards of a quadrilateral split. -/
def checkQuadNode (ps : PathState) (v0 v1 v2 v3 : Nat) : Bool :=
  let L := ps.faces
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
  isOldFaceAtDart ps (v1, v2) &&
  isOldFaceAtDart ps (v0, v1) &&
  isOldFaceAtDart ps (v2, v3) &&
  isOldFaceAtDart ps (v3, v0)

/-- Check the second cut in a pentagonal split against the first cut's face list. -/
def checkPentCut2 (L : List (List Nat)) (d1 d2 p1 p2 p3 : Nat × Nat) : Bool :=
  let L1 := u2splitFacesAtCore L d1
  let f2 := findFaceDartsCore L1 d2
  let fp1 := findFaceDartsCore L1 p1
  let fp2 := findFaceDartsCore L1 p2
  inDarts (listOfDartsCore L1) d2 &&
  Nat.beq f2.length 4 &&
  pairEq (prevElCore f2 d2) p1 &&
  pairEq (prevElCore fp1 p1) p2 &&
  pairEq (prevElCore fp2 p2) p3

/-- Check the face cycle and all cut data needed by a pentagonal split. -/
def checkPentNode (ps : PathState) (v0 v1 v2 v3 v4 : Nat) : Bool :=
  let L := ps.faces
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
  isOldFaceAtDart ps (v0, v1) && isOldFaceAtDart ps (v1, v2) &&
  isOldFaceAtDart ps (v2, v3) && isOldFaceAtDart ps (v3, v4) &&
  isOldFaceAtDart ps (v4, v0)

end Kepler.Text.LP.M25.Fleet.Core


namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core

/-! ## §1 Pure-Init Core Helper Equalities -/

theorem pairEq_iff (a b : Nat × Nat) : pairEq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [pairEq, Bool.and_eq_true, Nat.beq_eq]

theorem upairEq_iff (a b : Nat × Nat) :
    upairEq a b = true ↔ (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1) := by
  simp [upairEq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]

theorem inPairs_iff (ps : List (Nat × Nat)) (d : Nat × Nat) :
    inPairs ps d = true ↔ ∃ p ∈ ps, (p.1 = d.1 ∧ p.2 = d.2) ∨ (p.1 = d.2 ∧ p.2 = d.1) := by
  simp [inPairs, upairEq_iff]

theorem inDarts_iff (ds : List (Nat × Nat)) (d : Nat × Nat) :
    inDarts ds d = true ↔ d ∈ ds := by
  simp [inDarts, pairEq_iff]

theorem listPairsCore_eq_asm (f : List Nat) :
    M3.Core.listPairs f = Kepler.Assembly.listPairs f := by
  rw [listPairs_eq, graphData_listPairs_eq]

private theorem zip_rot1_eq_asm (f : List Nat) :
    f.zip (GraphData.rot1 f) = Kepler.Assembly.listPairs f := graphData_listPairs_eq f

private theorem nodup_of_mem_flatten {α : Type} {l : List (List α)}
    (hnd : l.flatten.Nodup) {x : List α} (hx : x ∈ l) : x.Nodup := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hr
    · exact hnd.1
    · exact ih hnd.2.1 hr

theorem listOfDartsCore_eq (L : List (List Nat)) :
    listOfDartsCore L = listOfDarts L := by
  unfold listOfDartsCore listOfDarts
  congr 1
  exact List.map_congr_left (fun f _ => listPairsCore_eq_asm f)

theorem findFaceDartsCore_eq (L : List (List Nat)) (d : Nat × Nat) :
    findFaceDartsCore L d = findFaceDarts L d := by
  unfold findFaceDartsCore findFaceDarts
  rw [listPairsCore_eq_asm]
  congr 2
  refine List.find?_congr (fun l _ => ?_)
  rw [listPairsCore_eq_asm, Bool.eq_iff_iff, inDarts_iff, decide_eq_true_iff]

private theorem idxOfDartAux_eq (d : Nat × Nat) (s : List (Nat × Nat)) :
    ∀ k : Nat, idxOfDartAux d k s = k + s.idxOf d := by
  induction s with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    unfold idxOfDartAux
    simp only [nat_add_eq]
    by_cases h : x = d
    · subst h
      rw [ite_eq_left (by simp [pairEq_iff])]
      have : (x :: xs).idxOf x = 0 := by simp [List.idxOf, List.findIdx, List.findIdx.go]
      omega
    · rw [ite_eq_right (by simpa [pairEq_iff] using h)]
      rw [ih (k + 1)]
      have hidx : (x :: xs).idxOf d = xs.idxOf d + 1 :=
        List.idxOf_cons_ne xs (by simpa [beq_iff_eq] using h)
      omega

theorem idxOfDartAux_zero (d : Nat × Nat) (s : List (Nat × Nat)) :
    idxOfDartAux d 0 s = s.idxOf d := by
  rw [idxOfDartAux_eq]; omega

private theorem instBEqProd_eq_dec :
    (instBEqProd : BEq (Nat × Nat)) = instBEqOfDecidableEq := by
  change BEq.mk _ = BEq.mk _
  congr 1

theorem prevElCore_eq (s : List (Nat × Nat)) (x : Nat × Nat) :
    prevElCore s x = prevEl s x := by
  unfold prevElCore prevEl
  dsimp only
  by_cases h : x ∈ s
  · have hin : inDarts s x = true := (inDarts_iff s x).mpr h
    rw [hin, ite_eq_right (by simp), ite_eq_right (not_not.mpr h)]
    simp only [idxOfDartAux_zero, nat_sub_eq]
    have hidx : @List.idxOf (Nat × Nat) instBEqProd x s =
        @List.idxOf (Nat × Nat) instBEqOfDecidableEq x s :=
      congrFun (congrFun (congrArg (@List.idxOf (Nat × Nat)) instBEqProd_eq_dec) x) s
    rw [hidx]
    by_cases h0 : @List.idxOf (Nat × Nat) instBEqOfDecidableEq x s = 0
    · rw [Nat.beq_eq.mpr h0, ite_eq_left rfl, ite_eq_left h0]
    · have h0b : Nat.beq (@List.idxOf (Nat × Nat) instBEqOfDecidableEq x s) 0 = false := by
        cases hb : Nat.beq (@List.idxOf (Nat × Nat) instBEqOfDecidableEq x s) 0 with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hb) h0
      rw [h0b, ite_eq_right (by simp), ite_eq_right h0]
  · have hin : inDarts s x = false := by
      cases hb : inDarts s x with
      | false => rfl
      | true => exact absurd ((inDarts_iff s x).mp hb) h
    rw [hin]; simp only [Bool.not_false, ↓reduceIte, ite_eq_left h]

theorem nextElCore_eq (s : List (Nat × Nat)) (x : Nat × Nat) :
    nextElCore s x = nextEl s x := by
  unfold nextElCore nextEl
  simp only [idxOfDartAux_zero, nat_sub_eq, nat_add_eq]
  by_cases h : s.idxOf x = s.length - 1
  · rw [ite_eq_left (Nat.beq_eq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (by simp [Nat.beq_eq, h]), ite_eq_right h]

theorem fListCore_eq (L : List (List Nat)) (d : Nat × Nat) :
    fListCore L d = fList L d := by
  unfold fListCore fList
  rw [findFaceDartsCore_eq, nextElCore_eq]

theorem u2rotLCore_eq_of_lt {l : List Nat} {k : Nat} (hk : k < l.length) :
    u2rotLCore l k = u2rotL l k := by
  cases l with
  | nil => simp at hk
  | cons a t =>
    unfold u2rotLCore u2rotL
    simp only [nat_mod_eq, Nat.mod_eq_of_lt hk]

theorem u2splitFacesAtCore_eq (L : List (List Nat)) (d : Nat × Nat) :
    u2splitFacesAtCore L d = u2splitFacesAt L d := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
    unfold u2splitFacesAtCore u2splitFacesAt
    have hprs : M3.Core.listPairs f = f.zip (GraphData.rot1 f) := listPairs_eq f
    rw [hprs]
    by_cases h : d ∈ f.zip (GraphData.rot1 f)
    · rw [ite_eq_left ((inDarts_iff _ _).mpr h), ite_eq_left h]
      simp only [idxOfDartAux_zero]
      have hk_lt : (f.zip (GraphData.rot1 f)).idxOf d < f.length := by
        have hlt := List.idxOf_lt_length_iff.mpr h
        have hlen : (f.zip (GraphData.rot1 f)).length = f.length := by
          have h1 : f.zip (GraphData.rot1 f) = Kepler.Assembly.listPairs f := graphData_listPairs_eq
            f
          rw [h1, listPairs_length]
        omega
      rw [u2rotLCore_eq_of_lt hk_lt]
      simp only [Nat.ble_eq]
    · rw [ite_eq_right (by simp [inDarts_iff, h]), ite_eq_right h, ih]

/-! ## §3 `PathStateValid`: Geometric Invariant Along Any Face-Only Split Path -/

/-- Exact geometric invariant of an untouched original root face `fL` at face index `fi`
relative to the root standard state `st0`. -/
private theorem dist_le_252_of_estd (st : LpGeoState) {u v : V3}
    (h : ({u, v} : Set V3) ∈ ESTD st.ctx.V) : dist u v ≤ 2.52 := by
  rcases h with ⟨a, b, heq, _, _, _, hle⟩
  have hdist : dist u v = dist a b := by
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact dist_comm _ _
  have h2 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  linarith

private theorem root_dart_mem_estd {st : LpGeoState} (hstd : st.std = true)
    {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    ({st.ctx.h d.1, st.ctx.h d.2} : Set V3) ∈ ESTD st.ctx.V := by
  have hd1 := st.ctx.g_mem_dart1 hd
  rw [st.ctx.hgdec, st.hE_std hstd] at hd1
  exact hd1

/-- Relate an unchanged face, its edges, and its geometric coordinates to the root state. -/
def UntouchedFaceInv (st0 st : LpGeoState) (fL : List Nat) : Prop :=
  fL ∈ st0.ctx.L ∧
  (∀ d ∈ Kepler.Assembly.listPairs fL,
    ({st.ctx.h d.1, st.ctx.h d.2} : Set V3) ∈ ESTD st.ctx.V ∧
    sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h d.1) (st.ctx.h d.2) =
      sigmaFan 0 st0.ctx.V st0.ctx.E (st0.ctx.h d.1) (st0.ctx.h d.2) ∧
    azimDart st.ctx.V st.ctx.E (st.ctx.g d) = azimDart st0.ctx.V st0.ctx.E (st0.ctx.g d) ∧
    tauVEF_p2 st.ctx.V st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d))
      =
      tauVEF_p2 st0.ctx.V st0.ctx.E ((hypermapOfFanTl st0.ctx.V st0.ctx.E st0.ctx.hfan).face
        (st0.ctx.g d)))

/-- Exact geometric invariant of a `quad2/3` split `(v0, v1, v2, v3)` cut along `(v1, v2)`
with diagonal `{v0, v2} ∈ [√8, 3]`, `dist(v0, v2) ≤ dist(v1, v3)`, and 4 outer `ESTD` edges. -/
def Quad23Inv (st : LpGeoState) (q : Nat × Nat × Nat × Nat) : Prop :=
  let v0 := q.1; let v1 := q.2.1; let v2 := q.2.2.1; let v3 := q.2.2.2
  sqrt8 ≤ dist (st.ctx.h v0) (st.ctx.h v2) ∧
  dist (st.ctx.h v0) (st.ctx.h v2) ≤ 3 ∧
  dist (st.ctx.h v0) (st.ctx.h v2) ≤ dist (st.ctx.h v1) (st.ctx.h v3) ∧
  ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V ∧
  ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V ∧
  ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V ∧
  ({st.ctx.h v3, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V ∧
  -- Both split triangles `[v0, v1, v2]` and `[v0, v2, v3]` remain 3-faces in `st.ctx.L`!
  (v0, v1) ∈ listOfDarts st.ctx.L ∧ (v1, v2) ∈ listOfDarts st.ctx.L ∧
  (v2, v0) ∈ listOfDarts st.ctx.L ∧ (v0, v2) ∈ listOfDarts st.ctx.L ∧
  (v2, v3) ∈ listOfDarts st.ctx.L ∧ (v3, v0) ∈ listOfDarts st.ctx.L ∧
  (findFaceDarts st.ctx.L (v2, v0)).length = 3 ∧
  (findFaceDarts st.ctx.L (v0, v2)).length = 3 ∧
  prevEl (findFaceDarts st.ctx.L (v2, v0)) (v2, v0) = (v1, v2) ∧
  prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1) ∧
  prevEl (findFaceDarts st.ctx.L (v0, v1)) (v0, v1) = (v2, v0) ∧
  prevEl (findFaceDarts st.ctx.L (v0, v2)) (v0, v2) = (v3, v0) ∧
  prevEl (findFaceDarts st.ctx.L (v3, v0)) (v3, v0) = (v2, v3) ∧
  prevEl (findFaceDarts st.ctx.L (v2, v3)) (v2, v3) = (v0, v2)

/-- Full geometric invariant of `PathState` at `LpGeoState` `st`. -/
structure PathStateValid (st0 : LpGeoState) (ps : PathState) (st : LpGeoState) : Prop where
  faces_eq : st.ctx.L = ps.faces
  oldFlags_len : ps.oldFlags.length = ps.faces.length
  st0_std : st0.std = true
  st0_V : st0.ctx.V = st.ctx.V
  st0_h : st0.ctx.h = st.ctx.h
  all_edges_le3 : ∀ d ∈ listOfDarts st.ctx.L, dist (st.ctx.h d.1) (st.ctx.h d.2) ≤ 3
  flat_spec : ∀ p ∈ ps.flatEdges, 2.52 ≤ dist (st.ctx.h p.1) (st.ctx.h p.2) ∧ dist (st.ctx.h p.1)
    (st.ctx.h p.2) ≤ sqrt8
  sup_spec : ∀ p ∈ ps.supEdges, sqrt8 ≤ dist (st.ctx.h p.1) (st.ctx.h p.2) ∧ dist (st.ctx.h p.1)
    (st.ctx.h p.2) ≤ 3
  std_spec : ∀ d ∈ listOfDarts st.ctx.L, inPairs ps.flatEdges d = false → inPairs ps.supEdges d =
    false →
    ({st.ctx.h d.1, st.ctx.h d.2} : Set V3) ∈ ESTD st.ctx.V
  ge3_spec : ∀ p ∈ ps.ge3Pairs, 3 ≤ dist (st.ctx.h p.1) (st.ctx.h p.2)
  geS8_spec : ∀ p ∈ ps.geS8Pairs, sqrt8 ≤ dist (st.ctx.h p.1) (st.ctx.h p.2)
  quad23_spec : ∀ q ∈ ps.quad23s, Quad23Inv st q
  old_spec : ∀ (fi : Nat) (hfi : fi < ps.faces.length), ps.oldFlags.getD fi false = true →
    UntouchedFaceInv st0 st ps.faces[fi]

theorem PathStateValid.edgeClass_bounds {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    (edgeClass ps d = 0 → ({st.ctx.h d.1, st.ctx.h d.2} : Set V3) ∈ ESTD st.ctx.V ∧
      2 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) ∧ dist (st.ctx.h d.1) (st.ctx.h d.2) ≤ 2.52) ∧
    (edgeClass ps d = 1 → 2.52 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) ∧ dist (st.ctx.h d.1) (st.ctx.h
      d.2) ≤ sqrt8) ∧
    (edgeClass ps d = 2 → sqrt8 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) ∧ dist (st.ctx.h d.1) (st.ctx.h
      d.2) ≤ 3) := by
  have hlo2 : 2 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) := by
    simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan st.ctx.hlpfan.2.2.2.2 (st.ctx.g_mem_dart1
      hd)
  refine ⟨?_, ?_, ?_⟩
  · intro hc0
    unfold edgeClass at hc0
    split at hc0; · omega
    split at hc0; · omega
    rename_i hns hnf
    have hns' : inPairs ps.supEdges d = false := Bool.eq_false_iff.mpr hns
    have hnf' : inPairs ps.flatEdges d = false := Bool.eq_false_iff.mpr hnf
    have he := hpv.std_spec d hd hnf' hns'
    exact ⟨he, hlo2, dist_le_252_of_estd st he⟩
  · intro hc1
    unfold edgeClass at hc1
    split at hc1; · omega
    split at hc1
    · rename_i hfl
      obtain ⟨p, hp, hpe⟩ := (inPairs_iff _ _).mp hfl
      have hb := hpv.flat_spec p hp
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [← h1, ← h2, dist_comm]; exact hb
    · omega
  · intro hc2
    unfold edgeClass at hc2
    split at hc2
    · rename_i hsp
      obtain ⟨p, hp, hpe⟩ := (inPairs_iff _ _).mp hsp
      have hb := hpv.sup_spec p hp
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [← h1, ← h2, dist_comm]; exact hb
    · split at hc2 <;> omega

theorem PathStateValid.ge3_of_inPairs {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {d : Nat × Nat} (h : inPairs ps.ge3Pairs d = true) :
    3 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  obtain ⟨p, hp, hpe⟩ := (inPairs_iff _ _).mp h
  have hb := hpv.ge3_spec p hp
  rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1, ← h2]
  · rw [← h1, ← h2, dist_comm]; exact hb

theorem PathStateValid.geS8_of_inPairs {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {d : Nat × Nat} (h : inPairs ps.geS8Pairs d = true) :
    sqrt8 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  obtain ⟨p, hp, hpe⟩ := (inPairs_iff _ _).mp h
  have hb := hpv.geS8_spec p hp
  rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1, ← h2]
  · rw [← h1, ← h2, dist_comm]; exact hb

theorem PathStateValid.oldFace_at_dart {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {d : Nat × Nat} (h : isOldFaceAtDart ps d = true) :
    ({st.ctx.h d.1, st.ctx.h d.2} : Set V3) ∈ ESTD st.ctx.V := by
  have hgen : ∀ (fs : List (List Nat)) (bs : List Bool),
      bs.length = fs.length →
      (∀ (fi : Nat) (hfi : fi < fs.length), bs.getD fi false = true → UntouchedFaceInv st0 st
        fs[fi]) →
      isOldFaceAtDart.go d fs bs = true →
      ({st.ctx.h d.1, st.ctx.h d.2} : Set V3) ∈ ESTD st.ctx.V := by
    intro fs bs
    induction fs generalizing bs with
    | nil => intro _ _ hgo; simp [isOldFaceAtDart.go] at hgo
    | cons f rest ih =>
      cases bs with
      | nil => intro hlen; simp at hlen
      | cons b bs =>
        intro hlen hold hgo
        unfold isOldFaceAtDart.go at hgo
        by_cases hm : inDarts (M3.Core.listPairs f) d = true
        · rw [ite_eq_left hm] at hgo
          have hu := hold 0 (by simp) (by simpa using hgo)
          rw [inDarts_iff, listPairsCore_eq_asm] at hm
          exact (hu.2 d hm).1
        · rw [ite_eq_right hm] at hgo
          refine ih bs (by simpa using hlen) (fun fi hfi hb => ?_) hgo
          exact hold (fi + 1) (by simp; omega) (by simpa using hb)
  exact hgen ps.faces ps.oldFlags hpv.oldFlags_len hpv.old_spec h

theorem pathStateValid_root (st : LpGeoState) (hstd : st.std = true) :
    PathStateValid st (PathState.root st.ctx.L) st := by
  refine
    { faces_eq := rfl
      oldFlags_len := by simp [PathState.root]
      st0_std := hstd
      st0_V := rfl
      st0_h := rfl
      all_edges_le3 := fun d hd => by
        have h252 := dist_le_252_of_estd st (root_dart_mem_estd hstd hd)
        linarith
      flat_spec := fun _ h => by cases h
      sup_spec := fun _ h => by cases h
      std_spec := fun d hd _ _ => root_dart_mem_estd hstd hd
      ge3_spec := fun _ h => by cases h
      geS8_spec := fun _ h => by cases h
      quad23_spec := fun _ h => by cases h
      old_spec := fun fi hfi _ => by
        refine ⟨List.getElem_mem hfi, fun d hd => ?_⟩
        have hdL : d ∈ listOfDarts st.ctx.L := by
          unfold listOfDarts; rw [List.mem_flatten]
          exact ⟨Kepler.Assembly.listPairs st.ctx.L[fi], List.mem_map_of_mem (List.getElem_mem hfi),
            hd⟩
        exact ⟨root_dart_mem_estd hstd hdL, rfl, rfl, rfl⟩ }

/-! ## §4 Invariance of `PathStateValid` Across Single Split (`lpCondTrans1`) & Quad/Pent Steps -/

theorem sigmaFan_split_not_in_face {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {v w : V3}
    (hd : (v, w) ∈ dartOfFan V E) (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    sigmaFan 0 V (splitFanEdge V E v w) d.1 d.2 = sigmaFan 0 V E d.1 d.2 := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hdE1 : d ∈ dart1OfFan V E := by rwa [p22b_fs_dartOfFan_eq hfan hfs] at hdE
  have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
    intro hmem
    exact fs_diag_not_in_dart hfan hfs hd h3 (by rwa [p22b_fs_dartOfFan_eq hfan hfs])
  have hdE1' : d ∈ dartOfFan V (splitFanEdge V E v w) :=
    Or.inr (dart1_subset_splitFanEdge v w hdE1)
  have hn := n_split_fan_face hfan hfs hd h3
  dsimp only at hn
  have hne1 : d ≠ (sigmaFan 0 V E v w, v) := fun h => hface (h ▸ face_last_point hfan hd1)
  have hne2 : d ≠ fFanPair 0 V E (v, w) := fun h => hface (by
    rw [h, ← faceMapTl_apply hd1]
    exact apply_mem_orbitMap _ _)
  have hneq_a : d ≠ (sigmaFan 0 V E v w, w) := by
    intro h; have hh : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := by simpa [dart1OfFan, h] using hdE1
    exact hwv_notin (by rwa [Set.pair_comm] at hh)
  have hneq_d : d ≠ (w, sigmaFan 0 V E v w) := by
    intro h; have hh : ({w, sigmaFan 0 V E v w} : Set V3) ∈ E := by simpa [dart1OfFan, h] using hdE1
    exact hwv_notin hh
  exact congrArg Prod.snd (hn.2.2.2.2 d hdE1' hneq_a hne1 hne2 hneq_d)

/-- Key list helper for `splitOldFlagsCore` aligned with `u2splitFacesAtCore`:
every surviving `true`-flagged face at index `fi` in `u2splitFacesAtCore fs ds`
was ALREADY a `true`-flagged face in `fs` AND does NOT contain `ds`! -/
private theorem splitOldFlags_spec (fs : List (List Nat)) (bs : List Bool) (ds : Nat × Nat)
    (hnd : (listOfDarts fs).Nodup) (hlen : bs.length = fs.length) :
    (splitOldFlagsCore fs bs ds).length = (u2splitFacesAtCore fs ds).length ∧
    ∀ (fi : Nat) (hfi : fi < (u2splitFacesAtCore fs ds).length),
      (splitOldFlagsCore fs bs ds).getD fi false = true →
      ∃ (fi0 : Nat) (hfi0 : fi0 < fs.length),
        (u2splitFacesAtCore fs ds)[fi] = fs[fi0] ∧
        bs.getD fi0 false = true ∧
        ds ∉ Kepler.Assembly.listPairs fs[fi0] := by
  induction fs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [splitOldFlagsCore, u2splitFacesAtCore]
    | cons _ _ => simp at hlen
  | cons f rest ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = rest.length := by simpa using hlen
      have hnd_all : (Kepler.Assembly.listPairs f).Nodup ∧ (listOfDarts rest).Nodup ∧
          ∀ x ∈ Kepler.Assembly.listPairs f, x ∉ listOfDarts rest := by
        unfold listOfDarts at hnd
        rw [List.map_cons, List.flatten_cons, List.nodup_append] at hnd
        exact ⟨hnd.1, hnd.2.1, fun x hx hy => hnd.2.2 x hx x hy rfl⟩
      by_cases hm : inDarts (M3.Core.listPairs f) ds = true
      · simp only [splitOldFlagsCore, u2splitFacesAtCore, ite_eq_left hm]
        have hds_f : ds ∈ Kepler.Assembly.listPairs f := by
          rwa [inDarts_iff, listPairsCore_eq_asm] at hm
        have hrf_len : ((u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).getLastD 0 ::
            (u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).dropLast).length = f.length :=
              by
          have hne : f ≠ [] := by intro h; subst h; simp [Kepler.Assembly.listPairs] at hds_f
          have hrlen : (u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).length = f.length :=
            by
            unfold u2rotLCore; cases f with
            | nil => exact absurd rfl hne
            | cons a t => simp [List.length_drop, List.length_take]; omega
          simp [List.length_dropLast, hrlen]; have := List.length_pos_of_ne_nil hne; omega
        by_cases hle : Nat.ble f.length 3 = true
        · have hle_rf : Nat.ble ((u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).getLastD 0
          ::
            (u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).dropLast).length 3 = true := by
            rw [hrf_len]; exact hle
          simp only [ite_eq_left hle, ite_eq_left hle_rf]
          refine ⟨by simp [hlen'], fun fi hfi htrue => ?_⟩
          cases fi with
          | zero => simp at htrue
          | succ j =>
            have hj : j < rest.length := by simpa using hfi
            refine ⟨j + 1, by simp; omega, rfl, by simpa using htrue, ?_⟩
            intro hmem
            have : ds ∈ listOfDarts rest := by
              unfold listOfDarts; rw [List.mem_flatten]
              exact ⟨Kepler.Assembly.listPairs rest[j], List.mem_map_of_mem (List.getElem_mem hj),
                hmem⟩
            exact hnd_all.2.2 ds hds_f this
        · have hle_rf : ¬Nat.ble ((u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).getLastD
          0 ::
            (u2rotLCore f (idxOfDartAux ds 0 (M3.Core.listPairs f))).dropLast).length 3 = true := by
            rw [hrf_len]; exact hle
          simp only [ite_eq_right hle, ite_eq_right hle_rf]
          refine ⟨by simp [hlen'], fun fi hfi htrue => ?_⟩
          cases fi with
          | zero => simp at htrue
          | succ fi' =>
            cases fi' with
            | zero => simp at htrue
            | succ j =>
              have hj : j < rest.length := by simpa using hfi
              refine ⟨j + 1, by simp; omega, rfl, by simpa using htrue, ?_⟩
              intro hmem
              have : ds ∈ listOfDarts rest := by
                unfold listOfDarts; rw [List.mem_flatten]
                exact ⟨Kepler.Assembly.listPairs rest[j], List.mem_map_of_mem (List.getElem_mem hj),
                  hmem⟩
              exact hnd_all.2.2 ds hds_f this
      · simp only [splitOldFlagsCore, u2splitFacesAtCore, ite_eq_right hm]
        have hds_nf : ds ∉ Kepler.Assembly.listPairs f := by
          intro hc; exact hm ((inDarts_iff _ _).mpr (listPairsCore_eq_asm f ▸ hc))
        obtain ⟨ih_len, ih_spec⟩ := ih bs hnd_all.2.1 hlen'
        refine ⟨by simp [ih_len], fun fi hfi htrue => ?_⟩
        cases fi with
        | zero =>
          exact ⟨0, by simp, rfl, by simpa using htrue, hds_nf⟩
        | succ j =>
          have hj : j < (u2splitFacesAtCore rest ds).length := by simpa using hfi
          obtain ⟨j0, hj0, heq, hb0, hnds⟩ := ih_spec j hj (by simpa using htrue)
          exact ⟨j0 + 1, by simp; omega, heq, by simpa using hb0, hnds⟩

/-- Core single-split preservation lemma: splitting `st` at dart `ds` (`findFaceDarts` length `> 3`)
preserving `st'.ctx.V = st.ctx.V`, `st'.ctx.h = st.ctx.h`, `st'.ctx.E = addDiag st.ctx.V st.ctx.E
(st.ctx.g ds)`,
and `st'.ctx.L = u2splitFacesAt st.ctx.L ds` preserves ALL untouched faces, ALL old `quad23s`,
and ALL edge/pair invariants! -/
theorem step1_untouched_and_quad23
    (st st' : LpGeoState) {ds : Nat × Nat}
    (hds : ds ∈ listOfDarts st.ctx.L)
    (h3 : 3 < (findFaceDarts st.ctx.L ds).length)
    (hV : st'.ctx.V = st.ctx.V) (hh : st'.ctx.h = st.ctx.h)
    (hE : st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g ds))
    (hL : st'.ctx.L = u2splitFacesAt st.ctx.L ds) :
    (∀ fL ∈ st.ctx.L, ds ∉ Kepler.Assembly.listPairs fL →
      ∀ d ∈ Kepler.Assembly.listPairs fL,
        sigmaFan 0 st'.ctx.V st'.ctx.E (st'.ctx.h d.1) (st'.ctx.h d.2) =
          sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h d.1) (st.ctx.h d.2) ∧
        azimDart st'.ctx.V st'.ctx.E (st'.ctx.g d) = azimDart st.ctx.V st.ctx.E (st.ctx.g d) ∧
        tauVEF_p2 st'.ctx.V st'.ctx.E ((hypermapOfFanTl st'.ctx.V st'.ctx.E st'.ctx.hfan).face
          (st'.ctx.g d)) =
          tauVEF_p2 st.ctx.V st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face
            (st.ctx.g d))) ∧
    (∀ q, Quad23Inv st q → Quad23Inv st' q) := by
  have hds1 : st.ctx.g ds ∈ dart1OfFan st.ctx.V st.ctx.E := st.ctx.g_mem_dart1 hds
  have hds_fan : st.ctx.g ds ∈ dartOfFan st.ctx.V st.ctx.E := Or.inr hds1
  have hadd : st'.ctx.E = splitFanEdge st.ctx.V st.ctx.E (st.ctx.g ds).1 (st.ctx.g ds).2 := by
    rw [hE, addDiag_of_mem hds1]; rfl
  have h3_fan : 3 < ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g ds)).ncard := by
    rw [ctx_face_ncard_eq st.ctx hds]; exact h3
  have hg_eq : ∀ d, st'.ctx.g d = st.ctx.g d := by
    intro d; rw [st'.ctx.hgdec, st.ctx.hgdec, hh]
  constructor
  · intro fL hfL hnds d hd
    have hdL : d ∈ listOfDarts st.ctx.L := by
      unfold listOfDarts; rw [List.mem_flatten]
      exact ⟨Kepler.Assembly.listPairs fL, List.mem_map_of_mem hfL, hd⟩
    have hff_eq : findFaceDarts st.ctx.L d = Kepler.Assembly.listPairs fL :=
      Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hd
    have hnotface : st.ctx.g d ∉ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g ds)
      := by
      intro hmem
      rw [← st.ctx.face_image_eq hds, st.ctx.list_face_eq_findFaceDarts hds] at hmem
      obtain ⟨d', hd'_in, hgd'⟩ := hmem
      have hcongr0 := Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hds hd'_in
      have hd'_L : d' ∈ listOfDarts st.ctx.L := (Kepler.Text.TameLp.dart_in_face st.ctx.L d').mp
        (hcongr0.symm ▸ hd'_in)
      have hd_eq : d' = d := st.ctx.hgBij.injOn
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hd'_L))
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hdL)) hgd'
      subst hd_eq
      have hff_congr := Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hds hd'_in
      rw [hff_eq] at hff_congr
      have hds_in : ds ∈ findFaceDarts st.ctx.L ds := (Kepler.Text.TameLp.dart_in_face st.ctx.L
        ds).mpr hds
      rw [← hff_congr] at hds_in
      exact hnds hds_in
    have hd_fan : st.ctx.g d ∈ dartOfFan st.ctx.V st.ctx.E := Or.inr (st.ctx.g_mem_dart1 hdL)
    have hσ : sigmaFan 0 st'.ctx.V st'.ctx.E (st'.ctx.h d.1) (st'.ctx.h d.2) =
        sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h d.1) (st.ctx.h d.2) := by
      rw [hV, hh, hadd]
      have h := sigmaFan_split_not_in_face st.ctx.hfan st.ctx.hlpfan.2.1 hds_fan h3_fan hd_fan
        hnotface
      simpa [st.ctx.hgdec] using h
    have haz : azimDart st'.ctx.V st'.ctx.E (st'.ctx.g d) = azimDart st.ctx.V st.ctx.E (st.ctx.g d)
      := by
      rw [hV, hadd, hg_eq]
      exact azim_split_fan_face_not_in_face st.ctx.hfan st.ctx.hlpfan.2.1 hds_fan hd_fan hnotface
    have htau : tauVEF_p2 st'.ctx.V st'.ctx.E ((hypermapOfFanTl st'.ctx.V st'.ctx.E
      st'.ctx.hfan).face (st'.ctx.g d)) =
        tauVEF_p2 st.ctx.V st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g
          d)) := by
      -- First show the face set of `g d` is unchanged across `addDiag`!
      have hf_ne : (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) ∉
          ({(hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g ds)} : Set (Set (V3 ×
            V3))) := by
        intro heq; simp only [Set.mem_singleton_iff] at heq
        exact hnotface (heq ▸ Hypermap.mem_face_self _ _)
      have hf_mem : (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) ∈
          (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet :=
        ⟨st.ctx.g d, st.ctx.g_mem_dartsTl hdL, rfl⟩
      -- Show `face(st', g d) = face(st, g d)` via list hypermap (`fL` is untouched in
      -- `u2splitFacesAt st.ctx.L ds`!)
      have hfL_mem' : fL ∈ st'.ctx.L := by
        rw [hL]
        have hpres : ∀ fs : List (List Nat), fL ∈ fs → ds ∉ Kepler.Assembly.listPairs fL → fL ∈
          u2splitFacesAt fs ds := by
          intro fs hmem hnd'
          induction fs with
          | nil => cases hmem
          | cons g rest ih =>
            unfold u2splitFacesAt
            rcases List.mem_cons.mp hmem with rfl | hrest
            · have hnot : ds ∉ fL.zip (GraphData.rot1 fL) := by rwa [zip_rot1_eq_asm]
              rw [ite_eq_right hnot]; exact List.mem_cons_self ..
            · by_cases hg : ds ∈ g.zip (GraphData.rot1 g)
              · rw [ite_eq_left hg]; dsimp only
                split <;> [exact List.mem_cons_of_mem _ hrest; exact List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hrest)]
              · rw [ite_eq_right hg]; exact List.mem_cons_of_mem _ (ih hrest)
        exact hpres st.ctx.L hfL hnds
      have hdL' : d ∈ listOfDarts st'.ctx.L := by
        unfold listOfDarts; rw [List.mem_flatten]
        exact ⟨Kepler.Assembly.listPairs fL, List.mem_map_of_mem hfL_mem', hd⟩
      have hff_eq' : findFaceDarts st'.ctx.L d = Kepler.Assembly.listPairs fL :=
        Kepler.Text.TameLp.findFaceDarts_eq_of_mem st'.ctx.hL.1 hfL_mem' hd
      have hface_eq : (hypermapOfFanTl st'.ctx.V st'.ctx.E st'.ctx.hfan).face (st'.ctx.g d) =
          (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) := by
        rw [← st'.ctx.face_image_eq hdL', ← st.ctx.face_image_eq hdL,
          st'.ctx.list_face_eq_findFaceDarts hdL', st.ctx.list_face_eq_findFaceDarts hdL,
          hff_eq', hff_eq]
        ext y; simp [hg_eq]
      rw [hface_eq, hV, hadd]
      exact tau_split_fan_face_eq st.ctx.hfan st.ctx.hlpfan.2.1 hds_fan hf_mem hf_ne
    exact ⟨hσ, haz, htau⟩
  · -- `Quad23Inv` preservation: both 3-faces `[v0, v1, v2]` and `[v0, v2, v3]` have length 3,
    -- while `findFaceDarts st.ctx.L ds` has length `> 3`, so `ds` cannot be in either 3-face!
    rintro ⟨v0, v1, v2, v3⟩ hq
    rcases hq with ⟨h1, h2, h3q, he01, he12, he23, he30,
      hd01, hd12, hd20, hd02, hd23, hd30, hl20, hl02, hp20, hp12, hp01, hp02, hp30, hp23⟩
    have hpres_tri : ∀ {a b : Nat}, (a, b) ∈ listOfDarts st.ctx.L →
        (findFaceDarts st.ctx.L (a, b)).length = 3 →
        (a, b) ∈ listOfDarts st'.ctx.L ∧ findFaceDarts st'.ctx.L (a, b) = findFaceDarts st.ctx.L (a,
          b) := by
      intro a b hab hlen3
      obtain ⟨fT, hfT, hab_fT⟩ : ∃ fT ∈ st.ctx.L, (a, b) ∈ Kepler.Assembly.listPairs fT := by
        unfold listOfDarts at hab; rw [List.mem_flatten] at hab
        obtain ⟨ps, hps, hm⟩ := hab; obtain ⟨fT, hfT, rfl⟩ := List.mem_map.mp hps
        exact ⟨fT, hfT, hm⟩
      have hff_fT := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfT hab_fT
      have hnds_fT : ds ∉ Kepler.Assembly.listPairs fT := by
        intro hmem
        have hcongr := congrArg List.length (Kepler.Text.TameLp.findFaceDarts_congr_of_mem
          st.ctx.hL.1 hab (hff_fT ▸ hmem))
        rw [hlen3] at hcongr; omega
      have hfT' : fT ∈ st'.ctx.L := by
        rw [hL]
        have hpres : ∀ fs : List (List Nat), fT ∈ fs → ds ∉ Kepler.Assembly.listPairs fT → fT ∈
          u2splitFacesAt fs ds := by
          intro fs hmem hnd'
          induction fs with
          | nil => cases hmem
          | cons g rest ih =>
            unfold u2splitFacesAt
            rcases List.mem_cons.mp hmem with rfl | hrest
            · have hnot : ds ∉ fT.zip (GraphData.rot1 fT) := by rwa [zip_rot1_eq_asm]
              rw [ite_eq_right hnot]; exact List.mem_cons_self ..
            · by_cases hg : ds ∈ g.zip (GraphData.rot1 g)
              · rw [ite_eq_left hg]; dsimp only
                split <;> [exact List.mem_cons_of_mem _ hrest; exact List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hrest)]
              · rw [ite_eq_right hg]; exact List.mem_cons_of_mem _ (ih hrest)
        exact hpres st.ctx.L hfT hnds_fT
      have hab' : (a, b) ∈ listOfDarts st'.ctx.L := by
        unfold listOfDarts; rw [List.mem_flatten]
        exact ⟨Kepler.Assembly.listPairs fT, List.mem_map_of_mem hfT', hab_fT⟩
      exact ⟨hab', by rw [Kepler.Text.TameLp.findFaceDarts_eq_of_mem st'.ctx.hL.1 hfT' hab_fT,
        hff_fT]⟩
    have hff12 : findFaceDarts st.ctx.L (v1, v2) = findFaceDarts st.ctx.L (v2, v0) := by
      have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (v2, v0)).mpr hd20)
      rw [hp20] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hd20 hm
    have hff01 : findFaceDarts st.ctx.L (v0, v1) = findFaceDarts st.ctx.L (v2, v0) := by
      have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (v1, v2)).mpr hd12)
      rw [hp12, hff12] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hd20
        hm
    have hff30 : findFaceDarts st.ctx.L (v3, v0) = findFaceDarts st.ctx.L (v0, v2) := by
      have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (v0, v2)).mpr hd02)
      rw [hp02] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hd02 hm
    have hff23 : findFaceDarts st.ctx.L (v2, v3) = findFaceDarts st.ctx.L (v0, v2) := by
      have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (v3, v0)).mpr hd30)
      rw [hp30, hff30] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hd02
        hm
    obtain ⟨hd01', hf01'⟩ := hpres_tri hd01 (hff01 ▸ hl20)
    obtain ⟨hd12', hf12'⟩ := hpres_tri hd12 (hff12 ▸ hl20)
    obtain ⟨hd20', hf20'⟩ := hpres_tri hd20 hl20
    obtain ⟨hd02', hf02'⟩ := hpres_tri hd02 hl02
    obtain ⟨hd23', hf23'⟩ := hpres_tri hd23 (hff23 ▸ hl02)
    obtain ⟨hd30', hf30'⟩ := hpres_tri hd30 (hff30 ▸ hl02)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hd01', hd12', hd20', hd02', hd23', hd30',
      by rw [hf20', hl20], by rw [hf02', hl02],
      by rw [hf20', hp20], by rw [hf12', hp12], by rw [hf01', hp01],
      by rw [hf02', hp02], by rw [hf30', hp30], by rw [hf23', hp23]⟩
    all_goals simp only [hV, hh]
    · exact h1
    · exact h2
    · exact h3q
    · exact he01
    · exact he12
    · exact he23
    · exact he30

/-! ## §5 `PathStateValid` Transport for `splitQuad` (5 Kids) & `splitPent` (11 Kids) -/

/-- Helper: every dart of `u2splitFacesAt L ds` is either an old dart of `L` or one of the two
new diagonal darts `(w1, w)` / `(w, w1)` (where `prevEl (findFaceDarts L ds) ds = (w1, v)`). -/
private theorem mem_darts_u2split_cases {L : fgraph ℕ} (hL : GoodList L)
    {ds p : Nat × Nat} (hds : ds ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L ds).length)
    (hp : p ∈ listOfDarts (u2splitFacesAt L ds)) :
    p ∈ listOfDarts L ∨
    p = (ds.2, (prevEl (findFaceDarts L ds) ds).1) ∨
    p = ((prevEl (findFaceDarts L ds) ds).1, ds.2) := by
  have hperm := u2splitFacesAt_darts_perm hL hds h3
  have hm := hperm.subset hp
  simp only [List.mem_cons] at hm
  rcases hm with rfl | rfl | hold
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl hold

private theorem prevEl_list3 {α : Type} [DecidableEq α] {a b c : α} (hnd : [a, b, c].Nodup) :
    prevEl [a, b, c] a = c ∧ prevEl [a, b, c] b = a ∧ prevEl [a, b, c] c = b := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hab, hac⟩, hbc, _⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold prevEl; rw [ite_eq_right (by simp), ite_eq_left (List.idxOf_cons_self)]; rfl
  · unfold prevEl; rw [ite_eq_right (by simp)]
    have hi : [a, b, c].idxOf b = 1 := by rw [List.idxOf_cons_ne _ hab, List.idxOf_cons_self]
    rw [ite_eq_right (by omega), hi]; rfl
  · unfold prevEl; rw [ite_eq_right (by simp)]
    have hi : [a, b, c].idxOf c = 2 := by rw [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc,
      List.idxOf_cons_self]
    rw [ite_eq_right (by omega), hi]; rfl

private theorem prevEl_list4 {α : Type} [DecidableEq α] {a b c e : α} (hnd : [a, b, c, e].Nodup) :
    prevEl [a, b, c, e] a = e ∧ prevEl [a, b, c, e] b = a ∧
    prevEl [a, b, c, e] c = b ∧ prevEl [a, b, c, e] e = c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold prevEl; rw [ite_eq_right (by simp), ite_eq_left (List.idxOf_cons_self)]; rfl
  · unfold prevEl; rw [ite_eq_right (by simp)]
    have hi : [a, b, c, e].idxOf b = 1 := by rw [List.idxOf_cons_ne _ hab, List.idxOf_cons_self]
    rw [ite_eq_right (by omega), hi]; rfl
  · unfold prevEl; rw [ite_eq_right (by simp)]
    have hi : [a, b, c, e].idxOf c = 2 := by rw [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc,
      List.idxOf_cons_self]
    rw [ite_eq_right (by omega), hi]; rfl
  · unfold prevEl; rw [ite_eq_right (by simp)]
    have hi : [a, b, c, e].idxOf e = 3 := by
      rw [List.idxOf_cons_ne _ hae, List.idxOf_cons_ne _ hbe, List.idxOf_cons_ne _ hce,
        List.idxOf_cons_self]
    rw [ite_eq_right (by omega), hi]; rfl

private theorem idxOf_getElem_nodup {α : Type} [DecidableEq α] :
    ∀ (s : List α), s.Nodup → ∀ (i : Nat) (hi : i < s.length), s.idxOf s[i] = i
  | [], _, _, hi => by simp at hi
  | a :: t, _, 0, _ => List.idxOf_cons_self
  | a :: t, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hi' : i < t.length := by simpa using hi
    have hne : a ≠ t[i] := fun heq => hnd.1 (heq ▸ List.getElem_mem hi')
    rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, idxOf_getElem_nodup t hnd.2 i hi']

private theorem getLastD_eq_getElem {α : Type} :
    ∀ (s : List α) (h : 0 < s.length) (d : α), s.getLastD d = s[s.length - 1]
  | [], h, _ => by simp at h
  | [a], _, _ => rfl
  | a :: b :: t, _, d => by
    simpa [List.getLastD] using getLastD_eq_getElem (b :: t) (by simp) d

private theorem prevEl_nextEl_of_nodup {α : Type} [DecidableEq α] {s : List α} (hnd : s.Nodup)
    {x : α} (hx : x ∈ s) : prevEl s (nextEl s x) = x := by
  have hlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hpos : 0 < s.length := by omega
  unfold nextEl
  by_cases hlast : s.idxOf x = s.length - 1
  · rw [ite_eq_left hlast]
    have hhd : s.headD x = s[0] := by cases s with | nil => simp at hpos | cons _ _ => rfl
    rw [hhd]
    have hmem0 : s[0] ∈ s := List.getElem_mem hpos
    have hi0 : s.idxOf s[0] = 0 := idxOf_getElem_nodup s hnd 0 hpos
    unfold prevEl; rw [ite_eq_right (not_not.mpr hmem0), ite_eq_left hi0, getLastD_eq_getElem s hpos
      s[0]]
    have heq : s[s.length - 1] = s[s.idxOf x] := by congr 1; omega
    rw [heq]; exact List.getElem_idxOf hlt
  · rw [ite_eq_right hlast]
    have hlt1 : s.idxOf x + 1 < s.length := by omega
    have hg : s.getD (s.idxOf x + 1) x = s[s.idxOf x + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]; rfl
    rw [hg]
    have hmem1 : s[s.idxOf x + 1] ∈ s := List.getElem_mem hlt1
    have hi1 : s.idxOf s[s.idxOf x + 1] = s.idxOf x + 1 := idxOf_getElem_nodup s hnd (s.idxOf x + 1)
      hlt1
    unfold prevEl; rw [ite_eq_right (not_not.mpr hmem1), ite_eq_right (by omega), hi1]
    simp only [Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_idxOf hlt

private theorem diag_ge_252_of_split (st : LpGeoState) {a b c : Nat}
    (hab : (a, b) ∈ listOfDarts st.ctx.L) (hbc : (b, c) ∈ listOfDarts st.ctx.L)
    (h3 : 3 < (findFaceDarts st.ctx.L (b, c)).length)
    (hpb : prevEl (findFaceDarts st.ctx.L (b, c)) (b, c) = (a, b)) :
    2.52 ≤ dist (st.ctx.h a) (st.ctx.h c) := by
  have hbc1 : st.ctx.g (b, c) ∈ dart1OfFan st.ctx.V st.ctx.E := st.ctx.g_mem_dart1 hbc
  have hbc1' : (st.ctx.h b, st.ctx.h c) ∈ dart1OfFan st.ctx.V st.ctx.E := by rwa [st.ctx.hgdec] at
    hbc1
  have hab1' : (st.ctx.h a, st.ctx.h b) ∈ dart1OfFan st.ctx.V st.ctx.E := by
    have h := st.ctx.g_mem_dart1 hab; rwa [st.ctx.hgdec] at h
  have hnotE := fs_diag_not_in_dart st.ctx.hfan st.ctx.hlpfan.2.1 (Or.inr hbc1')
    (by rw [← st.ctx.hgdec (b, c), ctx_face_ncard_eq st.ctx hbc]; exact h3)
  have hσ : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h b) (st.ctx.h c) = st.ctx.h a := by
    have h := ctx_h_w1_eq_sigma st.ctx hbc; rw [hpb, st.ctx.hgdec] at h; exact h.symm
  have hnot : ({st.ctx.h a, st.ctx.h c} : Set V3) ∉ ESTD st.ctx.V := fun hc => by
    apply hnotE; rw [hσ]
    exact Or.inr (by
      change {st.ctx.h c, st.ctx.h a} ∈ st.ctx.E
      rw [Set.pair_comm]
      exact st.hE_sub hc)
  have haV : st.ctx.h a ∈ st.ctx.V := (FAN_in_setOfEdge 0 _ _ _ _ st.ctx.hfan hab1').1
  have hbV : st.ctx.h b ∈ st.ctx.V := (FAN_in_setOfEdge 0 _ _ _ _ st.ctx.hfan hbc1').1
  have hcV : st.ctx.h c ∈ st.ctx.V := (FAN_in_setOfEdge 0 _ _ _ _ st.ctx.hfan hbc1').2.1
  have hne : st.ctx.h a ≠ st.ctx.h c := by
    intro he
    have hneS : setOfEdge (st.ctx.h b) st.ctx.V st.ctx.E ≠ {st.ctx.h c} := by
      intro h1; have hgt := p22a_fs_ncard_gt1 st.ctx.hfan st.ctx.hlpfan.2.1 (st.ctx.h b) hbV
      rw [h1, Set.ncard_singleton] at hgt; omega
    have hs := (SIGMA_FAN hneS st.ctx.hfan ((properties_of_setOfEdge_fan 0 _ _ _ _ st.ctx.hfan).mp
      hbc1')).2.1
    rw [hσ] at hs; exact hs he
  by_contra hlt; push Not at hlt
  exact hnot ⟨st.ctx.h a, st.ctx.h c, rfl, haV, hcV, hne, by
    change dist (st.ctx.h a) (st.ctx.h c) ≤ 2 * h0
    unfold h0
    linarith⟩

/-- Helper: after a `quad` split at `(v1, v2)` on 4-face `[v0, v1, v2, v3]`,
both new triangles `[v0, v1, v2]` and `[v0, v2, v3]` satisfy the `Quad23Inv` dart/prevEl equations.
-/
private theorem quad_split_tri_facts {L : fgraph ℕ} (hL : GoodList L) {v0 v1 v2 v3 : Nat}
    (_h01 : (v0, v1) ∈ listOfDarts L) (h12 : (v1, v2) ∈ listOfDarts L)
    (_h23 : (v2, v3) ∈ listOfDarts L) (_h30 : (v3, v0) ∈ listOfDarts L)
    (h4 : (findFaceDarts L (v1, v2)).length = 4)
    (hp12 : prevEl (findFaceDarts L (v1, v2)) (v1, v2) = (v0, v1))
    (hp01 : prevEl (findFaceDarts L (v0, v1)) (v0, v1) = (v3, v0))
    (_hp30 : prevEl (findFaceDarts L (v3, v0)) (v3, v0) = (v2, v3))
    (hnd' : (listOfDarts (u2splitFacesAt L (v1, v2))).Nodup) :
    let L' := u2splitFacesAt L (v1, v2)
    (v0, v1) ∈ listOfDarts L' ∧ (v1, v2) ∈ listOfDarts L' ∧
    (v2, v0) ∈ listOfDarts L' ∧ (v0, v2) ∈ listOfDarts L' ∧
    (v2, v3) ∈ listOfDarts L' ∧ (v3, v0) ∈ listOfDarts L' ∧
    (findFaceDarts L' (v2, v0)).length = 3 ∧
    (findFaceDarts L' (v0, v2)).length = 3 ∧
    prevEl (findFaceDarts L' (v2, v0)) (v2, v0) = (v1, v2) ∧
    prevEl (findFaceDarts L' (v1, v2)) (v1, v2) = (v0, v1) ∧
    prevEl (findFaceDarts L' (v0, v1)) (v0, v1) = (v2, v0) ∧
    prevEl (findFaceDarts L' (v0, v2)) (v0, v2) = (v3, v0) ∧
    prevEl (findFaceDarts L' (v3, v0)) (v3, v0) = (v2, v3) ∧
    prevEl (findFaceDarts L' (v2, v3)) (v2, v3) = (v0, v2) := by
  obtain ⟨f, hf, h12_f⟩ : ∃ f ∈ L, (v1, v2) ∈ Kepler.Assembly.listPairs f := by
    unfold listOfDarts at h12; rw [List.mem_flatten] at h12
    obtain ⟨ps, hps, hm⟩ := h12; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps; exact ⟨f, hf, hm⟩
  have hff_f : findFaceDarts L (v1, v2) = Kepler.Assembly.listPairs f :=
    Kepler.Text.TameLp.findFaceDarts_eq_of_mem hL.1 hf h12_f
  have hflen : f.length = 4 := by
    have := listPairs_length f; rw [← hff_f, h4] at this; exact this.symm
  have hrf4 : let prs := f.zip (GraphData.rot1 f)
      let rf0 := u2rotL f (prs.idxOf (v1, v2))
      rf0.getLastD 0 :: rf0.dropLast = [v0, v1, v2, v3] := by
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;> simp at hflen
    have hnd_f : [(a, b), (b, c), (c, e), (e, a)].Nodup :=
      nodup_of_mem_flatten hL.1 (List.mem_map_of_mem (f := Kepler.Assembly.listPairs) hf)
    rw [hff_f] at hp12
    have h01_f : (v0, v1) ∈ Kepler.Assembly.listPairs [a, b, c, e] := by
      rw [← hp12]
      exact prevEl_mem_of_mem h12_f
    rw [Kepler.Text.TameLp.findFaceDarts_eq_of_mem hL.1 hf h01_f] at hp01
    have hlp4 : Kepler.Assembly.listPairs [a, b, c, e] = [(a, b), (b, c), (c, e), (e, a)] := rfl
    rw [hlp4] at h12_f hp12 hp01
    obtain ⟨p0, p1, p2, p3⟩ := prevEl_list4 hnd_f
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_f
    rcases hnd_f with ⟨⟨hab_bc, hab_ce, hab_ea⟩, ⟨hbc_ce, hbc_ea⟩, hce_ea, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h12_f
    have hprs_eq : [a, b, c, e].zip (GraphData.rot1 [a, b, c, e]) = [(a, b), (b, c), (c, e), (e, a)]
      := rfl
    rcases h12_f with heq | heq | heq | heq
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [p0] at hp12; cases hp12; rw [p3] at hp01; cases hp01
      dsimp only; rw [hprs_eq, List.idxOf_cons_self]; rfl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [p1] at hp12; cases hp12; rw [p0] at hp01; cases hp01
      dsimp only; rw [hprs_eq, List.idxOf_cons_ne _ hab_bc, List.idxOf_cons_self]; rfl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [p2] at hp12; cases hp12; rw [p1] at hp01; cases hp01
      dsimp only; rw [hprs_eq, List.idxOf_cons_ne _ hab_ce, List.idxOf_cons_ne _ hbc_ce,
        List.idxOf_cons_self]; rfl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [p3] at hp12; cases hp12; rw [p2] at hp01; cases hp01
      dsimp only; rw [hprs_eq, List.idxOf_cons_ne _ hab_ea, List.idxOf_cons_ne _ hbc_ea,
        List.idxOf_cons_ne _ hce_ea, List.idxOf_cons_self]; rfl
  have hrf_eq : ∀ (fs : List (List Nat)), (listOfDarts fs).Nodup →
      f ∈ fs → [v0, v1, v2] ∈ u2splitFacesAt fs (v1, v2) ∧ [v0, v2, v3] ∈ u2splitFacesAt fs (v1, v2)
        := by
    intro fs hnd_fs hf_fs
    induction fs with
    | nil => cases hf_fs
    | cons g rest ih =>
      unfold listOfDarts at hnd_fs
      rw [List.map_cons, List.flatten_cons, List.nodup_append] at hnd_fs
      unfold u2splitFacesAt
      rcases List.mem_cons.mp hf_fs with rfl | hrest
      · have h12z : (v1, v2) ∈ f.zip (GraphData.rot1 f) := by rwa [zip_rot1_eq_asm]
        rw [ite_eq_left h12z]
        dsimp only at hrf4 ⊢
        rw [hrf4]; simp
      · have hnot : (v1, v2) ∉ g.zip (GraphData.rot1 g) := by
          intro hc
          have hc1 : (v1, v2) ∈ Kepler.Assembly.listPairs g := by rwa [← zip_rot1_eq_asm]
          have hc2 : (v1, v2) ∈ listOfDarts rest :=
            List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hrest, h12_f⟩
          exact hnd_fs.2.2 (v1, v2) hc1 (v1, v2) hc2 rfl
        rw [ite_eq_right hnot]
        obtain ⟨ha, hb⟩ := ih hnd_fs.2.1 hrest
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
  obtain ⟨ht1, ht2⟩ := hrf_eq L hL.1 hf
  have mem_of : ∀ {t : List Nat} {d : Nat × Nat}, t ∈ u2splitFacesAt L (v1, v2) →
      d ∈ Kepler.Assembly.listPairs t →
      d ∈ listOfDarts (u2splitFacesAt L (v1, v2)) ∧ findFaceDarts (u2splitFacesAt L (v1, v2)) d =
        Kepler.Assembly.listPairs t :=
    fun ht hd => ⟨List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ht, hd⟩,
      Kepler.Text.TameLp.findFaceDarts_eq_of_mem hnd' ht hd⟩
  obtain ⟨m01, f01⟩ := mem_of ht1 (by simp [Kepler.Assembly.listPairs] : (v0, v1) ∈
    Kepler.Assembly.listPairs [v0, v1, v2])
  obtain ⟨m12, f12⟩ := mem_of ht1 (by simp [Kepler.Assembly.listPairs] : (v1, v2) ∈
    Kepler.Assembly.listPairs [v0, v1, v2])
  obtain ⟨m20, f20⟩ := mem_of ht1 (by simp [Kepler.Assembly.listPairs] : (v2, v0) ∈
    Kepler.Assembly.listPairs [v0, v1, v2])
  obtain ⟨m02, f02⟩ := mem_of ht2 (by simp [Kepler.Assembly.listPairs] : (v0, v2) ∈
    Kepler.Assembly.listPairs [v0, v2, v3])
  obtain ⟨m23, f23⟩ := mem_of ht2 (by simp [Kepler.Assembly.listPairs] : (v2, v3) ∈
    Kepler.Assembly.listPairs [v0, v2, v3])
  obtain ⟨m30, f30⟩ := mem_of ht2 (by simp [Kepler.Assembly.listPairs] : (v3, v0) ∈
    Kepler.Assembly.listPairs [v0, v2, v3])
  have hnd1 : [(v0, v1), (v1, v2), (v2, v0)].Nodup :=
    nodup_of_mem_flatten hnd' (List.mem_map_of_mem (f := Kepler.Assembly.listPairs) ht1)
  have hnd2 : [(v0, v2), (v2, v3), (v3, v0)].Nodup :=
    nodup_of_mem_flatten hnd' (List.mem_map_of_mem (f := Kepler.Assembly.listPairs) ht2)
  obtain ⟨t1a, t1b, t1c⟩ := prevEl_list3 hnd1
  obtain ⟨t2a, t2b, t2c⟩ := prevEl_list3 hnd2
  refine ⟨m01, m12, m20, m02, m23, m30, by rw [f20]; rfl, by rw [f02]; rfl,
    by rw [f20]; exact t1c, by rw [f12]; exact t1b, by rw [f01]; exact t1a,
    by rw [f02]; exact t2a, by rw [f30]; exact t2c, by rw [f23]; exact t2b⟩

private theorem pathStateValid_quadCut {st0 : LpGeoState} {ps : PathState}
    {st st' : LpGeoState} (hpv : PathStateValid st0 ps st)
    {ds : Nat × Nat} {u w : Nat}
    (hds : ds ∈ listOfDarts ps.faces) (h4d : (findFaceDarts ps.faces ds).length = 4)
    (hprev_u : (prevEl (findFaceDarts ps.faces ds) ds).1 = u) (hw : ds.2 = w)
    (hV : st'.ctx.V = st.ctx.V) (hh : st'.ctx.h = st.ctx.h)
    (hE : st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g ds))
    (hL' : st'.ctx.L = u2splitFacesAt ps.faces ds)
    (hdist_le3 : dist (st.ctx.h u) (st.ctx.h w) ≤ 3)
    (newFlat newSup newGeS8 : List (Nat × Nat))
    (newQ23 : List (Nat × Nat × Nat × Nat))
    (hfl : ∀ p ∈ newFlat, 2.52 ≤ dist (st'.ctx.h p.1) (st'.ctx.h p.2) ∧ dist (st'.ctx.h p.1)
      (st'.ctx.h p.2) ≤ sqrt8)
    (hsp : ∀ p ∈ newSup, sqrt8 ≤ dist (st'.ctx.h p.1) (st'.ctx.h p.2) ∧ dist (st'.ctx.h p.1)
      (st'.ctx.h p.2) ≤ 3)
    (hgs : ∀ p ∈ newGeS8, sqrt8 ≤ dist (st'.ctx.h p.1) (st'.ctx.h p.2))
    (hq23 : ∀ q ∈ newQ23, Quad23Inv st' q)
    (hdiag_in : inPairs newFlat (u, w) = true ∨ inPairs newSup (u, w) = true) :
    PathStateValid st0
      { ps with
        faces := u2splitFacesAtCore ps.faces ds
        oldFlags := splitOldFlagsCore ps.faces ps.oldFlags ds
        flatEdges := newFlat ++ ps.flatEdges
        supEdges := newSup ++ ps.supEdges
        geS8Pairs := newGeS8 ++ ps.geS8Pairs
        quad23s := newQ23 ++ ps.quad23s } st' := by
  have hL_eq := hpv.faces_eq
  have hL'_st : st'.ctx.L = u2splitFacesAt st.ctx.L ds := by rw [hL_eq]; exact hL'
  have h3d : 3 < (findFaceDarts st.ctx.L ds).length := by rw [hL_eq, h4d]; omega
  obtain ⟨hinv_old, hinv_q23⟩ := step1_untouched_and_quad23 st st' (hL_eq ▸ hds) h3d hV hh hE
    hL'_st
  obtain ⟨hflag_len, hflag_spec⟩ := splitOldFlags_spec ps.faces ps.oldFlags ds (hL_eq ▸
    st.ctx.hL.1) hpv.oldFlags_len
  refine
    { faces_eq := by rw [u2splitFacesAtCore_eq]; exact hL'
      oldFlags_len := hflag_len
      st0_std := hpv.st0_std
      st0_V := hpv.st0_V.trans hV.symm
      st0_h := hpv.st0_h.trans hh.symm
      all_edges_le3 := fun d hd => by
        rw [hh]
        rcases mem_darts_u2split_cases st.ctx.hL (hL_eq ▸ hds) h3d (hL'_st ▸ hd) with hold | hnew1
          | hnew2
        · exact hpv.all_edges_le3 d hold
        · rw [hnew1, hL_eq, hprev_u, hw, dist_comm]; exact hdist_le3
        · rw [hnew2, hL_eq, hprev_u, hw]; exact hdist_le3
      flat_spec := fun p hp => by
        rcases List.mem_append.mp hp with hn | ho
        · exact hfl p hn
        · rw [hh]; exact hpv.flat_spec p ho
      sup_spec := fun p hp => by
        rcases List.mem_append.mp hp with hn | ho
        · exact hsp p hn
        · rw [hh]; exact hpv.sup_spec p ho
      std_spec := fun d hd hnf hns => by
        have hnf_new : inPairs newFlat d = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have : inPairs (newFlat ++ ps.flatEdges) d = true := by
            rw [inPairs_iff] at hc ⊢; obtain ⟨p, hp, hpe⟩ := hc; exact ⟨p, List.mem_append_left _
              hp, hpe⟩
          rw [this] at hnf; cases hnf
        have hnf_old : inPairs ps.flatEdges d = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have : inPairs (newFlat ++ ps.flatEdges) d = true := by
            rw [inPairs_iff] at hc ⊢; obtain ⟨p, hp, hpe⟩ := hc; exact ⟨p, List.mem_append_right _
              hp, hpe⟩
          rw [this] at hnf; cases hnf
        have hns_new : inPairs newSup d = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have : inPairs (newSup ++ ps.supEdges) d = true := by
            rw [inPairs_iff] at hc ⊢; obtain ⟨p, hp, hpe⟩ := hc; exact ⟨p, List.mem_append_left _
              hp, hpe⟩
          rw [this] at hns; cases hns
        have hns_old : inPairs ps.supEdges d = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have : inPairs (newSup ++ ps.supEdges) d = true := by
            rw [inPairs_iff] at hc ⊢; obtain ⟨p, hp, hpe⟩ := hc; exact ⟨p, List.mem_append_right _
              hp, hpe⟩
          rw [this] at hns; cases hns
        rcases mem_darts_u2split_cases st.ctx.hL (hL_eq ▸ hds) h3d (hL'_st ▸ hd) with hold | hnew1
          | hnew2
        · rw [hV, hh]; exact hpv.std_spec d hold hnf_old hns_old
        · rw [hL_eq, hprev_u, hw] at hnew1; subst hnew1
          rcases hdiag_in with hf1 | hs1
          · rw [inPairs_iff] at hf1; obtain ⟨p, hp, hpe⟩ := hf1
            have : inPairs newFlat (w, u) = true := (inPairs_iff _ _).mpr ⟨p, hp, hpe.symm⟩
            rw [this] at hnf_new; cases hnf_new
          · rw [inPairs_iff] at hs1; obtain ⟨p, hp, hpe⟩ := hs1
            have : inPairs newSup (w, u) = true := (inPairs_iff _ _).mpr ⟨p, hp, hpe.symm⟩
            rw [this] at hns_new; cases hns_new
        · rw [hL_eq, hprev_u, hw] at hnew2; subst hnew2
          rcases hdiag_in with hf1 | hs1
          · rw [hf1] at hnf_new; cases hnf_new
          · rw [hs1] at hns_new; cases hns_new
      ge3_spec := fun p hp => by rw [hh]; exact hpv.ge3_spec p hp
      geS8_spec := fun p hp => by
        rcases List.mem_append.mp hp with hn | ho
        · exact hgs p hn
        · rw [hh]; exact hpv.geS8_spec p ho
      quad23_spec := fun q hq => by
        rcases List.mem_append.mp hq with hn | ho
        · exact hq23 q hn
        · exact hinv_q23 q (hpv.quad23_spec q ho)
      old_spec := fun fi hfi htrue => by
        obtain ⟨fi0, hfi0, heq_f, hb0, hnds⟩ := hflag_spec fi hfi htrue
        rw [heq_f]
        have hu0 := hpv.old_spec fi0 hfi0 hb0
        have hf0_mem : ps.faces[fi0] ∈ st.ctx.L := by rw [hL_eq]; exact List.getElem_mem hfi0
        refine ⟨hu0.1, fun d hd => ?_⟩
        obtain ⟨he_d, hσ_d, haz_d, htau_d⟩ := hu0.2 d hd
        obtain ⟨hσ', haz', htau'⟩ := hinv_old ps.faces[fi0] hf0_mem hnds d hd
        exact ⟨by rw [hV, hh]; exact he_d, hσ'.trans hσ_d, haz'.trans haz_d, htau'.trans htau_d⟩ }

/-- **Quad-split `PathStateValid` transport (all 5 children `0..4`)**. -/
theorem pathStateValid_stepQuad {st0 : LpGeoState} {ps : PathState} {st st' : LpGeoState}
    (hpv : PathStateValid st0 ps st) {v0 v1 v2 v3 : Nat}
    (hchk : checkQuadNode ps v0 v1 v2 v3 = true)
    (kid : Nat) (hkid : kid < 5)
    (hgd' : st'.ctx.gdata = cgU2 (quadSplitNode v0 v1 v2 v3) kid ⟨ps.faces⟩)
    (hstep : faceSplitStep (quadSplitNode v0 v1 v2 v3) kid st st') :
    PathStateValid st0 (ps.stepQuad v0 v1 v2 v3 kid) st' := by
  -- Unpack `checkQuadNode`
  unfold checkQuadNode at hchk
  simp only [Bool.and_eq_true, inDarts_iff, listOfDartsCore_eq, findFaceDartsCore_eq,
    prevElCore_eq, fListCore_eq, pairEq_iff, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h30⟩, h4_12⟩, h4_01⟩, hp12⟩, hp01⟩, hp30⟩, _hf12⟩,
    _hf01⟩,
    ho12⟩, ho01⟩, ho23⟩, ho30⟩
  have hL_eq : st.ctx.L = ps.faces := hpv.faces_eq
  have he01 : ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V := hpv.oldFace_at_dart ho01
  have he12 : ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V := hpv.oldFace_at_dart ho12
  have he23 : ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V := hpv.oldFace_at_dart ho23
  have he30 : ({st.ctx.h v3, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V := hpv.oldFace_at_dart ho30
  have ha_eq : st.ctx.P (.inl (.ye (v0, v2))) = dist (st.ctx.h v0) (st.ctx.h v2) := by
    simp [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec]
  have hb_eq : st.ctx.P (.inl (.ye (v1, v3))) = dist (st.ctx.h v1) (st.ctx.h v3) := by
    simp [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec]
  have hs8_le3 : sqrt8 ≤ (3 : ℝ) := by unfold sqrt8; rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdiag_ge_252_02 : 2.52 ≤ dist (st.ctx.h v0) (st.ctx.h v2) :=
    diag_ge_252_of_split st (hL_eq ▸ h01) (hL_eq ▸ h12) (by rw [hL_eq, h4_12]; omega) (hL_eq ▸ hp12)
  have hdiag_ge_252_13 : 2.52 ≤ dist (st.ctx.h v1) (st.ctx.h v3) := by
    rw [dist_comm]
    exact diag_ge_252_of_split st (hL_eq ▸ h30) (hL_eq ▸ h01) (by rw [hL_eq, h4_01]; omega) (hL_eq ▸
      hp01)
  -- Match the 5 quad kids!
  simp only [faceSplitStep, List.getD_cons_zero, List.getD_cons_succ, Int.natAbs_natCast] at hstep
  match kid with
  | 0 =>
    obtain ⟨_hab, ha8, hV, hh, hE⟩ := hstep
    rw [ha_eq] at ha8
    have hL' : st'.ctx.L = u2splitFacesAt ps.faces (v1, v2) := congrArg GraphData.faces hgd'
    exact pathStateValid_quadCut hpv h12 h4_12 (by rw [hp12]) rfl hV hh hE hL'
      (le_trans ha8 hs8_le3)
      [(v0, v2)] [] [] []
      (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        rw [hh]
        exact ⟨hdiag_ge_252_02, ha8⟩)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (Or.inl (by simp [inPairs, upairEq]))
  | 1 =>
    obtain ⟨_hba, hb8, hV, hh, hE⟩ := hstep
    rw [hb_eq] at hb8
    have hL' : st'.ctx.L = u2splitFacesAt ps.faces (v0, v1) := congrArg GraphData.faces hgd'
    exact pathStateValid_quadCut hpv h01 h4_01 (by rw [hp01]) rfl hV hh hE hL' (by
      rw [dist_comm]
      exact le_trans hb8 hs8_le3)
      [(v1, v3)] [] [] []
      (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        rw [hh]
        exact ⟨hdiag_ge_252_13, hb8⟩)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (Or.inl (by simp [inPairs, upairEq]))
  | 2 =>
    obtain ⟨hab, h8a, ha3, hV, hh, hE⟩ := hstep
    rw [ha_eq, hb_eq] at hab; rw [ha_eq] at h8a ha3
    have hL' : st'.ctx.L = u2splitFacesAt ps.faces (v1, v2) := congrArg GraphData.faces hgd'
    have hL'_st : st'.ctx.L = u2splitFacesAt st.ctx.L (v1, v2) := hL_eq ▸ hL'
    have htri := quad_split_tri_facts st.ctx.hL (hL_eq ▸ h01) (hL_eq ▸ h12) (hL_eq ▸ h23) (hL_eq ▸
      h30)
      (hL_eq ▸ h4_12) (hL_eq ▸ hp12) (hL_eq ▸ hp01) (hL_eq ▸ hp30) (hL'_st ▸ st'.ctx.hL.1)
    exact pathStateValid_quadCut hpv h12 h4_12 (by rw [hp12]) rfl hV hh hE hL' ha3
      [] [(v0, v2)] [(v0, v2), (v1, v3)] [(v0, v1, v2, v3)]
      (fun _ h => by cases h)
      (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        rw [hh]
        exact ⟨h8a, ha3⟩)
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rw [hh]
        · exact h8a
        · exact le_trans h8a hab)
      (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        unfold Quad23Inv; dsimp only; rw [hL'_st]
        exact ⟨by rw [hh]; exact h8a, by rw [hh]; exact ha3, by rw [hh]; exact hab,
          by rw [hV, hh]; exact he01, by rw [hV, hh]; exact he12,
          by rw [hV, hh]; exact he23, by rw [hV, hh]; exact he30,
          htri.1, htri.2.1, htri.2.2.1, htri.2.2.2.1, htri.2.2.2.2.1, htri.2.2.2.2.2.1,
          htri.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.1,
          htri.2.2.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.2.2.2.1,
          htri.2.2.2.2.2.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (Or.inr (by simp [inPairs, upairEq]))
  | 3 =>
    obtain ⟨hba, h8b, hb3, hV, hh, hE⟩ := hstep
    rw [ha_eq, hb_eq] at hba; rw [hb_eq] at h8b hb3
    have hL' : st'.ctx.L = u2splitFacesAt ps.faces (v0, v1) := congrArg GraphData.faces hgd'
    have hp23 : prevEl (findFaceDarts st.ctx.L (v2, v3)) (v2, v3) = (v1, v2) := by
      have hf12_L : fList st.ctx.L (v1, v2) = (v2, v3) := hL_eq.symm ▸ _hf12
      have h12_in : (v1, v2) ∈ findFaceDarts st.ctx.L (v1, v2) := (Kepler.Text.TameLp.dart_in_face
        st.ctx.L (v1, v2)).mpr (hL_eq ▸ h12)
      have hnx : (v2, v3) ∈ findFaceDarts st.ctx.L (v1, v2) := hf12_L ▸ nextEl_mem_of_mem h12_in
      have hff12 : findFaceDarts st.ctx.L (v2, v3) = findFaceDarts st.ctx.L (v1, v2) :=
        Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 (hL_eq ▸ h12) hnx
      rw [hff12]
      have hff_nd : (findFaceDarts st.ctx.L (v1, v2)).Nodup := by
        have h12L : (v1, v2) ∈ listOfDarts st.ctx.L := hL_eq ▸ h12
        unfold listOfDarts at h12L; rw [List.mem_flatten] at h12L
        obtain ⟨ps', hps', hm⟩ := h12L; obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hps'
        rw [Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hf0 hm]
        exact nodup_of_mem_flatten st.ctx.hL.1 (List.mem_map_of_mem (f := Kepler.Assembly.listPairs)
          hf0)
      have hprev_next := prevEl_nextEl_of_nodup hff_nd h12_in
      have hfl_def : @nextEl (Nat × Nat) instBEqOfDecidableEq (findFaceDarts st.ctx.L (v1, v2)) (v1,
        v2) = (v2, v3) := by
        rw [← instBEqProd_eq_dec]; exact hf12_L
      exact (congrArg (prevEl (findFaceDarts st.ctx.L (v1, v2))) hfl_def).symm.trans hprev_next
    have hL'_st : st'.ctx.L = u2splitFacesAt st.ctx.L (v0, v1) := hL_eq ▸ hL'
    have htri := quad_split_tri_facts st.ctx.hL (hL_eq ▸ h30) (hL_eq ▸ h01) (hL_eq ▸ h12) (hL_eq ▸
      h23)
      (hL_eq ▸ h4_01) (hL_eq ▸ hp01) (hL_eq ▸ hp30) hp23 (hL'_st ▸ st'.ctx.hL.1)
    exact pathStateValid_quadCut hpv h01 h4_01 (by rw [hp01]) rfl hV hh hE hL'
      (by rw [dist_comm]; exact hb3)
      [] [(v1, v3)] [(v1, v3), (v0, v2)] [(v3, v0, v1, v2)]
      (fun _ h => by cases h)
      (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        rw [hh]
        exact ⟨h8b, hb3⟩)
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rw [hh]
        · exact h8b
        · exact le_trans h8b hba)
      (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        unfold Quad23Inv; dsimp only; rw [hL'_st]
        exact ⟨by rw [hh, dist_comm]; exact h8b, by rw [hh, dist_comm]; exact hb3,
          by rw [hh, dist_comm (st.ctx.h v3) (st.ctx.h v1)]; exact hba,
          by rw [hV, hh]; exact he30, by rw [hV, hh]; exact he01,
          by rw [hV, hh]; exact he12, by rw [hV, hh]; exact he23,
          htri.1, htri.2.1, htri.2.2.1, htri.2.2.2.1, htri.2.2.2.2.1, htri.2.2.2.2.2.1,
          htri.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.1,
          htri.2.2.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.2.2.2.1,
          htri.2.2.2.2.2.2.2.2.2.2.2.2.1, htri.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (Or.inr (by simp [inPairs, upairEq]))
  | 4 =>
    obtain ⟨h3a, h3b, rfl⟩ := hstep
    rw [ha_eq] at h3a; rw [hb_eq] at h3b
    refine
      { faces_eq := hpv.faces_eq
        oldFlags_len := hpv.oldFlags_len
        st0_std := hpv.st0_std
        st0_V := hpv.st0_V
        st0_h := hpv.st0_h
        all_edges_le3 := hpv.all_edges_le3
        flat_spec := hpv.flat_spec
        sup_spec := hpv.sup_spec
        std_spec := hpv.std_spec
        ge3_spec := fun p hp => by
          simp only [PathState.stepQuad, List.mem_cons] at hp
          rcases hp with rfl | rfl | ho
          · exact h3a
          · exact h3b
          · exact hpv.ge3_spec p ho
        geS8_spec := fun p hp => by
          simp only [PathState.stepQuad, List.mem_cons] at hp
          rcases hp with rfl | rfl | ho
          · exact le_trans hs8_le3 h3a
          · exact le_trans hs8_le3 h3b
          · exact hpv.geS8_spec p ho
        quad23_spec := hpv.quad23_spec
        old_spec := hpv.old_spec }
  | _ + 5 => omega

private theorem unchangedFace_after_cut
    (cA cB : LpGeoCtx) (ds : Nat × Nat)
    (hds : ds ∈ listOfDarts cA.L) (h3d : 3 < (findFaceDarts cA.L ds).length)
    (hVc : cB.V = cA.V) (hhc : cB.h = cA.h)
    (hEc : cB.E = addDiag cA.V cA.E (cA.g ds)) (hLc : cB.L = u2splitFacesAt cA.L ds) :
    ∀ fL ∈ cA.L, ds ∉ Kepler.Assembly.listPairs fL →
      fL ∈ cB.L ∧ ∀ d ∈ Kepler.Assembly.listPairs fL,
        sigmaFan 0 cB.V cB.E (cB.h d.1) (cB.h d.2) = sigmaFan 0 cA.V cA.E (cA.h d.1) (cA.h d.2)
          ∧
        azimDart cB.V cB.E (cB.g d) = azimDart cA.V cA.E (cA.g d) ∧
        tauVEF_p2 cB.V cB.E ((hypermapOfFanTl cB.V cB.E cB.hfan).face (cB.g d)) =
          tauVEF_p2 cA.V cA.E ((hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g d)) := by
  intro fL hfL hnds
  have hds1 : cA.g ds ∈ dart1OfFan cA.V cA.E := cA.g_mem_dart1 hds
  have hds_fan : cA.g ds ∈ dartOfFan cA.V cA.E := Or.inr hds1
  have hadd : cB.E = splitFanEdge cA.V cA.E (cA.g ds).1 (cA.g ds).2 := by
    rw [hEc, addDiag_of_mem hds1]
    rfl
  have h3_fan : 3 < ((hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g ds)).ncard := by
    rw [ctx_face_ncard_eq cA hds]; exact h3d
  have hg_eq : ∀ d, cB.g d = cA.g d := fun d => by rw [cB.hgdec, cA.hgdec, hhc]
  have hfL' : fL ∈ cB.L := by
    rw [hLc]
    have hpres : ∀ fs : List (List Nat), fL ∈ fs → ds ∉ Kepler.Assembly.listPairs fL → fL ∈
      u2splitFacesAt fs ds := by
      intro fs hm hnd'; induction fs with
      | nil => cases hm
      | cons g rest ih =>
        unfold u2splitFacesAt
        rcases List.mem_cons.mp hm with rfl | hr
        · rw [ite_eq_right (by rwa [zip_rot1_eq_asm])]; exact List.mem_cons_self ..
        · by_cases hg : ds ∈ g.zip (GraphData.rot1 g)
          · rw [ite_eq_left hg]; dsimp only; split <;> [exact List.mem_cons_of_mem _ hr; exact
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)]
          · rw [ite_eq_right hg]; exact List.mem_cons_of_mem _ (ih hr)
    exact hpres cA.L hfL hnds
  refine ⟨hfL', fun d hd => ?_⟩
  have hdL : d ∈ listOfDarts cA.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, hd⟩
  have hdL' : d ∈ listOfDarts cB.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL', hd⟩
  have hffA := Kepler.Text.TameLp.findFaceDarts_eq_of_mem cA.hL.1 hfL hd
  have hffB := Kepler.Text.TameLp.findFaceDarts_eq_of_mem cB.hL.1 hfL' hd
  have hnotface : cA.g d ∉ (hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g ds) := by
    intro hmem
    rw [← cA.face_image_eq hds, cA.list_face_eq_findFaceDarts hds] at hmem
    obtain ⟨d', hd'_in, hgd'⟩ := hmem
    have hcongr0 := Kepler.Text.TameLp.findFaceDarts_congr_of_mem cA.hL.1 hds hd'_in
    have hd'_L : d' ∈ listOfDarts cA.L := (Kepler.Text.TameLp.dart_in_face cA.L d').mp
      (hcongr0.symm ▸ hd'_in)
    have hd_eq : d' = d := cA.hgBij.injOn (Finset.mem_coe.mpr (List.mem_toFinset.mpr hd'_L))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr hdL)) hgd'
    subst hd_eq
    have hcongr := Kepler.Text.TameLp.findFaceDarts_congr_of_mem cA.hL.1 hds hd'_in
    rw [hffA] at hcongr
    have hds_in : ds ∈ findFaceDarts cA.L ds := (Kepler.Text.TameLp.dart_in_face cA.L ds).mpr
      hds
    rw [← hcongr] at hds_in; exact hnds hds_in
  have hd_fan : cA.g d ∈ dartOfFan cA.V cA.E := Or.inr (cA.g_mem_dart1 hdL)
  have hσ : sigmaFan 0 cB.V cB.E (cB.h d.1) (cB.h d.2) = sigmaFan 0 cA.V cA.E (cA.h d.1) (cA.h
    d.2) := by
    rw [hVc, hhc, hadd]
    simpa [cA.hgdec] using sigmaFan_split_not_in_face cA.hfan cA.hlpfan.2.1 hds_fan h3_fan
      hd_fan hnotface
  have haz : azimDart cB.V cB.E (cB.g d) = azimDart cA.V cA.E (cA.g d) := by
    rw [hVc, hadd, hg_eq]
    exact azim_split_fan_face_not_in_face cA.hfan cA.hlpfan.2.1 hds_fan hd_fan hnotface
  have hface_eq : (hypermapOfFanTl cB.V cB.E cB.hfan).face (cB.g d) =
      (hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g d) := by
    rw [← cB.face_image_eq hdL', ← cA.face_image_eq hdL,
      cB.list_face_eq_findFaceDarts hdL', cA.list_face_eq_findFaceDarts hdL, hffB, hffA]
    ext y; simp [hg_eq]
  have hf_ne : (hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g d) ∉
      ({(hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g ds)} : Set (Set (V3 × V3))) := by
    intro heq; simp only [Set.mem_singleton_iff] at heq
    exact hnotface (heq ▸ Hypermap.mem_face_self _ _)
  have htau : tauVEF_p2 cB.V cB.E ((hypermapOfFanTl cB.V cB.E cB.hfan).face (cB.g d)) =
      tauVEF_p2 cA.V cA.E ((hypermapOfFanTl cA.V cA.E cA.hfan).face (cA.g d)) := by
    rw [hface_eq, hVc, hadd]
    exact tau_split_fan_face_eq cA.hfan cA.hlpfan.2.1 hds_fan ⟨cA.g d, cA.g_mem_dartsTl hdL,
      rfl⟩ hf_ne
  exact ⟨hσ, haz, htau⟩

private theorem pentagon_diagonal_ge {st0 : LpGeoState} {ps : PathState}
    {st : LpGeoState} (hpv : PathStateValid st0 ps st) :
    ∀ {a b c : Nat},
    (a, b) ∈ listOfDarts ps.faces → (b, c) ∈ listOfDarts ps.faces →
    (findFaceDarts ps.faces (b, c)).length = 5 →
    prevEl (findFaceDarts ps.faces (b, c)) (b, c) = (a, b) →
    2.52 ≤ dist (st.ctx.h a) (st.ctx.h c) := by
  have hL_eq := hpv.faces_eq
  intro a b c hab hbc h5d hpb
  exact diag_ge_252_of_split st (hL_eq ▸ hab) (hL_eq ▸ hbc)
    (by rw [hL_eq, h5d]; omega) (hL_eq ▸ hpb)

private theorem pathStateValid_pentagonCut {st0 : LpGeoState} {ps : PathState}
    {st st' : LpGeoState} (hpv : PathStateValid st0 ps st)
    {a b c : Nat}
    (hab : (a, b) ∈ listOfDarts ps.faces) (hbc : (b, c) ∈ listOfDarts ps.faces)
    (h5d : (findFaceDarts ps.faces (b, c)).length = 5)
    (hpb : prevEl (findFaceDarts ps.faces (b, c)) (b, c) = (a, b))
    (hac8 : dist (st.ctx.h a) (st.ctx.h c) ≤ sqrt8)
    (hV : st'.ctx.V = st.ctx.V) (hh : st'.ctx.h = st.ctx.h)
    (hE : st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g (b, c)))
    (hL' : st'.ctx.L = u2splitFacesAt ps.faces (b, c))
    (g1 g2 : Nat × Nat)
    (hg1 : sqrt8 ≤ dist (st.ctx.h g1.1) (st.ctx.h g1.2))
    (hg2 : sqrt8 ≤ dist (st.ctx.h g2.1) (st.ctx.h g2.2)) :
    PathStateValid st0
      { ps with
        faces := u2splitFacesAtCore ps.faces (b, c)
        oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (b, c)
        flatEdges := (a, c) :: ps.flatEdges
        geS8Pairs := g1 :: g2 :: ps.geS8Pairs } st' := by
  have hL_eq := hpv.faces_eq
  have hs8_le3 : sqrt8 ≤ (3 : ℝ) := by
    unfold sqrt8
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hL'_st : st'.ctx.L = u2splitFacesAt st.ctx.L (b, c) := hL_eq ▸ hL'
  have h3d : 3 < (findFaceDarts st.ctx.L (b, c)).length := by rw [hL_eq, h5d]; omega
  obtain ⟨hinv_old, hinv_q23⟩ := step1_untouched_and_quad23 st st' (hL_eq ▸ hbc) h3d hV hh hE
    hL'_st
  obtain ⟨hflag_len, hflag_spec⟩ := splitOldFlags_spec ps.faces ps.oldFlags (b, c) (hL_eq ▸
    st.ctx.hL.1) hpv.oldFlags_len
  have hge252 := pentagon_diagonal_ge hpv hab hbc h5d hpb
  refine
    { faces_eq := by rw [u2splitFacesAtCore_eq]; exact hL'
      oldFlags_len := hflag_len
      st0_std := hpv.st0_std
      st0_V := hpv.st0_V.trans hV.symm
      st0_h := hpv.st0_h.trans hh.symm
      all_edges_le3 := fun d hd => by
        rw [hh]
        rcases mem_darts_u2split_cases st.ctx.hL (hL_eq ▸ hbc) h3d (hL'_st ▸ hd) with hold | hnew1
          | hnew2
        · exact hpv.all_edges_le3 d hold
        · rw [hnew1, hL_eq, hpb, dist_comm]; exact le_trans hac8 hs8_le3
        · rw [hnew2, hL_eq, hpb]; exact le_trans hac8 hs8_le3
      flat_spec := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | ho
        · rw [hh]; exact ⟨hge252, hac8⟩
        · rw [hh]; exact hpv.flat_spec p ho
      sup_spec := fun p hp => by rw [hh]; exact hpv.sup_spec p hp
      std_spec := fun d hd hnf hns => by
        have hnf' : upairEq (a, c) d = false ∧ inPairs ps.flatEdges d = false := by
          simpa [inPairs, Bool.or_eq_false_iff] using hnf
        rcases mem_darts_u2split_cases st.ctx.hL (hL_eq ▸ hbc) h3d (hL'_st ▸ hd) with hold | hnew1
          | hnew2
        · rw [hV, hh]; exact hpv.std_spec d hold hnf'.2 hns
        · rw [hL_eq, hpb] at hnew1; subst hnew1
          have : upairEq (a, c) (c, a) = true := by simp [upairEq]
          rw [this] at hnf'; cases hnf'.1
        · rw [hL_eq, hpb] at hnew2; subst hnew2
          have : upairEq (a, c) (a, c) = true := by simp [upairEq]
          rw [this] at hnf'; cases hnf'.1
      ge3_spec := fun p hp => by rw [hh]; exact hpv.ge3_spec p hp
      geS8_spec := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hh]; exact hg1
        · rcases List.mem_cons.mp hp' with rfl | ho
          · rw [hh]; exact hg2
          · rw [hh]; exact hpv.geS8_spec p ho
      quad23_spec := fun q hq => hinv_q23 q (hpv.quad23_spec q hq)
      old_spec := fun fi hfi htrue => by
        obtain ⟨fi0, hfi0, heq_f, hb0, hnds⟩ := hflag_spec fi hfi htrue
        rw [heq_f]
        have hu0 := hpv.old_spec fi0 hfi0 hb0
        have hf0_mem : ps.faces[fi0] ∈ st.ctx.L := by rw [hL_eq]; exact List.getElem_mem hfi0
        refine ⟨hu0.1, fun d hd => ?_⟩
        obtain ⟨he_d, hσ_d, haz_d, htau_d⟩ := hu0.2 d hd
        obtain ⟨hσ', haz', htau'⟩ := hinv_old ps.faces[fi0] hf0_mem hnds d hd
        exact ⟨by rw [hV, hh]; exact he_d, hσ'.trans hσ_d, haz'.trans haz_d, htau'.trans htau_d⟩ }

private theorem pathStateValid_pentagonTwoCuts {st0 : LpGeoState} {ps : PathState}
    {st st' : LpGeoState} (hpv : PathStateValid st0 ps st)
    {a1 b1 c1 a2 b2 c2 : Nat}
    (hab1 : (a1, b1) ∈ listOfDarts ps.faces) (hbc1 : (b1, c1) ∈ listOfDarts ps.faces)
    (h5_1' : (findFaceDarts ps.faces (b1, c1)).length = 5)
    (hpb1 : prevEl (findFaceDarts ps.faces (b1, c1)) (b1, c1) = (a1, b1))
    (hab2 : (a2, b2) ∈ listOfDarts ps.faces) (hbc2 : (b2, c2) ∈ listOfDarts ps.faces)
    (h5_2' : (findFaceDarts ps.faces (b2, c2)).length = 5)
    (hpb2 : prevEl (findFaceDarts ps.faces (b2, c2)) (b2, c2) = (a2, b2))
    (hcut2 : checkPentCut2 ps.faces (b1, c1) (b2, c2) (a2, b2) (a1, a2) (c2, a1) = true)
    (hac1 : dist (st.ctx.h a1) (st.ctx.h c1) ≤ sqrt8)
    (hac2 : dist (st.ctx.h a2) (st.ctx.h c2) ≤ sqrt8)
    (hV : st'.ctx.V = st.ctx.V) (hh : st'.ctx.h = st.ctx.h)
    (hE : st'.ctx.E = addDiag st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g (b1, c1))) (st.ctx.g
      (b2, c2)))
    (hL' : st'.ctx.L = u2splitFacesAt (u2splitFacesAt ps.faces (b1, c1)) (b2, c2)) :
    let f1 := u2splitFacesAtCore ps.faces (b1, c1)
    let o1 := splitOldFlagsCore ps.faces ps.oldFlags (b1, c1)
    PathStateValid st0
      { ps with
        faces := u2splitFacesAtCore f1 (b2, c2)
        oldFlags := splitOldFlagsCore f1 o1 (b2, c2)
        flatEdges := (a1, c1) :: (a2, c2) :: ps.flatEdges } st' := by
  have hL_eq := hpv.faces_eq
  have hs8_le3 : sqrt8 ≤ (3 : ℝ) := by
    unfold sqrt8
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  unfold checkPentCut2 at hcut2
  simp only [Bool.and_eq_true, inDarts_iff, listOfDartsCore_eq, findFaceDartsCore_eq,
    prevElCore_eq, u2splitFacesAtCore_eq, pairEq_iff, Nat.beq_eq] at hcut2
  rcases hcut2 with ⟨⟨⟨⟨hbc2_L1, h4_2⟩, hpb2_L1⟩, _hp2b⟩, _hp2c⟩
  have h3_1 : 3 < (findFaceDarts st.ctx.L (b1, c1)).length := by rw [hL_eq, h5_1']; omega
  have h3_2 : 3 < (findFaceDarts (u2splitFacesAt st.ctx.L (b1, c1)) (b2, c2)).length := by
    rw [hL_eq, h4_2]
    omega
  let ctx1 := lpCondTrans1 st.ctx (hL_eq ▸ hbc1) h3_1
  -- The intermediate fan context suffices to transport the untouched face invariants.
  have hge1 := pentagon_diagonal_ge hpv hab1 hbc1 h5_1' hpb1
  have hge2 := pentagon_diagonal_ge hpv hab2 hbc2 h5_2' hpb2
  have hL1_eq : ctx1.L = u2splitFacesAt ps.faces (b1, c1) := by
    change u2splitFacesAt st.ctx.L (b1, c1) = _
    rw [hL_eq]
  have hL'_st : st'.ctx.L = u2splitFacesAt ctx1.L (b2, c2) := by rw [hL1_eq]; exact hL'
  have hf1_eq : u2splitFacesAtCore ps.faces (b1, c1) = u2splitFacesAt ps.faces (b1, c1) :=
    u2splitFacesAtCore_eq _ _
  obtain ⟨hfl1_len, hfl1_spec⟩ := splitOldFlags_spec ps.faces ps.oldFlags (b1, c1) (hL_eq ▸
    st.ctx.hL.1) hpv.oldFlags_len
  obtain ⟨hfl2_len, hfl2_spec⟩ := splitOldFlags_spec (u2splitFacesAtCore ps.faces (b1, c1))
    (splitOldFlagsCore ps.faces ps.oldFlags (b1, c1)) (b2, c2) (by rw [hf1_eq, ← hL1_eq]; exact
      ctx1.hL.1) hfl1_len
  -- Two-step `darts` classification
  have hdarts_cls : ∀ d ∈ listOfDarts st'.ctx.L,
      d ∈ listOfDarts st.ctx.L ∨ d = (c1, a1) ∨ d = (a1, c1) ∨ d = (c2, a2) ∨ d = (a2, c2) := by
    intro d hd
    rcases mem_darts_u2split_cases ctx1.hL (hL1_eq ▸ hbc2_L1) (by rw [hL1_eq, h4_2]; omega)
      (hL'_st ▸ hd) with hd1 | hn2a | hn2b
    · rcases mem_darts_u2split_cases st.ctx.hL (hL_eq ▸ hbc1) h3_1 hd1 with hd0 | hn1a | hn1b
      · exact Or.inl hd0
      · rw [hL_eq, hpb1] at hn1a; exact Or.inr (Or.inl hn1a)
      · rw [hL_eq, hpb1] at hn1b; exact Or.inr (Or.inr (Or.inl hn1b))
    · rw [hL1_eq, hpb2_L1] at hn2a; exact Or.inr (Or.inr (Or.inr (Or.inl hn2a)))
    · rw [hL1_eq, hpb2_L1] at hn2b; exact Or.inr (Or.inr (Or.inr (Or.inr hn2b)))
  have hstep1 := unchangedFace_after_cut st.ctx ctx1 (b1, c1) (hL_eq ▸ hbc1) h3_1 rfl rfl rfl rfl
  have hstep2 := unchangedFace_after_cut ctx1 st'.ctx (b2, c2) (hL1_eq ▸ hbc2_L1)
    (by rw [hL1_eq, h4_2]; omega) hV hh (by rw [hE]; rfl) hL'_st
  refine
    { faces_eq := by rw [u2splitFacesAtCore_eq, hf1_eq]; exact hL'
      oldFlags_len := hfl2_len
      st0_std := hpv.st0_std
      st0_V := hpv.st0_V.trans hV.symm
      st0_h := hpv.st0_h.trans hh.symm
      all_edges_le3 := fun d hd => by
        rw [hh]
        rcases hdarts_cls d hd with hd0 | rfl | rfl | rfl | rfl
        · exact hpv.all_edges_le3 d hd0
        · rw [dist_comm]; exact le_trans hac1 hs8_le3
        · exact le_trans hac1 hs8_le3
        · rw [dist_comm]; exact le_trans hac2 hs8_le3
        · exact le_trans hac2 hs8_le3
      flat_spec := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hh]; exact ⟨hge1, hac1⟩
        · rcases List.mem_cons.mp hp' with rfl | ho
          · rw [hh]; exact ⟨hge2, hac2⟩
          · rw [hh]; exact hpv.flat_spec p ho
      sup_spec := fun p hp => by rw [hh]; exact hpv.sup_spec p hp
      std_spec := fun d hd hnf hns => by
        have hnf' : upairEq (a1, c1) d = false ∧ upairEq (a2, c2) d = false ∧ inPairs ps.flatEdges
          d = false := by
          simpa [inPairs, Bool.or_eq_false_iff, and_assoc] using hnf
        rcases hdarts_cls d hd with hd0 | rfl | rfl | rfl | rfl
        · rw [hV, hh]; exact hpv.std_spec d hd0 hnf'.2.2 hns
        · have : upairEq (a1, c1) (c1, a1) = true := by simp [upairEq]
          rw [this] at hnf'; cases hnf'.1
        · have : upairEq (a1, c1) (a1, c1) = true := by simp [upairEq]
          rw [this] at hnf'; cases hnf'.1
        · have : upairEq (a2, c2) (c2, a2) = true := by simp [upairEq]
          rw [this] at hnf'; cases hnf'.2.1
        · have : upairEq (a2, c2) (a2, c2) = true := by simp [upairEq]
          rw [this] at hnf'; cases hnf'.2.1
      ge3_spec := fun p hp => by rw [hh]; exact hpv.ge3_spec p hp
      geS8_spec := fun p hp => by rw [hh]; exact hpv.geS8_spec p hp
      quad23_spec := fun q hq => by
        -- Both cuts are on faces of length 5 and 4, so every 3-face of `q` survives both cuts!
        have hq0 := hpv.quad23_spec q hq
        rcases q with ⟨q0, q1, q2, q3⟩
        rcases hq0 with ⟨hq1, hq2, hq3, he0, he1, he2, he3,
          hd01, hd12, hd20, hd02, hd23, hd30, hl20, hl02, hp20, hp12q, hp01q, hp02q, hp30q, hp23q⟩
        have hpres_tri2 : ∀ {u w : Nat}, (u, w) ∈ listOfDarts st.ctx.L →
            (findFaceDarts st.ctx.L (u, w)).length = 3 →
            (u, w) ∈ listOfDarts st'.ctx.L ∧ findFaceDarts st'.ctx.L (u, w) = findFaceDarts
              st.ctx.L (u, w) := by
          intro u w huw hlen3
          obtain ⟨fT, hfT, huw_fT⟩ : ∃ fT ∈ st.ctx.L, (u, w) ∈ Kepler.Assembly.listPairs fT := by
            unfold listOfDarts at huw; rw [List.mem_flatten] at huw
            obtain ⟨ps', hps', hm⟩ := huw; obtain ⟨fT, hfT, rfl⟩ := List.mem_map.mp hps'; exact
              ⟨fT, hfT, hm⟩
          have hff0 := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfT huw_fT
          have hnds1 : (b1, c1) ∉ Kepler.Assembly.listPairs fT := fun hm => by
            have h := congrArg List.length (Kepler.Text.TameLp.findFaceDarts_congr_of_mem
              st.ctx.hL.1 huw (hff0 ▸ hm))
            rw [hlen3] at h; omega
          have hfT1 : fT ∈ ctx1.L := (hstep1 fT hfT hnds1).1
          have huw1 : (u, w) ∈ listOfDarts ctx1.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem
            hfT1, huw_fT⟩
          have hff1 := Kepler.Text.TameLp.findFaceDarts_eq_of_mem ctx1.hL.1 hfT1 huw_fT
          have hnds2 : (b2, c2) ∉ Kepler.Assembly.listPairs fT := fun hm => by
            have h := congrArg List.length (Kepler.Text.TameLp.findFaceDarts_congr_of_mem
              ctx1.hL.1 huw1 (hff1 ▸ hm))
            rw [hff1, ← hff0, hlen3, hL1_eq, h4_2] at h; omega
          have hfT2 : fT ∈ st'.ctx.L := (hstep2 fT hfT1 hnds2).1
          have huw2 : (u, w) ∈ listOfDarts st'.ctx.L := List.mem_flatten.mpr ⟨_,
            List.mem_map_of_mem hfT2, huw_fT⟩
          exact ⟨huw2, by rw [Kepler.Text.TameLp.findFaceDarts_eq_of_mem st'.ctx.hL.1 hfT2 huw_fT,
            hff0]⟩
        have hff12 : findFaceDarts st.ctx.L (q1, q2) = findFaceDarts st.ctx.L (q2, q0) := by
          have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (q2, q0)).mpr
            hd20)
          rw [hp20] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hd20 hm
        have hff01 : findFaceDarts st.ctx.L (q0, q1) = findFaceDarts st.ctx.L (q2, q0) := by
          have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (q1, q2)).mpr
            hd12)
          rw [hp12q, hff12] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1
            hd20 hm
        have hff30 : findFaceDarts st.ctx.L (q3, q0) = findFaceDarts st.ctx.L (q0, q2) := by
          have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (q0, q2)).mpr
            hd02)
          rw [hp02q] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hd02
            hm
        have hff23 : findFaceDarts st.ctx.L (q2, q3) = findFaceDarts st.ctx.L (q0, q2) := by
          have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face st.ctx.L (q3, q0)).mpr
            hd30)
          rw [hp30q, hff30] at hm; exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1
            hd02 hm
        obtain ⟨hd01', hf01'⟩ := hpres_tri2 hd01 (hff01 ▸ hl20)
        obtain ⟨hd12', hf12'⟩ := hpres_tri2 hd12 (hff12 ▸ hl20)
        obtain ⟨hd20', hf20'⟩ := hpres_tri2 hd20 hl20
        obtain ⟨hd02', hf02'⟩ := hpres_tri2 hd02 hl02
        obtain ⟨hd23', hf23'⟩ := hpres_tri2 hd23 (hff23 ▸ hl02)
        obtain ⟨hd30', hf30'⟩ := hpres_tri2 hd30 (hff30 ▸ hl02)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hd01', hd12', hd20', hd02', hd23', hd30',
          by rw [hf20', hl20], by rw [hf02', hl02],
          by rw [hf20', hp20], by rw [hf12', hp12q], by rw [hf01', hp01q],
          by rw [hf02', hp02q], by rw [hf30', hp30q], by rw [hf23', hp23q]⟩
        all_goals simp only [hV, hh]
        · exact hq1
        · exact hq2
        · exact hq3
        · exact he0
        · exact he1
        · exact he2
        · exact he3
      old_spec := fun fi hfi htrue => by
        obtain ⟨fi1, hfi1, heq2, hb1, hnds2⟩ := hfl2_spec fi hfi htrue
        obtain ⟨fi0, hfi0, heq1, hb0, hnds1⟩ := hfl1_spec fi1 hfi1 hb1
        rw [heq2, heq1]
        have hu0 := hpv.old_spec fi0 hfi0 hb0
        have hf0_mem : ps.faces[fi0] ∈ st.ctx.L := by rw [hL_eq]; exact List.getElem_mem hfi0
        have ⟨hf1_mem, hs1⟩ := hstep1 ps.faces[fi0] hf0_mem hnds1
        have ⟨_, hs2⟩ := hstep2 ps.faces[fi0] hf1_mem (by rwa [heq1] at hnds2)
        refine ⟨hu0.1, fun d hd => ?_⟩
        obtain ⟨he_d, hσ_d, haz_d, htau_d⟩ := hu0.2 d hd
        obtain ⟨hσ1, haz1, htau1⟩ := hs1 d hd
        obtain ⟨hσ2, haz2, htau2⟩ := hs2 d hd
        exact ⟨by rw [hV, hh]; exact he_d,
          hσ2.trans (hσ1.trans hσ_d), haz2.trans (haz1.trans haz_d), htau2.trans (htau1.trans
            htau_d)⟩ }
-- Match all 11 pentagon children!

/-- **Pent-split `PathStateValid` transport (all 11 children `0..10`)**. -/
theorem pathStateValid_stepPent {st0 : LpGeoState} {ps : PathState} {st st' : LpGeoState}
    (hpv : PathStateValid st0 ps st) {v0 v1 v2 v3 v4 : Nat}
    (hchk : checkPentNode ps v0 v1 v2 v3 v4 = true)
    (kid : Nat) (hkid : kid < 11)
    (hgd' : st'.ctx.gdata = cgU2 (pentSplitNode v0 v1 v2 v3 v4) kid ⟨ps.faces⟩)
    (hstep : faceSplitStep (pentSplitNode v0 v1 v2 v3 v4) kid st st') :
    PathStateValid st0 (ps.stepPent v0 v1 v2 v3 v4 kid) st' := by
  unfold checkPentNode at hchk
  simp only [Bool.and_eq_true, inDarts_iff, listOfDartsCore_eq, findFaceDartsCore_eq,
    prevElCore_eq, pairEq_iff, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩,
    h5_0⟩, h5_1⟩, h5_2⟩, h5_3⟩, h5_4⟩,
    hp12⟩, hp01⟩, hp40⟩, hp34⟩, hp23⟩,
    hc02⟩, hc13⟩, hc24⟩, hc30⟩, hc41⟩,
    ho01⟩, ho12⟩, ho23⟩, ho34⟩, ho40⟩
  have hye : ∀ a b, st.ctx.P (.inl (.ye (a, b))) = dist (st.ctx.h a) (st.ctx.h b) := by
    intro a b; simp [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec]
  simp only [faceSplitStep, List.getD_cons_zero, List.getD_cons_succ, Int.natAbs_natCast] at hstep
  match kid with
  | 0 =>
    obtain ⟨h0, h1, h2, h3, h4, rfl⟩ := hstep
    rw [hye] at h0 h1 h2 h3 h4
    refine
      { faces_eq := hpv.faces_eq, oldFlags_len := hpv.oldFlags_len
        st0_std := hpv.st0_std, st0_V := hpv.st0_V, st0_h := hpv.st0_h
        all_edges_le3 := hpv.all_edges_le3, flat_spec := hpv.flat_spec, sup_spec := hpv.sup_spec
        std_spec := hpv.std_spec, ge3_spec := hpv.ge3_spec, quad23_spec := hpv.quad23_spec, old_spec
          := hpv.old_spec
        geS8_spec := fun p hp => by
          simp only [PathState.stepPent, List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | ho
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact hpv.geS8_spec p ho }
  | 1 =>
    obtain ⟨ha, hb, hc, hV, hh, hE⟩ := hstep; rw [hye] at ha hb hc
    exact pathStateValid_pentagonCut hpv h01 h12 h5_0 hp12 ha hV hh hE
      (congrArg GraphData.faces hgd') (v2, v4) (v3, v0) hb hc
  | 2 =>
    obtain ⟨ha, hb, hc, hV, hh, hE⟩ := hstep; rw [hye] at ha hb hc
    exact pathStateValid_pentagonCut hpv h12 h23 h5_1 hp23 ha hV hh hE
      (congrArg GraphData.faces hgd') (v3, v0) (v4, v1) hb hc
  | 3 =>
    obtain ⟨ha, hb, hc, hV, hh, hE⟩ := hstep; rw [hye] at ha hb hc
    exact pathStateValid_pentagonCut hpv h23 h34 h5_2 hp34 ha hV hh hE
      (congrArg GraphData.faces hgd') (v4, v1) (v0, v2) hb hc
  | 4 =>
    obtain ⟨ha, hb, hc, hV, hh, hE⟩ := hstep; rw [hye] at ha hb hc
    exact pathStateValid_pentagonCut hpv h34 h40 h5_3 hp40 ha hV hh hE
      (congrArg GraphData.faces hgd') (v0, v2) (v1, v3) hb hc
  | 5 =>
    obtain ⟨ha, hb, hc, hV, hh, hE⟩ := hstep; rw [hye] at ha hb hc
    exact pathStateValid_pentagonCut hpv h40 h01 h5_4 hp01 ha hV hh hE
      (congrArg GraphData.faces hgd') (v1, v3) (v2, v4) hb hc
  | 6 =>
    obtain ⟨ha, hb, hV, hh, hE⟩ := hstep; rw [hye] at ha hb
    exact pathStateValid_pentagonTwoCuts hpv h01 h12 h5_0 hp12 h23 h34 h5_2 hp34 hc02 ha hb hV hh hE
      (congrArg GraphData.faces hgd')
  | 7 =>
    obtain ⟨ha, hb, hV, hh, hE⟩ := hstep; rw [hye] at ha hb
    exact pathStateValid_pentagonTwoCuts hpv h12 h23 h5_1 hp23 h34 h40 h5_3 hp40 hc13 ha hb hV hh hE
      (congrArg GraphData.faces hgd')
  | 8 =>
    obtain ⟨ha, hb, hV, hh, hE⟩ := hstep; rw [hye] at ha hb
    exact pathStateValid_pentagonTwoCuts hpv h23 h34 h5_2 hp34 h40 h01 h5_4 hp01 hc24 ha hb hV hh hE
      (congrArg GraphData.faces hgd')
  | 9 =>
    obtain ⟨ha, hb, hV, hh, hE⟩ := hstep; rw [hye] at ha hb
    exact pathStateValid_pentagonTwoCuts hpv h34 h40 h5_3 hp40 h01 h12 h5_0 hp12 hc30 ha hb hV hh hE
      (congrArg GraphData.faces hgd')
  | 10 =>
    obtain ⟨ha, hb, hV, hh, hE⟩ := hstep; rw [hye] at ha hb
    exact pathStateValid_pentagonTwoCuts hpv h40 h01 h5_4 hp01 h12 h23 h5_1 hp23 hc41 ha hb hV hh hE
      (congrArg GraphData.faces hgd')
  | _ + 11 => omega

end Kepler.Text.LP.M25.Fleet.Sound
