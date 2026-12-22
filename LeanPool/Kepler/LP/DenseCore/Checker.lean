/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Wave 3A LP DenseCore public facade (signatures identical to the pre-split Checker)
-- NOTE: Public facade preserving 100% of Kepler.Text.LP.DenseCore.Core signatures while routing buildDenseCache + checkDenseLeaf through kernel twins
module

public import LeanPool.Kepler.LP.DenseCore.CheckerSpec
public import LeanPool.Kepler.LP.DenseCore.CheckerKernel

@[expose] public section


namespace Kepler.Text.LP.DenseCore.Core

/-- Build the vertex, edge and dart lookup tables for a dense certificate. -/
@[inline] noncomputable def buildDenseCache (fs : DenseFaceState) : Option DenseGraphCache :=
  buildDenseCacheK fs

/-- Replay the natural-number row program at the current certificate leaf. -/
@[inline] noncomputable def checkDenseLeaf (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List Nat) : Bool :=
  checkDenseLeafK dgc dps infeas p rows

/-! ## §9 Unified 9-Split-Type `DenseTreeCert` & Shared-Cache Tree Checker -/

/-- Dense linear-program certificate with leaf rows and graph or bound splits. -/
inductive DenseTreeCert where
  | leaf (infeas : Bool) (p : Nat) (rows : List Nat)
  | quad (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCert)
  | pent (v0 v1 v2 v3 v4 : Nat)
      (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
  | tri (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCert)
  | s218 (v : Nat) (k0 k1 : DenseTreeCert)
  | s236 (v : Nat) (k0 k1 : DenseTreeCert)
  | edge (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCert)
  | addBig (v0 v1 v2 : Nat) (k0 : DenseTreeCert)
  | mid (vi vj : Nat) (k0 : DenseTreeCert)
  | high (vi : Nat) (k0 : DenseTreeCert)

/-- Look up the triangular face given the three oriented vertex labels. -/
def findTriFace (dgc : DenseGraphCache) (v0 v1 v2 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 && Nat.blt v2 32 then
    let w := getRawPairWord dgc.rawPairNat v0 v1
    if Nat.beq (Nat.land w 1) 1 &&
       Nat.beq (Nat.land (Nat.shiftRight w 13) 127) 3 &&
       Nat.beq (Nat.land (Nat.shiftRight w 20) 31) v2 &&
       Nat.beq (Nat.land (Nat.shiftRight w 25) 31) v2 then
      some (Nat.land (Nat.shiftRight w 8) 31)
    else none
  else none

/-- Look up the edge variable index from the unordered endpoints. -/
def findEdgeIdx (dgc : DenseGraphCache) (v0 v1 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 then
    let v := Nat.land (Nat.shiftRight dgc.edgeIdxNat (Nat.shiftLeft (pairKey v0 v1) 3)) 255
    if Nat.beq v 0 then none else some (Nat.sub v 1)
  else none

/-- Traverse the bound-and-face split tree with the current graph cache. -/
noncomputable def checkDenseTreeAux (fs : DenseFaceState) (dgc : DenseGraphCache) (dps : DenseDynState) :
    DenseTreeCert → Bool
  | .leaf infeas p rows => checkDenseLeaf dgc dps infeas p rows
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      dps.isEmpty && checkQuadNode fs v0 v1 v2 v3 &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 0) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 1) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 2) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 3) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 4) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 4) d DenseDynState.empty k4)
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      dps.isEmpty && checkPentNode fs v0 v1 v2 v3 v4 &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 0) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 1) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 2) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 3) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 4) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 4) d DenseDynState.empty k4) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 5) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 5) d DenseDynState.empty k5) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 6) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 6) d DenseDynState.empty k6) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 7) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 7) d DenseDynState.empty k7) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 8) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 8) d DenseDynState.empty k8) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 9) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 9) d DenseDynState.empty k9) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 10) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 10) d DenseDynState.empty k10)
  | .tri v0 v1 v2 k0 k1 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1, findEdgeIdx dgc v1 v2, findEdgeIdx dgc v2 v0 with
      | some fi, some e01, some e12, some e20 =>
          checkDenseTreeAux fs dgc (dps.addTriBig fi) k0 &&
          checkDenseTreeAux fs dgc (dps.addTriSmall fi e01 e12 e20) k1
      | _, _, _, _ => false
  | .s218 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAux fs dgc (dps.addYnGe218 v) k0 &&
      checkDenseTreeAux fs dgc (dps.addYnLe218 v) k1
  | .s236 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAux fs dgc (dps.addYnLe236 v) k0 &&
      checkDenseTreeAux fs dgc (dps.addYnGe236 v) k1
  | .edge v0 v1 _v2 k0 k1 =>
      match findEdgeIdx dgc v0 v1 with
      | none => false
      | some e01 =>
          checkDenseTreeAux fs dgc (dps.addYeGe225 e01) k0 &&
          checkDenseTreeAux fs dgc (dps.addYeLe225 e01) k1
  | .addBig v0 v1 v2 k0 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1 with
      | some fi, some e01 =>
          bitTest dps.yeGe225 e01 &&
          checkDenseTreeAux fs dgc (dps.addTriBig fi) k0
      | _, _ => false
  | .mid vi vj k0 =>
      Nat.beq dgc.nE 13 && !Nat.beq vi vj &&
      bitTest dgc.elemMask vi && bitTest dgc.elemMask vj &&
      bitTest dps.ynGe218 vi && bitTest dps.ynGe218 vj &&
      checkDenseTreeAux fs dgc (dps.addMid dgc.elemMask vi vj) k0
  | .high vi k0 =>
      Nat.beq dgc.nE 13 && bitTest dgc.elemMask vi &&
      bitTest dps.ynGe236 vi &&
      checkDenseTreeAux fs dgc (dps.addHigh dgc.elemMask vi) k0

/-- Build a cache for a face state and validate its dense proof tree. -/
noncomputable def checkDenseFace (fs : DenseFaceState) (cert : DenseTreeCert) : Bool :=
  match buildDenseCache fs with
  | none => false
  | some d => checkDenseTreeAux fs d DenseDynState.empty cert

/-- Validate a dense proof tree from the initial graph face cycles. -/
noncomputable def checkDenseTree (rootFaces : List (List Nat)) (cert : DenseTreeCert) : Bool :=
  checkDenseFace (DenseFaceState.root rootFaces) cert

/-- Fast batch checker for single-terminal M3 graphs (0 splits, 0 tree wrapping overhead). -/
noncomputable def checkDenseM3Leaf (rootFaces : List (List Nat)) (p : Nat) (rows : List Nat) : Bool :=
  checkDenseTree rootFaces (.leaf false p rows)

/-- Check all M3 row programs for the supplied graph face cycles. -/
noncomputable def checkDenseM3Batch : List (List (List Nat) × Nat × List Nat) → Bool
  | [] => true
  | (faces, p, rows) :: rest => checkDenseM3Leaf faces p rows && checkDenseM3Batch rest

theorem checkDenseM3Batch_mem :
    ∀ (xs : List (List (List Nat) × Nat × List Nat)),
      checkDenseM3Batch xs = true →
      ∀ x ∈ xs, checkDenseTree x.1 (.leaf false x.2.1 x.2.2) = true
  | [], _, _, h => by cases h
  | (faces, p, rows) :: rest, hchk, x, hx => by
      simp only [checkDenseM3Batch, Bool.and_eq_true] at hchk
      cases hx with
      | head => exact hchk.1
      | tail _ hm => exact checkDenseM3Batch_mem rest hchk.2 x hm

/-! ## §10 Term-Mode Hierarchical Assembly Combinators (for multi-leaf trees) -/

theorem checkDenseFace_of_dgc (fs : DenseFaceState) (dgc : DenseGraphCache) (cert : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (haux : checkDenseTreeAux fs dgc DenseDynState.empty cert = true) :
    checkDenseFace fs cert = true := by
  unfold checkDenseFace; rw [hgc]; exact haux

theorem checkDenseFace_quad (fs : DenseFaceState) (dgc : DenseGraphCache)
    (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (hn : checkQuadNode fs v0 v1 v2 v3 = true)
    (h0 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 0) k0 = true)
    (h1 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 2) k2 = true)
    (h3 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkDenseFace fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFace at h0 h1 h2 h3 h4 ⊢
  rw [hgc]
  simp only [checkDenseTreeAux, he, hn, h0, h1, h2, h3, h4, Bool.and_self]

theorem checkDenseFace_pent (fs : DenseFaceState) (dgc : DenseGraphCache)
    (v0 v1 v2 v3 v4 : Nat) (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)
    (h0 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)
    (h1 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)
    (h3 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)
    (h5 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)
    (h7 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)
    (h9 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkDenseFace fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFace at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  rw [hgc]
  simp only [checkDenseTreeAux, he, hn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

theorem face_from_dyn_ok (fs : DenseFaceState) (cert : DenseTreeCert)
    (hgc : (buildDenseCache fs).isSome = true)
    (haux : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d DenseDynState.empty cert = true) :
    checkDenseFace fs cert = true := by
  cases hc : buildDenseCache fs with
  | none => rw [hc] at hgc; cases hgc
  | some d => exact checkDenseFace_of_dgc fs d cert hc (haux d hc)

theorem face_quad_ok (fs : DenseFaceState) (v0 v1 v2 v3 : Nat)
    (k0 k1 k2 k3 k4 : DenseTreeCert)
    (hgc : (buildDenseCache fs).isSome = true)
    (hn : checkQuadNode fs v0 v1 v2 v3 = true)
    (h0 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 0) k0 = true)
    (h1 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 2) k2 = true)
    (h3 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkDenseFace fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  cases hc : buildDenseCache fs with
  | none => rw [hc] at hgc; cases hgc
  | some dgc => exact checkDenseFace_quad fs dgc v0 v1 v2 v3 k0 k1 k2 k3 k4 hc hn h0 h1 h2 h3 h4

theorem face_pent_ok (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
    (hgc : (buildDenseCache fs).isSome = true)
    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)
    (h0 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)
    (h1 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)
    (h3 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)
    (h5 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)
    (h7 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)
    (h9 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkDenseFace fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  cases hc : buildDenseCache fs with
  | none => rw [hc] at hgc; cases hgc
  | some dgc => exact checkDenseFace_pent fs dgc v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hc hn h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem dyn_tri_ok (fs : DenseFaceState) (v0 v1 v2 : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => (findTriFace d v0 v1 v2).isSome && (findEdgeIdx d v0 v1).isSome &&
                  (findEdgeIdx d v1 v2).isSome && (findEdgeIdx d v2 v0).isSome) = true)
    (h0 : ∀ d, buildDenseCache fs = some d →
      checkDenseTreeAux fs d ((dpsFn d).addTriBig ((findTriFace d v0 v1 v2).getD 0)) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d →
      checkDenseTreeAux fs d ((dpsFn d).addTriSmall ((findTriFace d v0 v1 v2).getD 0)
        ((findEdgeIdx d v0 v1).getD 0) ((findEdgeIdx d v1 v2).getD 0) ((findEdgeIdx d v2 v0).getD 0)) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.tri v0 v1 v2 k0 k1) = true := by
  intro d hd; rw [hd] at hg
  cases hf : findTriFace d v0 v1 v2 with
  | none => simp [hf] at hg
  | some fi =>
    cases h01 : findEdgeIdx d v0 v1 with
    | none => simp [hf, h01] at hg
    | some e01 =>
      cases h12 : findEdgeIdx d v1 v2 with
      | none => simp [hf, h01, h12] at hg
      | some e12 =>
        cases h20 : findEdgeIdx d v2 v0 with
        | none => simp [hf, h01, h12, h20] at hg
        | some e20 =>
          have hk0 := h0 d hd; have hk1 := h1 d hd
          rw [hf] at hk0; rw [hf, h01, h12, h20] at hk1
          simp only [Option.getD] at hk0 hk1
          simp only [checkDenseTreeAux, hf, h01, h12, h20, hk0, hk1, Bool.and_self]

theorem dyn_s218_ok (fs : DenseFaceState) (v : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)
    (hv : Nat.blt v 32 = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnGe218 v) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnLe218 v) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.s218 v k0 k1) = true := by
  intro d hd; have hk0 := h0 d hd; have hk1 := h1 d hd
  simp only [checkDenseTreeAux, hv, hk0, hk1, Bool.and_self]

theorem dyn_s236_ok (fs : DenseFaceState) (v : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)
    (hv : Nat.blt v 32 = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnLe236 v) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnGe236 v) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.s236 v k0 k1) = true := by
  intro d hd; have hk0 := h0 d hd; have hk1 := h1 d hd
  simp only [checkDenseTreeAux, hv, hk0, hk1, Bool.and_self]

theorem dyn_edge_ok (fs : DenseFaceState) (v0 v1 v2 : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)
    (hg : (match buildDenseCache fs with | none => false | some d => (findEdgeIdx d v0 v1).isSome) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYeGe225 ((findEdgeIdx d v0 v1).getD 0)) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYeLe225 ((findEdgeIdx d v0 v1).getD 0)) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.edge v0 v1 v2 k0 k1) = true := by
  intro d hd; rw [hd] at hg
  cases h01 : findEdgeIdx d v0 v1 with
  | none => simp [h01] at hg
  | some e01 =>
    have hk0 := h0 d hd; have hk1 := h1 d hd
    rw [h01] at hk0 hk1; simp only [Option.getD] at hk0 hk1
    simp only [checkDenseTreeAux, h01, hk0, hk1, Bool.and_self]

theorem dyn_addBig_ok (fs : DenseFaceState) (v0 v1 v2 : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCert)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => match findTriFace d v0 v1 v2, findEdgeIdx d v0 v1 with
        | some _, some e01 => bitTest (dpsFn d).yeGe225 e01 | _, _ => false) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addTriBig ((findTriFace d v0 v1 v2).getD 0)) k0 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.addBig v0 v1 v2 k0) = true := by
  intro d hd; rw [hd] at hg
  cases hf : findTriFace d v0 v1 v2 with
  | none => simp [hf] at hg
  | some fi =>
    cases h01 : findEdgeIdx d v0 v1 with
    | none => simp [hf, h01] at hg
    | some e01 =>
      simp only [hf, h01] at hg
      have hk0 := h0 d hd; rw [hf] at hk0; simp only [Option.getD] at hk0
      simp only [checkDenseTreeAux, hf, h01, hg, hk0, Bool.and_self]

theorem dyn_mid_ok (fs : DenseFaceState) (vi vj : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCert)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => Nat.beq d.nE 13 && !Nat.beq vi vj && bitTest d.elemMask vi && bitTest d.elemMask vj &&
        bitTest (dpsFn d).ynGe218 vi && bitTest (dpsFn d).ynGe218 vj) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addMid d.elemMask vi vj) k0 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.mid vi vj k0) = true := by
  intro d hd; rw [hd] at hg; have hk0 := h0 d hd
  simp only [checkDenseTreeAux, hk0, Bool.and_true]; exact hg

theorem dyn_high_ok (fs : DenseFaceState) (vi : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCert)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => Nat.beq d.nE 13 && bitTest d.elemMask vi && bitTest (dpsFn d).ynGe236 vi) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addHigh d.elemMask vi) k0 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.high vi k0) = true := by
  intro d hd; rw [hd] at hg; have hk0 := h0 d hd
  simp only [checkDenseTreeAux, hk0, Bool.and_true]; exact hg

/-! ## §11 Fast `RowCmd` Tree Cert & Combinators (mirrors §9–§10, zero `CheckerSoundLeaf` import) -/

/-- Compressed dense proof tree storing typed compact row programs at leaves. -/
inductive DenseTreeCertC where
  | leaf (infeas : Bool) (p : Nat) (rows : List RowCmd)
  | quad (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCertC)
  | pent (v0 v1 v2 v3 v4 : Nat)
      (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCertC)
  | tri (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCertC)
  | s218 (v : Nat) (k0 k1 : DenseTreeCertC)
  | s236 (v : Nat) (k0 k1 : DenseTreeCertC)
  | edge (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCertC)
  | addBig (v0 v1 v2 : Nat) (k0 : DenseTreeCertC)
  | mid (vi vj : Nat) (k0 : DenseTreeCertC)
  | high (vi : Nat) (k0 : DenseTreeCertC)

/-- Expand compact row commands to the natural-number row representation. -/
def DenseTreeCertC.toDenseTreeCert : DenseTreeCertC → DenseTreeCert
  | .leaf infeas p rows => .leaf infeas p (rows.map RowCmd.toWord)
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      .quad v0 v1 v2 v3 k0.toDenseTreeCert k1.toDenseTreeCert k2.toDenseTreeCert k3.toDenseTreeCert k4.toDenseTreeCert
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      .pent v0 v1 v2 v3 v4 k0.toDenseTreeCert k1.toDenseTreeCert k2.toDenseTreeCert k3.toDenseTreeCert
        k4.toDenseTreeCert k5.toDenseTreeCert k6.toDenseTreeCert k7.toDenseTreeCert k8.toDenseTreeCert
        k9.toDenseTreeCert k10.toDenseTreeCert
  | .tri v0 v1 v2 k0 k1 => .tri v0 v1 v2 k0.toDenseTreeCert k1.toDenseTreeCert
  | .s218 v k0 k1 => .s218 v k0.toDenseTreeCert k1.toDenseTreeCert
  | .s236 v k0 k1 => .s236 v k0.toDenseTreeCert k1.toDenseTreeCert
  | .edge v0 v1 v2 k0 k1 => .edge v0 v1 v2 k0.toDenseTreeCert k1.toDenseTreeCert
  | .addBig v0 v1 v2 k0 => .addBig v0 v1 v2 k0.toDenseTreeCert
  | .mid vi vj k0 => .mid vi vj k0.toDenseTreeCert
  | .high vi k0 => .high vi k0.toDenseTreeCert

/-- Replay compact row commands using the dense graph cache. -/
@[inline] noncomputable def checkDenseLeafC (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List RowCmd) : Bool :=
  checkDenseLeafCmdK dgc dps infeas p rows

/-- Traverse the compressed proof tree while updating the graph and bounds. -/
noncomputable def checkDenseTreeAuxC (fs : DenseFaceState) (dgc : DenseGraphCache) (dps : DenseDynState) :
    DenseTreeCertC → Bool
  | .leaf infeas p rows => checkDenseLeafC dgc dps infeas p rows
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      dps.isEmpty && checkQuadNode fs v0 v1 v2 v3 &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 0) with | none => false | some d => checkDenseTreeAuxC (fs.stepQuad v0 v1 v2 v3 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 1) with | none => false | some d => checkDenseTreeAuxC (fs.stepQuad v0 v1 v2 v3 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 2) with | none => false | some d => checkDenseTreeAuxC (fs.stepQuad v0 v1 v2 v3 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 3) with | none => false | some d => checkDenseTreeAuxC (fs.stepQuad v0 v1 v2 v3 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 4) with | none => false | some d => checkDenseTreeAuxC (fs.stepQuad v0 v1 v2 v3 4) d DenseDynState.empty k4)
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      dps.isEmpty && checkPentNode fs v0 v1 v2 v3 v4 &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 0) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 1) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 2) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 3) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 4) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 4) d DenseDynState.empty k4) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 5) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 5) d DenseDynState.empty k5) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 6) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 6) d DenseDynState.empty k6) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 7) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 7) d DenseDynState.empty k7) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 8) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 8) d DenseDynState.empty k8) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 9) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 9) d DenseDynState.empty k9) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 10) with | none => false | some d => checkDenseTreeAuxC (fs.stepPent v0 v1 v2 v3 v4 10) d DenseDynState.empty k10)
  | .tri v0 v1 v2 k0 k1 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1, findEdgeIdx dgc v1 v2, findEdgeIdx dgc v2 v0 with
      | some fi, some e01, some e12, some e20 =>
          checkDenseTreeAuxC fs dgc (dps.addTriBig fi) k0 &&
          checkDenseTreeAuxC fs dgc (dps.addTriSmall fi e01 e12 e20) k1
      | _, _, _, _ => false
  | .s218 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAuxC fs dgc (dps.addYnGe218 v) k0 &&
      checkDenseTreeAuxC fs dgc (dps.addYnLe218 v) k1
  | .s236 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAuxC fs dgc (dps.addYnLe236 v) k0 &&
      checkDenseTreeAuxC fs dgc (dps.addYnGe236 v) k1
  | .edge v0 v1 _v2 k0 k1 =>
      match findEdgeIdx dgc v0 v1 with
      | none => false
      | some e01 =>
          checkDenseTreeAuxC fs dgc (dps.addYeGe225 e01) k0 &&
          checkDenseTreeAuxC fs dgc (dps.addYeLe225 e01) k1
  | .addBig v0 v1 v2 k0 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1 with
      | some fi, some e01 =>
          bitTest dps.yeGe225 e01 &&
          checkDenseTreeAuxC fs dgc (dps.addTriBig fi) k0
      | _, _ => false
  | .mid vi vj k0 =>
      Nat.beq dgc.nE 13 && !Nat.beq vi vj &&
      bitTest dgc.elemMask vi && bitTest dgc.elemMask vj &&
      bitTest dps.ynGe218 vi && bitTest dps.ynGe218 vj &&
      checkDenseTreeAuxC fs dgc (dps.addMid dgc.elemMask vi vj) k0
  | .high vi k0 =>
      Nat.beq dgc.nE 13 && bitTest dgc.elemMask vi &&
      bitTest dps.ynGe236 vi &&
      checkDenseTreeAuxC fs dgc (dps.addHigh dgc.elemMask vi) k0

/-- Verify a compressed dense certificate from the given face state. -/
noncomputable def checkDenseFaceC (fs : DenseFaceState) (cert : DenseTreeCertC) : Bool :=
  match buildDenseCache fs with
  | none => false
  | some d => checkDenseTreeAuxC fs d DenseDynState.empty cert

/-- Verify a compressed dense certificate rooted at the given face cycles. -/
noncomputable def checkDenseTreeC (rootFaces : List (List Nat)) (cert : DenseTreeCertC) : Bool :=
  checkDenseFaceC (DenseFaceState.root rootFaces) cert

/-- Check one compact M3 certificate for the supplied graph. -/
noncomputable def checkDenseM3LeafC (rootFaces : List (List Nat)) (p : Nat) (rows : List RowCmd) : Bool :=
  checkDenseTreeC rootFaces (.leaf false p rows)

/-- Check a batch of compact M3 certificates for the same graph. -/
noncomputable def checkDenseM3BatchC : List (List (List Nat) × Nat × List RowCmd) → Bool
  | [] => true
  | (faces, p, rows) :: rest => checkDenseM3LeafC faces p rows && checkDenseM3BatchC rest

theorem checkDenseM3BatchC_mem :
    ∀ (xs : List (List (List Nat) × Nat × List RowCmd)),
      checkDenseM3BatchC xs = true →
      ∀ x ∈ xs, checkDenseTreeC x.1 (.leaf false x.2.1 x.2.2) = true
  | [], _, _, h => by cases h
  | (faces, p, rows) :: rest, hchk, x, hx => by
      simp only [checkDenseM3BatchC, Bool.and_eq_true] at hchk
      cases hx with
      | head => exact hchk.1
      | tail _ hm => exact checkDenseM3BatchC_mem rest hchk.2 x hm

theorem face_from_dyn_okC (fs : DenseFaceState) (cert : DenseTreeCertC)
    (hgc : (buildDenseCache fs).isSome = true)
    (haux : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d DenseDynState.empty cert = true) :
    checkDenseFaceC fs cert = true := by
  unfold checkDenseFaceC
  cases hc : buildDenseCache fs with
  | none => rw [hc] at hgc; cases hgc
  | some d => exact haux d hc

theorem face_quad_okC (fs : DenseFaceState) (v0 v1 v2 v3 : Nat)
    (k0 k1 k2 k3 k4 : DenseTreeCertC)
    (hgc : (buildDenseCache fs).isSome = true)
    (hn : checkQuadNode fs v0 v1 v2 v3 = true)
    (h0 : checkDenseFaceC (fs.stepQuad v0 v1 v2 v3 0) k0 = true)
    (h1 : checkDenseFaceC (fs.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkDenseFaceC (fs.stepQuad v0 v1 v2 v3 2) k2 = true)
    (h3 : checkDenseFaceC (fs.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkDenseFaceC (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkDenseFaceC fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFaceC at h0 h1 h2 h3 h4 ⊢
  cases hc : buildDenseCache fs with
  | none => rw [hc] at hgc; cases hgc
  | some dgc => simp only [checkDenseTreeAuxC, he, hn, h0, h1, h2, h3, h4, Bool.and_self]

theorem face_pent_okC (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCertC)
    (hgc : (buildDenseCache fs).isSome = true)
    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)
    (h0 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)
    (h1 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)
    (h3 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)
    (h5 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)
    (h7 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)
    (h9 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkDenseFaceC (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkDenseFaceC fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFaceC at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  cases hc : buildDenseCache fs with
  | none => rw [hc] at hgc; cases hgc
  | some dgc => simp only [checkDenseTreeAuxC, he, hn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

theorem dyn_tri_okC (fs : DenseFaceState) (v0 v1 v2 : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCertC)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => (findTriFace d v0 v1 v2).isSome && (findEdgeIdx d v0 v1).isSome &&
                  (findEdgeIdx d v1 v2).isSome && (findEdgeIdx d v2 v0).isSome) = true)
    (h0 : ∀ d, buildDenseCache fs = some d →
      checkDenseTreeAuxC fs d ((dpsFn d).addTriBig ((findTriFace d v0 v1 v2).getD 0)) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d →
      checkDenseTreeAuxC fs d ((dpsFn d).addTriSmall ((findTriFace d v0 v1 v2).getD 0)
        ((findEdgeIdx d v0 v1).getD 0) ((findEdgeIdx d v1 v2).getD 0) ((findEdgeIdx d v2 v0).getD 0)) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.tri v0 v1 v2 k0 k1) = true := by
  intro d hd; rw [hd] at hg
  cases hf : findTriFace d v0 v1 v2 with
  | none => simp [hf] at hg
  | some fi =>
    cases h01 : findEdgeIdx d v0 v1 with
    | none => simp [hf, h01] at hg
    | some e01 =>
      cases h12 : findEdgeIdx d v1 v2 with
      | none => simp [hf, h01, h12] at hg
      | some e12 =>
        cases h20 : findEdgeIdx d v2 v0 with
        | none => simp [hf, h01, h12, h20] at hg
        | some e20 =>
          have hk0 := h0 d hd; have hk1 := h1 d hd
          rw [hf] at hk0; rw [hf, h01, h12, h20] at hk1
          simp only [Option.getD] at hk0 hk1
          simp only [checkDenseTreeAuxC, hf, h01, h12, h20, hk0, hk1, Bool.and_self]

theorem dyn_s218_okC (fs : DenseFaceState) (v : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCertC)
    (hv : Nat.blt v 32 = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addYnGe218 v) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addYnLe218 v) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.s218 v k0 k1) = true := by
  intro d hd; have hk0 := h0 d hd; have hk1 := h1 d hd
  simp only [checkDenseTreeAuxC, hv, hk0, hk1, Bool.and_self]

theorem dyn_s236_okC (fs : DenseFaceState) (v : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCertC)
    (hv : Nat.blt v 32 = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addYnLe236 v) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addYnGe236 v) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.s236 v k0 k1) = true := by
  intro d hd; have hk0 := h0 d hd; have hk1 := h1 d hd
  simp only [checkDenseTreeAuxC, hv, hk0, hk1, Bool.and_self]

theorem dyn_edge_okC (fs : DenseFaceState) (v0 v1 v2 : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCertC)
    (hg : (match buildDenseCache fs with | none => false | some d => (findEdgeIdx d v0 v1).isSome) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addYeGe225 ((findEdgeIdx d v0 v1).getD 0)) k0 = true)
    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addYeLe225 ((findEdgeIdx d v0 v1).getD 0)) k1 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.edge v0 v1 v2 k0 k1) = true := by
  intro d hd; rw [hd] at hg
  cases h01 : findEdgeIdx d v0 v1 with
  | none => simp [h01] at hg
  | some e01 =>
    have hk0 := h0 d hd; have hk1 := h1 d hd
    rw [h01] at hk0 hk1; simp only [Option.getD] at hk0 hk1
    simp only [checkDenseTreeAuxC, h01, hk0, hk1, Bool.and_self]

theorem dyn_addBig_okC (fs : DenseFaceState) (v0 v1 v2 : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCertC)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => match findTriFace d v0 v1 v2, findEdgeIdx d v0 v1 with
        | some _, some e01 => bitTest (dpsFn d).yeGe225 e01 | _, _ => false) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addTriBig ((findTriFace d v0 v1 v2).getD 0)) k0 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.addBig v0 v1 v2 k0) = true := by
  intro d hd; rw [hd] at hg
  cases hf : findTriFace d v0 v1 v2 with
  | none => simp [hf] at hg
  | some fi =>
    cases h01 : findEdgeIdx d v0 v1 with
    | none => simp [hf, h01] at hg
    | some e01 =>
      simp only [hf, h01] at hg
      have hk0 := h0 d hd; rw [hf] at hk0; simp only [Option.getD] at hk0
      simp only [checkDenseTreeAuxC, hf, h01, hg, hk0, Bool.and_self]

theorem dyn_mid_okC (fs : DenseFaceState) (vi vj : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCertC)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => Nat.beq d.nE 13 && !Nat.beq vi vj && bitTest d.elemMask vi && bitTest d.elemMask vj &&
        bitTest (dpsFn d).ynGe218 vi && bitTest (dpsFn d).ynGe218 vj) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addMid d.elemMask vi vj) k0 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.mid vi vj k0) = true := by
  intro d hd; rw [hd] at hg; have hk0 := h0 d hd
  simp only [checkDenseTreeAuxC, hk0, Bool.and_true]; exact hg

theorem dyn_high_okC (fs : DenseFaceState) (vi : Nat)
    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCertC)
    (hg : (match buildDenseCache fs with
      | none => false
      | some d => Nat.beq d.nE 13 && bitTest d.elemMask vi && bitTest (dpsFn d).ynGe236 vi) = true)
    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d ((dpsFn d).addHigh d.elemMask vi) k0 = true) :
    ∀ d, buildDenseCache fs = some d → checkDenseTreeAuxC fs d (dpsFn d) (.high vi k0) = true := by
  intro d hd; rw [hd] at hg; have hk0 := h0 d hd
  simp only [checkDenseTreeAuxC, hk0, Bool.and_true]; exact hg

-- V7B_PACKED_START

/-! ## §12 Packed `DenseCacheMeta` & `PackedDgc` Tree Checker & Combinators -/

/-- Read the triangle containing the oriented pair and specified third vertex from the packed
table. -/
def findTriFaceM (m : DenseCacheMeta) (v0 v1 v2 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 && Nat.blt v2 32 then
    let w := getRawPairWord m.rawPairNat v0 v1
    if Nat.beq (Nat.land w 1) 1 && Nat.beq (Nat.land (Nat.shiftRight w 13) 127) 3 &&
       Nat.beq (Nat.land (Nat.shiftRight w 20) 31) v2 && Nat.beq (Nat.land (Nat.shiftRight w 25) 31) v2 then
      some (Nat.land (Nat.shiftRight w 8) 31) else none else none

/-- Retrieve the edge index directly from the packed unordered-pair table. -/
def findEdgeIdxM (m : DenseCacheMeta) (v0 v1 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 then
    let v := Nat.land (Nat.shiftRight m.edgeIdxNat (Nat.shiftLeft (pairKey v0 v1) 3)) 255
    if Nat.beq v 0 then none else some (Nat.sub v 1) else none

theorem listNatEqK_eq : ∀ (xs ys : List Nat), listNatEqK xs ys = true → xs = ys
  | [], [], _ => rfl | [], _ :: _, h => by cases h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold listNatEqK at h; dsimp only at h
    cases hb : Nat.beq x y
    · rw [hb] at h; cases h
    · rw [hb] at h; rw [Nat.beq_eq.mp hb, listNatEqK_eq xs ys h]

theorem cacheMetaEqK_eq (a b : DenseCacheMeta) (h : cacheMetaEqK a b = true) : a = b := by
  cases a; cases b; unfold cacheMetaEqK at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩ := h
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,listNatEqK_eq _ _ h18,listNatEqK_eq _ _ h19,h20,h21]

theorem packedDgcEqK_eq (a b : PackedDgc) (h : packedDgcEqK a b = true) : a = b := by
  cases a; cases b; unfold packedDgcEqK at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h; simp only [h1,h2,h3,h4,h5,h6,h7]

theorem packedCacheEqK_eq (opt : Option (DenseCacheMeta × PackedDgc)) (m : DenseCacheMeta) (pdc : PackedDgc)
    (h : packedCacheEqK opt m pdc = true) : opt = some (m, pdc) := by
  cases opt with
  | none => cases h
  | some pr => cases pr with | mk m' p' =>
    unfold packedCacheEqK at h; simp only [Bool.and_eq_true] at h
    rw [cacheMetaEqK_eq m' m h.1, packedDgcEqK_eq p' pdc h.2]

/-- Replay compact row commands by reading the packed graph data. -/
@[inline] noncomputable def checkDenseLeafP (m : DenseCacheMeta) (pdc : PackedDgc) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List RowCmd) : Bool :=
  checkDenseLeafCmdP m pdc dps infeas p rows

/-- Traverse a proof tree with packed caches for the current face and bound states. -/
noncomputable def checkDenseTreeAuxP (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc) (dps : DenseDynState) :
    DenseTreeCertC → Bool
  | .leaf infeas p rows => checkDenseLeafP m pdc dps infeas p rows
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      dps.isEmpty && checkQuadNode fs v0 v1 v2 v3 &&
      (match buildPackedCacheK (fs.stepQuad v0 v1 v2 v3 0) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepQuad v0 v1 v2 v3 0) m' p' DenseDynState.empty k0) &&
      (match buildPackedCacheK (fs.stepQuad v0 v1 v2 v3 1) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepQuad v0 v1 v2 v3 1) m' p' DenseDynState.empty k1) &&
      (match buildPackedCacheK (fs.stepQuad v0 v1 v2 v3 2) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepQuad v0 v1 v2 v3 2) m' p' DenseDynState.empty k2) &&
      (match buildPackedCacheK (fs.stepQuad v0 v1 v2 v3 3) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepQuad v0 v1 v2 v3 3) m' p' DenseDynState.empty k3) &&
      (match buildPackedCacheK (fs.stepQuad v0 v1 v2 v3 4) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepQuad v0 v1 v2 v3 4) m' p' DenseDynState.empty k4)
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      dps.isEmpty && checkPentNode fs v0 v1 v2 v3 v4 &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 0) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 0) m' p' DenseDynState.empty k0) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 1) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 1) m' p' DenseDynState.empty k1) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 2) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 2) m' p' DenseDynState.empty k2) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 3) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 3) m' p' DenseDynState.empty k3) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 4) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 4) m' p' DenseDynState.empty k4) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 5) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 5) m' p' DenseDynState.empty k5) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 6) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 6) m' p' DenseDynState.empty k6) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 7) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 7) m' p' DenseDynState.empty k7) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 8) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 8) m' p' DenseDynState.empty k8) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 9) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 9) m' p' DenseDynState.empty k9) &&
      (match buildPackedCacheK (fs.stepPent v0 v1 v2 v3 v4 10) with | none => false | some (m', p') => checkDenseTreeAuxP (fs.stepPent v0 v1 v2 v3 v4 10) m' p' DenseDynState.empty k10)
  | .tri v0 v1 v2 k0 k1 =>
      match findTriFaceM m v0 v1 v2, findEdgeIdxM m v0 v1, findEdgeIdxM m v1 v2, findEdgeIdxM m v2 v0 with
      | some fi, some e01, some e12, some e20 => checkDenseTreeAuxP fs m pdc (dps.addTriBig fi) k0 && checkDenseTreeAuxP fs m pdc (dps.addTriSmall fi e01 e12 e20) k1
      | _, _, _, _ => false
  | .s218 v k0 k1 => Nat.blt v 32 && checkDenseTreeAuxP fs m pdc (dps.addYnGe218 v) k0 && checkDenseTreeAuxP fs m pdc (dps.addYnLe218 v) k1
  | .s236 v k0 k1 => Nat.blt v 32 && checkDenseTreeAuxP fs m pdc (dps.addYnLe236 v) k0 && checkDenseTreeAuxP fs m pdc (dps.addYnGe236 v) k1
  | .edge v0 v1 _v2 k0 k1 =>
      match findEdgeIdxM m v0 v1 with
      | none => false
      | some e01 => checkDenseTreeAuxP fs m pdc (dps.addYeGe225 e01) k0 && checkDenseTreeAuxP fs m pdc (dps.addYeLe225 e01) k1
  | .addBig v0 v1 v2 k0 =>
      match findTriFaceM m v0 v1 v2, findEdgeIdxM m v0 v1 with
      | some fi, some e01 => bitTest dps.yeGe225 e01 && checkDenseTreeAuxP fs m pdc (dps.addTriBig fi) k0
      | _, _ => false
  | .mid vi vj k0 =>
      Nat.beq m.nE 13 && !Nat.beq vi vj && bitTest m.elemMask vi && bitTest m.elemMask vj &&
      bitTest dps.ynGe218 vi && bitTest dps.ynGe218 vj && checkDenseTreeAuxP fs m pdc (dps.addMid m.elemMask vi vj) k0
  | .high vi k0 =>
      Nat.beq m.nE 13 && bitTest m.elemMask vi && bitTest dps.ynGe236 vi && checkDenseTreeAuxP fs m pdc (dps.addHigh m.elemMask vi) k0

/-- Initialize the packed face-state cache and verify a compressed proof tree. -/
noncomputable def checkDenseFaceP (fs : DenseFaceState) (cert : DenseTreeCertC) : Bool :=
  match buildPackedCacheK fs with | none => false | some (m, pdc) => checkDenseTreeAuxP fs m pdc DenseDynState.empty cert

/-- Verify a compressed proof tree from root cycles using packed graph tables. -/
noncomputable def checkDenseTreeP (rootFaces : List (List Nat)) (cert : DenseTreeCertC) : Bool :=
  checkDenseFaceP (DenseFaceState.root rootFaces) cert

/-- Check an M3 row program against the packed graph table. -/
noncomputable def checkDenseM3LeafP (rootFaces : List (List Nat)) (p : Nat) (rows : List RowCmd) : Bool :=
  checkDenseTreeP rootFaces (.leaf false p rows)

/-- Check a batch of M3 programs sharing the packed graph data. -/
noncomputable def checkDenseM3BatchP : List (List (List Nat) × Nat × List RowCmd) → Bool
  | [] => true
  | (faces, p, rows) :: rest => checkDenseM3LeafP faces p rows && checkDenseM3BatchP rest

theorem checkDenseM3BatchP_mem :
    ∀ (xs : List (List (List Nat) × Nat × List RowCmd)), checkDenseM3BatchP xs = true → ∀ x ∈ xs, checkDenseTreeP x.1 (.leaf false x.2.1 x.2.2) = true
  | [], _, _, h => by cases h
  | (faces, p, rows) :: rest, hchk, x, hx => by
      simp only [checkDenseM3BatchP, Bool.and_eq_true] at hchk
      cases hx with | head => exact hchk.1 | tail _ hm => exact checkDenseM3BatchP_mem rest hchk.2 x hm

theorem checkDenseFaceP_of_packed (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc) (cert : DenseTreeCertC)
    (hgc : packedCacheEqK (buildPackedCacheK fs) m pdc = true)
    (haux : checkDenseTreeAuxP fs m pdc DenseDynState.empty cert = true) :
    checkDenseFaceP fs cert = true := by
  unfold checkDenseFaceP; rw [packedCacheEqK_eq _ m pdc hgc]; exact haux

theorem face_from_dyn_okP (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc) (cert : DenseTreeCertC)
    (hgc : packedCacheEqK (buildPackedCacheK fs) m pdc = true)
    (haux : checkDenseTreeAuxP fs m pdc DenseDynState.empty cert = true) :
    checkDenseFaceP fs cert = true :=
  checkDenseFaceP_of_packed fs m pdc cert hgc haux

theorem face_quad_okP (fs : DenseFaceState) (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCertC)
    (hgc : (buildPackedCacheK fs).isSome = true) (hn : checkQuadNode fs v0 v1 v2 v3 = true)
    (h0 : checkDenseFaceP (fs.stepQuad v0 v1 v2 v3 0) k0 = true) (h1 : checkDenseFaceP (fs.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkDenseFaceP (fs.stepQuad v0 v1 v2 v3 2) k2 = true) (h3 : checkDenseFaceP (fs.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkDenseFaceP (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkDenseFaceP fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFaceP at h0 h1 h2 h3 h4 ⊢
  cases hc : buildPackedCacheK fs with
  | none => rw [hc] at hgc; cases hgc
  | some pr => cases pr with | mk m pdc => simp only [checkDenseTreeAuxP, he, hn, h0, h1, h2, h3, h4, Bool.and_self]

theorem face_pent_okP (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat) (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCertC)
    (hgc : (buildPackedCacheK fs).isSome = true) (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)
    (h0 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true) (h1 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true) (h3 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true) (h5 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true) (h7 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true) (h9 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkDenseFaceP (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkDenseFaceP fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFaceP at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  cases hc : buildPackedCacheK fs with
  | none => rw [hc] at hgc; cases hgc
  | some pr => cases pr with | mk m pdc => simp only [checkDenseTreeAuxP, he, hn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

theorem dyn_tri_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (v0 v1 v2 : Nat) (dps dps0 dps1 : DenseDynState) (fi e01 e12 e20 : Nat) (k0 k1 : DenseTreeCertC)
    (hf : findTriFaceM m v0 v1 v2 = some fi) (h01 : findEdgeIdxM m v0 v1 = some e01)
    (h12 : findEdgeIdxM m v1 v2 = some e12) (h20 : findEdgeIdxM m v2 v0 = some e20)
    (hd0 : dps.addTriBig fi = dps0) (hd1 : dps.addTriSmall fi e01 e12 e20 = dps1)
    (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) (h1 : checkDenseTreeAuxP fs m pdc dps1 k1 = true) :
    checkDenseTreeAuxP fs m pdc dps (.tri v0 v1 v2 k0 k1) = true := by
  subst hd0; subst hd1; simp only [checkDenseTreeAuxP, hf, h01, h12, h20, h0, h1, Bool.and_self]

theorem dyn_s218_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (v : Nat) (dps dps0 dps1 : DenseDynState) (k0 k1 : DenseTreeCertC)
    (hv : Nat.blt v 32 = true) (hd0 : dps.addYnGe218 v = dps0) (hd1 : dps.addYnLe218 v = dps1)
    (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) (h1 : checkDenseTreeAuxP fs m pdc dps1 k1 = true) :
    checkDenseTreeAuxP fs m pdc dps (.s218 v k0 k1) = true := by
  subst hd0; subst hd1; simp only [checkDenseTreeAuxP, hv, h0, h1, Bool.and_self]

theorem dyn_s236_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (v : Nat) (dps dps0 dps1 : DenseDynState) (k0 k1 : DenseTreeCertC)
    (hv : Nat.blt v 32 = true) (hd0 : dps.addYnLe236 v = dps0) (hd1 : dps.addYnGe236 v = dps1)
    (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) (h1 : checkDenseTreeAuxP fs m pdc dps1 k1 = true) :
    checkDenseTreeAuxP fs m pdc dps (.s236 v k0 k1) = true := by
  subst hd0; subst hd1; simp only [checkDenseTreeAuxP, hv, h0, h1, Bool.and_self]

theorem dyn_edge_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (v0 v1 v2 : Nat) (dps dps0 dps1 : DenseDynState) (e01 : Nat) (k0 k1 : DenseTreeCertC)
    (h01 : findEdgeIdxM m v0 v1 = some e01) (hd0 : dps.addYeGe225 e01 = dps0) (hd1 : dps.addYeLe225 e01 = dps1)
    (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) (h1 : checkDenseTreeAuxP fs m pdc dps1 k1 = true) :
    checkDenseTreeAuxP fs m pdc dps (.edge v0 v1 v2 k0 k1) = true := by
  subst hd0; subst hd1; simp only [checkDenseTreeAuxP, h01, h0, h1, Bool.and_self]

theorem dyn_addBig_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (v0 v1 v2 : Nat) (dps dps0 : DenseDynState) (fi e01 : Nat) (k0 : DenseTreeCertC)
    (hf : findTriFaceM m v0 v1 v2 = some fi) (h01 : findEdgeIdxM m v0 v1 = some e01)
    (hb : bitTest dps.yeGe225 e01 = true) (hd0 : dps.addTriBig fi = dps0)
    (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) :
    checkDenseTreeAuxP fs m pdc dps (.addBig v0 v1 v2 k0) = true := by
  subst hd0; simp only [checkDenseTreeAuxP, hf, h01, hb, h0, Bool.and_self]

theorem dyn_mid_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (vi vj : Nat) (dps dps0 : DenseDynState) (k0 : DenseTreeCertC)
    (hg : (Nat.beq m.nE 13 && !Nat.beq vi vj && bitTest m.elemMask vi && bitTest m.elemMask vj &&
           bitTest dps.ynGe218 vi && bitTest dps.ynGe218 vj) = true)
    (hd0 : dps.addMid m.elemMask vi vj = dps0) (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) :
    checkDenseTreeAuxP fs m pdc dps (.mid vi vj k0) = true := by
  subst hd0; simp only [checkDenseTreeAuxP, h0, Bool.and_true]; exact hg

theorem dyn_high_okP_lit (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (vi : Nat) (dps dps0 : DenseDynState) (k0 : DenseTreeCertC)
    (hg : (Nat.beq m.nE 13 && bitTest m.elemMask vi && bitTest dps.ynGe236 vi) = true)
    (hd0 : dps.addHigh m.elemMask vi = dps0) (h0 : checkDenseTreeAuxP fs m pdc dps0 k0 = true) :
    checkDenseTreeAuxP fs m pdc dps (.high vi k0) = true := by
  subst hd0; simp only [checkDenseTreeAuxP, h0, Bool.and_true]; exact hg

end Kepler.Text.LP.DenseCore.Core
