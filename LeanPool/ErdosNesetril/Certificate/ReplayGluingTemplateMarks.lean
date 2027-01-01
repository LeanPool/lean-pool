/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Represent the distinguished edges in gluing templates and compute their images after
gluing. -/

@[expose] public section

namespace EN.Certificate

open RootedFlag

/-- The root size, extension size and distinguished edge needed to glue a rooted flag. -/
structure GluingMarkData where
  /-- The number of active positions shared by the roots. -/
  rootCount : ℕ
  /-- The number of active positions outside the shared root in this flag. -/
  extensionCount : ℕ
  /-- The distinguished edge in the root-first numbering of the active positions. -/
  endpoints : ℕ × ℕ
  deriving DecidableEq

/-- Move a right-hand extension coordinate past the active positions of the left-hand flag. -/
def GluingMarkData.shiftRight (rootCount extensionCount i : ℕ) : ℕ :=
  if i < rootCount then i else i + extensionCount

/-- Place the two marked edges in the common numbering of the glued graph. -/
def GluingMarkData.combine (left right : GluingMarkData) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let move := shiftRight left.rootCount left.extensionCount
  (left.endpoints, Prod.map move move right.endpoints)

private theorem numberSum_left {A B : Type} [Fintype A] [Fintype B]
    (a : A ≃ Fin (Fintype.card A)) (b : B ≃ Fin (Fintype.card B)) (u : A) :
    (numberSum a b (.inl u)).val = (a u).val := rfl

private theorem numberSum_right {A B : Type} [Fintype A] [Fintype B]
    (a : A ≃ Fin (Fintype.card A)) (b : B ≃ Fin (Fintype.card B)) (u : B) :
    (numberSum a b (.inr u)).val = Fintype.card A + (b u).val := rfl

private theorem left_number {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (a : A ≃ Fin (Fintype.card A)) (b : B ≃ Fin (Fintype.card B))
    (c : C ≃ Fin (Fintype.card C)) (u : A ⊕ B) :
    (numberSum a (numberSum b c) (leftIn u)).val = (numberSum a b u).val := by
  cases u <;> simp [leftIn, numberSum_left, numberSum_right]

private theorem right_number {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (a : A ≃ Fin (Fintype.card A)) (b : B ≃ Fin (Fintype.card B))
    (c : C ≃ Fin (Fintype.card C)) (u : A ⊕ C) :
    (numberSum a (numberSum b c) (rightIn u)).val =
      GluingMarkData.shiftRight (Fintype.card A) (Fintype.card B) (numberSum a c u).val := by
  cases u with
  | inl u => simp [rightIn, numberSum_left, GluingMarkData.shiftRight, (a u).isLt]
  | inr u =>
    change Fintype.card A + (Fintype.card B + (c u).val) =
      GluingMarkData.shiftRight (Fintype.card A) (Fintype.card B) (Fintype.card A + (c u).val)
    unfold GluingMarkData.shiftRight
    split <;> omega

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} {status : Fin r → Bool}

/-- Extract the finite data for the marked edge of a rooted flag. -/
def gluingMarkData (F : RootedFlag σ status (Fin x)) : GluingMarkData :=
  ⟨Fintype.card (ActivePositions status), Fintype.card (ActivePositions F.active),
    numberedMark (numberSum (activeNumbering status) (activeNumbering F.active)) F.mark⟩

theorem gluingMarks_eq_data (F : RootedFlag σ status (Fin x))
    (G : RootedFlag σ status (Fin y)) : F.gluingMarks G = F.gluingMarkData.combine
      G.gluingMarkData := by
  simp only [gluingMarks, gluingMarkData, GluingMarkData.combine, numberedMark, Prod.map,
    left_number, right_number]

end RootedFlag

/-- A flag’s stored gluing data together with the equalities to its decoded flag. -/
structure CheckedGluingMark (root : TypeKey) (flag : FlagKey) where
  present : (decodeFlag root flag).isSome
  /-- The marked-edge data stored for the decoded flag. -/
  data : GluingMarkData
  checked : (preparedFlag root flag present).gluingMarkData = data
  /-- The shape is shared by every gluing that uses this flag. -/
  cachedShape : ℕ × ℕ × ℕ
  shape_eq : cachedShape = flag.shape

/-- Check the marked edges, canonical keys and witnesses for one gluing cell. -/
def checkedMarkGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val])
    (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey) : Bool :=
  let marks := left.data.combine right.data
  decide (left.cachedShape = template.left.shape ∧
    right.cachedShape = template.right.shape) &&
    decide (replayMaskMoveKeys (template.data.labels marks.1 marks.2) witnesses = some keys)

theorem checkedMarkGluingCellOK_sound (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (ht : (statusForest root.graph root.status).IsTree)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val])
    (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey)
    (h : checkedMarkGluingCellOK block root i j left right template witnesses keys = true) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧ decodeFlag root block.flags[j.val] =
      some G ∧
      RootedFlag.replayGluing F G = some keys := by
  apply templateMaskGluingCellOK_sound block root ht i j left.present right.present template
    witnesses keys
  simpa only [checkedMarkGluingCellOK, templateMaskGluingCellOK, gluingMarks_eq_data,
    left.checked, right.checked, left.shape_eq, right.shape_eq] using h

end EN.Certificate
