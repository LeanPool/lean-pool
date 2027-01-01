/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Construct a representative directly from its checked relabelling witnesses. -/

@[expose] public section

namespace EN.Certificate

open VerifiedFlagAction

/-- Read the canonical keys stored in the verified relabeling witnesses. -/
def witnessKeys {W : Type} (witnesses : List (VerifiedReplayKey × W)) : List PatternKey :=
  witnesses.map fun w => w.1.key

theorem gluing_of_decode {block : CertificateBlock} {root : TypeKey}
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size) (keys : List PatternKey)
    (h : ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some keys) :
    gluing (present := present) (i, j) = some keys := by
  obtain ⟨F, G, hf, hg, he⟩ := h
  rw [decodeFlag_eq_prepared _ _ (present i)] at hf
  rw [decodeFlag_eq_prepared _ _ (present j)] at hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- Construct a flag-pair representative from checked marks and shape data. -/
def checkedMarkRepresentative (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (tree : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val]) (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (h : checkedMarkGluingCellOK block root i j left right template witnesses
      (witnessKeys witnesses) = true) : Representative block root present :=
  ⟨(i, j), witnessKeys witnesses, gluing_of_decode present i j _
    (checkedMarkGluingCellOK_sound block root tree i j left right template witnesses _ h)⟩

/-- Construct a representative using a shared gluing template and mask witnesses. -/
def templateMaskRepresentative (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (tree : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size) (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (h : templateMaskGluingCellOK block root i j (present i) (present j) template witnesses
      (witnessKeys witnesses) = true) : Representative block root present :=
  ⟨(i, j), witnessKeys witnesses, gluing_of_decode present i j _
    (templateMaskGluingCellOK_sound block root tree i j (present i) (present j) template
      witnesses _ h)⟩

/-- Construct a representative from the tree gluing and mask certificates. -/
def treeMaskRepresentative (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (tree : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size) (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (h : treeMaskGluingCellOK block root i j (present i) (present j) witnesses
      (witnessKeys witnesses) = true) : Representative block root present :=
  ⟨(i, j), witnessKeys witnesses, gluing_of_decode present i j _
    (treeMaskGluingCellOK_sound block root tree i j (present i) (present j) witnesses _ h)⟩

/-- Construct a representative from the checked tree-based adjacency program. -/
def treeProgramRepresentative (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (tree : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size) (witnesses : List (VerifiedReplayKey × ReplayPermutation))
    (h : treeProgramGluingCellOK block root i j (present i) (present j) witnesses
      (witnessKeys witnesses) = true) : Representative block root present :=
  ⟨(i, j), witnessKeys witnesses, gluing_of_decode present i j _
    (treeProgramGluingCellOK_sound block root tree i j (present i) (present j) witnesses _ h)⟩

namespace PageWitness

/-- Evaluate the small leaf vector in the known dimension. -/
def smallLeaves {n : Fin 6} (u : LabelledPattern (n.val + 2)) : Array Nat :=
  let d := fun i => (u.leaves (Fin.ofNat _ i)).val
  match n.val with
  | 0 => #[d 0, d 1]
  | 1 => #[d 0, d 1, d 2]
  | 2 => #[d 0, d 1, d 2, d 3]
  | 3 => #[d 0, d 1, d 2, d 3, d 4]
  | 4 => #[d 0, d 1, d 2, d 3, d 4, d 5]
  | _ => #[d 0, d 1, d 2, d 3, d 4, d 5, d 6]

theorem smallLeaves_eq {n : Fin 6} (u : LabelledPattern (n.val + 2)) :
    smallLeaves u = Array.ofFn (fun i => (u.leaves i).val) := by
  rcases n with ⟨n, hn⟩
  interval_cases n <;> rfl

/-- Compare the fields of two serialized canonical keys. -/
def sameKey {n : Fin 6} (u : LabelledPattern (n.val + 2)) (k : PatternKey) : Bool :=
  (n.val + 2 == k.activeSize) && (u.mask.val == k.mask) &&
    (replayMarkNumber u.firstMark == k.firstMark) &&
    (replayMarkNumber u.secondMark == k.secondMark) &&
    (smallLeaves u).toList == k.leaves.toList

theorem sameKey_iff {n : Fin 6} (u : LabelledPattern (n.val + 2)) (k : PatternKey) :
    sameKey u k = true ↔ replayLabelFields u = k := by
  cases k
  simp only [sameKey, Bool.and_eq_true, beq_iff_eq, smallLeaves_eq, Array.toList_inj,
    replayLabelFields, PatternKey.mk.injEq, and_assoc]

/-- When all seven leaves are zero, permuting the leaf vector leaves it
    unchanged. Keep the original calculation in all other cases. -/
def testedLeaves {n : Fin 6} (raw : ReplayLabel) (u : LabelledPattern (n.val + 2)) : Array Nat :=
  if n.val == 5 && raw.leaves.toList == [0,0,0,0,0,0,0] then #[0,0,0,0,0,0,0]
  else smallLeaves u

theorem testedLeaves_eq (n : Fin 6) (raw : ReplayLabel)
    (σ : Equiv.Perm (Fin (n.val + 2))) (mask : ActiveMask n) :
    let u := { relabel (raw.toLabel n) σ with mask := mask }
    testedLeaves raw u = smallLeaves u := by
  intro u
  unfold testedLeaves
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hn, hz⟩ := h
    have hl : raw.leaves = #[0,0,0,0,0,0,0] := Array.toList_inj.mp hz
    have hu (i : Fin (n.val + 2)) : (u.leaves i).val = 0 := by
      change ((relabel (raw.toLabel n) σ).leaves i).val = 0
      rw [relabel_leaves]
      generalize σ.symm i = j
      simp only [ReplayLabel.toLabel, hl]
      rcases j with ⟨j,hj⟩
      rw [hn] at hj
      interval_cases j <;> rfl
    unfold smallLeaves
    simp only [hu, hn]
  · rfl

/-- Compare the fields of a labelled pattern directly with a proposed canonical key. -/
def quickKey {n : Fin 6} (raw : ReplayLabel) (u : LabelledPattern (n.val + 2)) (k : PatternKey)
    : Bool :=
  (n.val + 2 == k.activeSize) && (u.mask.val == k.mask) &&
    (replayMarkNumber u.firstMark == k.firstMark) &&
    (replayMarkNumber u.secondMark == k.secondMark) &&
    (testedLeaves raw u).toList == k.leaves.toList

theorem quickKey_eq (n : Fin 6) (raw : ReplayLabel)
    (σ : Equiv.Perm (Fin (n.val + 2))) (mask : ActiveMask n) (k : PatternKey) :
    let u := { relabel (raw.toLabel n) σ with mask := mask }
    quickKey raw u k = sameKey u k := by
  intro u
  unfold quickKey sameKey
  rw [testedLeaves_eq n raw σ mask]

/-- Check a proposed serialized key using the stored mask move and its active size. -/
def fastMatch (n : Fin 6) (raw : ReplayLabel) (key : PatternKey)
    (p : CheckedMaskMove) : Bool :=
  if n = p.level then
    let t := raw.toLabel p.level
    let u : LabelledPattern (p.level.val + 2) :=
      { relabel t (p.witness.checked p.level p.valid) with mask := p.destination }
    decide (t.mask = p.source) &&
      (decide (u.firstMark.1 < u.firstMark.2 ∧ u.secondMark.1 < u.secondMark.2 ∧
        replayMarkNumber u.firstMark ≤ replayMarkNumber u.secondMark) && quickKey raw u key)
  else false

theorem fastMatch_eq (n : Fin 6) (raw : ReplayLabel) (key : PatternKey) (p : CheckedMaskMove) :
    fastMatch n raw key p = maskMoveMatches n raw key p := by
  apply Bool.eq_iff_iff.mpr
  unfold fastMatch maskMoveMatches
  split <;> simp only [Bool.and_eq_true, quickKey_eq, sameKey_iff, decide_eq_true_eq, and_assoc]

/-- A successful move already determines the next output key. -/
def moves : List (Fin 6 × ReplayLabel) → List (VerifiedReplayKey × CheckedMaskMove) → Bool
  | [], [] => true
  | (n, raw) :: rest, (k, p) :: ws =>
    fastMatch n raw k.key p && moves rest ws
  | _, _ => false

/-- Recover the original optional list, including every failure case. -/
theorem moves_eq (xs : List (Fin 6 × ReplayLabel))
    (ws : List (VerifiedReplayKey × CheckedMaskMove)) :
    replayMaskMoveKeys xs ws = if moves xs ws then some (witnessKeys ws) else none := by
  induction xs generalizing ws with
  | nil => cases ws <;> rfl
  | cons a rest ih =>
    obtain ⟨n, raw⟩ := a
    cases ws with
    | nil => rfl
    | cons w ws =>
      obtain ⟨k,p⟩ := w
      simp only [replayMaskMoveKeys, moves, fastMatch_eq, ih]
      cases maskMoveMatches n raw k.key p <;> cases moves rest ws <;> rfl

theorem moves_iff (xs : List (Fin 6 × ReplayLabel))
    (ws : List (VerifiedReplayKey × CheckedMaskMove)) :
    moves xs ws = true ↔ replayMaskMoveKeys xs ws = some (witnessKeys ws) := by
  rw [moves_eq]
  cases moves xs ws <;> simp

/-- Check the marks and their supplied witnesses in a single pass. -/
def markedOK (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val]) (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) : Bool :=
  let marks := left.data.combine right.data
  decide (left.cachedShape = template.left.shape ∧
    right.cachedShape = template.right.shape) &&
    moves (template.data.labels marks.1 marks.2) witnesses

theorem markedOK_eq (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val]) (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) :
    markedOK block root i j left right template witnesses =
    checkedMarkGluingCellOK block root i j left right template witnesses (witnessKeys witnesses)
      := by
  apply Bool.eq_iff_iff.mpr
  simp only [markedOK, checkedMarkGluingCellOK, Bool.and_eq_true, decide_eq_true_eq, moves_iff]

/-- Supply the original checked constructor with the equivalent test result. -/
def representative (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (tree : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val]) (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (h : markedOK block root i j left right template witnesses = true) :
    Representative block root present :=
  checkedMarkRepresentative block root tree present i j left right template witnesses
    ((markedOK_eq block root i j left right template witnesses) ▸ h)

end PageWitness

end EN.Certificate
