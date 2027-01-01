/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Share graph-mask relabellings between gluing completions that differ
only in the marked edges or in the leaf counts. -/

@[expose] public section

namespace EN.Certificate

/-- Verify a tree gluing cell against the supplied mask relabeling witnesses. -/
def treeMaskGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey) : Bool :=
  ((preparedFlag root block.flags[i.val] hi).treeProgramGluingInputs
    (preparedFlag root block.flags[j.val] hj)).any fun inputs =>
      decide (replayMaskMoveKeys inputs witnesses = some keys)

theorem treeMaskGluingCellOK_sound (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (ht : (statusForest root.graph root.status).IsTree)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey)
    (h : treeMaskGluingCellOK block root i j hi hj witnesses keys = true) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧ decodeFlag root block.flags[j.val] =
      some G ∧
      RootedFlag.replayGluing F G = some keys := by
  apply treeProgramGluingCellOK_sound block root ht i j hi hj
    (witnesses.map fun (key, p) => (key, p.witness)) keys
  unfold treeMaskGluingCellOK at h
  unfold treeProgramGluingCellOK
  generalize (preparedFlag root block.flags[i.val] hi).treeProgramGluingInputs
    (preparedFlag root block.flags[j.val] hj) = inputs at h ⊢
  cases inputs with
  | none => simp at h
  | some labels =>
    simp only [Option.any_some, decide_eq_true_eq] at h ⊢
    exact replayMaskMoveKeys_direct labels witnesses keys h

end EN.Certificate
