/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications

/-! Validate a flag once and use its graph, status and mark directly when
checking the many gluing entries that contain it. -/

@[expose] public section

namespace EN.Certificate

private theorem optionBindSome {α β : Type u} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

theorem decodeFlag_mark_present (t : TypeKey) (f : FlagKey)
    (hf : (decodeFlag t f).isSome) : (markOfFlag t f).isSome := by
  cases hm : markOfFlag t f with
  | none => simp [decodeFlag, hm] at hf
  | some m => simp

theorem decodeFlag_conditions_atMark (t : TypeKey) (f : FlagKey)
    (hf : (decodeFlag t f).isSome) {m} (hm : markOfFlag t f = some m) :
    (∀ i j : Fin t.size, (graphOfFlag t f).Adj (.inl i) (.inl j) ↔ t.graph.Adj i j) ∧
    (graphOfFlag t f).Adj (Sum.map Subtype.val Subtype.val m.1)
      (Sum.map Subtype.val Subtype.val m.2) ∧
    flagAdmissible (graphOfFlag t f) (Sum.elim t.status (flagStatus t f)) := by
  simp only [decodeFlag, hm, optionBindSome] at hf
  split at hf
  · rename_i ht
    split at hf
    · rename_i he
      split at hf
      · exact ⟨ht, he, by assumption⟩
      · contradiction
    · contradiction
  · contradiction

/-- Read the computational fields of a decoded flag without rechecking the
admissibility test. The proof of successful decoding supplies all invariants. -/
def preparedFlag (t : TypeKey) (f : FlagKey) (hf : (decodeFlag t f).isSome) :
    RootedFlag t.graph t.status (Fin f.extensionSize) :=
  let h := decodeFlag_conditions_atMark t f hf (Option.some_get (decodeFlag_mark_present t f
    hf)).symm
  ⟨graphOfFlag t f, inferInstance, flagStatus t f,
    SimpleGraph.ext (funext fun i => funext fun j => propext (h.1 i j)),
    (markOfFlag t f).get (decodeFlag_mark_present t f hf), h.2.1, h.2.2⟩

theorem decodeFlag_eq_prepared (t : TypeKey) (f : FlagKey) (hf : (decodeFlag t f).isSome) :
    decodeFlag t f = some (preparedFlag t f hf) := by
  let m := (markOfFlag t f).get (decodeFlag_mark_present t f hf)
  have hm : markOfFlag t f = some m := (Option.some_get (decodeFlag_mark_present t f hf)).symm
  have h := decodeFlag_conditions_atMark t f hf hm
  conv_lhs =>
    unfold decodeFlag
    rw [hm]
  simp only [optionBindSome, dite_eq_left h.1, dite_eq_left h.2.1, dite_eq_left h.2.2]
  rfl

/-- Check a gluing entry using flags with separately verified decodings. -/
def preparedGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) : Bool :=
  ((preparedFlag root block.flags[i.val] hi).replayGluingInputs
    (preparedFlag root block.flags[j.val] hj)).any fun inputs =>
      decide (replayGluingWithWitnesses targets inputs witnesses = some keys)

theorem preparedGluingCellOK_eq (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) :
    preparedGluingCellOK block root targets i j hi hj witnesses keys =
      replayGluingCellOK block root targets i j witnesses keys := by
  unfold preparedGluingCellOK replayGluingCellOK
  rw [replayBlockInputs_eq block root i j _ _
    (decodeFlag_eq_prepared _ _ hi) (decodeFlag_eq_prepared _ _ hj)]

end EN.Certificate
