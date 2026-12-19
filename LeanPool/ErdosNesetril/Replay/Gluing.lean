/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Recover the gluing value of rooted flags from their checked marked-edge data. -/
@[expose] public section
namespace EN.Certificate

/-- Discharge the common gluing argument once rather than repeating its
    dependent rewrites at every representative of a flag pair. -/
theorem gluingOfCheckedMarks (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (ht : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val])
    (template : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey)
    (h : checkedMarkGluingCellOK block root i j left right template witnesses keys = true) :
    VerifiedFlagAction.gluing (present := present) (i, j) = some keys := by
  obtain ⟨F, G, hf, hg, he⟩ :=
    checkedMarkGluingCellOK_sound block root ht i j left right template witnesses keys h
  rw [decodeFlag_eq_prepared _ _ (present _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he
end EN.Certificate
