/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Derive checked flag gluing cells from the template and mark data. -/

@[expose] public section

namespace EN.Certificate

theorem treeMaskGluingCellOK_of_template (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (t : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey)
    (h : templateMaskGluingCellOK block root i j hi hj t witnesses keys = true) :
    treeMaskGluingCellOK block root i j hi hj witnesses keys = true := by
  simp only [templateMaskGluingCellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := preparedGluingTemplate_eq_of_shape root hi t.leftPresent hj t.rightPresent h.1.1 h.1.2
  rw [treeMaskGluingCellOK, RootedFlag.treeProgramGluingInputs_of_template _ _ _ (hs.trans
    t.checked)]
  simpa only [Option.any_some, decide_eq_true_eq] using h.2

theorem treeMaskGluingCellOK_of_checkedMarks (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (left : CheckedGluingMark root block.flags[i.val])
    (right : CheckedGluingMark root block.flags[j.val])
    (t : CheckedGluingTemplate root)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey)
    (h : checkedMarkGluingCellOK block root i j left right t witnesses keys = true) :
    treeMaskGluingCellOK block root i j left.present right.present witnesses keys = true := by
  apply treeMaskGluingCellOK_of_template block root i j left.present right.present t witnesses keys
  simpa only [checkedMarkGluingCellOK, templateMaskGluingCellOK, RootedFlag.gluingMarks_eq_data,
    left.checked, right.checked, left.shape_eq, right.shape_eq] using h

end EN.Certificate
