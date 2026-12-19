/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0466
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0949
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0963Slice017
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0964Slice001
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice029
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0971Slice014
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice003
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice004
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice035
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0977

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge02Part0238Slice002 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 7680).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 8192).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 8704).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017
end
end

/- ENReplay.Coefficients.Merge02Part0238Slice018 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 9216).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 9728).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 10240).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 10752).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 11264).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-71508743874419 -48 27023101285896192\
    \x3b-22014441696873 -48 27023101285892608;43762179696051 -50 27023101285892160;-2964854632\
    65503 -51 27023101285892104;26653172370317 -51 27023101285892097;-270522158622649 -50 2702\
    3101285892096;38265051908117 -50 27023101281730560;-362501244852821 -51 27023101281698304;\
    67536585530209 -50 27023101281697800;729159136442767 -51 27023101281697793;30537422679887 \
    -47 27023101281697792;-30695516288869 -49 27023101279633408;308627425395929 -51 2702310127\
    9601152;-18821272282643 -48 27023101279600648;135361818564987 -51 27023101279600641;-77712\
    937133211 -51 27023101279600640;20792449403497 -49 27023101155901440;602868538434411 -51 2\
    7023101155872768;-471056992861243 -50 27023101155869184;75912998922661 -51 270231011558687\
    36;19103889789829 -50 27023101155868673;-443566522724223 -50 27023101155868672;-8029122037\
    4633 -49 27023101151707136;-187392810090799 -51 27023101151678464;-502600000944447 -51 270\
    23101151674880;-222026949216695 -50 27023101151674432;36326520583735 -51 27023101151674376\
    \x3b48381980423145 -49 27023101151674369;-158699042769181 -49 27023101151674368;4061201574\
    937 -49 27023101147512832;580846621883585 -51 27023101147484160;-336422744447877 -51 27023\
    101147480576;-170563702565695 -51 27023101147480128;-100835505869599 -51 27023101147480072\
    \x3b126515409636927 -50 27023101147480065;-2170686019558011 -51 27023101147480064;-2652936\
    50792869 -50 27023101145415680;146819864360227 -51 27023101145387008;-557144407529513 -51 \
    27023101145383424;141119860327071 -51 27023101145382976;6292213875867 -47 2702310114538292\
    0;-59773217062103 -48 27023101145382913;-140796069511445 -49 27023101145382912;10578086596\
    8963 -50 27023101143318528;36548220942805 -49 27023101143286272;150057410727339 -51 270231\
    01143285768;-60567147363873 -51 27023101143285761;643655063489177 -51 27023101143285760;-5\
    9742552607873 -50 27023101141221376;107388178344567 -50 27023101141192704;-4602204614581 -\
    46 27023101141189120;-1207801435737 -50 27023101141188672;22291863944801 -49 2702310114118\
    8609;-351164751993551 -51 27023101141188608;-11151687329615 -50 27023088606543872;-3665501\
    5679447 -51 27023088606515200;-38086922184733 -51 27023088606511616;25658742347571 -51 270\
    23088606511112;25496078828157 -50 27023088606511105;-65422484410565 -50 27023088606511104;\
    -30782080638685 -50 27023088602349568;-34671844531459 -48 27023088602320896;-4337796165283\
    3 -50 27023088602317312;-87665856478057 -51 27023088602316808;113437685857 -42 27023088602\
    316801;-346988773840205 -51 27023088602316800;-42795865738439 -51 27023088472326144;-17984\
    070416789 -49 27023088472297472;-12815968276847 -50 27023088472293888;65612167314069 -51 2\
    7023088472293384;-2479027335419 -51 27023088472293377;-64855003228709 -51 2702308847229337\
    6;-214687208142623 -51 27023088468131840;-329049961421393 -51 27023088468103168;-122934108\
    991145 -51 27023088468099584;-345905876681 -44 27023088468099080;98072260013637 -51 270230\
    88468099073;-14725297205707 -49 27023088468099072;-12577590646493 -48 27023088463937536;-1\
    6674632562095 -49 27023088463908864;-104084257700121 -51 27023088463905280;6231278438525 -\
    50 27023088463904776;-3505946436127 -49 27023088463904769;3614222366629 -50 27023088463904\
    768;-35785192860915 -50 27023088405217280;-39088187000583 -50 27023088405188608;-188772198\
    70167 -51 27023088405185024;-17499206963847 -51 27023088405184520;11802932709739 -50 27023\
    088405184513;-28189170273475 -51 27023088405184512;-94802157218687 -50 27023088401022976;-\
    232472008719 -46 27023088400994304;-32705791516727 -50 27023088400990720;107457151408241 -\
    51 27023088400990216;24131631519421 -48 27023088400990209;-142160513068363 -49 27023088400\
    990208;-126879851591115 -50 27023088396828672;25111301715687 -51 27023088396800000;-746325\
    56604949 -50 27023088396796416;25592963584593 -50 27023088396795912;3907792170907 -46 2702\
    3088396795905;-56778422902347 -51 27023088396795904;-12928339822461 -47 27023088394731520;\
    12519058809415 -50 27023088394702848;-95325861156817 -51 27023088394699264;8297696147645 -\
    51 27023088394698760;72264496555849 -51 27023088394698753;-5934004040665 -51 2702308839469\
    8752;-72556427178465 -51 27023088266805248;-14683741437691 -50 27023088266776576;-63333095\
    00527 -49 27023088266772992;27776853855629 -50 27023088266772488;8730563269905 -49 2702308\
    8266772481;-169351878546931 -50 27023088266772480;-9443228744993 -49 27023088262610944;-31\
    360470529639 -51 27023088262582272;38877078737117 -51 27023088262578688;24761500677729 -5\
    0 27023088262578184;14057291677179 -50 27023088262578177;68904730345983 -51 27023088262578\
    176;-148828352780177 -51 27023088260513792;-148020739927797 -51 27023088260485120;35633213\
    730051 -51 27023088260481536;-46284294395101 -51 27023088260481032;5247149098779 -51 27023\
    088260481025;-41949132391621 -49 27023088260481024;-175988487129309 -51 27023088203890688;\
    -37881523304473 -50 27023088203862016;-14198856174697 -49 27023088203858432;7220888842734\
    5 -51 27023088203857928;5658036950549 -51 27023088203857921;-65477484979237 -50 2702308820\
    3857920;-121225005401825 -50 27023088199696384;-28121362624547 -49 27023088199667712;-4562\
    4567680143 -49 27023088199664128;-402357914097 -50 27023088199663624;244939573992487 -51 2\
    7023088199663617;45441389644869 -51 27023088199663616;-356223408534679 -51 270230881955020\
    80;-135195015890409 -51 27023088195473408;-108272964842857 -50 27023088195469824;764113483\
    11929 -51 27023088195469320;75407412445481 -51 27023088195469313;-889022769619 -44 2702308\
    8195469312;-510012172295647 -51 27023088193404928;-8181781396703 -48 27023088193376256;-99\
    437555956861 -50 27023088193372672;-17424105770699 -51 27023088193372168;81483343296909 -5\
    0 27023088193372161;12648594751605 -50 27023088193372160;-11681508152227 -47 2702308818921\
    0624;-2101083493335 -47 27023088189181952;-4134525108777 -47 27023088189178368;18126140908\
    031 -51 27023088189177864;4709516122009 -48 27023088189177857;-62656669536871 -50 27023088\
    189177856;-441001381104417 -51 27023088187113472;-104228672065911 -51 27023088187084800;-1\
    99239974397019 -51 27023088187081216;12473360154425 -49 27023088187080712;30584251512243 -\
    50 27023088187080705;-71329649558017 -49 27023088187080704;30161049280323 -51 270230844457\
    65632;230155758014675 -51 27023084445761600;139306787569 -46 27023084445761537;87367362865\
    533 -51 27023084445761536;128489468894275 -51 27023084110249984;132909408329309 -51 270230\
    84110221312;252568437991835 -51 27023084110217728;203634366867723 -51 27023084110217280;97\
    80339163571 -49 27023084110217224;106700888327511 -51 27023084110217217;-68456686478983 -5\
    0 27023084110217216;-342034178738253 -51 27023084106027008;-385090068046567 -51 2702308410\
    6022976;91479361720075 -51 27023084106022913;428467727276257 -50 27023084106022912;-564637\
    4241723 -51 27023084099764224;99762745306693 -51 27023084099735552;-140125006192027 -51 27\
    023084099731968;42619320390571 -50 27023084099731520;36550824951639 -50 27023084099731457;\
    171384294361577 -50 27023084099731456;-11411661714331 -48 27023083976032256;-655038041585\
    7 -48 27023083976003584;144118426418311 -51 27023083976000000;435836085634735 -51 27023083\
    975999552;12461356735155 -47 27023083975999496;45332846628287 -51 27023083975999489;409519\
    209062701 -51 27023083975999488;-265213014642943 -51 27023083971837952;61374213863007 -50 \
    27023083971809280;-49888784050947 -49 27023083971805696;141362292445461 -50 27023083971805\
    248;39194807253925 -50 27023083971805192;-6962129296031 -51 27023083971805185;-27749599050\
    0105 -49 27023083971805184;-36791229409299 -50 27023083967614976;176538540614903 -50 27023\
    083967610944;35052415035527 -50 27023083967610881;47305701998379 -49 27023083967610880;317\
    238560036289 -51 27023083965546496;18528601220277 -48 27023083965517824;-6543385765339 -4\
    8 27023083965514240;42533284654133 -48 27023083965513792;-1892206116349 -46 27023083965513\
    736;-48014456210211 -51 27023083965513729;-1128461035466207 -51 27023083965513728;-2562078\
    54900279 -51 27023083961352192;-100144896510889 -51 27023083961323520;259270650782387 -51 \
    27023083961319936;-43213390645409 -51 27023083961319488;-56723830222963 -51 27023083961319\
    432;74326701303155 -51 27023083961319425;-116630383197203 -51 27023083961319424;-118184755\
    045871 -51 27023013444616192;-389552930323633 -51 27023013444583936;-188926232317859 -50 2\
    7023013444583432;-1215032471433191 -51 27023013444583424;12973335917579 -50 27023013440421\
    888;-180401009494267 -50 27023013440393216;-5940695776211 -47 27023013440389632;4171205368\
    2747 -51 27023013440389184;-345288964529333 -51 27023013440389128;-1003536693018265 -51 27\
    023013440389120;-45317121298853 -51 27023013239095296;-99876267744279 -50 2702301323906662\
    4;499577837599 -51 27023013239063040;31862207726147 -51 27023013239062592;-26618873236347\
    1 -51 27023013239062536;-120830176981613 -49 27023013239062528;-147330572064773 -51 270230\
    12974854144;-9141918068469 -50 27023012974825472;-103117084550073 -50 27023012974821888;58\
    457493032883 -51 27023012974821440;38475648207549 -51 27023012974821384;38980212998729 -5\
    1 27023012974821376;8885462194845 -51 27023012970659840;-4033202982029 -47 270230129706311\
    68;-135446124046701 -51 27023012970627584;1525906938927 -45 27023012970627136;-12271326531\
    9237 -51 27023012970627080;181706968971033 -50 27023012970627072;-31219827652781 -50 27023\
    012964368384;-14460850353317 -51 27023012964339712;-8100807154091 -50 27023012964336128;20\
    029277873121 -51 27023012964335680;-1380551135645 -50 27023012964335624;10493935156275 -4\
    7 27023012964335616;-125662360072351 -51 27023012958076928;-366382688178647 -51 2702301295\
    8044672;54251851703889 -50 27023012958044168;-43080297923687 -49 27023012958044160;-302693\
    26902895 -51 27023012955979776;-65455293257059 -50 27023012955951104;-113100261186521 -51 \
    27023012955947520;-105637658625 -43 27023012955947072;-21408564686077 -51 2702301295594701\
    6;64972472090219 -51 27023012955947008;147304862033269 -51 27022126328320000;-150149699627\
    427 -51 27022126328315968;-974133996701537 -51 27022126328315905;212198095366711 -50 27022\
    126328315904;196061679460607 -49 27022126322057216;229953547740355 -51 27022126322028544;4\
    1598736840983 -48 27022126322024512;84736812600095 -51 27022126322024456;-304505570499379 \
    -51 27022126322024449;9094903198085 -51 27022126322024448;391378748269807 -51 270221261270\
    22080;525097436940561 -51 27022126126993408;174236939867565 -51 27022126126989824;85558121\
    316151 -50 27022126126989376;-241446966383663 -49 27022126126989320;-315187300345677 -50 2\
    7022126126989313;-1534599607612269 -51 27022126126989312;81211817251811 -48 27022126124896\
    256;17197875320683 -47 27022126124892224;-388694836381291 -51 27022126124892161;1713292037\
    14891 -49 27022126124892160;105322767823061 -48 27022126122799104;227838803875151 -51 2702\
    2126122795520;-206934978830009 -50 27022126122795009;279265440154935 -50 27022126122795008\
    \x3b540855320243965 -50 27022126120730624;186652188523861 -50 27022126120701952;1096147733\
    92575 -49 27022126120698368;-13643048450905 -50 27022126120697920;-615149650168263 -51 270\
    22126120697864;-474022253218501 -50 27022126120697857;-731566424950935 -51 270221261206978\
    56;484690296974517 -51 27022126116536320;266727971796005 -51 27022126116507648;14047820436\
    1751 -50 27022126116503616;-59937812698111 -50 27022126116503560;-159207300406479 -51 2702\
    2126116503553;531415007862343 -51 27022126116503552;615181927519421 -51 27022126114439168;\
    118780938513537 -50 27022126114410496;395859702551445 -51 27022126114406912;-4687734227448\
    3 -50 27022126114406408;-106948358257579 -51 27022126114406401;776092661402665 -51 2702212\
    6114406400;175510584776473 -51 27021860172496896;-104885524562413 -50 27021860172468224;-8\
    8766469565703 -51 27021860172464640;22654125412559 -51 27021860172464192;39041699828631 -5\
    1 27021860172464129;-706653686468553 -51 27021860172464128;-71031245533353 -51 27021860105\
    388032;-13400437538711 -51 27021860105359360;47743282490889 -51 27021860105355776;30759823\
    729339 -50 27021860105355328;179069486657193 -51 27021860105355265;364797757862097 -51 270\
    21860105355264;-219943285748219 -51 27021860103290880;18206426275513 -49 27021860103262208\
    \x3b-38599354586045 -49 27021860103258624;-1319670944125 -49 27021860103258176;-8822577836\
    775 -49 27021860103258113;-98356878157377 -51 27021860103258112;-395973979334591 -50 27021\
    859971170304;-1870033586533 -49 27021859971141632;7907334502299 -46 27021859971138048;5376\
    6709073263 -50 27021859971137600;-34333780581487 -49 27021859971137544;79150940133617 -51 \
    27021859971137537;-138374646153421 -49 27021859971137536;-370112987592139 -51 270218599690\
    73152;-82452419065439 -51 27021859969044480;-163570244334445 -51 27021859969040896;-509700\
    46069663 -51 27021859969040448;513708770993661 -51 27021859969040392;-1257784110961 -47 27\
    021859969040385;294359154632845 -50 27021859969040384;-392367590719911 -51 270218599669760\
    00;-358227520817239 -51 27021859966947328;-42478433841819 -51 27021859966943744;-140390206\
    442067 -50 27021859966943296;34929703209535 -50 27021859966943233;-759954618963223 -51 270\
    21859966943232;26101934233599 -51 27021859964878848;122099576720461 -50 27021859964850176;\
    -147503331514881 -51 27021859964846592;2844381660151 -51 27021859964846144;27283958436070\
    9 -51 27021859964846088;4875994651953 -51 27021859964846080;-272858575797673 -51 270218598\
    36952576;-57521015573455 -51 27021859836923904;33580158748105 -51 27021859836920320;-61071\
    968532711 -51 27021859836919872;270214920292773 -51 27021859836919809;146698079662201 -51 \
    27021859836919808;-512833142097377 -51 27021859834855424;-2120496094675 -45 27021859834826\
    752;-217605969466717 -51 27021859834823168;2778731377561 -51 27021859834822720;30181159450\
    4309 -51 27021859834822657;-141385409043857 -50 27021859834822656;-720270937618231 -51 270\
    21859830661120;42963198130169 -50 27021859830632448;-53784935375029 -49 27021859830628864;\
    -57235238644657 -50 27021859830628416;158072583058549 -50 27021859830628360;4733979668110\
    5 -50 27021859830628353;-335998812432879 -51 27021859830628352;-593439103264657 -51 270218\
    59826466816;4917291861429 -50 27021859826438144;-207231873433413 -51 27021859826434560;955\
    130429441 -49 27021859826434112;90071322413969 -51 27021859826434049;-258926471638981 -50 \
    27021859826434048;7918916116737 -51 22520195027304968;-87103555960681 -51 2252019502730452\
    0;2815721596667 -51 22520195027304457;19989376791233 -50 22520195014725696;19593848532785 \
    -51 22520195014725633;-2481531444153 -50 22520195014722112;-5396315348691 -51 225201950147\
    21601;24294446019849 -50 22520195014721545;151928869807961 -52 22520195012628992;910475307\
    9255 -49 22520195012624897;22036430068373 -51 22519095647801856;7438100561221 -50 22519095\
    647797824;701913834045 -51 22519095647797768;-136821647148269 -51 22519095647797761;-15210\
    066308961 -51 22519095647797313;-830597027643 -47 22519095645704704;15531644270233 -50 225\
    19095645700672;-3298864755651 -51 22519095645700616;920878667879 -50 22519095645700168;558\
    01316260159 -51 22519095641509952;4701424013799 -51 22519095641509889;24294446019849 -50 2\
    2519095641506368;-3247674005125 -48 22519095641505857;8079019609635 -50 22519095639412800;\
    34826672056149 -49 22519095639412744;-7834274859917 -51 22519095639408712;-16694398058434\
    7 -51 22519095515681280;23449183278419 -51 22519095515677248;337642628751 -51 225190955156\
    77192;-12698221335705 -51 22519095515677185;-41025535686487 -50 22519095515676744;-5926249\
    152821 -50 22519095515676737;20110994869913 -51 22519095505195520;-26484079424519 -51 2251\
    9095505195072;-11186132127269 -51 22519095505195016;-2830582066983 -51 22519095505195009;-\
    5396315348691 -51 22519095505191488;-20755826329059 -51 22519095505191432;-3045849146835 -\
    50 22519095505191425;6273628940999 -49 22519095505190984;8375650044959 -48 225190955051909\
    77;3329913275407 -49 22519095503097920;6185011333711 -51 22519095503097857;-2481531444153 \
    -50 22519095503094336;-3072898894597 -51 22519095503093825;363961549199541 -52 22519095501\
    001216;9104753079255 -49 22519095500997184;-6799711385141 -50 22519095500997121;9306770437\
    261 -51 22519061493583873;-1372192401053 -51 22519061493579848;4260961402955 -50 225190614\
    89390080;466242974717 -48 22519061489389569;-3279833743795 -51 22519061489385985;892621413\
    0029 -50 22519061487292424;17485470381651 -50 22519061487288840;-24760866190763 -49 225190\
    61155942912;-10849557860519 -50 22519061155942464;-12625618051823 -50 22519061155942408;-9\
    891305934689 -51 22519061155942401;14206893500325 -51 22519061155938824;-69024318204105 -5\
    1 22519061155938376;-2898940898541 -50 22519061155938369;-2412680721903 -47 22519061151748\
    608;1198449795625 -47 22519061151748104;3828995606821 -51 22519061151748097;-919427985453\
    1 -50 22519061151744520;12647169263347 -51 22519061151744513;-6880929512719 -49 2251906114\
    5456648;1758563353097 -48 22519061145456641;14213852604535 -51 22519061145453064;278519511\
    85 -43 22519061145452616;34608863438479 -51 22519061145452609;7291346525395 -50 2251906114\
    3359552;-7842801413055 -51 22519061143359489;9455537868529 -50 22519061143355457;562491384\
    82269 -50 22519061141262848;11710507730377 -50 22519061141262337;2296478342245 -49 2251906\
    1141258753;-3133620853197 -51 22518546229625352;28844608576943 -51 22518546229624904;12060\
    479525775 -51 22518545961193984;813711661749 -51 22518545961193480;-15210066308961 -51 225\
    18545961189896;-9038423701017 -49 22518545961189448;328132946659 -47 22518545959096832;-32\
    83820619829 -49 22518545959092737;54649142841233 -51 22518545952805376;132393147904759 -5\
    2 22518545952804865;57150059097047 -52 22518545952801281;15531644270233 -50 22518545826976\
    256;-33508391979305 -51 22518545826975808;4395690691125 -51 22518545826975752;-48509767619\
    97 -50 22518545826972224;10211123850433 -49 22518545826972168;12153256109181 -48 225185458\
    26971720;6834207932723 -49 22518545824879104;-136821647148269 -51 22518545824878656;-12698\
    221335705 -51 22518545824878600;1086665090213 -50 22518545824878593;5709699908761 -50 2251\
    8545824875072;4319465174283 -50 22518545824875016;-87877646305065 -51 22518545824875009;15\
    66348276539 -50 22518545824874568;21134075447673 -51 22518545822781952;-1457902922867 -50 \
    22518545822777920;-99785272657195 -50 22518545822777864;-3205910020321 -51 225185458227778\
    57;28308920125117 -51 22518545822777416;-830597027643 -47 22518545820684800;-589839939778\
    9 -51 22518545820680768;27666436636281 -50 22518545820680712;8915302837785 -49 22518545820\
    680264;14742887282955 -51 22518545818587648;-2615610504987 -51 22518545818587200;-25107299\
    32169 -48 22518545818587144;2601779283099 -51 22518545818587137;-3247674005125 -48 2251854\
    5818583616;8375650044959 -48 22518545818583560;12634049935851 -50 22518545818583553;224043\
    3593771 -51 22518545818583112;45115774838349 -52 22518545816490496;-1777034729655 -46 2251\
    8545816489992;6464996237511 -49 22518545816489985;6273628940999 -49 22518545816486408;3222\
    4748423857 -50 22518545816486401;-1655731863949 -47 22518545816485960;8079019609635 -50 22\
    518545814393344;37762947032669 -48 22518545814392896;3299897606795 -50 22518545814392840;-\
    7834274859917 -51 22518545814389312;-3754622725281 -51 22518545814388808;-39920212311833 -\
    50 22518545759867392;-1248682315359 -49 22518545759863304;-13816199630821 -51 225185457598\
    62856;-31183697135601 -51 22518545751478784;5895924121255 -51 22518545751478280;-319214856\
    91947 -51 22518545751478273;-3045849146835 -50 22518545751474696;532785317669 -50 22518545\
    751474689;11033446808301 -50 22518545751474248"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 11776).take 435) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows).drop 0).take 435 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 0 435 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 573
    (certificateNumeral% "467934729735546470146473581374993016143351341067176671413512034033930\
    6770284825737976855190239164698762084247258448423717331140137122128481904179222708652114\
    6319114872655107628397140435171685143129659708627676289475527371287419282027838506122892\
    2557159924380921929417964565098504678654635214422503084523520")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 11776).take 435)
      (EN.Certificate.ReplayResidualRows.Merge01Part0477.rows.take 138) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7174790651857 -50 22518545747284480;\
    -3631044770223 -49 22518545747284032;-1838058712895 -51 22518545747283976;15442348749447 -\
    51 22518545747283969;-20755826329059 -51 22518545747280448;-3072898894597 -51 225185457472\
    80392;9285738142611 -51 22518545747280385;-2100047850431 -47 22518545747279944;16502571692\
    7985 -51 22518545745187328;-6799711385141 -50 22518545745183240;10399521295311 -49 2251854\
    5745183233;-13195193820089 -51 22518544082141704;35150463429823 -51 22518544082141256;2567\
    861497601 -50 22518543813709832;-30458920658323 -51 22518543813705800;-15293708405655 -50 \
    22518543679492160;7570654471983 -50 22518543679492104;-3006465386995 -50 22518543679488576\
    \x3b37314007401979 -51 22518543679488520;4469248120861 -48 22518543679488072;135112870072\
    3 -50 22518543677391424;-1135998188287 -49 22518543677391368;-5070486291625 -51 2251854367\
    7390920;-32192765833347 -51 22518543675294272;-33644747627781 -50 22518543675294216;-20706\
    620226867 -51 22518543675293768;11569722532855 -51 22518543673197120;20536875500375 -51 22\
    518543673197064;-277339197417 -46 22518543673196616;-448248831857 -49 22518543671103552;21\
    82658027167 -51 22518543671103496;-747574211285 -51 22518543671099464;-6491102219113 -48 2\
    2518543669006344;-8261048624605 -51 22518543669002312;10189381686129 -48 22518543666909248\
    \x3b-2739582347193 -49 22518543666909192;874324339207 -51 22518543666905160;9306770437261 \
    -51 22518477443043392;-1372192401053 -51 22518477443039808;229523227 -47 22518477440946688\
    \x3b780101096897 -49 22518477440946177;22864302310361 -51 22518477440942593;2024009750117 \
    -48 22518477306728960;466242974717 -48 22518477306728512;17018577295405 -50 22518477306728\
    449;-3279833743795 -51 22518477306724928;9018157031355 -51 22518477306724865;892621413002\
    9 -50 22518477302534208;17485470381651 -50 22518477302530624;21850058869809 -50 2251847717\
    4607936;-40350988525193 -51 22518477174607880;4637153787979 -49 22518477174603848;-6610719\
    9777 -47 22518477172511232;-9891305934689 -51 22518477172510784;281781846423 -51 225184771\
    72510721;-2898940898541 -50 22518477172507200;-18621223578939 -50 22518477172507137;494083\
    5729241 -50 22518477168316928;13414332202175 -51 22518477168316480;-17145156626081 -49 225\
    18477168316424;9740297517987 -51 22518477168316417;-69024318204105 -51 22518477168312896;7\
    06005600417 -49 22518477168312833;-1644316866341 -48 22518477168312392;-6277075100183 -51 \
    22518477166219328;-1518205635851 -51 22518477166219265;34608863438479 -51 2251847716621574\
    4;1770391918179 -50 22518477166215240;7876675594449 -51 22518477164122176;35359879340797 -\
    50 22518477164122120;1479221517141 -49 22518477164118088;-24760866190763 -49 2251847704039\
    0656;-4104440165233 -50 22518477040390208;3269858269777 -51 22518477040390152;142068935003\
    25 -51 22518477040386624;-28077477728043 -51 22518477040386120;-59267367562723 -51 2251847\
    7038293504;3828995606821 -51 22518477038293056;21171827295787 -51 22518477038292993;126471\
    69263347 -51 22518477038289472;20329437204595 -50 22518477038289409;-15200526751263 -50 22\
    518477034099200;1198449795625 -47 22518477034098752;36584753211795 -51 22518477034098689;-\
    9194279854531 -50 22518477034095168;4147543819469 -49 22518477034095105;-64106887666933 -5\
    1 22518477032002048;-8748767317337 -51 22518477032001600;-1141533171553 -47 22518477032001\
    544;-19892195164085 -51 22518477032001537;27851951185 -43 22518477031998016;-827442430592\
    5 -50 22518477031997953;105580124791 -45 22518477031997512;565268485711 -48 22518477029904\
    896;-199245826245 -46 22518477029904448;6962196802755 -51 22518477029904392;-595367938405\
    9 -50 22518477029904385;9455537868529 -50 22518477029900864;3057538264385 -50 225184770299\
    00801;-9748386890941 -51 22518477029900360;-688257387743 -46 22518477027807296;-1697320156\
    8621 -51 22518477027807233;14213852604535 -51 22518477027803712;-10495065011289 -50 225184\
    77027803208;238334041515169 -51 22518477025710592;11710507730377 -50 22518477025710144;-86\
    53866679693 -51 22518477025710081;2296478342245 -49 22518477025706560;5646666186527 -50 22\
    518477025706497;12837096914797 -51 22518472944652800;1075030510015 -46 22518472944648705;-\
    2563034508017 -51 22518472938361344;38543300061183 -51 22518472938360833;-30822130927733 -\
    51 22518472938357249;20566410943465 -51 22518472877543936;8370443940897 -49 22518472877543\
    425;-50425492222553 -51 22518472877539841;-25422625542631 -51 22518472873349632;4970697719\
    397 -50 22518472873345537;-1693549459141 -50 22518472871252480;-7378983126401 -51 22518472\
    871251969;15524686061427 -51 22518472871248385;-40115049969743 -50 22518472737034752;43835\
    59674995 -49 22518472737034241;-21390577636235 -50 22518472737030657;-35110211032199 -51 2\
    2518472734937600;-5643153670961 -49 22518472734937089;3998118064963 -49 22518472734933505;\
    5667867338181 -48 22518472730743296;-127173285493 -45 22518472730739201;88462084686967 -5\
    2 22518443081207809;15229241762259 -51 22518443081204225;10045818401519 -51 22518442680651\
    784;-1398654154943 -48 22518442680647752;-40084622142963 -51 22518442678555136;88141750322\
    67 -50 22518442678554625;604348961057 -49 22518442678551041;39988586649599 -51 22518442672\
    263176;-40182565748715 -51 22518442672263169;7896543417183 -50 22518442672259585;175362242\
    81011 -51 22518442672259144;7030912082205 -51 22518442668068928;4940706302683 -50 22518442\
    668068865;-29603462083031 -51 22518442668064840;36827923919893 -50 22518442665972224;11638\
    9737033993 -52 22518442665971713;120761720516503 -52 22518442665968129;-1442963857469 -48 \
    22518408585155072;10211123850433 -49 22518408585154568;-603899754993 -48 22518408585150984\
    \x3b-3133620853197 -51 22518408583057472;28844608576943 -51 22518408583053888;576559882261\
    3 -50 22518408515948608;160089286361 -44 22518408515948552;-9038423701017 -49 225184085159\
    45024;1566348276539 -50 22518408515944520;-14689934242677 -48 22518408320913920;-824817773\
    5921 -51 22518408320913416;28308920125117 -51 22518408320909832;-13816199630821 -51 225184\
    08320909384;-36107926621443 -51 22518408314622464;4395690691125 -51 22518408314622016;2766\
    6436636281 -50 22518408314621960;6378577932087 -47 22518408314618432;8915302837785 -49 225\
    18408314618376;-3658517259393 -50 22518408312525312;-5679666634557 -50 22518408312524808;2\
    240433593771 -51 22518408312521224;11033446808301 -50 22518408312520776;-60203158302583 -5\
    1 22518408308330560;-4011535023303 -50 22518408308330504;-1655731863949 -47 22518408308326\
    976;-2100047850431 -47 22518408308326472;40699222009189 -49 22518408306233856;329989760679\
    5 -50 22518408306233352;-3754622725281 -51 22518408306229768;-3006465386995 -50 2251839999\
    5220480;37314007401979 -51 22518399995220032;1739262755735 -51 22518399995216448;-13195193\
    820089 -51 22518399993122880;35150463429823 -51 22518399993119296;1351128700723 -50 225183\
    99928111616;-1135998188287 -49 22518399928111168;-5070486291625 -51 22518399928107584;2567\
    861497601 -50 22518399926014016;-30458920658323 -51 22518399926010432;-33644747627781 -50 \
    22518399730979328;-32192765833347 -51 22518399730978880;-20706620226867 -51 22518399730975\
    296;11569722532855 -51 22518399726785024;20536875500375 -51 22518399726784576;-27733919741\
    7 -46 22518399726780992;-15293708405655 -50 22518399724687872;7570654471983 -50 2251839972\
    4687424;34014722211153 -51 22518399724683840;-448248831857 -49 22518399722590720;218265802\
    7167 -51 22518399722590272;-747574211285 -51 22518399722586688;-6491102219113 -48 22518399\
    718395968;-8261048624605 -51 22518399718392384;10189381686129 -48 22518399716299264;-27395\
    82347193 -49 22518399716298816;874324339207 -51 22518399716295232;5452104974255 -50 225182\
    70944875008;1086665090213 -50 22518270944870976;-87877646305065 -51 22518270944870920;-320\
    5910020321 -51 22518270944870913;328132946659 -47 22518270942777856;-3283820619829 -49 225\
    18270942773824;55154772798549 -52 22518270938583552;2601779283099 -51 22518270938583048;64\
    64996237511 -49 22518270938583041;12634049935851 -50 22518270938579464;32224748423857 -50 \
    22518270938579457;54649142841233 -51 22518270936486400;132393147904759 -52 225182709364859\
    52;57150059097047 -52 22518270936482368;-19492586414195 -50 22518270869377536;-31921485691\
    947 -51 22518270869377088;15442348749447 -51 22518270869377025;532785317669 -50 2251827086\
    9373504;9285738142611 -51 22518270869373441;59009377232195 -51 22518270867280384;103995212\
    95311 -49 22518270867276289;3835077597513 -50 22518133707248128;17018577295405 -50 2251813\
    3707247624;9018157031355 -51 22518133707244040;229523227 -47 22518133705150976;78010109689\
    7 -49 22518133705150528;22864302310361 -51 22518133705146944;1907691998943 -47 22518133638\
    042112;281781846423 -51 22518133638041664;9740297517987 -51 22518133638041608;-18621223578\
    939 -50 22518133638038080;706005600417 -49 22518133638038024;30456687975355 -51 2251813350\
    5921536;-17145156626081 -49 22518133505921088;3269858269777 -51 22518133505921032;-1644316\
    866341 -48 22518133505917504;-28077477728043 -51 22518133505917448;21850058869809 -50 2251\
    8133503824384;-40350988525193 -51 22518133503823936;4637153787979 -49 22518133503820352;-3\
    636793655287 -48 22518133501727232;-1518205635851 -51 22518133501726784;-1141533171553 -4\
    7 22518133501726728;1770391918179 -50 22518133501723200;105580124791 -45 22518133501723144\
    \x3b1466934973215 -51 22518133499630080;6962196802755 -51 22518133499629576;-974838689094\
    1 -51 22518133499625992;7876675594449 -51 22518133497532928;35359879340797 -50 22518133497\
    532480;1479221517141 -49 22518133497528896;-51065529514801 -51 22518133436715520;211718272\
    95787 -51 22518133436715072;36584753211795 -51 22518133436715016;20329437204595 -50 225181\
    33436711488;4147543819469 -49 22518133436711432;-5030272582551 -50 22518133434618368;-5953\
    679384059 -50 22518133434617864;3057538264385 -50 22518133434614280;-58607406023833 -51 22\
    518133430424064;-19892195164085 -51 22518133430423616;-16973201568621 -51 2251813343042356\
    0;-8274424305925 -50 22518133430420032;-10495065011289 -50 22518133430419976;1258357645506\
    31 -51 22518133428326912;-8653866679693 -51 22518133428326408;5646666186527 -50 2251813342\
    8322824;-25422625542631 -51 22518125050204672;4970697719397 -50 22518125050200640;20566410\
    943465 -51 22518124915986944;-50425492222553 -51 22518124915986496;8370443940897 -49 22518\
    124915982912;12837096914797 -51 22518124913889792;1075030510015 -46 22518124913885760;-169\
    3549459141 -50 22518124911792640;-7378983126401 -51 22518124911792192;15524686061427 -51 2\
    2518124911788608;-2563034508017 -51 22518124907598336;38543300061183 -51 22518124907597888\
    \x3b-30822130927733 -51 22518124907594304;-35110211032199 -51 22518124844683776;-564315367\
    0961 -49 22518124844683328;3998118064963 -49 22518124844679744;-40115049969743 -50 2251812\
    4840489472;4383559674995 -49 22518124840489024;-21390577636235 -50 22518124840485440;56678\
    67338181 -48 22518124838392320;-127173285493 -45 22518124838388288;24136488650909 -49 2251\
    8122902721024;1658284979965 -50 22518122902717440;19264528111979 -50 22518122902716992;-99\
    8216341986897 -51 22518122902716936;203889610721709 -50 22518122902716929;172546683242625\
    7 -51 22518122902716928;-29671823476323 -51 22518122902716544;28911412015015 -51 225181229\
    02716481;-49210335210375 -49 22518122902716480;140161090664681 -51 22518122902716425;51505\
    77816167 -46 22518122902716418;1673909113432131 -51 22518122902716417;1196684778396209 -5\
    1 22518122902716416;852646704713233 -52 22518122898530304;28811214050721 -51 2251812289852\
    6720;98249518077465 -51 22518122898526272;10016227156269 -51 22518122898526216;59958659101\
    015 -50 22518122898526209;629074598250119 -51 22518122898526208;344178310273561 -51 225181\
    22898523136;-96712373019247 -50 22518122898522688;4573212329045 -48 22518122898522632;5627\
    3810026273 -51 22518122898522625;-292554696549365 -51 22518122898522624;136135915166207 -5\
    1 22518122898522240;-9059596344161 -49 22518122898522184;-101188550063973 -51 225181228985\
    22177;7329877269329 -48 22518122898522176;620737062744635 -52 22518122898522128;-997763478\
    8475 -49 22518122898522121;-3811531372315 -49 22518122898522120;503147354974647 -51 225181\
    22898522114;609386783341863 -51 22518122898522113;1106468460885845 -50 22518122898522112;2\
    41857565861635 -51 22518122768506880;-57726259801519 -49 22518122768503296;-2915950665823 \
    -49 22518122768502848;-64754986572835 -50 22518122768502792;-967515542851479 -51 225181227\
    68502785;40228049654167 -47 22518122768502784;39906197477141 -50 22518122768499712;9269506\
    0944215 -50 22518122768499264;-308117539383559 -51 22518122768499208;-9655961795665 -49 22\
    518122768499201;-433260480135343 -50 22518122768499200;80625593255007 -50 2251812276849881\
    6;-126273744923825 -50 22518122768498760;-100037196290683 -50 22518122768498753;-243017485\
    929513 -51 22518122768498752;153622006118655 -51 22518122768498704;150359162055697 -51 225\
    18122768498697;-527327752797037 -51 22518122768498696;130666037545215 -51 2251812276849869\
    0;-279002825995241 -51 22518122768498689;-1050220031133759 -51 22518122768498688;175109653\
    676581 -51 22518122766406144;490019023985955 -51 22518122766402560;534319997317579 -51 225\
    18122766402112;-328702995863817 -51 22518122766402056;-43963793077555 -49 2251812276640204\
    9;282045400423509 -50 22518122766402048;135368553196413 -51 22518122766401664;-73903381323\
    539 -51 22518122766401601;70396084639641 -51 22518122766401600;994490595377 -48 2251812276\
    6401545;30192191460397 -49 22518122766401538;-299871704389317 -50 22518122766401537;321246\
    477059855 -51 22518122766401536;339354799334941 -50 22518122764312576;53470174660053 -49 2\
    2518122764308992;186187991415485 -50 22518122764308544;-1844454154283 -51 2251812276430848\
    8;-168854312890881 -49 22518122764308481;-272510708151953 -50 22518122764308480;3870513395\
    6391 -49 22518122764305408;31815076420851 -49 22518122764304960;-423823351971247 -51 22518\
    122764304904;-147647954269729 -51 22518122764304897;-12564971685691 -48 22518122764304896;\
    110008864482581 -51 22518122764304512;12965655060795 -51 22518122764304456;-4781590667962\
    7 -49 22518122764304449;-251985851260057 -50 22518122764304448;47153889666491 -51 22518122\
    764304400;137347413543381 -51 22518122764304393;264910350342507 -51 22518122764304392;1307\
    83772587163 -50 22518122764304386;-804678814923135 -51 22518122764304385;-102603693614749 \
    -47 22518122764304384;213115415090533 -49 22518122760118272;211358378108165 -51 2251812276\
    0114688;129961810065075 -49 22518122760114240;-3683007856387 -46 22518122760114184;-292056\
    603727171 -51 22518122760114177;623723299632973 -50 22518122760114176;211148075328885 -51 \
    22518122760111104;4708425219125 -45 22518122760110656;-45265153079081 -50 2251812276011060\
    0;-25424933093795 -50 22518122760110593;90463361898849 -50 22518122760110592;5166760374785\
    79 -52 22518122760110208;11441891613999 -51 22518122760110152;-45802916595215 -50 22518122\
    760110145;107066777386671 -49 22518122760110144;258946411502029 -52 22518122760110096;5254\
    560718589 -49 22518122760110089;-96479513230457 -50 22518122760110088;28891761952671 -49 2\
    2518122760110082;-184897252206035 -50 22518122760110081;1843835558387669 -52 2251812276011\
    0080;88462084686967 -52 22518064985673792;15229241762259 -51 22518064985670208;10045818401\
    519 -51 22518064851456064;-1398654154943 -48 22518064851452480;39988586649599 -51 22518064\
    849358912;17536224281011 -51 22518064849355328;-40084622142963 -51 22518064717238784;88141\
    75032267 -50 22518064717238336;604348961057 -49 22518064717234752;7030912082205 -51 225180\
    64713044480;4940706302683 -50 22518064713044032;-29603462083031 -51 22518064713040448;-401\
    82565748715 -51 22518064710946880;7896543417183 -50 22518064710943296;36827923919893 -50 2\
    2518064708850176;116389737033993 -52 22518064708849728;120761720516503 -52 225180647088461\
    44;-8827711594565 -50 18014533811437641;13492691862973 -51 18014533811437634;-706869800584\
    31 -51 18014533811437633;-9090306198417 -50 18014533811437578;-149152118167027 -50 1801453\
    3811437577;-82978142100181 -51 18014533803049992;-614245647763 -48 18014533803049985;-1187\
    98554714821 -50 18014533803049544;-9725077251903 -49 18014533803049488;20735134658167 -48 \
    18014533803049481;-26076341396745 -48 18014533803049480;20987066597939 -51 180145338030494\
    74;-22367921912607 -50 18014533803049473;-1260658871483 -50 18014533803049040;-10415212965\
    457 -51 18014533803049032;2508450449595 -46 18014533803048977;26602765818899 -51 180145338\
    03048970;44152062636921 -49 18014533803048969;3172935506003 -49 18014533800952448;36541963\
    197189 -51 18014533800952385;191506123897753 -50 18014533800952384;-4984184925187 -50 1801\
    4533800951937;-8839213844719 -51 18014533800951874;28923296535959 -50 18014533800951873;-2\
    455506308709 -51 18014465156973184;-28576964353877 -50 18014465156973121;5178392736511 -5\
    0 18014465156973120;-2154702317415 -50 18014465156972680;-5574465878247 -51 18014465156972\
    673;-755737301529 -47 18014465156972624;-57034960659389 -51 18014465156972616;-14135977471\
    43 -49 18014465156972610;-242861687202847 -51 18014465156972609;19677319940301 -51 1801446\
    5154876032;-53365313474781 -50 18014465154875976;-20198350692841 -51 18014465154875968;-31\
    500946400159 -51 18014465154875528;-37894595909295 -51 18014465154875472;-152876387585645 \
    -51 18014465154875464;613147383289 -51 18014465152779328;-1097183119613 -48 18014465152779\
    265;661486445601 -47 18014465152778880;36841784058629 -50 18014465152778817;3419412711495\
    3 -51 18014465152778816;773119541369 -51 18014465152778754;32609146096639 -51 180144651527\
    78753;16864270127439 -51 18014465152778369;22872671216449 -51 18014465152778306;6817196141\
    8115 -51 18014465152778305;19866551412981 -51 18014465150682176;10438548533727 -51 1801446\
    5150682120;3671068514591 -51 18014465150681728;49761867868829 -51 18014465150681672;568605\
    3388801 -49 18014465150681664;-1005970471685 -50 18014465150681616;352235260605859 -51 180\
    14465150681608;18197533352213 -51 18014465150681224;701803115171 -49 18014465150681168;540\
    0329634703 -49 18014465150681160;-90316299709549 -51 18014465083573312;-16450688767039 -5\
    1 18014465083573256;752381362827 -50 18014465083573249;-21976426808645 -50 180144650835728\
    64;-180234961055709 -51 18014465083572808;6333855242065 -48 18014465083572801;-64703697406\
    573 -49 18014465083572800;-8355410962451 -50 18014465083572752;-39359703068075 -49 1801446\
    5083572744;1364544127793 -50 18014465083572738;49139613001965 -51 18014465083572737;-14271\
    56436051 -48 18014465083572360;15609405987843 -51 18014465083572353;5798115007443 -50 1801\
    4465083572304;-15268676406653 -50 18014465083572296;203736324939 -46 18014465083572290;945\
    13143317263 -51 18014465083572289;-12936793343255 -51 18014465081475712;47234696629259 -5\
    1 18014465081475649;40155985023301 -48 18014465081475648;-1327628996869 -50 18014465081475\
    201;1962531057495 -48 18014465081475138;31058129505423 -51 18014465081475137;-699360478890\
    7 -50 18014430929355784;3009105094153 -48 18014430929355336;38769282237781 -51 18014430929\
    355280;-976034619215 -51 18014430929355272;-15540141091045 -51 18014430929354832;683149972\
    26529 -51 18014430929354824;-9363738573783 -51 18014430862246920;2577878037975 -47 1801443\
    0862246472;3691394341419 -51 18014430862246416;64514873431621 -51 18014430862246408;537675\
    018849 -50 18014430862245968;-149401152156783 -51 18014430862245960"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 12211).take 436) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows).drop 435).take 436 := by
  have h := PrefixCheckMain.two 435 436 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 758
    (certificateNumeral% "118348132801881964533047149732087259594380385878302305498393774578118\
    7710964591869577644603281094516474686894689891938287654865000576643842585297202066662193\
    2455937792402720132454132874027346380944184292389222804318429414172913888052647739966721\
    1388258801596861067797497510434270081604918936003001604688467306")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 12211).take 436)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0477.rows.drop 138).take 322) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-46901662712575 -51 18014430728029248;199\
    20558878587 -51 18014430728029192;-29152505836443 -50 18014430728028800;-593204841515 -50 1801\
    4430728028744;-318851309856953 -51 18014430728028736;41479477748511 -51 18014430728028688;1854\
    3971585395 -48 18014430728028680;-24258557144283 -51 18014430728028296;-5767716825069 -51 1801\
    4430728028240;263930716479471 -51 18014430728028232;4769772415677 -50 18014430725932096;610595\
    9818403 -50 18014430725932040;-15141520913549 -51 18014430725931648;82866585125663 -51 1801443\
    0725931592;-55709453697073 -51 18014430725931584;1348945391275 -50 18014430725931536;-53881688\
    637883 -51 18014430725931528;8788210480189 -50 18014430725931144;11208456888443 -50 1801443072\
    5931088;42467816880485 -50 18014430725931080;-55792665433401 -51 18014430723834888;-2865138959\
    26143 -51 18014430723834440;-198121553017 -47 18014430723834384;-418959600831515 -51 180144307\
    23834376;-12152888548519 -50 18014430723833936;-15289416205279 -47 18014430723833928;430791900\
    3041 -50 18014430721737792;8634677064869 -50 18014430721737736;-1194400123017 -51 180144307217\
    37344;77997234600737 -51 18014430721737288;506181428552341 -51 18014430721737280;243556322079\
    1 -49 18014430721737232;115067501979041 -51 18014430721737224;-12608239256463 -50 180144307217\
    36840;2036963459745 -49 18014430721736784;-15942702835657 -50 18014430721736776;-568536090686\
    1 -51 13510813916594369;55568569685829 -51 13510813916594313;-18377655233493 -51 1351081391659\
    4306;-355155240926323 -51 13510813916594305;27176408206501 -51 13510813916594250;-672335576551\
    241 -51 13510813916594249;15569021762557 -51 13510813916594243;-46582446729263 -50 13510813916\
    594242;-225706370233135 -49 13510813916594241;9134407563525 -51 13510813916594194;845210841143\
    7 -50 13510813916594187;86731635436297 -51 13510813916594186;-914210034219 -50 135108139165941\
    85;3782015361257 -50 13510813914497168;60183699266425 -52 13510813914497112;80916142452799 -5\
    0 13510813914497105;225771437543 -44 13510813914497104;118066130532359 -52 13510813914497098;4\
    16154475311413 -51 13510813914497097;684256019431247 -51 13510813914497096;6121844533553 -48 1\
    3510813914497049;-5542152978749 -51 13510813914497042;23942045057225 -51 13510813914497041;401\
    80669566399 -51 13510813914497035;38528764767983 -50 13510813914497034;754129072213377 -52 135\
    10813914497033"
theorem prefixPageLength : rows.length = 62 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 12647).take 62) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.rows).drop 359).take 62 := by
  have h := PrefixCheckMain.one 359 62 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0476Slice024.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 100 13461891807016549272042114017156309632
    ((EN.Certificate.ReplayResidualRows.Merge01Part0476.rows.drop 12647).take 62)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0477.rows.drop 460).take 38) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.source ++
    EN.Certificate.ReplayResidualRows.BlockSource328.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (283, 252,
    (certificateNumeral% "463004371015643308018786850199225183066691038538146665895492611231813\
    3556747000724080835435542699384010364370007486932307967855463113650142416121455286073089\
    5200632733459033874579758792972287189473050228004812136155533440682886561935951250003326\
    336036606788310018343442928981")), (3, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows
    EN.Certificate.ReplayResidualRows.BlockSource328.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows.drop 286 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 16636 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource328.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows
      EN.Certificate.ReplayResidualRows.BlockSource328.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource328.keysMatch).trans
    (ReplayPlan000325.sliceKeys _
      EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows
      EN.Certificate.ReplayResidualRows.BlockSource328.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0963
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0964



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (140, 372,
    (certificateNumeral% "308457631329836236466761328471204152754323883278508307762752381568362\
    5047775858414830522554772389884691412708554925666662398139723370103819060896386784675000\
    5174775441901880612974669250480303065484027051800816630341467198805")
    ), (512, 0, 0), (512, 0, 0), (371, 396,
    (certificateNumeral% "105778928290143190609076641583687028858005788587043927823649345545269\
    2216993617397226905536474519832478124203464948406481157127751405734693813108060367487851\
    7738848082018662719766534365568521411188310353888076200126213383473356776293057364083483\
    7912187380579488711925204834083869130942292271823239825177182208")
    ), (327, 454,
    (certificateNumeral% "747575862015613045263427033219809399516337170723856465768903727131384\
    4833899438599481120296780538141030295358557357636369896452456925599149536236459070970157\
    1618978066745950854779200614934711885407033494849415002536012268359915124586809112700056\
    79108301500830651989300227120590854865568596924761246665378154")
    ), (364, 398,
    (certificateNumeral% "502146015689282855954198122142117546482846320563143230329945459164499\
    4637265852872048535920083102187184864676877847271453849050371657832764103680618356775244\
    7041675493312336933533020082398845026451519009615450037025001511482614078550050405443980\
    167084481502261920455858857878954")
    ), (276, 433,
    (certificateNumeral% "119612137932310437124806454052858588358467451152611344605583528907629\
    9861520793460423673779642320090933926721081317714123963109264849919576377785999646644119\
    7488467918963346172989606798280763231113651499034401095546615566286418409497274994167054\
    3119885326155483946571132921210260738237438398647189636570048808")
    ), (324, 498,
    (certificateNumeral% "116334232170614701795119502750354942508179480794947315747188326810222\
    0886374037213855010689202260281032887149680538165194837145455993275814174504662381270326\
    2258291384114943426455199386235862216749577781091627685269278218299860050649382830765755\
    2736964426366207388376088650468570411597816795069654477025467045")
    ), (452, 141,
    (certificateNumeral% "117034566879171690353161014937450717155803853019414708869136381989471\
    2356954446692748714902915668902853270366519371427542456701725072869886175951114342666231\
    6604882916310441326685047448072472593007553007039684079565340105776185822391895298967567\
    3304197469242065279835011177286556514597723489707377014453152346")
    ), (135, 146,
    (certificateNumeral% "268594163009684931327163371096914702383995950062924266378275544494699\
    9960041321474382246"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource329.rows
    EN.Certificate.ReplayResidualRows.BlockSource330.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource329.rows.drop 3413 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource330.rows.drop 16150 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource329.rows
      EN.Certificate.ReplayResidualRows.BlockSource330.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource329.rows
      EN.Certificate.ReplayResidualRows.BlockSource330.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0964
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource331.source ++
    EN.Certificate.ReplayResidualRows.BlockSource332.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (74, 438,
    (certificateNumeral% "167940308613988636764634381903494709815612578721402970036812054006790\
    7659393071681577101567229134839040992720900399299236559383263596488753161554268083380307\
    8600142288176380289991109138375169151720181557598469683461126591134120996438293358445709\
    1165062439785289045")
    ), (512, 0, 0), (512, 0, 0), (495, 26,
    (certificateNumeral% "163920903307802531183406963853157641700409371935486764810764382407406\
    5371587255064638546861171394094894684287631662750365082411426120748860283137727741040124\
    8094981399671563457011445626557421918511207278421884463913663582937535860507580889069926\
    19448884255327799442657792924749420978009128001253462723526656")
    ), (269, 457,
    (certificateNumeral% "290252545772849490542403548697750223201987275697461846367580804742875\
    3016402508080715015327525371237484946934328624341105190121197313322182502277811017901534\
    0635157232031817975570374365252080798275113128298132786703017015573477729144594286476741\
    638082092260126150270123724116783133610405959134476599250474661")
    ), (232, 468,
    (certificateNumeral% "297310787688767630893691294536660997392218009993344841340478521476683\
    6290937231114131955037664501716388003954050446298973989952049765928244389795491560351501\
    6545304847558771066413654264906404346755669581244216334541313560615462908742052080833364\
    709478032257579331734103008558078347945235954898016553417660053")
    ), (204, 489,
    (certificateNumeral% "181430343050380935879530839800018661636319705012599274166703634859530\
    0538524644494373967031345183838462182092266528047062635500488248715884163475296889631098\
    8440780516255921842898863666686761572357088877869571278382469175969484175208833049173712\
    36531493993952929455889951604912208753992045642618563908490917")
    ), (327, 346,
    (certificateNumeral% "453490121348105735214419199944073006899226809533249327282972675634924\
    4468292758314430186859575613347152251025001619026589008045468134862803591878044862608179\
    9369329536751611104208942593375546449784850081700352130809358947373673969592941480617161\
    9479831552664081081816089781343610763649650739881460887978330")
    ), (153, 463,
    (certificateNumeral% "116114731107350409903868615270104307270876395858934648159399482351406\
    8017810324760413053602217185236344499303229310671130158032888504266688474375171888983164\
    3807575012294153241365849116382388979958822784680477962187912898577254371079932605799695\
    7032000903643845397234636850192858222343858326830980873778795850")
    ), (238, 459,
    (certificateNumeral% "673037432817042265031658022254864364650726419959637327820893474437177\
    6720995245744425154956681166215211575091483097820817137847895125910976973956314186266899\
    4661386638732950925609724658633023935972054470687395683542458922940940253146547958324041\
    41498066530897960352216164052147527325909263089498490442963541")
    ), (268, 352,
    (certificateNumeral% "328180335445128491340371268842905701220044050993560938842518988839479\
    5404754884704432682611213175114961505378046178616248373888937043648024740430781818074824\
    7947403706660913460644631653690257079265465079313858892967491688289899929")
    ), (512, 0, 0), (209, 248,
    (certificateNumeral% "174589482225421330869509198111967354308420651870091533417555539153649\
    45921094205109404550031037589210579686332912043965685060956218325152084342661081600"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource331.rows
    EN.Certificate.ReplayResidualRows.BlockSource332.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 4005 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 20130 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource331.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource332.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource331.rows
      EN.Certificate.ReplayResidualRows.BlockSource332.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource331.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource332.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource331.rows
      EN.Certificate.ReplayResidualRows.BlockSource332.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0965
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource337.source ++
    EN.Certificate.ReplayResidualRows.BlockSource338.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (104, 408, 0), (0, 512, 0), (78, 478,
    (certificateNumeral% "118347125164905841656714779519666459775403883994092838876615964726314\
    1816629328925161841256775200877550535104444883159840418309813644611254045199132866148394\
    9590990683142597452127109442678839177097773415687620453884679891290320181020974800116438\
    5994395430284159621439663614568736609687893839900367202114950485")
    ), (440, 177,
    (certificateNumeral% "243163301610284155980791782822371975778219899525822651459593859675646\
    7427660879768342440747775117819833697161930225742018757125498468166233063702223416382266\
    8586699896684241084918968779433065488003699991515516626457962998698815329031368766943616\
    774114815047552435534507712695059767867229047843082152347443794")
    ), (468, 171,
    (certificateNumeral% "117830919561765161974297941104398313718352590015976669626998458577489\
    8537721733369346750659399358127551380996378403404645994942741137608958194161773746479013\
    1425921444020650788421921821238212940015091573639233878611240156552790293964763469218153\
    74786833515454159873516539386410")
    ), (24, 488, 0), (132, 394,
    (certificateNumeral% "231748026726213249073133836706141526534044848170380437896314862192711\
    8159031334127369553952424873566793579760439725659938275683665784860525567015288152743992\
    7968720791620432309708485042785621685876053215218203694079144759340699953142417416068995\
    192289134297442645667772255229815425513785965238943045821748565")
    ), (331, 214,
    (certificateNumeral% "149259014860363225550174301555149580934688743827804747727089489385849\
    2969713830100896411417666125926596079722296429677984670427696500732793081405408828166186\
    2202394143671830596747215700120834466580920654509580654969818157883344199755715435589316\
    46966810413743485910739901213046163431064380322311768977178629")
    ), (195, 343,
    (certificateNumeral% "340623412827258847856020943024953781942178348447651420416434729375950\
    8295456365338939661594440764929859144442614088525216379627500191733180994853202406112290\
    6794763485031862212565977112648504529098305760750308402322188050911249785846279530022717\
    78464551853598372920022330982780119312536470290466")
    ), (277, 235,
    (certificateNumeral% "364162494894345108088414305797256959161399067842746130999774293293139\
    9536813469461993571505969318183317738788505427007048848070876703055915887912988183782486\
    9284714235422839805803042769474468862866987666251648472309712880239973433967361084358656")
    ), (380, 132,
    (certificateNumeral% "114909422147958068723515170988144037408502356439273174018693112421170\
    8101546711590428738871305925959834768765462953153392595568382863604220435858595269439496\
    71964106484754108323346634612120424446748179330710036807680")
    ), (113, 399, 7433581732843539396591853710375753969827840), (149, 363,
    (certificateNumeral% "117667248279509062372879535091859494306306412993815730195141747119278\
    9095983832708294114133748012498737874110624284998574218040360782662894844397120202894211\
    01283170478446505023859669687195980321823223311618105431905621")), (47, 246, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource337.rows
    EN.Certificate.ReplayResidualRows.BlockSource338.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16562 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 4560 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource337.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource338.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource337.rows
      EN.Certificate.ReplayResidualRows.BlockSource338.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource337.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource338.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource337.rows
      EN.Certificate.ReplayResidualRows.BlockSource338.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0971
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource339.source ++
    EN.Certificate.ReplayResidualRows.BlockSource340.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (348, 164, 0), (28, 499,
    (certificateNumeral% "185476275898850055356056214162681704181279108514474454704781319998725\
    8515241038562469655887011884304488096882857801406231250882400820410373591337298055842914\
    7195480963989227278953290292372972905625810034402581482167348573874574696804135844080273\
    92164384466167676986745093039997303425557738434300698904843605")
    ), (407, 235,
    (certificateNumeral% "227601559123117933562570264123787880659980497365394410407307051306933\
    5490129099401215739757203286041291437611985106975680839308609525271614303882718836262685\
    727157780131906062242150389803040601393162218332683189103031945775816166305553157455913")
    ), (375, 166,
    (certificateNumeral% "440245442613054371960283154097097172099039438363434601773300590855561\
    5854639373828812694564227599296921936759449794968389770251017341176652186571249535853913\
    8546157287365365977711805192655798017620113168880003413120032968453717197785931110684537\
    679395926715898559201280")
    ), (455, 75,
    (certificateNumeral% "295006046203553827867075870442514843743227566277592072686220174738421\
    6187167219940760763267054128689940693389659509116656294382541424513177806325796191625377\
    2437871779289289515242554561050322486140594378367674994469578303858601585936580263628850\
    212972402837525740963403665031961143388877240082054257324326912")
    ), (284, 251,
    (certificateNumeral% "340623412827258847856020943024953781942178348447651420416434729168948\
    4172388753425407688943157428189516629753125159710364310565510250714370687729373892478184\
    7628639917970208279983882059738937325671638223043020518274816977566882966677535938331992\
    52739542717440878173720875593370908939766861561856")
    ), (414, 122,
    (certificateNumeral% "112355890594286188443832724070759651878802655605677370954197354123689\
    4891954902623332515446883166498250074703599984178994249243144249173995549385954362740708\
    7565564800273951308620338240344193853537943234787037737461954684901008890089620555322989\
    2906132642386445408471062507415025495966097527644165348408688640")
    ), (448, 95,
    (certificateNumeral% "625626402400391685830929807453727755271842942968650200822604065357535\
    0465214279642237906812534224872431161922462259731776901988476841287688411005162526808843\
    9301943383430461743391787707264526351987790203022030329290216652434048982629453236513837\
    6998343686")
    ), (375, 137,
    (certificateNumeral% "450811333235767676887329926489027830991329467225641461191414418706554\
    7215793194960992812875965104313972509269687217782690098966839140452237209481489940548280\
    6226544198886288539447607370296404937695624656507095834399053908059675238543386331295601\
    813480143196909161017595221")
    ), (245, 267,
    (certificateNumeral% "328350051636620641875235960976097411938145934607034010956490520925277\
    3778810550350121772254625749368107787580604416")
    ), (248, 148,
    (certificateNumeral% "8570336236047948136223797825819533880118415966841561788274005"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice042.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource339.rows
    EN.Certificate.ReplayResidualRows.BlockSource340.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 20011 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource340.rows.drop 2159 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice042.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource339.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource340.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource339.rows
      EN.Certificate.ReplayResidualRows.BlockSource340.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource339.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource340.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource339.rows
      EN.Certificate.ReplayResidualRows.BlockSource340.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0972
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0974



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource343.source ++
    EN.Certificate.ReplayResidualRows.BlockSource344.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(18, 494,
    (certificateNumeral% "387647319624323674959639364206935751655275392366569632150128106229674\
    2869938122257739685603806739016324066781900086282312184542019278165")
    ), (190, 510,
    (certificateNumeral% "157380796683215330941681800939336080034640406979159253769697274997903\
    7935261347154342470648911717949405737955787610931887366056751702676620648442645971638028\
    2774344261087029347817989125168393566613646259049851703341262044767536398659871066725941\
    75045179185916866364131260072635514836309")
    ), (103, 480,
    (certificateNumeral% "119669795811115368274756092464698170925598587805221851525792279573747\
    0598398330865009869907433484805309509152549425491640857930587838953250658138898179661400\
    6429745494017725081210295973189954089026322433459999979560167223801757875658371938216148\
    1145000469128214761533679593339053849974822694642063729910699349")
    ), (142, 486,
    (certificateNumeral% "440245442613054371960283518259574749781542575956098400073737734015047\
    8245287376040530292236250309114757631432836785353438545018592590424453336445549385728053\
    3916468407888646368401177166725434485984458116472796700978016692494523942543024699733800\
    135591187729354420038314")
    ), (109, 475,
    (certificateNumeral% "183855075436732909957624273581030459853603770302837078429879690070523\
    5122017071220135042014870395028449716381295204348119540116515592349504282563708132015144\
    677968516705308351726592685528820757688401729340678507681109")
    ), (0, 512, 0), (243, 512,
    (certificateNumeral% "649687600745541445269556817232665397762384327792441266696914817081153\
    0810647769481666282454033051842343991176984752159752961500584182446176071707531315948354\
    2815805317915461998445748401477845760660984191017858147164295373391132738289826938306731\
    76363057086982306361226486412123020677436757")
    ), (47, 512,
    (certificateNumeral% "119669966585417541987520210028286643167045814181568043162775321691257\
    8216203580730568804090956976546910858911604506143912875029720555283555532677314873798784\
    2258585104334983363525047403634770440532776018819025032442955371702416828450488374909240\
    2031380347128978219746856309899246861096824161354691423061235029")
    ), (207, 477,
    (certificateNumeral% "173645956889280528652627318804473148826619092011675153615143176916358\
    9486937358116103851947419836310144205381854917642921061104747001988355575155451625322961\
    2889683235839177055501433874048351772454831345092704244866658206935124142236019370")
    ), (125, 511,
    (certificateNumeral% "107908381575835210129186642304628735879938698112306511477282562248926\
    5138440621579468930216549377946982443782942489690728119367343434253530712992036963330808\
    1228481612578656769615736091541756036976873755619047867507227489717076893904460442433194\
    3363734470961179769262724398908910713758263075921782338636567893")
    ), (146, 511,
    (certificateNumeral% "246354205736427898204939420528987470624788311331095049937141521630351\
    4580163693417694209755759014552471428297787577804747905563601128202117128852416082733190\
    2520630354108196504508540282663117509298772654784396850876115967834863331186122924063188\
    095973467464081691071292025779209808550")
    ), (199, 365,
    (certificateNumeral% "147721844450404690811467950073961314764637782382294275027564961460763\
    7572054384877195759490232360108667287503083790047603544316173071381274071528697491040853\
    4571084462709860930613256490016526638959277152943530371991152297996037898828809132275278\
    74713155629692977484169683664917")
    ), (94, 510,
    (certificateNumeral% "745804122480349568585982192637113954185099717661243323136777309635834\
    5903602534127089117194781555084355930734628464719668976889955100815753969506141104919180\
    1150062115541801555201117415574272170023699984191164338831613829531800344223969364170593\
    621")
    ), (79, 485,
    (certificateNumeral% "105801645654020640921565882096626030605307621153511738785291761313551\
    1605019607481873780082088228129907818419987140563157329947180868876857986953694856073023\
    9555661967951086931468426567375486909760329488949593264271186154577064169598570470661459\
    5228078851008548351427142852883748861220546021619012305248998741")
    ), (149, 471,
    (certificateNumeral% "998909193298538972354310300775920816329632025588190117349090407004670\
    9308961816287701170400117285073161908793416582484646132722915131332340592307253121264796\
    418553635850935817882672448773705070881636633550860895959034972772935082")
    ), (116, 458,
    (certificateNumeral% "696558663029214445784509581824535981227518122694451670600944147158143\
    9694873925697949904511055012010199476012349948328823881163715032199128690707948778892636\
    0321203974655981154256741817824674584588104978358056147737662626932363653113240687265542\
    87705360134076091935393698194375243243787005958903125")
    ), (98, 507,
    (certificateNumeral% "108999472614094808513928541061220434439879169720528780119590748774245\
    4968098343070579262987069120473267118729037948374634349887400621767452145310841537333355\
    6381083399684082420732170769940464095391602831686789595209552614094577484158122431667241\
    6492347171027101266513351077549979319786755002291541")
    ), (68, 510,
    (certificateNumeral% "423940901899480800979137734557711177298546455542583530499990916707849\
    5354201038409766678822090628302056071552879052036519435975698253823832891038417201509776\
    577088475450672587744380124169578424968885048993023709297761392602202338841941")
    ), (101, 503,
    (certificateNumeral% "228588502866403695135664010468881555539028915058881282607706223244755\
    1545299704374774559437773442435848089627422124866718307413376820211869250093302867925676\
    5576828441881559090069842413914558445759306937720264726614064860771226114489140029027385\
    7792500897322139915968986038443667430930431383311930271321")
    ), (95, 469,
    (certificateNumeral% "225640437347071521775587091808519225051521732901689464635697259062646\
    392707973286765984420392195820134014373179425214229200896")
    ), (186, 460,
    (certificateNumeral% "341953653264337577800996727166059568656662719282261233544992893705149\
    0991812322735165964000964405747221609494870665691176678856501369562192287190500017439071\
    3253175306456708344432502035665067920995066832234058007400435669672205547292907010273403\
    91786107766872971040616789376900506926702434538837")
    ), (166, 484,
    (certificateNumeral% "605061371768182696619720411915696469474065283240984135757435026977712\
    8973809365256229182207487636767421280460325048582349533328182283022218649102829371748001\
    8266647167973626752886276930968765938707707275594518861509809962386506843963009489543362\
    99455077247407258436432534089760768")
    ), (151, 429,
    (certificateNumeral% "275153401633158982475176971310685732561899648977149565348779682673238\
    8097411765155186880402324973908743893619002894062539500216504200225996342632932968129772\
    9477952756113302216324804083522740889369157329337707013693098144665457823807900128441337\
    66365923112884295259477")
    ), (162, 418,
    (certificateNumeral% "309795189266204804748546726852391854380957144181970911790077040142426\
    3564122231377553847189825472846385494320945347039047877343351032194731703980175238006087\
    2308964849816636465045799039615040857639467249965824852430780103766954075166336837153738\
    66245311895608541653089535261945451861")
    ), (89, 471,
    (certificateNumeral% "743186940519251693625070830827493949119411055747633251097839202702866\
    2053157103619093091347638592797748129707924370754043836686406064749692900919170321377897\
    6342113571794384806307588572037295080403397929932745677804443101948654975451140516559259\
    53112185812427356274561830367331372515606544927236889798595925")
    ), (123, 460,
    (certificateNumeral% "656016830523393112361853054310526210217236635630480351706296983903957\
    4574282526324520452119280091777379960743062896529953501652671345419979238897855641890110\
    7074193802861499259612331534561990174901854927206417834540611781117092966869784045438834\
    0893973005117986")
    ), (119, 444,
    (certificateNumeral% "892923839321889434123687540883334842134543051344626731330517844346447\
    3801302528720334099147929992084801699644460241688138086362712420917059600619913462613618\
    5805310158662618581871109099860531507971611258491253462543792896818810825709691595450715\
    8163859072226741141257468747275817057925529605021979989")
    ), (119, 436,
    (certificateNumeral% "348798374735113060204565445657552672708790628810395054506429162880973\
    4473039385423859461177654836417123571406578049778491385371545936326992797684839013279119\
    2020659632552195292109580698022219372184586597078828494404920126862964661840019196288227\
    15319670895820084507999628469036852811203916840566784")
    ), (106, 468,
    (certificateNumeral% "119845480354286223627245930321470138000038066239175098745448643810631\
    6322517227257840245278037926505875781716081318635898274380908832512468223934402621384639\
    3045168325184086672036045590155908284933695828193424408507369055611149300308209526013309\
    2747601811927142813552072502404982112809348181893946953456156672")
    ), (84, 456,
    (certificateNumeral% "108610583144663459319396583216147407706012177887067877460075036746322\
    6331764889109577863699100207513718458619256398226868320234568502775436532718757363041518\
    6906782185308094545110869023266405756752491801545111771692449839304024491244758568100883\
    0318634124942791331586690496600379846905175314341288659672279722")
    ), (137, 424,
    (certificateNumeral% "295443715349392704724880555897931369171786930470157918657626934899538\
    8349392320877806044815746394791486760861436103678081815941341424803452008641986273565897\
    2140670325208895355944864626533338412359208587887139610735979748649725189458269773865697\
    57330178237589780393551622482598")
    ), (62, 450,
    (certificateNumeral% "299927586302879758854035900512398732827361234166690661133683819691528\
    1005149083951484914871058356039325842418528895539665642172159016441283493836900417982120\
    15445")
    ), (28, 484,
    (certificateNumeral% "424382495069684601305926185085287116885722582013736718882529260282162\
    77078402848045487445")
    ), (152, 460,
    (certificateNumeral% "193621993291378002968497721113268302100424505424400320189553627515096\
    4397344276528053604576166870248163800421601813766992779407871803262640352643985810409668\
    9882432818326300441962137067470124125859621203873352793327951579994574812277230707817364\
    9293151773352897316317942722327827797")
    ), (35, 479,
    (certificateNumeral% "290252537399644755935460733929477951782069199725059915389392318535922\
    5494776317633913522290101371675341001838685423538587199209808982768383999099140533175966\
    5160441125889739810236295873117858946370029018305391556426993078919876819404642220972737\
    731000332634537615496069991482417150370861693612915288965120000")
    ), (145, 456,
    (certificateNumeral% "738609288373481761812201389744828422929475804994202881582464704571138\
    1520630937683309953980128746979384614645392661159487836486327374506532106948798410071063\
    9505130074792100684974909317210204247148792693084831565706608312221424507357701653054746\
    3593461007292239080941794526890")
    ), (86, 426,
    (certificateNumeral% "109586164615591114734187289226669347198965412558816122072880852147265\
    2532145225171273680528391164260672288118511703795356879048385454959138151628077219141843\
    74067159815175929128992994955923389942776642775547904")
    ), (64, 448,
    (certificateNumeral% "378561835570628588827772816608335694975854875357978156396609478739916\
    2958923947517323911722467518570628971466699303010070492716815701")), (39, 6, 1365)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice038.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource343.rows
    EN.Certificate.ReplayResidualRows.BlockSource344.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource343.rows.drop 4382 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource344.rows.drop 17917 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.take_zero, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice038.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource343.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource344.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource343.rows
      EN.Certificate.ReplayResidualRows.BlockSource344.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource343.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource344.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource343.rows
      EN.Certificate.ReplayResidualRows.BlockSource344.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0974
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0975



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource345.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346Upper.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(422, 374,
    (certificateNumeral% "117037306491631197207198769645519506924422917438590952837173771498373\
    8986776262049886470825464266227603683120845820060171044470007556629323804526691457955587\
    3847424802231329743070343731830221364750580592100364958335623903957050493773264289792994\
    8998561573341124263880177202948479401921270487120366955484501")
    ), (390, 347,
    (certificateNumeral% "119846208990821060515286709119982834693823143991727065910922360639530\
    6122866096552524875806363619119986589828896406262910543638844984705142883453085293293105\
    7123987695877253367922042066563061670808298701550296353332653063417470776956050271489152\
    5805283670938589764505623612679323822940619053813017112128869717")
    ), (508, 304,
    (certificateNumeral% "162421900076097776827353013241731720023842244762869007593097763725192\
    5212748763611328914346352789582878064999262409570038611889771714393285107536561165378465\
    3927380868743855178467295198683593774092143747182373941634705635949793302492657640812647\
    30894288591914055742690433198712767266859658")
    ), (428, 328,
    (certificateNumeral% "831600128972799921523488630432016069194771358551190225115495861824346\
    3855251273899880688693743003443933626493840436746527406187871040247159868940152682053662\
    5806780537440071975167289506449020180757506787832882180396064501270962619998496770962309\
    3783441613454720396629423705531671981699629056")
    ), (506, 261,
    (certificateNumeral% "119846208990821060495472809816616282574668108273893300928400576941426\
    2625602540216958797642799794402235961609288625047976338282138415831180140780052649074045\
    6872890891803063419278859527168071304949416038585196446936171650461588116486048572270593\
    3154590800937225408932104355302261602263993266892467883282006016")
    ), (363, 205,
    (certificateNumeral% "154897592469071794526622706790944262163666892001115574308909933197671\
    6465272667209287613558435677331352455265008803827821317094332754094378166332835134274174\
    2107539574450725582484270379089790602304564209498211125402767988820086938887596386090030\
    07939593767389122419395192912188451498")
    ), (378, 190,
    (certificateNumeral% "133056020635647987443758180439195381019352507244899818427223359357953\
    8604937870291773272541845010715166345344334515769189042876225170667098984967933430264278\
    8090453555677123070657443616435629212533810002372225148092793248159252671995356751232440\
    428832383156328876303924171899359335630318338048")
    ), (294, 400,
    (certificateNumeral% "743186940519251693625070830827493949123813510173763794817442034243837\
    0142433731785524176808103754991767543782630770407098918075135494900857040919341357277116\
    0179606801343223639622146042255344277790364021511255036838653024741930231273260599085580\
    04076117580769066617148488735457737878704543893820573306847232")
    ), (448, 392,
    (certificateNumeral% "119846208990821060515287012710192284638998454707005440838428442718218\
    0997713325406505249062966973263156773764027755426358246524363016863774897153897100170113\
    2007537356217349432699513730656395333112839676295556339882786997490581900316397843142320\
    4300683926548221807823014469720087239929178525139575748357171882")
    ), (449, 411,
    (certificateNumeral% "746112873355941661247651130541460431201433016834110249781956205107546\
    1855383256532407826631609815453032675215868656523146507400303623095649039028143106092147\
    3452378963007818756551312911459361936932813026329201038104398497099714150920985485479344\
    62051247936538706374870914382116390816440882194807285588077226")
    ), (432, 301,
    (certificateNumeral% "165601929845408953082557812102666939227401130593152442601512903180688\
    9086591296853645763250478839916406721108128939340733785936841309797277613015216184264819\
    9432897800699201756842479834972721355632595794208052135360008583909485488810")
    ), (490, 300,
    (certificateNumeral% "158615101451017207246589733113786033609266081675551363447969347538959\
    4813853850571038499657515876747219328381356466949524445492337789679259374199698361129867\
    6547891419767321523774977213205666428084553672880911760948805967753126209480210865067245\
    50367170290074688248068675374380069421141")
    ), (256, 363,
    (certificateNumeral% "146296641834498364886824966698325580535424618140692695979124456749007\
    6253889196638759115859423955570604236019973619339418226724518067542224448614063297121694\
    2916509042937351744999304087165850712760696321145247320080317601129104625586190817324470\
    041419492220507301552374236883997524795354805513495719706624")
    ), (435, 339,
    (certificateNumeral% "519750080607999922100255066930878722463724945000314789140582709145760\
    3956689784182875673599576398803017173735588692055427045654085941087650509302693226564066\
    8709423110655260780207507144315955012232292882285662574312741959830349657803821201991774\
    029883661720772538885491184717845335703027712")
    ), (506, 230,
    (certificateNumeral% "119846208990820980681650838749050622757082106148586139204206418552988\
    5539400493703134944508056343348655175908246272203468047257603294445977970574429598958759\
    1431638489331884018016445383549829858337899798009083490330310883107724187450217591904066\
    7646309635252907647131074089171042738868186132216122903520870400")
    ), (498, 153,
    (certificateNumeral% "127575086215034959295516895325445846624592639680014172053999763968216\
    4295993394839794470676666048893624090599567593209942593374077567417018748723050847345582\
    99290128996723351163162923070362614871263914")
    ), (388, 124,
    (certificateNumeral% "100100224384062669732948769192596440843494870874984032131616650457205\
    6074434284742758065090005475979588985907593961557084305832403636888544501071917270722757\
    8087345136363151561595516263425074586299729987482192414418502180567397215893802325854283\
    479277109248")
    ), (405, 403,
    (certificateNumeral% "119846208990821060198564307348697438969249838596852937104597547193917\
    8139008828033211983091942092316915511184150058050597413358729650485916264038799948198840\
    5796142983656074011757670030654233881882367388890075235855797790070627489903272724929915\
    4600884038455985992250327541150498352474782761127560128202014720")
    ), (327, 329,
    (certificateNumeral% "119840722420290347165659039721173357924298695844446721301380725381492\
    6879939977407551723515705425216333299801436282228284751307943438743409150959543439554277\
    5511312688399512683106583783955882831499049695527167669007386595957012258404074666891267\
    7844199868113582149752226926542606803463643249405534213493140138")
    ), (424, 269,
    (certificateNumeral% "512505815741777978643453503155900571278098208072277755964708931624449\
    5775781039009967227362942692739282567670890358639123783185492001468550872779554616375920\
    2874736743270008834032160944074852447007956496522143128705365558248834337848474771551608\
    47290041281194")
    ), (260, 296,
    (certificateNumeral% "275153401633158982475176971310685732561899599623925613334515034602913\
    5949911541924114701156096641306143844061623864973288223999829673740452142530153611348700\
    4143215540527659721461057939846741370894593642351820064497302225951017596632853421179074\
    27665925410029859504128")
    ), (254, 334,
    (certificateNumeral% "634306254944138545858166848144970565764349458794442849065122355068956\
    5892144340738387021120048614393171268947996702570317129980876318830062757239280946359634\
    1997998898017173951372422231237501565950018689211640087070147456786647896655104827976996\
    40674797786722770192226767877297910666581")
    ), (411, 344,
    (certificateNumeral% "898846567431157953864652595394516059855430356860281842458397336559922\
    4347772140003714331998666461252451715788477119189017535590355532579228362228323199210932\
    4758110777086870925691935022846763324114534282002149802347550076345515467135256785488347\
    220641006778380715137376147148759211332473464380375230888367445")
    ), (386, 345,
    (certificateNumeral% "731483209172491824434124804685649266664394897775436318296932165288160\
    9886347759454997043941721684865394768123080801132682370329171204207393012971269182382547\
    8398876025232436263445176860663673151049821933703834944189376973025409399312349538708245\
    20611351610037779287311567623039262123972979376475943053352")
    ), (412, 232,
    (certificateNumeral% "656016830523393112362408720192685069458518701416589768433530527394688\
    4146007951424888747432708727118163399226012929202073758540343769258108864921626743529513\
    0413869878024872707896565921997674043298416581837177673072193461803081046439997716312554\
    8309275266252800")
    ), (403, 259,
    (certificateNumeral% "117037313467596196422666050005481986970666538994887797897393698835858\
    7922720635570793881679574406891524684985939910754520167014013465454336279260342723703959\
    0457156986632097394428920733646419585891063326166197120953919529484753238610994404269387\
    8747067413342764948853952804818844447535565389556988369739912")
    ), (317, 261,
    (certificateNumeral% "544997460523614156569633508839926051107485357516242272666295566980821\
    0860423423350950261285976890213740379639233648758861000465628282999604921024881745613329\
    5032058492660486837390117799022987669930796332302104834030353042182679125762570731331495\
    185719368427700783185835863505624268068908206216533")
    ), (340, 268,
    (certificateNumeral% "332640051589119968609395452172806443693944444855936747522227545244667\
    2865403354920533278251232346711583409472304042686604406391654964941047323013887570899413\
    1273618976398456342429816449877770288721105603761253113942729882644514719690725917611534\
    32497404180285075570178445134970030016643989504")
    ), (430, 224,
    (certificateNumeral% "973320665092734979976783275882728815977222082228315828501923960066925\
    9004765904562452239036074319211550633709996690731915602970293081085238135756105386105741\
    2112957843889727511176803733121703936")
    ), (440, 271,
    (certificateNumeral% "118440336117094344887391044405324951707049476481437678427804561772364\
    3242107529406874877006745484783690028666911561818957245446080811021133720022220717987999\
    5750460517996207034537177880346917392349338595960608139527853586476688600690143737922227\
    4103941528676027764122615097543357992656038831202655471098920960")
    ), (421, 204,
    (certificateNumeral% "691584876987908442427528651214969965330018045238956815744666794509623\
    0837430907257446692443463179325550207770997872667114133693791572102470797123588405752844\
    82503033918567513500330")
    ), (485, 219,
    (certificateNumeral% "119845520546536685545872962620576094261580700971287973559124976152824\
    3358989732172549636464866598436591084584153869912927653993148829793151701348908416741266\
    5691057872829333503187983928936019582380242166493818284825732867343889900925526903366037\
    3734924577479997888118856695556533338825244453420275585987379200")
    ), (458, 93,
    (certificateNumeral% "250250560960156674332371923183592542156045879320482102743374587027647\
    0269326498289356716329049601080275207202381862270597630647840550121720551698862213984684\
    3241697575859177823569905686296323410329228258828266140101024281658471279531545991514986\
    44383509162")
    ), (332, 292,
    (certificateNumeral% "738609287685598257729303933556890546683947652903304864312738793023466\
    1081337407599267523132931740474890976159016320046860913614702887272377567459857619563121\
    4778239067039780283285353328098495220466962208885684170968432055490118722318261520441321\
    5632972500231501970709313224704")
    ), (338, 174,
    (certificateNumeral% "812109500193664012068336542216588299997707712081098122699381343055031\
    8480643891706152929918301125931439997832567724192920678088833818865928825846932988667735\
    4632688323979870604549452187685306219666580310641486447331724476956137849230740230267345\
    9002732007664724161767289550955797602981120")
    ), (331, 181,
    (certificateNumeral% "519750080607999950952152878679846727348484581374602666193032154419792\
    8821782652450450240027425274085412900149807668080302550947731974579426855411004469260276\
    2981917578649613967325413886010654155412778068807246548420285337568943106416679167493250\
    129768679554490978547952458518065930913710080")
    ), (340, 172,
    (certificateNumeral% "484054983228445007316281609899427857273164776227927616132716346032487\
    9086277466694948459385587497013997007790705818477094478548856207982971522885827251759987\
    6775688584289355972776651096794472061726987645989512157808877729855437939295372203849105\
    121953744627972649657331402487627776")
    ), (248, 340,
    (certificateNumeral% "892923839321889434123687537998142309425590877675852401666621163033451\
    2461931546950347797460576563854233592159534225077860363822686838242476434979383401010017\
    4440971398553211947613041530957691323836915945346044237718546849567802208711811560757916\
    8828426269553723838773987709100779395985063795051812181")
    ), (410, 232,
    (certificateNumeral% "119846208988202518029177455597739401664927348734815002204357583942374\
    2042702138091038989965481074010410802428363986902559977070187784970768650592600017931422\
    2730054496265501094375313352035782272120186374232410963000406536464460194451673396681228\
    2459483598555631711089753809973949071308994282125026102423322624")
    ), (362, 248,
    (certificateNumeral% "217998984209445662627853400718399587719446162460684722845096325366756\
    1885553488266072858218728110720313373548610941438808289472131212744428205681015443341335\
    3927561284085676410332251825995117120019499618786728336330765357817900922136166204767828\
    1720262844740276154855717467112872292259855184429066")
    ), (321, 191,
    (certificateNumeral% "202150793268320757746968279488958831579255024245169401435669655450154\
    7736415947430874133791849009234981496408673472685964336740510612220538593738186671628614\
    855502454202379281546647106334639808301626598421463409521506584428019712")
    ), (373, 257,
    (certificateNumeral% "754474497083521123411930635731752131935038956740504830007832916545784\
    5995189263904240513731570724750927137869399201040414659500804775565206243928087838255185\
    4186795909526845759272685868533048983661653227924704800803495744858027605809255202664700\
    269909")
    ), (384, 309,
    (certificateNumeral% "142867814291502309459790006541333574741520641560737814325833385116046\
    8064932168804364454223527220543226991254232630586927747624182079893477891686058713583820\
    0632351335932104200788764946193870830894444565792631070883440034392387641637743465513249\
    165980781670954028492790329220885483031470373747946422272")
    ), (343, 169,
    (certificateNumeral% "610963283594132505694267390585063221135397102339640587294750926982636\
    0321141952887326993976709254053414018726607066134049160697972083656522039465402056894354\
    0984419587151192604680024195046151645125946779198167057029982814053798293516585644049527\
    5769856")
    ), (469, 43, 0), (220, 292,
    (certificateNumeral% "704392708180886995136453046555355475358463101381495362837280945368898\
    5367422998126325563411835429171928991932493609416627898570324946055882343543234556341308\
    4590502698608056869434901237710408275335420881501396092911141381454274818889839749625414\
    9187055846133536220599637")
    ), (295, 217,
    (certificateNumeral% "123383052531934494586704531388481661101729553311403323105100952627345\
    0019110343365932209021908955953876565083421970266664959255889320229196427471704682684821\
    74124164118385250938413452041052668501750926272593057471856803577856")
    ), (455, 252,
    (certificateNumeral% "383999152708715897154363590530917274129815963137086877682783188615085\
    9145055600693692187662771803477123816170464125433200625437544399408912782077124052248272\
    3386980855796230155223250048596836352")
    ), (258, 254,
    (certificateNumeral% "139519349894045224081826178263021069083516251524158021802571665152389\
    4597818927242829685389082937315270305563685448350729365189136152973189702802815526286377\
    3666430806672327985995963694566128877243576178800935356044656060130190303814654373701378\
    595483294320099653471866967568709039859782014635868160")
    ), (385, 127,
    (certificateNumeral% "906475507740615848430230539182879790642505587587467815593717995862022\
    0754958231803737336860896194544669472644961623526322060511379845231423051513100934476347\
    3795604891394084444039020544")
    ), (327, 185,
    (certificateNumeral% "553268742517465727801654381825488153468326164298991586666087643958753\
    7081883877528532942731929471725717597182146100470127596680171404115123090157961334915258\
    691446886147837956980736")), (93, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice051.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource345.rows
    EN.Certificate.ReplayResidualRows.BlockSource346Upper.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource345.rows.drop 19648 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource346Upper.rows.drop 13308 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0975Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice051.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource345.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346Upper.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource345.rows
      EN.Certificate.ReplayResidualRows.BlockSource346Upper.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource345.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346Upper.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource345.rows
      EN.Certificate.ReplayResidualRows.BlockSource346Upper.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0975
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6470688507243 -50 2147482635;18726612\
    0067077 -52 2147482625;376120261984625 -52 2147482624;-65313161534249 -51 1073740938;25355\
    266676287 -50 1073740937;218640837942043 -52 1073740933;276147194453121 -52 1073740932;-62\
    729033753559 -51 1073740813;-76480106866315 -51 1073740811;39398964011513 -51 1073740804;2\
    9112451702705 -50 1073740801;380607197541997 -52 1073740800;-47232797168335 -51 1040186899\
    \x3b57463789269295 -51 1040186897;34534646092257 -51 1040186896;-148117206167071 -51 10401\
    86450;18921757686909 -51 1040186448;-8418832957167 -51 1040186441;-19753981050547 -50 1040\
    186440;75660733446831 -52 1040186439;-9846472559301 -51 1040186436;112966991333053 -51 104\
    0186435;357588682429191 -52 1040186434;-89225893591583 -51 1040186384;72533523483497 -51 1\
    040186379;-6723701326761 -51 1040186370;811473494411 -49 1040186369;3942435659759 -46 1040\
    186368;55971884349007 -51 1040121069;-67409385325695 -51 1040121068;-128669399737451 -51 1\
    040121065;-81269465880799 -52 1040121064;72100671291199 -51 1040121063;-15097006308409 -4\
    8 1040120848;-308592788115 -45 1040120843;-91210149802719 -50 1040120839;31835263493131 -5\
    1 1040120834;6975144933 -44 1040120833;78800647114241 -51 1040120832;46846755184083 -52 53\
    6870482;-27523392644505 -51 536870066;8225408179277 -51 536870058;656848109485041 -52 5368\
    70053;-81563058006257 -51 536870002;31312277555179 -51 536869994;-35097930250923 -51 53686\
    9993;29186489418281 -51 536869992;3835314214679 -49 536869989;595264733250979 -52 53686998\
    8;89098299689149 -52 536869987;-100649314482649 -51 536869906;32935666799957 -51 536869902\
    \x3b2508048151625 -46 536869900;-837546111877 -48 536869899;19808036821319 -50 536869893;1\
    787834167291 -48 536869891;208551776130761 -52 536869889;947163931752209 -52 536869888;153\
    191672395843 -52 534773330;-27395500854983 -51 534773202;32185549729239 -50 534773201;3699\
    3341496823 -50 534773198;-29254514070897 -48 534773138;95685695942505 -51 534773137;679080\
    0737789 -50 534773136;-44354426366241 -50 534773135;2661168986907 -46 534773134;2349020940\
    3541 -52 534773133;-5942237411753 -48 534773132;17813212858615 -49 534772914;-174019014770\
    3 -48 534772910;-8023488542807 -48 534772908;3912722408103 -48 534772906;132110252950581 -\
    51 534772901;69999745119381 -51 534772850;43570765516467 -50 534772846;1705600113665 -47 5\
    34772845;-81511715249725 -51 534772844;-186287274253421 -51 534772842;-3786143518449 -49 5\
    34772841;-1223380906037 -51 534772840;30115083568927 -50 534772837;28582047838993 -52 5347\
    72836;120407683022819 -52 534772835;-4881264617827 -51 534772786;49652263306671 -51 534772\
    785;-3698011192329 -51 534772783;-21946559138809 -49 534772782;-19666619312069 -49 5347727\
    80;16109320950069 -51 534772778;-6839625948661 -51 534772776;1275287076263 -46 534772775;6\
    5505302494029 -51 534772774;2145399140571 -47 534772773;-85408087578257 -51 534772771;-580\
    05532697663 -52 534772770;366720853858863 -52 534772769;-9287597082865 -47 534772754;-2881\
    2129134359 -51 534772750;22095345595581 -51 534772748;-7814947772595 -49 534772741;-381160\
    75322955 -51 534772739;5859668752721 -49 534772737;100976521100617 -52 534772736;-80206986\
    70957 -50 534772306;30375909149719 -50 534771890;-32386399709623 -51 534771886;65926494132\
    51 -51 534771882;149944992153403 -52 534771877;-22440236074841 -50 534771826;2367142423469\
    3 -51 534771822;-9718217388225 -49 534771821;-42366781642987 -51 534771820;203528801301 -4\
    7 534771818;-561098134323 -49 534771817;-13912859904361 -48 534771816;-37105890703857 -51 \
    534771813;112282801039527 -52 534771812;15923918803607 -50 534771811;-40506359316577 -50 5\
    34771762;-10463003491223 -51 534771754;-35602572321735 -51 534771752;33771451359037 -51 53\
    4771751;-2858668395113 -51 534771749;-18454631839101 -51 534771747;58750511572273 -51 5347\
    71746;99225256064269 -52 534771745;40341736079323 -51 534642225;6342335792419 -49 53464200\
    1;-36674065636911 -51 534641999;88161663272125 -51 534641998;127069353881321 -52 534641994\
    \x3b2552927282383 -50 534641937;660857791625 -44 534641934;-17758803090321 -51 534641933;-\
    43225446821949 -51 534641930;4074582417973 -48 534641929;33197436852695 -50 534641928;-150\
    41092880865 -49 534641874;61969626026157 -51 534641873;-79007826120617 -51 534641871;68709\
    82220761 -48 534641866;-45794757144499 -51 534641864;18670576567541 -51 534641862;74191751\
    6799 -49 534641746;-26603715206915 -51 534641745;13599515904193 -51 534641743;303806700882\
    53 -49 534641738;17836189020159 -50 534641736;-50024232964247 -50 534641734;1127414809717\
    1 -51 534641733;80928616772785 -52 534641730;82025419421123 -51 534641682;-2748799726199 -\
    51 534641681;-40459200932113 -51 534641679;19259485092945 -49 534641678;-16877427572305 -5\
    0 534641676;-6052068789373 -51 534641674;44552636132091 -51 534641672;-6103147121667 -48 5\
    34641670;12597371742283 -48 534641669;-3188639330483 -48 534641667;-173376520173109 -51 53\
    4641666;98161343258045 -51 534641665;6645346852161 -49 534641664;-7868545922489 -49 469761\
    586;2262538736249 -48 469761585;4797815768239 -51 469761521;6425396319559 -49 469761519;-2\
    0160198087155 -51 469761170;-92257117932747 -51 469761169;-38101123661285 -51 469761167;43\
    57605747077 -50 469761162;10476051600591 -51 469761161;-17405115419333 -50 469761157;-4646\
    7981546061 -50 469761156;-38810140727817 -50 469761106;-5428671977479 -51 469761105;253339\
    31622703 -50 469761103;-155689735298665 -50 469761098;-13591227880571 -50 469761097;218699\
    85672819 -50 469761096;24653854431723 -51 469761095;-51022447302917 -51 469761093;83742760\
    36515 -51 469761092;3243423627431 -48 469761091;-18767975809561 -49 469761090;482803511644\
    29 -50 469761041;-31420882324183 -49 469761039;36206862919959 -50 469761037;1916452798875 \
    -48 469761035;-228733152094673 -51 469761028;-46100343239987 -51 469761026;-5987853702991 \
    -50 469761025;100009627234143 -51 469761024;-57516632606411 -51 469696050;-2538706067967 -\
    49 469696049;-2338403339867 -47 469695985;-28504892602015 -51 469695983;-72495379797691 -5\
    1 469695794;-32801073693847 -50 469695793;34918628732357 -51 469695791;7642634724745 -48 4\
    69695790;54358314933903 -51 469695789;-6577633234771 -50 469695786;-47924962987889 -51 469\
    695785;-23420847399811 -50 469695730;12762513605775 -49 469695729;-18990955957483 -51 4696\
    95727;-36354199590613 -50 469695726;-68355629547511 -51 469695725;-22868489801053 -51 4696\
    95724;-36737333340449 -51 469695723;-6427106984489 -50 469695722;27305620951925 -50 469695\
    721;-826373642299 -47 469695720;23537315808617 -50 469695719;-1229956666593 -49 469695634;\
    18375764453931 -51 469695633;4505712900337 -50 469695631;-8913155195137 -49 469695626;1005\
    5161889187 -51 469695625;23555693824685 -50 469695624;36123331453573 -50 469695623;6372615\
    6924315 -51 469695621;40156724634429 -50 469695620;-59882257023375 -51 469695570;-10440219\
    0786297 -51 469695569;12160332729299 -50 469695567;-1005014123767 -46 469695562;-270946120\
    4267 -46 469695561;78044859226113 -51 469695560;2142039496103 -48 469695559;658783484563 -\
    47 469695557;112073214723039 -51 469695556;2484267265035 -51 469695555;31024809892549 -51 \
    469695554;38171297473619 -51 469695505;-28819877555307 -51 469695503;-136712771707789 -51 \
    469695501;48756823542877 -51 469695499;95329180545201 -51 469695497;26204000460437 -49 469\
    695495;-30530799642001 -51 469695492;4812789187157 -48 469695490;-20499732858755 -51 46969\
    5489;18181395707547 -49 469695488;-1992176506839 -50 469694002;2324993008917 -50 469694001\
    \x3b-21323917053259 -49 469693937;-18207815126247 -51 469693935;2534321958707 -49 46969387\
    4;7273308463809 -49 469693873;11234640825823 -49 469693871;16232335188375 -51 469693870;-1\
    8647167234183 -51 469693869;3935286565107 -49 469693810;-10777899786601 -49 469693809;-531\
    8422487961 -49 469693807;-10309026824159 -49 469693806;-3463946297865 -46 469693805;129754\
    03713445 -51 469693804;8171901440233 -50 469693803;426567575855 -48 469693586;-22335932163\
    251 -50 469693585;4539623857541 -51 469693583;4561233250005 -48 469693582;-38711271959377 \
    -51 469693581;-19888177931907 -49 469693580;12299693911427 -51 469693579;-27592942718163 -\
    51 469693578;26667693509929 -51 469693577;18294856165389 -49 469693573;7671359753177 -48 4\
    69693572;-89341858268375 -51 469693522;27358922343213 -50 469693521;-36475188666703 -50 46\
    9693519;-1195866112905 -48 469693518;1653333895367 -47 469693517;12839105193943 -50 469693\
    516;8664690889531 -49 469693515;52815068887443 -51 469693514;71670477342309 -51 469693513;\
    -4907731441199 -48 469693512;-1983709884495 -46 469693511;-175385870709057 -51 469693509;2\
    5724242752857 -51 469693508;41372760207431 -51 469693507;-28097527033289 -51 469693506;332\
    78455292203 -51 469693457;-101172134275 -45 469693455;-515155751289 -49 469693453;-6508569\
    3851717 -51 469693451;5054837611351 -47 469693444;-30523376507595 -51 469693442;1045005214\
    4055 -50 469693440;2093407279023 -49 465567314;-36196653408023 -51 465567186;-154537274635\
    1 -48 465567185;13979481249229 -50 465567182;1250712366195 -51 465567154;-12297903486153 -\
    50 465567153;-27758667815969 -49 465567151;1412928491911 -48 465567150;2935739642971 -51 4\
    65567149;13564968634809 -50 465567090;-14952435179665 -51 465567086;-33854575874069 -50 46\
    5567085;34599275533243 -50 465567083;6463609426769 -51 465566898;9135567800117 -50 4655668\
    94;-107709942387481 -51 465566893;-64184233409483 -51 465566891;-55931491425799 -51 465566\
    890;-64347438021171 -51 465566885;39687621600711 -50 465566834;29774081355749 -51 46556683\
    3;26250667841637 -50 465566831;-39369944696501 -51 465566830;46660532126471 -51 465566829;\
    -37148322933067 -49 465566827;3022758445585 -49 465566826;31574819111043 -50 465566825;766\
    2774516553 -50 465566824;-25627826908971 -51 465566821;-55950572437519 -50 465566820;-4422\
    221452127 -47 465566819;7189879887075 -48 465566770;-5237822731751 -49 465566769;587187353\
    9355 -50 465566767;-26280442626997 -51 465566766;20737235312835 -51 465566765;-86062862239\
    33 -48 465566763;9821361387071 -49 465566762;27682068555161 -51 465566761;827910112211 -4\
    6 465566760;20347737387941 -50 465566759;-29417692350127 -51 465566758;-15879361585679 -5\
    1 465566757;-149605570366569 -51 465566756;-1099302458639 -49 465566755;216959955529 -48 4\
    65566754;9023472445203 -50 465566753;-9851692702805 -50 465566738;12804389892343 -50 46556\
    6734;-131354227030137 -51 465566733;38378470867169 -51 465566731;44473317115985 -51 465566\
    725;-195575115365313 -51 465566723;-206375498080583 -51 465566721;-134848901180591 -51 465\
    566720;7389218980499 -49 465566290;30209394061993 -51 465566162;4714333693863 -50 46556616\
    1;24464169690177 -51 465566158;-94109899015327 -51 465566130;41305755743527 -50 465566129;\
    -50977473274605 -51 465566127;-46718993502043 -51 465566126;63943781212791 -51 465566125;-\
    74477394639 -50 465566066;81513679841135 -51 465566062;-22648752938161 -50 465566061;-6850\
    469215133 -51 465566059;22452457967507 -51 465565874;-1383362437103 -48 465565870;86474587\
    742871 -51 465565869;8761800234641 -51 465565867;49637567927971 -51 465565866;18606090784\
    5 -46 465565861;-13761360727137 -50 465565810;-1437925374191 -51 465565809;-257908556685 -\
    49 465565807;-76444014292665 -50 465565806;-23503417376297 -51 465565805;-35304532878919 -\
    51 465565803;72536141332029 -51 465565802;45977908638063 -51 465565801;5245117446003 -49 4\
    65565800;120581096114323 -51 465565797;-7684675650123 -51 465565796;1796095467227 -49 4655\
    65795;33879161831707 -50 465565746;311148744179 -47 465565745;-31185834054475 -50 46556574\
    3;4685592745945 -49 465565742;-19013771363469 -51 465565741;-54443169013645 -51 465565739;\
    84797886161787 -51 465565738;-49443320530441 -51 465565737;112289504023685 -51 465565736;6\
    509790803703 -49 465565735;61901770415863 -51 465565734;-126571606929893 -51 465565733;916\
    71920697067 -51 465565732;13923455504445 -49 465565731;27930606815215 -51 465565730;109636\
    84945951 -49 465565729;-10553721460645 -51 465436210;-56141326754403 -51 465436209;2054877\
    8016699 -49 465436145;-4156606242461 -48 465436143;2225943436543 -51 465435986;16277751203\
    839 -51 465435985;32465427085043 -51 465435983;-5390288963687 -50 465435981;6389656773595 \
    -50 465435978;-8370922944255 -50 465435954;5895039025489 -51 465435953;3362639848459 -48 4\
    65435951;-21898225908669 -50 465435950;-68009717420383 -50 465435949;49150494209611 -51 46\
    5435946;-18110173226989 -50 465435945;25313797044653 -51 465435922;-23132193159411 -50 465\
    435921;-5469915653549 -51 465435919;-54759921528841 -50 465435918;-34102648576587 -50 4654\
    35917;2035075685237 -51 465435915;-17393183696199 -49 465435914;-12079277673461 -49 465435\
    913;-60992852509385 -51 465435912;249751935897 -47 465435857;-125385090127835 -51 46543585\
    5;14684130263895 -50 465435850;82611088816561 -51 465435849;-25534290946111 -50 465435848;\
    528480041197 -49 465435846;68633755750715 -51 465435794;-39206527600433 -49 465435793;-899\
    13725661101 -51 465435791;-48037835065549 -51 465435790;55623215255043 -51 465435789;46334\
    25958703 -51 465435787;-31645230253703 -50 465435786;67577759018905 -51 465435785;-3111072\
    422693 -50 465435784;4926334580399 -51 465435782;33380932908671 -50 465435781;-17191259986\
    529 -49 465435780;-61319215143587 -50 465435730;-15139120897521 -51 465435729;843789430647\
    1 -48 465435727;89704967975963 -51 465435726;-38813663828853 -50 465435725;58307608553005 \
    -51 465435723;-1369322775559 -46 465435722;-3727066475871 -49 465435721;42487902948687 -5\
    0 465435720;4066881628659 -49 465435718;3810692097227 -50 465435717;7227304556231 -50 4654\
    35716;26341179941169 -50 465435715;65455741522315 -51 465435714;15069761923183 -51 4654356\
    66;5945608696707 -49 465435665;14994414553747 -49 465435663;9233123827073 -50 465435662;-9\
    2298278112831 -51 465435661;-5009477763297 -49 465435659;4945855784907 -51 465435658;16181\
    904013305 -50 465435657;63499171206161 -51 465435656;-92590574762359 -51 465435654;-381459\
    2518421 -50 465435653;16103730954275 -50 465435652;-39658719907423 -51 465435651;-15652750\
    999869 -49 465435650;-4996403907597 -48 465435649;-71931373401753 -51 465435648;-989830270\
    625 -51 465434194;48770685353 -50 465434066;5452556231975 -51 465434065;-21805402887363 -5\
    1 465434062;10510335858933 -49 465434034;-26643567864875 -51 465434033;5552648447957 -50 4\
    65434031;73043614987 -51 465434030;-20543341559309 -51 465434029;-13482475858281 -51 46543\
    3970;-6074864951125 -50 465433966;-62778642816325 -51 465433965;2785443472875 -51 46543396\
    3;1090444296979 -47 465433778;-17097283512993 -51 465433777;34381026627005 -51 465433775;-\
    12605238733973 -49 465433774;-1811612031447 -51 465433773;5487407216943 -50 465433771;-176\
    86674223705 -51 465433770;-65511668728391 -51 465433765;3827552196991 -48 465433746;-89976\
    893283875 -51 465433745;10556742821085 -49 465433743;-18240676620387 -50 465433742;-376140\
    73279243 -50 465433741;515435510831 -50 465433739;717606721193 -51 465433738;60578719659 -\
    43 465433736;874709755033 -49 465433733;-7518079835789 -50 465433732;-19930014823347 -49 4\
    65433714;-33371306988387 -51 465433713;-71108934236411 -51 465433711;22491698854947 -51 46\
    5433710;42230720421291 -51 465433709;39830949029357 -50 465433707;-2825882479939 -50 46543\
    3706;-26745406241585 -51 465433705;24235944332841 -51 465433704;3477905413661 -50 46543370\
    1"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 947
    (certificateNumeral% "247836151412963843799677083024983426688542833502077777020894576417982\
    5502104512222935599028841572797338042586379069512694222148656780553233557407291576914817\
    7205573805342113440569216925600714120507162707397890281547626463274677233624309694853523\
    966389180985371134544136532768842929493")
    (EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.take 498)
      (EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.take 449) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-13853416523491 -49 465433700;1320143\
    1995117 -50 465433699;-23019083237619 -50 465433682;45789344879661 -51 465433681;474847118\
    79355 -51 465433679;9367491118785 -48 465433678;-217260437313 -47 465433677;-7933199243650\
    1 -51 465433675;8567264296007 -51 465433674;-36604872751517 -51 465433673;-49474354859671 \
    -50 465433672;8884559453491 -49 465433670;16439705168761 -51 465433669;-25574865246841 -5\
    1 465433668;2492418434179 -47 465433667;-47178055648207 -51 465433666;18817248266761 -50 4\
    65433618;-14976978664475 -51 465433614;44569599393851 -50 465433613;-10874302540621 -51 46\
    5433611;5000963762779 -51 465433605;-10416319739663 -51 465433604;-3566601088163 -49 46543\
    3603;-60682611784943 -51 465433602;-5377099597251 -50 465433600;-16695700163463 -51 465370\
    445;16853728131647 -51 465370442;-29148734007233 -51 465370385;-20593794923437 -51 4653703\
    81;-614542640431 -47 465370379;-19997256852865 -51 465370378;-8459986114889 -50 465370377;\
    -18054142314269 -51 465370376;1690698053001 -51 465370130;-6016971147539 -50 465370126;-23\
    902051355593 -51 465370125;-30130542655691 -51 465370123;46912241991805 -51 465370122;-300\
    07108553967 -51 465370120;-15071942489285 -50 465370117;-51971446627033 -51 465370115;-791\
    8046333183 -51 465370113;-27700317987103 -51 465370112;-2589899370989 -51 463469999;-14652\
    55601397 -48 463469998;1561110743221 -48 463469997;2480515679929 -46 463469617;-3158452328\
    6603 -51 463469615;1523661174117 -48 463469613;-49673228078731 -51 463469609;5593801975043\
    1 -50 463469607;-3441713296127 -48 463469606;16512062151503 -51 463469604;-21487404867081 \
    -50 463469602;4416648159085 -51 463469601;-604852962849 -47 463469581;-103151498012769 -5\
    1 463469569;12432568008599 -51 463469568;427706892497 -51 463468975;308795261309 -49 46346\
    8974;45027599607275 -51 463468973;1597850863153 -47 463468593;-30071092617223 -51 46346859\
    1;-6957148039535 -49 463468589;23602077925099 -50 463468585;9964818761347 -51 463468583;-2\
    7281602983511 -51 463468582;15055056172373 -51 463468580;-6543888101269 -50 463468578;-626\
    9780920841 -50 463468577;4730043319337 -50 436207154;166021323788557 -51 436207153;-267001\
    76543051 -50 436206674;-1250145772677 -49 436206673;-41828915801447 -51 436206666;-1389582\
    1830841 -49 436206664;-50141844084679 -51 436206663;403802880993141 -51 436206661;70415909\
    27991 -51 436206659;1593467149901587 -52 436206658;16911584822401 -48 436206609;1396479629\
    7857 -49 436206603;72149753833271 -51 436206594;4060192223881 -50 436206593;12032203782935\
    1 -49 436206592;-14783636988787 -51 436141618;37489960067671 -50 436141617;-8707153032439 \
    -50 436141298;31161459844571 -51 436141297;46326176222663 -51 436141294;9639575083259 -49 \
    436141292;-9823948205469 -50 436141291;106599861366171 -51 436141290;16858707520233 -51 43\
    6141288;461627075267585 -52 436141287;1707610590137 -50 436141138;28430434193 -46 43614113\
    7;9326030435791 -51 436141130;-1348928106135 -47 436141128;-3020503383033 -48 436141127;67\
    382593348737 -51 436141125;3634715983917 -48 436141123;46790162645377 -50 436141122;216111\
    6826693 -49 436141073;-51294390418913 -51 436141067;-24411438092179 -50 436141063;72446296\
    561833 -51 436141058;-2894993119281 -50 436141057;196997040573263 -52 436141056;2721241834\
    117 -51 436139570;16259673283149 -52 436139569;172574879055 -47 436139378;21469964989929 -\
    51 436139377;16276968780279 -50 436139374;420773883119 -51 436139372;62280026652863 -52 43\
    6139371;-26883088526329 -51 436139090;-9284027195721 -50 436139089;-3336153380711 -50 4361\
    39086;26854979210351 -51 436139084;-35956050461609 -51 436139083;6311561547167 -48 4361390\
    82;2038815525911 -48 436139080;26056419950595 -50 436139079;1948257174197 -46 436139077;28\
    944954625183 -50 436139075;44012825247063 -50 436139074;21156011300229 -51 436139025;-2119\
    3180121149 -51 436139019;-698928176805 -45 436139010;32845093022181 -52 436139008;15014320\
    5550089 -52 402652656;84055855070413 -51 402652655;-11086272658339 -48 402652335;-11748495\
    319347 -50 402652330;104209351740913 -51 402652325;-63159433197647 -51 402652242;-12317253\
    3490905 -51 402652239;3022516584399 -50 402652234;186281650247327 -51 402652232;6522194402\
    507 -49 402652231;1331433033483 -46 402652229;103697134642047 -51 402652227;8091311069246\
    9 -52 402652226;-581538921797 -50 402652175;40049104051791 -50 402652174;86127255696383 -5\
    1 402652171;112601819565249 -51 402652165;15679022449217 -51 402652162;9282248001529 -49 4\
    02652161;93957947850419 -51 402652160;10290122375831 -49 402587120;-5882795331785 -51 4025\
    87119;-8340309451879 -51 402586959;-524378267683 -47 402586958;306440934501913 -52 4025869\
    54;30477063574029 -51 402586866;-73602565655323 -51 402586863;24576085854817 -50 402586862\
    \x3b-53468547311953 -51 402586860;-28157613518495 -50 402586859;3393582831967 -46 40258685\
    8;271203156298067 -52 402586856;139359821487829 -51 402586855;10370083070601 -49 402586799\
    \x3b-2835033819565 -50 402586794;7991437678959 -51 402586791;127480930738635 -52 402586789\
    \x3b7862071871977 -48 402586706;-89478517044115 -51 402586703;7641527822837 -51 402586698;\
    -25417444165079 -50 402586696;37067377256831 -50 402586695;79443966513273 -51 402586693;32\
    197811427845 -50 402586691;75069587891589 -51 402586690;20958677825527 -50 402586639;-8534\
    284266009 -51 402586638;-120035291969679 -51 402586635;-336542719417 -49 402586634;6854585\
    4965027 -50 402586631;-12836024023785 -51 402586629;-3934711564539 -47 402586626;-73844908\
    543293 -51 402586625;132456110788435 -51 402586624;-15519989866125 -48 402585072;-44616405\
    57745 -50 402585071;-14982834207471 -51 402585039;19288885930735 -50 402584946;16857312767\
    787 -49 402584943;1843205497215 -49 402584942;-13088531226801 -50 402584940;-1063867606284\
    3 -51 402584939;1976058035261 -46 402584751;19273451519 -51 402584750;22492430334775 -51 4\
    02584747;-4665411312275 -51 402584746;-23937997501509 -51 402584741;-9736576386293 -50 402\
    584658;-4394697914507 -48 402584655;2703835051555 -48 402584654;448508514145 -51 402584652\
    \x3b9266310150795 -51 402584651;3683150198427 -51 402584650;-16144819657685 -49 402584648;\
    -11349408061447 -49 402584647;-20948262910079 -51 402584645;-50929227517447 -51 402584643;\
    76924257139787 -51 402584642;19947817232409 -51 402584591;759090567847 -50 402584590;10609\
    811224861 -51 402584587;-1557416264845 -51 402584581;-12183660098859 -51 402584578;5112732\
    490909 -49 402584576;21432347118957 -51 394264082;28455244250087 -50 394264080;-4756004776\
    195 -48 394264048;12880715419661 -51 394264047;15501155373421 -51 394264016;-2625783600397\
    9 -51 394264015;72908500359 -47 394264014;-190177172846319 -51 394263922;21209251966667 -5\
    1 394263920;11642175551897 -51 394263919;-931404059389 -48 394263918;226593412514379 -52 3\
    94263916;37810677706995 -51 394263915;-121036715256781 -51 394263728;-6976648234953 -47 39\
    4263727;3155375538423 -49 394263726;-6185118892183 -49 394263723;-7889943200165 -50 394263\
    722;61274905533709 -52 394263717;139058616197949 -51 394263696;-48225523105601 -50 3942636\
    95;-10824251935927 -50 394263694;-109337054151831 -50 394263691;-6266740778563 -48 3942636\
    90;43233952978135 -51 394263689;82608878643349 -51 394263685;203798169901401 -52 394263684\
    \x3b-165291407307749 -51 394263634;21119504207893 -51 394263632;-23593150177365 -49 394263\
    631;-5836209734569 -51 394263630;-29725301877927 -51 394263628;1337684294499 -46 394263627\
    \x3b-356005623659 -50 394263626;-118277263722877 -51 394263625;-7269342312731 -49 39426362\
    4;12744139226645 -50 394263623;-8555498462419 -49 394263621;-57133365833443 -51 394263620;\
    -26862575021651 -52 394263619;24807594267363 -51 394263618;-84566656611049 -50 394263600;1\
    7546723176949 -51 394263599;27858389114837 -51 394263598;18200380358493 -51 394263595;1107\
    7868900777 -50 394263594;-48078914604931 -50 394263593;-10094146991 -47 394263591;24411158\
    04179 -48 394263590;2605919017017 -49 394263589;19741942908467 -50 394263588;-343371591326\
    35 -51 394263586;130018727988007 -52 394263585;95406762341099 -51 394263568;-9403626230742\
    1 -51 394263567;-33631204099911 -50 394263566;-70075072324597 -50 394263563;2726397064586\
    1 -51 394263557;-11161838885799 -51 394263556;-326030930914201 -51 394263554;866032792143\
    3 -48 394263553;-53517904751113 -52 394263552;-11382600620495 -51 394263058;-397882985932\
    5 -50 394263056;-36544121326757 -51 394263024;-27418921058091 -51 394263023;-112997386383 \
    -48 394262992;-4258658922045 -49 394262991;10053943065501 -51 394262990;24867308583245 -5\
    0 394262898;-49099553154479 -50 394262896;250067069647 -51 394262895;-28380415905039 -51 3\
    94262894;23699515874133 -50 394262892;-4465459249559 -49 394262891;22007384509225 -50 3942\
    62704;16309982156029 -51 394262703;16734881970371 -51 394262702;-874923376371 -47 39426269\
    9;-5124765933029 -51 394262698;1806921659301 -51 394262693;575564793801 -43 394262672;1255\
    8874233301 -51 394262671;-820588239125 -50 394262670;103123903408695 -51 394262667;3176563\
    669869 -48 394262666;15805274313897 -50 394262665;-39954760868859 -51 394262661;2353420876\
    159 -48 394262660;-104240155847739 -51 394262610;28986896913009 -51 394262608;-30508969737\
    079 -51 394262607;44088881221413 -50 394262606;-8590302452687 -50 394262604;-9776947769938\
    5 -51 394262603;-111291194375097 -51 394262602;-10889926106113 -50 394262601;134005273115\
    1 -46 394262600;15155035390783 -50 394262599;-14295448664997 -51 394262597;19242749375977 \
    -49 394262596;1080055153859 -49 394262595;-6097415927179 -51 394262594;-10241432296153 -5\
    1 394262576;-32635810966541 -50 394262575;-7889525220447 -51 394262574;17376890731171 -51 \
    394262571;-14172588373147 -49 394262570;-2993869028845 -49 394262569;-33777797500979 -51 3\
    94262567;-35773677789585 -51 394262566;2554653470359 -51 394262565;1170393346745 -51 39426\
    2564;-2388841290181 -48 394262562;-49186268401393 -51 394262561;-38917393454255 -51 394198\
    546;17177230501447 -51 394198544;-117993418317473 -51 394198512;-100690121722395 -51 39419\
    8511;-7994544251479 -49 394198480;13783019538541 -50 394198479;1759894414435 -48 394198478\
    \x3b-43419711054961 -51 394198386;-156334047688881 -51 394198384;-5074079411847 -49 394198\
    383;23875977721305 -50 394198382;96697773362227 -51 394198380;40681303231343 -51 394198379\
    \x3b4323187054933 -50 394198352;-10597656883179 -50 394198351;19103214581623 -51 394198350\
    \x3b1176358766059 -47 394198347;-28762490649655 -51 394198346;50995423139939 -51 394198320\
    \x3b9479090352115 -51 394198319;65689727952009 -51 394198318;2186558775217 -48 394198315;1\
    3899712188063 -48 394198314;4336577891257 -49 394198313;-124738449980199 -51 394198258;191\
    16250807199 -50 394198256;-99742871603603 -51 394198255;41264118648703 -51 394198254;-1052\
    3698233425 -51 394198252;-110812826811621 -51 394198251;3046427445241 -51 394198250;182868\
    6638565 -49 394198249;3294037442861 -47 394198248;-15529418369459 -50 394198247;8201281235\
    411 -49 394198192;4064581985899 -48 394198191;-68216894028945 -51 394198190;-1390414170866\
    3 -49 394198187;-1015693072929 -51 394198186;12958049549757 -51 394198185;-5793660520241 -\
    49 394198183;10571833748875 -51 394198181;98490808659 -41 394198160;1977136120675 -46 3941\
    98159;-30416202932481 -51 394198158;49908956591933 -51 394198155;6094190379323 -51 3941981\
    54;-97041972343385 -50 394198153;40586246695845 -50 394198151;11567665627659 -51 394198149\
    \x3b-27195459271185 -49 394198148;43931987301985 -51 394198098;-4422995287987 -51 39419809\
    6;13919850886985 -49 394198095;-134246864806267 -51 394198094;24716444033223 -50 394198092\
    \x3b-3455257211629 -51 394198091;-11849926142315 -50 394198090;-69350422633535 -51 3941980\
    89;-63793750353 -49 394198088;-333724415841 -51 394198087;-154165112019387 -51 394198085;-\
    142523980419775 -51 394198084;72044755362171 -51 394198083;25632540218159 -50 394198082;-2\
    821323052609 -51 394198064;6394765028361 -50 394198063;1010374458403 -48 394198062;4849473\
    9045325 -51 394198059;-2851703797639 -49 394198058;63105881448917 -51 394198057;-142065312\
    63539 -50 394198055;-13058498443107 -51 394198053;-61995103472065 -51 394198052;7970688019\
    845 -51 394198050;1076333398839 -51 394198049;-14328530160991 -50 394198032;-2854087253338\
    5 -50 394198031;-14999390131339 -49 394198030;58761632701487 -51 394198027;55020120600519 \
    -51 394198026;6506463220949 -51 394198025;102734452727463 -51 394198023;51416844822879 -5\
    0 394198021;-4604725366995 -50 394198020;2742907872581 -49 394198018;9066025409581 -51 394\
    198017;53304839912127 -51 394198016;7036947540223 -51 394197522;-18983733346427 -51 394197\
    520;-192184616987359 -51 394197488;18999246480301 -51 394197487;15205819639321 -51 3941974\
    56;15283298791119 -50 394197455;-6992674629209 -51 394197454;93513404132357 -51 394197362;\
    10146105844453 -49 394197360;100031868436681 -51 394197359;-10098584859831 -48 394197358;-\
    10740991363293 -50 394197356;-3767134403795 -51 394197355;-1927997148273 -49 394197328;-59\
    21420585107 -50 394197327;8977794987123 -51 394197326;-100494283092459 -51 394197323;53827\
    93492197 -50 394197296;4621255668087 -49 394197295;-3594469372515 -51 394197294;-473631780\
    35381 -51 394197291;10930878579455 -51 394197290;528253764055 -51 394197289;-2498784228562\
    3 -50 394197234;-54179037233727 -51 394197232;-5613820645203 -49 394197231;11127576987447 \
    -50 394197230;-9026246849895 -50 394197228;8632257369925 -49 394197227;3901673560193 -49 3\
    94197226;4180781231201 -50 394197225;2749769046053 -51 394197224;39097444164465 -51 394197\
    223;-23391548700899 -50 394197168;19470093015195 -51 394197167;-2277359417691 -50 39419716\
    6;2453862182013 -47 394197163;4614719024243 -50 394197162;13606383948647 -51 394197161;210\
    91863538915 -51 394197159;4876175082403 -51 394197157;-13357755396651 -49 394197136;-48620\
    547687903 -51 394197135;-23299694124821 -51 394197134;6150482809339 -50 394197131;-6646394\
    192539 -50 394197130;6232776983175 -49 394197129;34287365604239 -51 394197127;-82575160407\
    21 -51 394197125;2070906428685 -49 394197124;-11544091167699 -51 394197074;71374412142681 \
    -51 394197072;-27017434322005 -50 394197071;-18144804032671 -50 394197070;129064195832683 \
    -51 394197068;-34934399060237 -50 394197067;4202718442395 -50 394197066;-18616146368267 -4\
    9 394197065;4935484672019 -48 394197064;-6089387634771 -51 394197063;-22105778059269 -50 3\
    94197061;16074578597163 -50 394197060;30168234490845 -51 394197059;-26751259518779 -51 394\
    197058;-9732154227399 -51 394197040;-25669616235457 -50 394197039;10409810607481 -50 39419\
    7038;-11495981159213 -50 394197035;-2748032888195 -49 394197034;-2426049344475 -51 3941970\
    33;-12230309334993 -48 394197031;-5294219969403 -50 394197029;-60257869833451 -51 39419702\
    8;-2534580141961 -47 394197026;2241452083777 -49 394197025;-7888413761659 -51 394196142;-1\
    203457180421 -47 394196139;-3192544941251 -51 394196138;-26099648259217 -51 394196133;-172\
    44193203071 -49 394196112;20165482749099 -51 394196110;34059470274425 -49 394196107;-43773\
    28121219 -48 394196106;233152506859 -51 394196105;-92107822073817 -51 394196101;-822546043\
    0505 -48 394196100;18406829295915 -51 394196046;-33243801135739 -51 394196042;-74377372011\
    189 -51 394196041;-16925847011563 -50 394196040;-2265375654739 -49 394196037;1170109373448\
    5 -51 394196036;-21157115453693 -49 394196035;43845346191339 -51 394196034"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 918
    (certificateNumeral% "119840721421419001517979013415131441646209378197145415910834135449862\
    9769090101173640510479607472863698602745658148876358600591055934743459505918781990664359\
    0563377746521041028226037649739045001836526571359673241197097034769550116776179067887383\
    6144640999867596821203659711637636460794440876737508322152808448")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 498).take 511)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 449).take 407) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5385326747777 -51 394195984;295011262\
    88283 -51 394195983;5163227491205 -50 394195982;46630408282073 -51 394195979;606200161947 \
    -46 394195973;-17871551233545 -51 394195972;-133443452166377 -51 394195970;1609892145437 -\
    48 394195968;-6096100077047 -49 394002002;-130810281405847 -51 394001906;-325058885919 -5\
    0 394001904;-44396236927059 -50 394001903;26402992776885 -50 394001746;-26355957645645 -5\
    0 394001744;5451833277055 -49 394001743;17430390128697 -50 394001742;-6070590246585 -48 39\
    4001738;-63028475991129 -50 394001714;701773996027 -51 394001712;14018412302789 -48 394001\
    711;-50748514282193 -50 394001710;-30611251370263 -51 394001708;27811208104993 -50 3940017\
    06;-18797353473743 -51 394001705;-12872477764135 -48 394001650;39709791226455 -50 39400164\
    8;32849985065197 -50 394001647;21996154639775 -51 394001646;-11756594864077 -50 394001644;\
    7784355239597 -51 394001643;-25142302751755 -50 394001642;53395015118159 -51 394001641;-18\
    425256619239 -51 394001639;3497510798241 -50 394001618;4382525643531 -51 394001615;1376551\
    4528903 -50 394001610;63494308583257 -51 394001609;107093473916715 -51 394001607;917440715\
    8121 -48 394001606;32456577351333 -50 394001586;8209188476697 -48 394001583;-1499442379214\
    9 -51 394001578;44732888215065 -51 394001577;89050455158677 -51 394001575;26170837839299 -\
    51 394001574;23883408270091 -51 394001573;-26606534638055 -49 394001522;-89012112150621 -5\
    1 394001520;64434705224521 -51 394001519;128234844601315 -51 394001518;-26716397273357 -4\
    9 394001516;45678741220551 -51 394001515;-4492980178303 -47 394001514;7447429428659 -50 39\
    4001513;-7336532449379 -49 394001511;-133206885628909 -51 394001510;1328652144613 -51 3940\
    01509;-16029071569513 -51 394001508;16869824520903 -51 394001507;5155222893385 -49 3940014\
    90;17136315206919 -50 394001487;456227707081 -48 394001482;-8344517015423 -51 394001481;14\
    86987848673 -47 394001479;-296953265071 -44 394001478;-44600713650571 -51 394001477;-39137\
    70560895 -51 394001475;23602290800217 -50 394001474;-23947209685219 -51 394001426;15771427\
    093467 -51 394001424;10813915822159 -50 394001423;-26542602600609 -51 394001422;-208234326\
    94783 -50 394001420;6400438780239 -50 394001419;-4125272376873 -50 394001418;328117119985\
    9 -47 394001417;1784644211165 -49 394001415;8228127193 -51 394001414;-48157581008437 -51 3\
    94001413;22202636074977 -49 394001412;3484726773263 -51 394001411;57967485702611 -51 39400\
    1410;-160641903805361 -51 394001409;2852538962963 -47 394001408;-5411191038771 -49 3939999\
    54;11850251499 -43 393999890;7323501614451 -51 393999888;-15989730168599 -51 393999858;274\
    00307899167 -51 393999856;1098776892179 -49 393999855;11916009529757 -49 393999826;2277218\
    951819 -49 393999824;-171800462765 -46 393999823;1595384701777 -51 393999822;-515484935770\
    9 -51 393999762;-16269397198153 -50 393999760;-12443030251767 -49 393999759;3264742536531\
    5 -50 393999758;-12899854932079 -50 393999756;11110210609813 -50 393999730;-8498548070075 \
    -48 393999728;-28164826461433 -51 393999727;-108006797877497 -51 393999726;-3031469157453\
    1 -51 393999724;-7565716289643 -48 393999723;66003597317563 -51 393999698;-12982053523837 \
    -50 393999696;-11400728222849 -51 393999695;-1101949677847 -49 393999694;6252642583159 -4\
    9 393999692;399328394857 -48 393999691;-32331554219601 -50 393999690;-43383276222521 -51 3\
    93999666;-14643463236907 -49 393999664;39866931968793 -51 393999663;-14634690545667 -51 39\
    3999662;-20480075863603 -50 393999660;32863697048835 -50 393999659;-27150695490293 -50 393\
    999658;44963925970687 -51 393999657;-17892199066945 -50 393999602;40631804937865 -51 39399\
    9600;58027493440261 -51 393999599;-75316853345281 -51 393999598;-1046014738553 -50 3939995\
    96;562201147157 -50 393999595;25653609200155 -49 393999594;-1630428607383 -46 393999593;-2\
    7144128401547 -51 393999591;-38439859638243 -51 393999570;40751404011063 -51 393999568;150\
    6953907261 -49 393999567;-7360556093513 -50 393999566;-75640704461637 -50 393999564;-33350\
    75627901 -48 393999563;-20098447718731 -50 393999562;-9678727573081 -49 393999561;71695690\
    93111 -50 393999559;18104265879345 -51 393999558;5195683157671 -50 393999538;-131992685696\
    43 -48 393999536;27912016863145 -51 393999535;25042696992179 -50 393999534;-1216934815653 \
    -50 393999532;-11939587487855 -49 393999531;-8023168998593 -50 393999530;7079517171093 -4\
    9 393999529;-9153013239571 -51 393999527;43551006545551 -50 393999526;764003367847 -48 393\
    999525;44494552373913 -51 393999506;-4172219304455 -48 393999504;31658180939911 -50 393999\
    503;32707262580443 -51 393999502;-76245225477843 -51 393999500;6268356327633 -49 393999499\
    \x3b-8667112073179 -48 393999498;-67406665957165 -50 393999497;-68081369616463 -51 3939994\
    95;-8451030000259 -48 393999494;12403972983009 -49 393999493;-17436462905509 -51 393999492\
    \x3b11514719209831 -51 393999474;-112528130077943 -51 393999472;13135723367583 -49 3939994\
    71;-31052611996117 -51 393999470;-38052756771119 -51 393999468;14809945480589 -50 39399946\
    7;32730079713397 -51 393999466;-10185583182113 -51 393999465;-103374814769 -46 393999463;1\
    2335317109229 -51 393999462;-49629248134449 -51 393999461;-44501200244659 -50 393999460;-6\
    10405894291 -45 393999459;-1553850464387 -46 393999442;-7905437410205 -49 393999440;991697\
    25929579 -51 393999439;17868516402763 -51 393999438;-35580598041593 -51 393999436;63556823\
    87103 -49 393999435;-44004522096077 -50 393999434;-61961273356259 -51 393999433;-806925129\
    03603 -51 393999431;7291258243175 -48 393999430;24106032469217 -51 393999429;1025799963845\
    5 -51 393999428;-3874414511123 -49 393999427;-8945665244217 -51 393999426;-19834983797197 \
    -49 393999378;18817519157367 -50 393999376;-6582868175845 -50 393999375;-9072058920497 -5\
    0 393999374;40448704227199 -51 393999372;-528803348161 -49 393999371;28263662437709 -50 39\
    3999370;-2930062646801 -46 393999369;-12896381531311 -51 393999367;7635504740275 -49 39399\
    9366;-5633609089519 -49 393999365;-16537043118459 -51 393999364;-31551946089779 -51 393999\
    363;9934171486987 -49 393999362;-11899497557131 -51 393999360;-1650766248483 -50 393998930\
    \x3b-4630361172517 -50 393998834;-20103134437055 -51 393998832;4489272083 -42 393998831;-5\
    300848141815 -50 393998674;38254186672701 -51 393998672;5249164809873 -50 393998671;-17282\
    7320793 -49 393998642;-47850789115443 -51 393998640;-35086956650393 -51 393998639;-3115554\
    951639 -51 393998638;-23177623064359 -51 393998636;-57199823286519 -51 393998634;236542930\
    0657 -49 393998633;-13632944308529 -49 393998578;26076114184913 -51 393998576;244823444754\
    87 -50 393998575;1512112930187 -47 393998574;-773197190789 -45 393998572;-1943306930093 -5\
    1 393998571;4014624586245 -51 393998570;-1399159003305 -50 393998569;5320558095813 -51 393\
    998567;806727352091 -49 393998546;-647337595177 -51 393998543;-14730932863277 -50 39399853\
    8;14658481381983 -50 393998537;4098346469351 -49 393998535;10941989861467 -51 393998534;10\
    54029419045 -49 393998514;-10293936199739 -50 393998511;4035256579757 -51 393998505;166630\
    4321921 -51 393998503;-5851415238959 -51 393998502;-16184864365621 -51 393998450;-15504305\
    533739 -51 393998448;-13530486700925 -49 393998447;-14730754724465 -50 393998446;364988255\
    26471 -51 393998444;-38625328436337 -51 393998443;-11293182468467 -51 393998442;3849724891\
    3971 -51 393998441;-4449096910283 -51 393998439;1472853010439 -48 393998438;-4164911569027\
    9 -51 393998437;2747837637723 -51 393998436;1080863203263 -47 393998435;-6005321454095 -5\
    0 393998418;-28314794516201 -50 393998415;3527074188091 -49 393998410;3892159859811 -50 39\
    3998409;-11244427057523 -51 393998407;12564966886279 -50 393998406;-3107111384689 -50 3939\
    98405;4181244866927 -51 393998403;-10290975359459 -50 393998402;6445639683669 -48 39399780\
    8;-44740481236717 -51 393997807;80251015271293 -51 393997490;-34045875205647 -51 393997487\
    \x3b18048640822313 -50 393997482;2468111108259 -50 393997477;11953507863071 -50 393997426;\
    -7451759995131 -48 393997424;17365516406365 -51 393997423;556383368503 -45 393997422;22039\
    264108797 -50 393997420;-38229020143553 -50 393997418;24214712932983 -51 393997417;-589540\
    7887855 -49 393997415;17684041520681 -49 393997413;31021867424861 -51 393997412;-434475014\
    85149 -51 393997411;3631204297281 -51 393997328;48789408275395 -51 393997327;-286737223727\
    11 -50 393997326;38197219296311 -51 393997323;15276131966275 -50 393997317;15549873160511 \
    -49 393997316;-21861281370129 -51 393997315;14595353177595 -50 393997313;-13368744859561 -\
    50 393997312;-13222534612593 -50 393936466;19996394293721 -50 393936370;-24324970001461 -5\
    1 393936368;30122004400137 -50 393936367;1038970225019 -49 393936210;2417565595959 -48 393\
    936208;2070769444635 -51 393936207;-8893590264685 -50 393936206;-10815357230247 -50 393936\
    202;-938692939203 -47 393936178;17618815822747 -50 393936176;16130627510875 -51 393936175;\
    -16722769014959 -51 393936174;2611484476255 -51 393936172;1188961506119 -51 393936170;4357\
    135332859 -49 393936169;711386135717 -48 393936114;23707505480793 -51 393936112;-125485919\
    63617 -51 393936111;-1334508442073 -51 393936110;51420659584699 -51 393936108;-14460363219\
    747 -50 393936107;59063514375273 -51 393936106;-23374297378935 -51 393936105;6837849853348\
    5 -50 393936103;10753195909197 -51 393936050;11618749149915 -49 393936047;-26216148569597 \
    -51 393936042;6988630561745 -51 393936041;18629709684743 -49 393936039;28961976948873 -51 \
    393936037;68394130485197 -51 393935986;4223788200761 -51 393935984;26067713625927 -50 3939\
    35983;-35154442420729 -50 393935982;-6373904169927 -48 393935980;-14887609390351 -49 39393\
    5979;-15162260979679 -50 393935978;-6576906536823 -51 393935977;26225514977041 -51 3939359\
    75;-5964496797873 -48 393935973;-29635673956491 -50 393935972;874350054415 -50 393935971;-\
    17394077555129 -50 393935954;-5941118327977 -51 393935951;-63395913478733 -51 393935946;-3\
    0944356254137 -50 393935945;-21970061022993 -50 393935943;60793377853483 -51 393935941;227\
    69277430275 -50 393935939;28298224635023 -51 393935938;-28993679501967 -51 393935890;25439\
    28693259 -50 393935888;-44011022489939 -50 393935887;-71409146255693 -51 393935886;-127464\
    3206637 -51 393935884;18641209085321 -50 393935883;70095643620487 -51 393935882;4355016020\
    6353 -51 393935881;-10176316044583 -51 393935879;-16061985531393 -50 393935877;51471128297\
    25 -51 393935876;-58884155880079 -50 393935875;1266989383661 -50 393935874;14360393269037 \
    -49 393935873;-12530929852699 -49 393935872;14854567448447 -50 393934158;5807543537351 -4\
    9 393934156;3761453776623 -51 393934154;2158509354873 -49 393934130;-716093867031 -47 3939\
    34126;1502504190523 -46 393934124;-49860087019419 -51 393934122;12482030386289 -49 3939341\
    21;-42645708758409 -51 393934002;-4314186844983 -49 393933998;-15150918171441 -50 39393399\
    6;-7149037214581 -49 393933995;12628183975393 -51 393933994;-1817466146355 -47 393933993;-\
    548490115141 -51 393933989;7462221960691 -51 393933970;-10932495196729 -51 393933968;-6810\
    773463027 -51 393933966;-949089751643 -48 393933964;-53106939057785 -51 393933963;-5741955\
    445253 -51 393933962;1574610663171 -48 393933961;-42852810299011 -51 393933957;10924223828\
    2791 -51 393933956;48953076717973 -51 393933938;20587573693315 -51 393933936;-136166450551\
    55 -51 393933934;-30463453380065 -51 393933932;73129103912659 -51 393933931;-130839279981\
    3 -50 393933930;5467705250649 -48 393933929;4285492591653 -50 393933927;5049532378937 -51 \
    393933925;-30339986212033 -51 393933924;-1899093210203 -50 393933923;7151854573649 -51 393\
    933902;14556763652671 -51 393933898;-860193232271 -46 393933897;31261289294623 -50 3939338\
    93;-56266392823665 -51 393933892;2382495280127 -46 393933891;14525931585627 -51 393933890;\
    -32298853153755 -50 393933842;-28151817409075 -51 393933840;10406832278837 -50 393933839;-\
    1053934474509 -49 393933838;6904638270179 -50 393933836;-33709862721651 -51 393933835;-383\
    5353883919 -51 393933834;-25864095483993 -51 393933833;29634246624437 -51 393933831;-63744\
    59786953 -50 393933829;-56022720481257 -51 393933828;1510251511605 -47 393933827;144184496\
    2053 -46 393933826;-33252250041137 -50 393933824;-18346821807919 -50 393932370;22954781255\
    661 -50 393932274;-15857308214551 -51 393932272;-21723102298967 -51 393932271;55119137581\
    7 -50 393932114;4674246140657 -49 393932112;-25901120889165 -51 393932111;-13473662939137 \
    -50 393932082;-13553354374663 -49 393932080;-384022014097 -51 393932079;5267971238973 -50 \
    393932078;25169155550957 -51 393932076;-11955316311493 -50 393932074;4290531552461 -50 393\
    932073;21171782429913 -51 393932018;24501128352609 -51 393932016;-2177379261719 -48 393932\
    015;-491333629049 -48 393932014;802553119087 -47 393932012;10764157225833 -50 393932011;35\
    06352005569 -49 393932010;-4751134320125 -49 393932009;13521553752683 -50 393932007;221857\
    69375451 -50 393931954;15300387860493 -51 393931951;-9234445519785 -50 393931945;-19347752\
    444703 -51 393931943;7895823818719 -50 393931890;-22755286983389 -51 393931888;-1450372197\
    4137 -51 393931887;3345278512269 -51 393931886;4558133509125 -50 393931884;10774440932771 \
    -49 393931883;4925566365369 -49 393931882;21312451258049 -51 393931881;-15524068543735 -5\
    0 393931879;457452408205 -51 393931877;6206346968957 -48 393931876;-44432641009959 -51 393\
    931875;54142535543785 -51 393931794;2150212111213 -50 393931792;-10468905716927 -49 393931\
    791;326460431579 -48 393931790;-3975972419933 -51 393931788;-17333859947501 -49 393931787;\
    6515880679583 -51 393931786;-28985283257849 -51 393931785;-10988681454793 -50 393931783;73\
    35656054927 -50 393931781;-16034081579837 -51 393931780;-26472116866375 -51 393931779;-129\
    5225573 -42 393931777;-1410767395397 -48 393931776;20363695818435 -51 393929900;1662777739\
    867 -50 393929899;-597193601105 -49 393929874;-3295766919531 -49 393929872;7295087202093 -\
    49 393929868;5615018077851 -49 393929867;28893667017449 -51 393929866;7428577843475 -50 39\
    3929865;3771633209795 -51 393929861;7624015294169 -50 393929860;-22627287834359 -51 393929\
    834;-1154708859705 -46 393929833;-1796595749619 -49 393929831;84434794271 -48 393929829;-5\
    8276914891555 -51 393929828;5035680045967 -50 393929827;729034661469 -51 393929744;6848280\
    194343 -50 393929743;6226176929215 -51 393929739;27272777720475 -50 393929733;-10872189900\
    59 -48 393929732;-11231898099519 -50 393929731;12519712377529 -51 393929728;-179956646347\
    9 -48 393739600;13905603916511 -51 393739598;3498017821947 -49 393739594;-59724377734397 -\
    50 393739502;-8382267431025 -50 393739500;41885360431159 -51 393739498;-16163452970261 -4\
    8 393739496;22615620113293 -50 393739495;-41975938558911 -50 393739472;-215235932667 -46 3\
    93739471;-3990212659735 -49 393739466;-17314916722045 -50 393739463;-44663123936231 -51 39\
    3739462;6220509627155 -51 393739408;-789746671975 -49 393739407;2943638453433 -48 39373940\
    2;107723728899477 -51 393739399;-91946980296179 -51 393739398;14200284604257 -50 393739397\
    \x3b-11022194902967 -51 393739396;33708442638577 -51 393739280;6836692549573 -49 393739279\
    \x3b-6290241104497 -51 393739278;98902276221865 -51 393739275;13761859991643 -50 393739274\
    \x3b-37847582505135 -50 393739271;-70340977667081 -51 393739270;52362998838851 -51 3937392\
    69"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 1009).take 510) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0976Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.rows).drop 497).take 510 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 497
    510 EN.Certificate.ReplayResidualRows.Merge00Part0976Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice036.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 856).take 315) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.rows).drop 344).take 315 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 344 315
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice015.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 825
    (certificateNumeral% "119846208990821058852086754773668472527554537732121633126077337366936\
    9534913709426255315492906316164793618422329813551149025202153409753115245279263271682134\
    0903750532517874951111397457773661770021608185620629006098671375074072445209862395887858\
    0591940043423698957917405482442953799315138736980463200110291594")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 1009).take 510)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 856).take 315) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-17332066101429 -50 393739268;-207716\
    74119207 -50 393739266;-1946547348421 -51 393739265;-11252846328657 -51 393739264;-3652830\
    6305247 -51 393731666;14773689049731 -50 393731602;-6837320993037 -50 393731600;5981258977\
    4829 -51 393731570;-42914106998037 -51 393731568;-1707295670693 -50 393731567;556401645697\
    7 -49 393731410;30113765879911 -51 393731408;-89115356933021 -51 393731407;-1777297851254\
    3 -51 393731406;37568377069951 -51 393731402;-22368884774771 -50 393731346;-7577872249034\
    5 -51 393731344;23311530285143 -51 393731343;2782443049587 -50 393731342;52485164527341 -5\
    1 393731340;54415346356969 -51 393731338;45607705735923 -51 393731336;18361125720393 -50 3\
    93731314;5297145926543 -50 393731312;37239115654031 -51 393731311;-1645765127741 -51 39373\
    1310;-22761738743377 -51 393731308;32676460699253 -51 393731307;14903104209383 -51 3937313\
    06;-29463057434029 -49 393731304;13596602885999 -49 393731303;-9843046621523 -51 393731282\
    \x3b-19369346174173 -49 393731280;-1687892700101 -51 393731279;-12116843015887 -50 3937312\
    74;-26655323042307 -49 393731272;106105322452479 -51 393731271;-6832647399865 -50 39373127\
    0;5804013334463 -51 393731250;-6416540496637 -49 393731248;39478210253625 -51 393731247;-6\
    7359594068687 -51 393731242;-16269342274717 -50 393731240;-22028749524383 -50 393731239;29\
    957663763361 -51 393731238;-15514228074293 -51 393731237;-9928097001673 -50 393731218;1134\
    7385085817 -51 393731216;1604633044819 -47 393731215;-53745104160899 -51 393731210;1531889\
    0518629 -50 393731208;-2603463961467 -51 393731207;9768300984143 -50 393731206;25492600738\
    915 -51 393731205;3404253316353 -49 393731204;39001319502457 -50 393731154;10524903406297 \
    -50 393731152;-30337691806223 -50 393731151;-15610486001985 -50 393731146;19149278388809 -\
    51 393731144;-62112616969473 -51 393731143;-13023729020547 -50 393731142;207128662935 -50 \
    393731141;117147364169 -46 393731140;-169005161595 -50 393731138;215305372391 -44 39373109\
    0;5980039887089 -51 393731088;84432697024015 -51 393731087;-27293455349867 -50 393731086;-\
    64509146257283 -51 393731084;-4561456814009 -50 393731083;-385057485523 -48 393731082;-276\
    56545657543 -50 393731080;49982451274499 -50 393731079;-148589314251257 -51 393731078;-774\
    4603496535 -50 393731077;-13099224048773 -49 393731076;42720534782519 -51 393731074;-21604\
    620097219 -50 393731073;-39933880917497 -51 393731072;34289741233263 -51 393729490;-482030\
    6262797 -51 393729486;16803837253345 -50 393729422;-14516964954107 -50 393729420;414845820\
    52753 -51 393729362;-11840193969041 -51 393729360;3584369612241 -51 393729358;-39310803264\
    259 -51 393729356;5233644504067 -51 393729354;-55704009765525 -51 393729298;-5326276233786\
    7 -51 393729296;43676274131115 -51 393729294;-12435851308383 -49 393729292;625167846443 -4\
    9 393729291;11399921169129 -49 393729290;38256467132973 -51 393729288;-1699341434957 -47 3\
    93729262;6419528780311 -51 393729260;28897228591853 -51 393729258;7220962216565 -49 393729\
    256;-16005067302207 -50 393729255;-39900922492839 -51 393729234;63441309269913 -51 3937292\
    32;-8231229699703 -50 393729231;-80388749215339 -51 393729230;2136181605039 -51 393729228;\
    1434793609763 -47 393729227;-2452777365055 -50 393729226;-3031836921115 -51 393729224;-477\
    143470221 -47 393729223;-31596507078355 -50 393729222;368469865219 -50 393729170;976863032\
    0753 -51 393729168;-9440469658397 -50 393729167;-262132067509 -50 393729166;3179711501369\
    9 -50 393729164;15591028891251 -51 393729163;116052938973 -47 393729162;-57199666981115 -5\
    1 393729160;-6303115531781 -48 393729159;12375835984279 -51 393729158;17179490870409 -51 3\
    93729157;2157817186343 -50 393729156;-35629939275185 -51 393729042;-7221052053375 -49 3937\
    29040;4271947280125 -51 393729039;65937586390521 -51 393729038;18905617090987 -51 39372903\
    6;75193221182451 -51 393729035;-42291622079229 -51 393729034;43435721586327 -50 393729032;\
    29106379523845 -51 393729031;20460175859475 -51 393729030;-12889685113303 -51 393729029;55\
    12990726273 -47 393729028;15493750125843 -51 393729026;984245505177 -49 393729024;19176968\
    831153 -51 390069842;-32835984854729 -51 390069746;239568226264049 -52 390069744;468376340\
    61033 -50 390069743;-1457991810171 -50 390069714;66533783022961 -51 390069711;102821905833\
    855 -51 390069710;17456416587199 -51 390069618;2880267362743 -50 390069615;-3836392103895 \
    -48 390069614;13126185693181 -48 390069611;-8118301380685 -49 390069426;2353583612329 -51 \
    390069423;1851121792339 -50 390069422;-24249366286881 -50 390069419;-3639865008121 -49 390\
    069418;413012716264853 -52 390069413;11644408351719 -49 390069362;-29256446337011 -49 3900\
    69360;7904341758375 -51 390069359;-754012889451 -47 390069358;-8149024975445 -49 390069355\
    \x3b-27389537604905 -49 390069354;26411923201347 -50 390069353;3179537342285 -49 390069352\
    \x3b-16958257695791 -50 390069349;245700857332661 -52 390069348;-25370198902489 -50 390069\
    347;-30400040535945 -50 390069330;112792589369199 -51 390069327;-25623724959301 -51 390069\
    326;17695426630123 -50 390069323;9084534113837 -49 390069322;38465586403901 -50 390069320;\
    13407638376389 -49 390069319;-71575490581221 -51 390069317;-2432914339687 -47 390069315;42\
    8764804142565 -52 390069314;19298698448793 -50 390069298;-11843715521535 -49 390069295;-61\
    95236701403 -51 390069294;61634136418329 -51 390069291;14935464270799 -50 390069290;-54962\
    235142069 -51 390069288;-7147355269231 -48 390069287;-15277265804457 -49 390069286;-803326\
    6251479 -49 390069285;3689006424409 -49 390069283;50494371635637 -51 390069282;89444589475\
    707 -50 390069281;71259405414695 -51 390069266;19811670162891 -50 390069263;8595294050911 \
    -49 390069262;-29512909302107 -50 390069259;-1089615763717 -48 390069253;25652598461031 -5\
    0 390069251;83632108354141 -51 390069250;-63383004412335 -51 390069249;49776812934145 -50 \
    390069248;-24679577771601 -51 390068818;15149913534745 -51 390068722;55173453614473 -51 39\
    0068720;5679360894201 -50 390068719;8320120984829 -50 390068690;1892425793303 -47 39006868\
    7;167113069974873 -52 390068686;53586766405865 -51 390068594;50636524446271 -51 390068591;\
    -5030721169469 -48 390068590;200724456483475 -52 390068587;10132688542395 -51 390068402;-1\
    7155110823327 -51 390068399;-6992636299039 -48 390068398;-12067434906437 -49 390068395;-37\
    7552559107 -51 390068394;144545628641685 -51 390068389;-13499642863689 -51 390068338;-3458\
    9004226709 -51 390068336;15693215472065 -51 390068335;12015814074461 -49 390068334;-562806\
    37470275 -51 390068331;1813844284619 -49 390068330;-32267828718135 -51 390068329;756541731\
    6057 -49 390068328;437362519239 -48 390068325;212389555068915 -52 390068324;1086762720841 \
    -48 390068323;-3974704492621 -48 390068306;-317353558803 -46 390068303;6153274871769 -51 3\
    90068302;-7284935283441 -48 390068299;-3274312892827 -51 390068298;29909989879753 -50 3900\
    68296;14589512912951 -50 390068295;-2399221230103 -49 390068293;-16002097685159 -49 390068\
    291;28655080140475 -49 390068290;-9937666661569 -48 390068274;-20701330022613 -51 39006827\
    1;44540754349393 -51 390068270;81227746375297 -51 390068267;-34162923249543 -50 390068266;\
    -77397906272293 -51 390068264;2697492613011 -51 390068263;5501282141729 -48 390068262;1839\
    8149343835 -51 390068261;68024719159497 -51 390068259;2476675384217 -49 390068258;73608702\
    682857 -50 390068257;-28983425355295 -51 390004306;-20362190426331 -51 390004178;108340412\
    649985 -52 390004174;59166060616491 -51 390004050;-923524820503 -50 390004046;358369803104\
    9 -50 390004043;232977454768655 -52 390004042;-125157191586339 -51 390003986;-106272236476\
    3 -50 390003984;668218001131 -47 390003983;-3217039843897 -48 390003982;4414576809467 -47 \
    390003979;13565059506105 -51 390003978;268235480838829 -52 390003977;-7732713349819 -48 39\
    0003976;11639011788697 -51 390003954;-14996473282393 -50 390003950;-11811669257343 -50 390\
    003946;-22410812535 -44 390003944;128629118097053 -52 390003943;16246500756331 -49 3900038\
    26;-6804951086423 -51 390003822;-11604678144427 -51 390003818;-36240796824611 -50 39000381\
    7;19950789018871 -51 390003816;19830003292293 -51 390003815;136466119989527 -52 390003812;\
    -3759993621991 -51 390003811;-90835700449025 -51 390003762;22121233643201 -50 390003759;-8\
    205098523803 -51 390003758;11212059712155 -51 390003755;-18302762389299 -49 390003754;-398\
    8636983043 -50 390003752;66617898581591 -51 390003751;-29390432932739 -51 390003749;812861\
    78573005 -51 390003747;331831076686681 -52 390003745;67546517116155 -51 390003730;-8808386\
    9118349 -51 390003727;-47561135413099 -51 390003726;-7999892855121 -49 390003723;641949428\
    55 -47 390003722;91685224946275 -51 390003720;12088198280045 -49 390003719;-1178303965333\
    5 -49 390003717;13690767812385 -50 390003715;965853298525 -51 390003714;20152337898239 -5\
    0 390003713;35433471433631 -49 390003712;-4677965946411 -49 389938770;-33904431206347 -51 \
    389938674;219302730905583 -52 389938672;-52672409555735 -51 389938671;4290050896521 -51 38\
    9938642;-5869003600003 -50 389938639;67364895770569 -51 389938638;-22669043143127 -51 3899\
    38546;76347764293715 -51 389938543;-51375296957425 -51 389938542;98169412055575 -52 389938\
    539;-8988110846215 -49 389938514;-4131966476947 -48 389938511;-11568633913981 -51 38993851\
    0;20726731150593 -51 389938507;190465693711705 -52 389938506;-7461826644243 -51 389938450;\
    19366236068197 -51 389938448;-23378697666123 -50 389938447;-84180631303 -44 389938446;-153\
    2460389615 -48 389938443;51090628792619 -51 389938442;105760395026257 -52 389938441;-45078\
    0022225 -46 389938440;-49873113180073 -50 389938386;-52733795061219 -51 389938383;11544319\
    82649 -48 389938382;-47401339245721 -51 389938379;7664538806781 -51 389938378;-14356331465\
    397 -49 389938376;123815076133465 -52 389938374;-62061575364797 -51 389938354;354547107179\
    5 -51 389938351;-6151868712537 -50 389938350;-26970851465139 -50 389938347;-648564431939 -\
    45 389938346;-23107086862345 -51 389938344;-26384241976409 -50 389938342;105081905389437 -\
    51 389938341;70284856887827 -51 389938290;-43944276454569 -50 389938288;-61698898869715 -5\
    0 389938287;464153661881 -50 389938286;19925562470711 -51 389938283;-61361452301493 -51 38\
    9938282;8128011913695 -47 389938281;2610025496191 -50 389938280;-51290580327893 -51 389938\
    278;-4036157190315 -48 389938277;185059889163345 -52 389938276;-26097470376675 -51 3899382\
    75;3837658964739 -50 389938258;2950302513849 -47 389938255;15152947267271 -51 389938254;67\
    133917454235 -51 389938251;11552304358863 -50 389938250;-6827821978991 -49 389938248;-1024\
    4780719831 -50 389938246;15222186993901 -49 389938245;-18839082761249 -49 389938243;127103\
    597342941 -52 389938242;-68607857986335 -51 389938226;10631231125125 -50 389938223;-910147\
    3446199 -50 389938222;-28815011606115 -50 389938219;2240770232567 -50 389938218;2439065599\
    2825 -51 389938216;37080491002079 -50 389938214;-3255655863075 -49 389938213;6488453168781\
    7 -51 389938211;-4068516661439 -51 389938210;1176215228257 -45 389938209;4613607049393 -5\
    0 389938194;34613582879843 -51 389938191;13710158532393 -50 389938190;9494592806963 -49 38\
    9938187;15698073390857 -50 389938186;-78975046148213 -51 389938184;29288929140667 -49 3899\
    38182;2283200485959 -50 389938181;55324046083417 -51 389938179;4241440048183 -51 389938178\
    \x3b-15709354566499 -49 389938177;21252534132441 -52 389938176;565979253269 -50 389937746;\
    -19166159458883 -50 389937650;40169916335231 -51 389937648;20740620245025 -50 389937647;12\
    3588683371 -50 389937618;13401549767773 -51 389937615;5843406771687 -51 389937522;-2674680\
    7769599 -51 389937519;-14148668775861 -51 389937518;13719671304265 -51 389937515;-79505175\
    2863 -50 389937490;-4276331162659 -50 389937487;1010591147169 -48 389937483;8257332319457 \
    -50 389937426;-8191266330111 -51 389937424;-39913375385383 -51 389937423;4922500850521 -5\
    0 389937422;34426980728323 -51 389937419;2616593649875 -51 389937418;8581770702537 -50 389\
    937417;24584604048855 -51 389937416;-23442232656679 -51 389937362;33972908896431 -51 38993\
    7359;-6958569794491 -51 389937358;296742324685 -49 389937355;3349497487889 -51 389937354;4\
    500400315339 -50 389937352;-524221445903 -49 389937330;9026937225817 -51 389937327;-155431\
    8521283 -51 389937323;10388609095891 -51 389937320;37720526695 -45 389937318;-156441560858\
    03 -51 389937266;74940307385843 -51 389937264;41406273683639 -51 389937263;-3500590538957\
    1 -51 389937262;-63844335028625 -51 389937259;-22993414193465 -51 389937258;1078913117209\
    9 -51 389937257;-16460658242047 -51 389937256;-470710146767 -50 389937254;-58695350892131 \
    -51 389937253;16163285619795 -51 389937252;-3898029148443 -49 389937251;-5614839527163 -5\
    1 389937234;-33920275143395 -50 389937231;-1628526452881 -50 389937230;-7850735083069 -51 \
    389937227;10148061115743 -51 389937226;-3294346852413 -51 389937224;2270887584427 -51 3899\
    37222;184181268835 -51 389937221;-28757011478059 -51 389937219;-1264233042393 -51 38993721\
    8;-333445635791 -48 389937202;-7542356956129 -51 389937199;8644137349277 -51 389937198;292\
    980499883 -51 389937195;157567864303 -51 389937194;9996168125597 -51 389937192;53083947359\
    87 -51 389937190;-510185707587 -47 389937189;5761909611079 -51 389937187;15006459734217 -5\
    1 389937186;-14237566367339 -51 389937185;-4680051995599 -51 389936722;1236545204883 -46 3\
    89936626;600978466973 -49 389936624;1241581054387 -49 389936623;-591503006527 -49 38993659\
    4;-876269363693 -49 389936591;6198591095907 -51 389936498;-42108362503341 -51 389936495;43\
    432740876759 -51 389936466;-1728015433193 -48 389936463;-6783929104399 -51 389936462;26329\
    96902227 -50 389936459;7967830685331 -51 389936458;109912561199 -45 389936402;-24667186878\
    453 -51 389936400;786611398177 -51 389936399;-6227406832835 -51 389936398;-25591653487773 \
    -51 389936395;17813102363387 -51 389936394;-23658884737503 -51 389936393;-25708132861927 -\
    50 389936392;-4159986037851 -50 389936338;6060936985867 -50 389936335;15730188703645 -51 3\
    89936330;-430520981521 -45 389936328;-29655362410321 -51 389936306;-13756477439313 -50 389\
    936303;8004427783799 -51 389936302;-1663310561811 -49 389936299;-1535896770287 -51 3899362\
    98;-6081333547271 -50 389936296;-11414068731725 -50 389936294;-16624325377371 -51 38993629\
    3;-21470193476543 -51 389936242;78375652849259 -51 389936240;6194741215695 -49 389936239;1\
    913245835949 -51 389936238;-8041273594357 -49 389936235;728555364161 -46 389936234;-365968\
    59523125 -50 389936233;19790563526423 -51 389936232;2244104123027 -47 389936230;4136308905\
    147 -50 389936229;-2528193882639 -49 389936228;44303735316225 -51 389936227;-1055696589437\
    7 -51 389936210;-1967941003139 -48 389936207;-11848678196877 -51 389936206;-7223239209199 \
    -51 389936203;-886733622935 -50 389936202;3436767604283 -51 389936200;-7193297039903 -50 3\
    89936198;12039329716175 -51 389936197;-1467750150477 -50 389936195;-2782617579769 -50 3899\
    36194;4537413087517 -50 389936146;31449830893629 -50 389936143;-3029182059091 -50 38993614\
    2;11811817234345 -50 389936139;505266650279 -46 389936138;50304513744889 -51 389936136;-56\
    14497541567 -51 389936134;-22192252281581 -51 389936133;-15322079001611 -50 389936131;7286\
    668436283 -50 389936130;4481551070373 -49 389936128;222333285005 -47 389935698"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 1519).take 500) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.rows).drop 495).take 500 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 495 500
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice036.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1171).take 326) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.rows).drop 147).take 326 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 147 326
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice015.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 826
    (certificateNumeral% "299605209196489778738458357762178037595823758006713481189819370247157\
    2568729590557477508253689231555787275801890743469914739559702260492400684385518696054795\
    7064847708585047843079028034700034929389014613216212811228887719563632351473421346574326\
    882916934152988257292931168304469379249297975117212941214711978")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 1519).take 500)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1171).take 326) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3224630510111 -51 389935378;-13371753\
    151127 -51 389935369;-7626383880217 -51 389935368;-210932076029 -51 389935314;83308323303\
    5 -51 389935306;-3368903444719 -49 389935304;3756739875187 -51 389935282;-2130624045119 -4\
    9 389935275;-24574254152347 -51 389935272;3359612730203 -51 389935270;-2291759120007 -51 3\
    89935218;-14667974378949 -50 389935216;-17698775964877 -51 389935215;6697401925053 -50 389\
    935211;-3825478897607 -51 389935210;-7372981897151 -51 389935209;-43041757288171 -51 38993\
    5208;-6058530119329 -51 389935206;-8612616631645 -50 389935205;770651962083 -51 389935204;\
    -2721251078571 -51 389935203;-9668448842045 -51 389935186;-3227666544071 -49 389935176;-12\
    77923894727 -51 389935174;3168910869667 -51 389935173;-6830342713543 -51 389935171;-358462\
    6414503 -51 389935170;-19903555046909 -51 389934674;11831298930651 -50 389934578;243352680\
    0227 -51 389934576;-3252598615547 -49 389934575;725246814757 -50 389934546;5730476017447 -\
    51 389934543;-513216413287 -48 389934542;-18806363242073 -50 389934450;4664575282141 -50 3\
    89934447;408000145433 -48 389934446;-12676887954389 -50 389934258;-427199867691 -47 389934\
    255;6456320484717 -49 389934254;1880643757033 -47 389934251;-8426309549645 -51 389934250;3\
    6645350624759 -51 389934245;16147829448653 -51 389934194;-8720346112201 -50 389934192;1747\
    5734273037 -51 389934191;-37209323379097 -51 389934190;15441531077923 -51 389934187;140807\
    83153847 -51 389934186;49545211964555 -51 389934185;-339260566647 -49 389934184;-564621338\
    10503 -51 389934181;64952389167613 -51 389934180;5218935748157 -51 389934179;162593546553\
    1 -48 389934130;-40688091025193 -51 389934127;-16701801898089 -51 389934126;-1608810084075\
    1 -51 389934123;4177052080267 -49 389934122;2901479862267 -47 389934120;-7585394595427 -5\
    1 389934118;34382816789869 -50 389934117;-2008061700209 -51 389934115;-10026420557427 -50 \
    389934113;12488902370671 -51 389934098;7963692996957 -50 389934095;4232669401659 -51 38993\
    4094;-13580299360973 -51 389934091;28000190129337 -51 389934085;-11631960026857 -51 389934\
    083;1203005172213 -48 389934081;3533982709811 -48 389934080;6922506472201 -51 389873234;-6\
    914155901777 -51 389873106;10647487563951 -51 389872978;-718145111703 -50 389872974;332689\
    0805007 -50 389872971;12467862328389 -51 389872970;-2734212479981 -51 389872914;-842196638\
    2685 -50 389872912;-13450760782149 -51 389872911;-2568702200839 -49 389872910;144350736605\
    31 -51 389872907;8310610534543 -47 389872906;-38511334237901 -50 389872905;5028339872395 -\
    51 389872904;-3650914139381 -49 389872754;1371364215867 -50 389872750;5551545444079 -49 38\
    9872746;12568501899827 -51 389872745;11793401242419 -51 389872744;9696500974435 -50 389872\
    740;2697498757979 -47 389872739;-47252663540649 -51 389872690;-55435764241115 -51 38987268\
    7;5894056325587 -51 389872686;1096865182915 -48 389872683;-1569444040991 -51 389872682;-22\
    98606287605 -51 389872680;-13516985014895 -50 389872677;-51852324215653 -51 389872675;4370\
    158140873 -50 389872673;39393303233359 -51 389872658;3130633315943 -49 389872655;136150321\
    4853 -49 389872654;-27185406649155 -51 389872651;-6750769444897 -51 389872650;-44399303958\
    15 -50 389872648;-2348439045159 -49 389872645;-43971583623223 -50 389872643;2500936711241\
    5 -51 389872642;-4404180267905 -50 389872641;-22416461005439 -51 389872640;21205349099455 \
    -51 389869138;17328582416173 -51 389869042;1244098769769 -48 389869040;-10841135823879 -5\
    0 389869039;-3404117454063 -50 389869010;-13882176030993 -51 389869007;-12490309000115 -5\
    1 389868914;7772210249879 -50 389868911;4872125168517 -51 389868882;7704587305291 -51 3898\
    68879;8671507249363 -51 389868878;3705418999033 -51 389868875;-12967591722065 -51 38986887\
    4;2619689723501 -47 389868818;-7021894145475 -51 389868816;-19095098954011 -50 389868815;-\
    25211030823027 -51 389868814;-2771584317373 -50 389868811;-19232971957247 -51 389868810;69\
    4173180457 -47 389868809;7176330609107 -51 389868808;-6056008724395 -51 389868722;-9779222\
    550003 -51 389868719;-1542919558289 -48 389868718;6967986178725 -51 389868715;916084183542\
    5 -50 389868714;-988964329427 -49 389868712;-996703337443 -51 389868709;-2376315565753 -4\
    8 389868658;13838886477357 -50 389868656;22074215510531 -51 389868655;3107637098149 -51 38\
    9868654;-11287629859999 -50 389868651;-2582753637387 -48 389868650;-17094870554447 -51 389\
    868649;8202099216505 -51 389868648;2200470392107 -48 389868645;5398431206767 -50 389868644\
    \x3b-5165347258451 -51 389868643;32234743645625 -51 389868594;-8058546810997 -51 389868591\
    \x3b18889185103973 -51 389868586;3390526391967 -50 389868584;-5443045001777 -49 389868581;\
    -4446055853515 -50 389868579;9420873757717 -51 389868562;-2981998405799 -49 389868559;1354\
    2141661903 -51 389868558;121426742431 -46 389868555;-8339958378635 -51 389868554;189861271\
    41351 -51 389868552;-331106098719 -51 389868549;-18697813437261 -50 389868547;-11956364263\
    253 -51 389868545;7828805746679 -50 389868544;-4705649612199 -51 389545426;-3716332466125 \
    -50 389545422;-8874722674249 -51 389545298;20221231328453 -51 389545296;33675469743 -43 38\
    9545294;-33421432981293 -51 389545290;13320182558945 -51 389545234;46515914171335 -50 3895\
    45232;32031358629381 -51 389545230;-28294633654165 -50 389545227;-91697751870467 -51 38954\
    5226;-25453298001059 -51 389545224;-10186920619567 -51 389545198;-5865948367231 -50 389545\
    194;-23297861058489 -51 389545192;18377563480607 -51 389545191;-675335486451 -46 389545170\
    \x3b-45079000323971 -51 389545168;4073064076327 -48 389545167;36130453381531 -51 389545166\
    \x3b4959259287029 -47 389545163;40764534179969 -51 389545162;1501334210887 -49 389545160;1\
    95251378533 -49 389545159;-30995176609329 -51 389545158;-86443626382921 -51 389545106;-311\
    86214181177 -51 389545104;3900072685915 -51 389545103;-19951667934643 -51 389545102;-39217\
    38644603 -51 389545099;-9782493660985 -49 389545098;21085684566085 -51 389545096;-82100044\
    11821 -51 389545095;-20334773327007 -51 389545094;-6149698649471 -48 389545093;-1204141420\
    789 -50 389545092;-121849059836873 -51 389545010;-17499106961311 -50 389545008;-6037764777\
    357 -50 389545007;-7175038016923 -51 389545006;14486210918021 -48 389545003;3058812356546\
    3 -50 389545002;-7154610602139 -51 389545000;11350345201593 -50 389544999;-70582352586205 \
    -51 389544998;4270255412347 -49 389544997;8601890325431 -51 389544996;5466649824321 -49 38\
    9544995;36814977240249 -51 389544993;89297955520663 -51 389544978;-3786317261999 -50 38954\
    4976;-17076657804641 -49 389544975;-11592471848079 -49 389544974;-107161130664137 -51 3895\
    44971;18694644682133 -49 389544970;-16474255146465 -50 389544968;-6270031690777 -47 389544\
    967;-76010169081963 -51 389544966;-54319053589239 -51 389544965;20931449579769 -50 3895449\
    64;121793498601533 -51 389544963;85463450886249 -51 389544962;17867724073953 -51 389544961\
    \x3b-3648598914441 -47 389544960;-23720819153 -44 389541458;51907214138481 -51 389541394;-\
    2591657580373 -50 389541392;-203999714925 -49 389541362;-52723691569247 -51 389541360;-355\
    62285462887 -51 389541359;38217397652391 -51 389541330;-7948110570413 -51 389541328;243236\
    827605 -45 389541327;3818131855905 -51 389541326;30590008251511 -51 389541234;-45477681003\
    535 -50 389541232;16623351890171 -51 389541231;-10248209059095 -50 389541230;-485297964225\
    3 -49 389541227;6914149187457 -50 389541202;-317037126347 -45 389541200;-10384759666817 -5\
    1 389541199;423552448983 -47 389541198;23600117937145 -51 389541195;-1300611729487 -47 389\
    541194;-71141988839439 -51 389541138;-11793256932843 -50 389541136;12439875702943 -50 3895\
    41135;-7979094683357 -51 389541134;2845032742427 -51 389541131;63221641908763 -51 38954113\
    0;-426255782343 -47 389541128;-13374924737863 -51 389541106;-13240737783323 -49 389541104;\
    26632781953061 -51 389541103;-35457274859389 -51 389541102;18581035474233 -49 389541099;-4\
    0731174271687 -51 389541098;1119792477323 -50 389541096;-18294688939533 -51 389541095;-138\
    23511579981 -49 389541074;3854319915595 -50 389541072;-16038155915221 -49 389541071;348365\
    4850917 -51 389541070;-24031401686361 -51 389541067;-20659056606507 -51 389541066;-1469035\
    2240225 -51 389541064;-206115322455 -45 389541063;34494065613761 -51 389541062;-4096869278\
    823 -51 389541042;24260750680755 -51 389541040;22922626803089 -51 389541039;-2009302622052\
    5 -50 389541038;-7790924611813 -51 389541035;-3548631228403 -50 389541034;-20075208616505 \
    -49 389541032;37701982562417 -51 389541031;-48614047256885 -51 389541030;2385638651251 -5\
    1 389541029;5669963775609 -51 389541010;4551080177805 -50 389541008;11151975077521 -50 389\
    541007;-800672818077 -47 389541006;9407544660877 -49 389541003;-32488261411677 -51 3895410\
    02;12473873018071 -51 389541000;22555532325251 -51 389540999;-34458623958957 -51 389540998\
    \x3b1842460315335 -49 389540997;1516827743973 -51 389540996;-46287367736751 -51 389540978;\
    7100981590151 -51 389540976;-8926626833587 -49 389540975;-522532812379 -51 389540974;13662\
    761012439 -49 389540971;4682788266069 -50 389540970;49936158214197 -51 389540968;406599560\
    8589 -51 389540967;-22376392063937 -50 389540966;22025013706073 -51 389540965;304683637856\
    83 -50 389540964;11948828210383 -51 389540963;-47818221862185 -50 389540914;19851103151 -4\
    2 389540912;-20317347565745 -50 389540911;-41560877627903 -51 389540910;12191193140851 -5\
    0 389540907;-21259059169269 -51 389540906;-56282635053433 -51 389540904;-17948820769261 -5\
    0 389540903;33586133711409 -51 389540902;10614466124571 -50 389540901;-7257051883259 -51 3\
    89540900;12787865875889 -50 389540899;-7775309584381 -48 389540897;-6804609928605 -47 3895\
    40882;-19417578875483 -50 389540880;15357136420269 -50 389540879;5074552548563 -49 3895408\
    78;18640250792021 -50 389540875;-37777037979589 -51 389540874;10326726628453 -50 389540872\
    \x3b4176818071869 -49 389540871;499320513411 -51 389540870;-21226094651307 -50 389540869;-\
    344272374405 -44 389540868;6758694824579 -48 389540867;-1756818314379 -47 389540865;571833\
    82007271 -51 389540864;-5566843581983 -50 389537362;-40069692191543 -51 389537266;29121169\
    552701 -51 389537264;5763221329447 -50 389537263;-23635843941149 -51 389537234;17370446529\
    495 -50 389537231;-24622460534555 -51 389537230;-100322812917 -48 389537138;-266002629036\
    1 -50 389537135;2686872465625 -50 389537134;29529588711113 -51 389537131;-26899039570739 -\
    51 389536946;-3790931818091 -50 389536944;-9671325849239 -50 389536943;21071842652071 -50 \
    389536942;22842786761291 -51 389536939;-19038159935697 -50 389536938;-13202896329143 -50 3\
    89536933;-3603566053 -39 389536914;-35106791403719 -51 389536912;-24079557702559 -51 38953\
    6911;-1661973972789 -50 389536910;18853372171087 -51 389536907;7407596553585 -49 389536906\
    \x3b-21900250479973 -50 389536904;-1757521966735 -48 389536901;13257493980391 -51 38953690\
    0;70041074511971 -51 389536850;17934503653851 -50 389536848;66779734022775 -51 389536847;-\
    44655272116395 -50 389536846;-57697491501711 -51 389536843;9306641018489 -50 389536842;948\
    93197197 -47 389536840;-4032614878309 -48 389536839;-33142029565469 -51 389536837;43256758\
    275411 -51 389536836;100153592631 -46 389536834;1832167678399 -51 389536818;-1125966947122\
    5 -51 389536816;13089986844857 -50 389536815;-8006748653229 -50 389536814;19254004943761 -\
    51 389536811;-43696288114691 -51 389536810;-56585500810043 -51 389536808;64673011322565 -5\
    1 389536807;10289329955759 -50 389536806;-14020340998859 -51 389536805;43787678342127 -51 \
    389536804;10667064356787 -51 389536802;-842156779817 -51 389536801;666877699663 -49 389536\
    786;19363347068389 -51 389536783;27634169027887 -51 389536782;-23063691737907 -51 38953677\
    9;-8050593826257 -50 389536773;4018191923525 -51 389536772;-21817812166137 -49 389536770;2\
    3730890202201 -51 389536769;6959914294501 -50 389536768;-3960931117693 -51 389536240;20011\
    211000469 -51 389536207;15621743839735 -51 389536206;-1829611566943 -49 389536111;15755807\
    857021 -51 389536110;1068262083847 -50 389536107;11004572366427 -51 389535920;-16046990364\
    77 -48 389535919;-1521295715189 -50 389535918;4046507080133 -51 389535915;24343551180321 -\
    51 389535914;-6076826994427 -50 389535909;-1243043824635 -49 389535887;-3787332392573 -48 \
    389535886;-3558888696677 -50 389535883;20681032400941 -51 389535882;4581258813819 -50 3895\
    35880;14740293613481 -51 389535877;-9679550489261 -49 389535824;-24370789817847 -51 389535\
    823;-112717874873 -48 389535822;19029590194537 -50 389535819;-3691298315749 -51 389535818;\
    -3132967211031 -51 389535816;-3668293761445 -50 389535815;-33563630355993 -51 389535813;40\
    35973663931 -50 389535812;10081051191901 -50 389535810;50977514400795 -51 389535792;428879\
    2692221 -50 389535791;512462941471 -45 389535790;-37989545397083 -51 389535787;-4150500799\
    563 -49 389535786;23625737763707 -51 389535784;-3805513982121 -48 389535783;-3149096749484\
    3 -51 389535782;-7689475133765 -50 389535781;-26990255593925 -51 389535780;-40832926273 -4\
    9 389535778;-2549494105221 -51 389535777;-24817775453547 -51 389414226;1379580045549 -51 3\
    89414224;-26141012906549 -51 389414222;11799635139311 -51 389414218;-18910161030355 -50 38\
    9414158;-11177936342715 -51 389414155;-635740499071 -51 389414154;1865247240655 -49 389414\
    152;-4180352218863 -51 389414096;-21526855139947 -51 389414095;23128984092491 -50 38941409\
    0;10163682841039 -48 389414088;-20434503892855 -51 389414086;-38711081583095 -51 389414032\
    \x3b4803051818993 -49 389414031;-483910517005 -49 389414026;-90991486142875 -51 389414024;\
    -1976365741185 -49 389414022;1670151808185 -50 389414021;-714975530699 -51 389414020;14121\
    853030629 -51 389413906;-43006493210147 -51 389413904;53407873092425 -51 389413903;-279699\
    92341759 -51 389413902;-431555932497 -50 389413899;-12019307439497 -50 389413898;714851321\
    04297 -51 389413896;-89111602856503 -51 389413894;36143577671107 -51 389413893;10550600335\
    585 -51 389413892;-23371987122917 -51 389413891;25053267162659 -51 389413890;3367323005232\
    3 -51 389413889;-828781921481 -51 389413888;-57984782835 -51 389406192;-11296110369321 -5\
    1 389406160;-10681442096635 -51 389406159;-11483897774413 -51 389406158;-7249148777241 -5\
    0 389406064;2629224061691 -50 389406063;-588016713739 -47 389406062;17722316773991 -51 389\
    406059;-10292717846471 -50 389406032;1408936616885 -50 389406031;15557935477855 -51 389406\
    030;23326536442393 -51 389406027;-1807065218863 -50 389406026;413133260971 -47 389405968;5\
    432123706123 -51 389405966;-1000656157285 -50 389405963;-1283136515343 -50 389405962;83808\
    23079685 -50 389405904;958820304447 -47 389405903;-4797660434393 -48 389405902;-4413808749\
    775 -51 389405899;26911672599391 -51 389405898;3709817496543 -49 389405896;11113585714749 \
    -50 389405894;20619045247271 -50 389405872;-492885275403 -48 389405871;5155445579069 -50 3\
    89405870;15341768993449 -51 389405867;5087701074059 -51 389405866;-19473471274083 -50 3894\
    05864;-3815605013547 -49 389405862;5233875862947 -49 389405861;37762441876757 -51 38940583\
    9;4844761037117 -50 389405838;-7658106159501 -50 389405835;-12704392269053 -51 389405834;-\
    22047258856807 -51 389405832;-20085434788089 -51 389405830;-21138999882199 -51 389405829;1\
    2934159842927 -51 389405776;-4277583145409 -50 389405775"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 2019).take 507) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.rows).drop 483).take 507 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 483 507 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice036.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1497).take 144) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.rows).drop 473).take 144 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 473 144 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice015.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 651
    (certificateNumeral% "694576887865567126154505211472466256551143055509876216607800544327350\
    8025889123453916926001532696777800696682688483175046802314538580764528163846146781549834\
    8881836219781001130095323778135790733320100420545949157471525578721080752633544704")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 2019).take 507)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1497).take 144) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-711454853333 -48 389405774;276410488\
    9731 -50 389405771;-32502249130529 -51 389405770;641035682977 -47 389405768;-294661358945\
    9 -50 389405766;2167488904585 -49 389405765;31401366514517 -51 389405764;-1965966666431 -5\
    0 389405762;4869263815707 -51 389405744;89980483631 -45 389405743;-20113800893293 -51 3894\
    05742;-9120864360999 -50 389405739;-343635598311 -48 389405738;393847057935 -49 389405736;\
    -32692880820687 -51 389405734;-2216294648111 -51 389405733;6178303716669 -49 389405732;841\
    5697680573 -51 389405730;-9783861328701 -50 389405729;-10698134129387 -51 389405712;-85741\
    36725655 -51 389405711;16482666351667 -51 389405710;-18234643622893 -51 389405707;-3483810\
    0870707 -51 389405706;12187572167133 -51 389405704;10652603047205 -50 389405702;-723821757\
    8773 -51 389405701;-11451503674595 -50 389405700;17617360299925 -51 389405698;-12211603991\
    233 -51 389405697;6355454026957 -51 389405696;2004559000465 -46 387972592;215241845899843 \
    -50 387972591;-11703593841643 -51 387972559;31734648050743 -52 387972558;-31308037696415 -\
    51 387972178;-856961910489 -50 387972175;29975128169619 -51 387972174;-19128586916061 -51 \
    387972168;56848675913541 -51 387972167;-48356757793143 -52 387972163;1610041352436171 -52 \
    387972162;16511941199155 -50 387972143;47118915881561 -51 387972142;-1488936654401 -50 387\
    972138;1863302910035 -51 387972135;-2048661218485 -51 387972134;285532410980929 -51 387972\
    133;-30762029274607 -51 387972130;50372534331749 -51 387972129;15077722424839 -50 38797211\
    1;-6582914163415 -51 387972110;39784444840853 -51 387972098;-4464198524961 -47 387972097;3\
    46586123810563 -52 387972096;-3261371631811 -49 387971568;115066322981185 -52 387971567;10\
    83465405 -42 387971154;-2653213541457 -49 387971151;7467459734315 -51 387971144;-144006896\
    1187 -51 387971143;11525031655159 -51 387971139;186002268098951 -52 387971138;89055317086\
    3 -49 387971119;-7753967004391 -51 387971114;4691748336379 -51 387971111;23006723137735 -5\
    1 387971109;1853436684773 -49 387971106;-7342711027673 -50 387448338;502652292890237 -52 3\
    87448336;51606335712983 -51 387448304;156271124408661 -52 387448303;-9747564319489 -50 387\
    448272;4323634097225 -49 387448271;4595607766897 -51 387448270;-4189381748315 -51 38744805\
    0;-5108642327835 -50 387448048;-18693594357287 -51 387448047;-10001672816159 -51 387448046\
    \x3b3658189565495 -51 387448040;13808458340887 -47 387448039;37443835884873 -51 387448016;\
    -102230251029 -43 387448015;1115655550511 -51 387448014;136431039125625 -52 387448010;-494\
    6431854679 -48 387448007;-9103655829705 -51 387448006;6200278506999 -51 387447952;-3246594\
    002447 -50 387447951;-18803385865 -49 387447950;14466545198943 -50 387447943;-182691425263\
    01 -50 387447942;204249993597399 -52 387447940;18700951316025 -51 387447890;2902775874387 \
    -51 387447888;31718365871435 -51 387447887;-9475751179087 -51 387447886;23339050718115 -5\
    0 387447880;-1409290469121 -51 387447879;4491973409267 -51 387447878;7050419229113 -50 387\
    447876;1995548509329 -51 387447875;179585792628077 -51 387447874;78847176257465 -51 387447\
    856;-47855684147391 -51 387447855;481138437093 -49 387447854;17223790284209 -51 387447850;\
    -2099607998881 -49 387447847;1797051768317 -50 387447846;144180833049913 -51 387447845;-11\
    762815987811 -51 387447844;14534417845817 -49 387447842;-3085470183153 -50 387447841;19473\
    466869779 -51 387447824;26562241518223 -51 387447823;3235420382407 -49 387447822;-35597619\
    953247 -51 387447815;8070528330615 -50 387447814;32140293289441 -51 387447812;-33386422416\
    89 -51 387447810;5304304808551 -51 387447809;70368450174257 -51 387447808;3773886977431 -5\
    0 387447314;119777090112241 -52 387447312;12364259208341 -50 387447280;32309976193957 -51 \
    387447279;9239541706005 -51 387447026;-1427610942325 -49 387447024;-5695718701231 -49 3874\
    47023;4027509315639 -50 387447016;66003873163699 -51 387447015;-12864397224893 -51 3874469\
    92;1950189700127 -51 387446991;10517944415119 -50 387446986;467913190735 -49 387446983;173\
    02217736617 -51 387446928;-3217468758143 -51 387446927;13720405984911 -51 387446919;-29340\
    20630755 -50 387446918;46548734882091 -52 387446916;5661518951067 -51 387446866;-226565122\
    94501 -51 387446864;-1451828932789 -50 387446863;13989665243193 -51 387446856;167251373520\
    33 -51 387446855;-16282770350831 -51 387446854;13946677892531 -51 387446852;1319188291271\
    3 -50 387446851;86177286132543 -51 387446850;27181393528193 -51 387446832;2353096920563 -5\
    0 387446831;-3753563440879 -50 387446826;-12843679602159 -51 387446823;84497868463109 -52 \
    387446821;3312972979611 -51 387446820;15591417554397 -51 387446818;163166327098455 -52 387\
    440210;5568505123709 -49 387440114;-6414717157261 -51 387440112;282825626024503 -52 387440\
    111;-181765489807 -50 387440079;-4689252717247 -51 387440078;-24132047463739 -51 387439762\
    \x3b-17918020817571 -51 387439760;-21654292234609 -51 387439759;7418567630089 -50 38743975\
    8;4666124501069 -49 387439752;277330018989757 -52 387439748;-40473438102739 -51 387439698;\
    -8798019608793 -50 387439696;-19895583084373 -51 387439695;-4905418643759 -51 387439694;-3\
    2402786981941 -51 387439688;5067861942317 -50 387439687;2905265274235 -49 387439684;260290\
    09738045 -49 387439682;13825230925543 -50 387439666;-12854057571949 -50 387439664;-1108710\
    7882809 -51 387439663;982931921431 -46 387439662;-1057550545003 -48 387439658;-28893232782\
    759 -51 387439656;17838828556683 -51 387439655;-147677374797 -45 387439654;67483022203015 \
    -50 387439653;-26920267086471 -51 387439652;-12181518350029 -51 387439650;51182009961 -47 \
    387439649;-3855551954821 -50 387439634;-10526468865591 -51 387439631;-4705495311929 -51 38\
    7439630;51176577124241 -51 387439620;1614162756871 -50 387439618;-2633462267761 -50 387439\
    617;96211369532973 -52 387439616;56095046511833 -52 387186126;695196062507 -51 387185902;3\
    4485959897517 -51 387185895;-4068436684215 -50 387185874;-2089048016473 -47 387185871;-193\
    04286105011 -51 387185870;61397651551495 -51 387185866;4562815190677 -51 387185863;1313072\
    96426319 -52 387185862;-7586624365297 -51 387185714;9086490584961 -49 387185711;-156565521\
    9061 -49 387185710;3116508078701 -51 387185706;-722447013477 -50 387185703;15109750237003 \
    -51 387185702;43881038664801 -51 387185701;-329913961859 -47 387185699;33340626778757 -50 \
    387185697;-1467763796479 -51 387185682;-18577856449865 -51 387185679;4075367235385 -51 387\
    185678;-18065551456883 -50 387185671;-173024688983 -49 387185670;-18754414414803 -51 38718\
    5667;-1705655337023 -50 387185666;-3965382346561 -50 387185665;111494542492527 -52 3871856\
    64;-924632872759 -51 385875314;109669646504229 -51 385875308;29273383611775 -49 385875307;\
    1425868218101 -50 385875115;11808126932121 -51 385875114;66840534084671 -52 385875109;9286\
    5954071747 -50 385874991;57300221365995 -50 385874987;62572288680287 -51 385874986;4340274\
    3704525 -51 385874983;42299181467633 -51 385874982;-2600066688799 -50 385874981;1009121926\
    5791 -51 385874978;383771776181141 -52 385874977;-45123565003 -44 385874955;3239311638677\
    9 -51 385874949;71783665737039 -51 385874945;15467607530741 -52 385874944;10724695456527 -\
    51 385874290;32855662334467 -51 385874284;-1807449298667 -49 385874283;-3807210923745 -50 \
    385874091;4839926732733 -51 385873967;-10692485843643 -51 385873963;-338657707463 -49 3858\
    73962;126182590647651 -51 385873959;30549106618083 -50 385873958;-11416743436539 -51 38587\
    3957;-5271893701257 -50 385873954;-11436369478491 -51 385873953;38988622868365 -50 3853510\
    88;-646970438417 -51 385351085;7613203474525 -49 385351026;-41952013953539 -51 385351021;1\
    3363519179567 -51 385351020;508847374275 -46 385351019;6011090935669 -49 385350989;-839656\
    0886273 -51 385350987;28883470904357 -51 385350986;-101847730909551 -50 385350864;-4879989\
    83017 -46 385350863;-34848978934707 -51 385350861;-13008215912927 -51 385350859;3851746206\
    8495 -50 385350858;57976000630011 -51 385350855;-223533602537 -45 385350854;-4183054371996\
    5 -51 385350829;-29029578758129 -51 385350827;-6614180392127 -50 385350826;7886811777659 -\
    51 385350822;-2858990274957 -51 385350821;33544528110891 -51 385350797;2718718902465 -48 3\
    85350795;3724407754199 -49 385350794;-100447614106747 -51 385350790;19743539426681 -51 385\
    350789;7021503288589 -51 385350788;-11197318277011 -48 385350704;13625436201593 -51 385350\
    703;56215041931119 -50 385350701;22812318854891 -51 385350699;57435453020039 -51 385350698\
    \x3b-82980023573759 -51 385350695;19720944921429 -51 385350694;50074133716829 -51 38535069\
    3;9962343397919 -48 385350692;-28199198211657 -51 385350690;19624774349107 -51 385350689;-\
    141016485064969 -51 385350669;65373238719279 -51 385350667;90560569769265 -51 385350666;72\
    183311718789 -51 385350662;3671561675145 -49 385350661;-7813606790169 -50 385350660;-10630\
    8018490049 -51 385350657;24148176084029 -51 385350656;51884130906425 -51 385350064;-380339\
    73739117 -51 385350061;-29012649008403 -51 385350002;-28267305507687 -48 385349997;6446131\
    400939 -49 385349996;12653906307875 -51 385349995;4299008712303 -50 385349965;-95931930600\
    57 -51 385349963;85496516883 -41 385349840;101369694989965 -51 385349839;16161671170143 -5\
    1 385349837;-38967979826189 -50 385349835;2420206152115 -51 385349834;-2672559529473 -49 3\
    85349831;25964472564813 -51 385349830;-14301253643679 -51 385349805;-6307830668473 -50 385\
    349803;-19558168516215 -50 385349798;39177922476727 -50 385349773;9168166077949 -49 385349\
    771;28364946332557 -51 385349770;-6897341173337 -51 385349766;1238083449395 -49 385349765;\
    -22613152391779 -51 385349764;-78591985540697 -51 385349680;-108278119536325 -51 385349679\
    \x3b-4008178609901 -47 385349677;75240264207773 -51 385349675;-1865682340353 -51 385349674\
    \x3b-25765088022965 -51 385349671;33397481470881 -50 385349670;-6693640306201 -49 38534966\
    9;-76047081657495 -51 385349668;9727841403161 -51 385349666;-50104769108725 -51 385349665;\
    21964150728897 -50 385343058;-121555732480321 -51 385342866;74611994781041 -51 385342864;-\
    2406810644249 -51 385342863;-61746465623853 -51 385342861;48306039597 -46 385342860;109191\
    50891117 -51 385342834;-73436986453655 -51 385342828;-13528536385215 -51 385342827;4687318\
    2909947 -51 385342642;6716742819179 -51 385342637;-56262540966441 -51 385342636;1071155915\
    2705 -49 385342635;2231811894713 -51 385342634;6457601817359 -51 385342629;65176569880791 \
    -50 385342610;28561285243847 -51 385342605;-1315372356103 -50 385342604;-7219084582735 -4\
    9 385342603;10166686621909 -51 385342602;-25030692309639 -51 385342600;-21045353448049 -5\
    1 385342597;-14405481322221 -50 385342596;3226937071011 -50 385342514;-118556534220611 -5\
    1 385342512;8952047695063 -47 385342511;45129165136311 -51 385342509;20100961879873 -51 38\
    5342508;-3822666371421 -48 385342507;10811130447357 -49 385342506;40764442692453 -51 38534\
    2504;72660300386773 -51 385342503;10674910230561 -51 385342502;-30648608905065 -51 3853425\
    01;16045954022483 -49 385342500;26622793783687 -50 385342498;-28133604567333 -51 385342497\
    \x3b-3944254044169 -50 385342482;11511088861277 -51 385342476;-704436883133 -49 385342475;\
    6771125069009 -50 385342469;4072369274463 -48 385342468;1280470588231 -51 385342465;197889\
    9401751 -49 385342464;9630468655777 -51 385342034;-8380364954475 -49 385341842;-3547872308\
    8495 -51 385341840;-5335105292357 -49 385341839;14142220013089 -50 385341837;574140501910\
    5 -49 385341836;-33048716518507 -51 385341810;-57794317187647 -51 385341804;-402820925259\
    7 -51 385341803;-3548841856779 -49 385341618;2225640938385 -49 385341613;-37944808179963 -\
    51 385341612;13508872341639 -51 385341611;67370656635289 -51 385341586;1218449603105 -48 3\
    85341581;15926204602141 -50 385341580;1194786367235 -51 385341579;-25491389237573 -51 3853\
    41578;4762985204397 -50 385341576;-2252943255693 -51 385341573;16606166739985 -51 38534157\
    2;52553740850713 -51 385341490;-3133848679657 -47 385341488;-5744011764725 -51 385341487;1\
    4438190898099 -51 385341485;-2935540938227 -48 385341484;-128938816843 -48 385341483;13538\
    243592569 -51 385341482;-41544166317475 -51 385341480;8951836710227 -51 385341479;17491148\
    113581 -50 385341478;16799286662143 -51 385341477;-13843579962143 -51 385341476;2227081825\
    4357 -50 385341474;-21730574572173 -51 385341473;45491377876117 -51 385334704;183613529612\
    43 -51 385334701;-5823058897287 -49 385334642;20180035021703 -49 385334637;-6900399610298\
    5 -51 385334636;-11140058338749 -50 385334635;81279115911543 -51 385334445;31514632208021 \
    -51 385334443;-15658090134675 -51 385334442;5086737578017 -49 385334437;-14177583965153 -5\
    1 385334320;34647661241967 -50 385334319;-20844402058559 -50 385334317;-48650262152583 -5\
    1 385334315;-49666986096779 -51 385334314;-1811673844853 -47 385334311;402477932841 -51 38\
    5334310;-11791145198307 -51 385334309;-8215802338735 -50 385334306;44133327402409 -50 3853\
    34305;9905193590429 -51 385334285;-2602954513771 -49 385334283;-100642216417 -46 385334277\
    \x3b-241997872017 -43 385334273;9814768265921 -51 385334272;9418913947575 -51 385089106;-9\
    904337876991 -50 385088914;-11827769192957 -49 385088912;-3008310360667 -51 385088911;2796\
    0510964495 -52 385088909;4492506876685 -50 385088908;20945285523889 -51 385088882;-6387893\
    741517 -50 385088876;173423999663795 -52 385088875;-6248379334455 -51 385088850;1357318188\
    8659 -51 385088844;-16316458221037 -51 385088843;5986859179121 -48 385088842;-159768145978\
    53 -49 385088722;3376132203947 -50 385088719;38093236416329 -51 385088716;24041892449995 -\
    49 385088715;-5851794070849 -51 385088714;-5323848370525 -51 385088711;27367025667801 -49 \
    385088710;-5008561761637 -51 385088690;-6428686039631 -50 385088684;180865717707 -45 38508\
    8683;-31163880553869 -51 385088682;-98960844434847 -51 385088678;76185296730735 -52 385088\
    677;56391871344159 -51 385088626;-64503920736827 -51 385088621;-7951576116559 -51 38508862\
    0;-2669847578915 -49 385088619;-2036387511515 -49 385088618;4855762195149 -48 385088614;-1\
    707939428617 -50 385088613;125423008668369 -52 385088612;-50492855046747 -51 385088611;-33\
    48036016911 -48 385088562;-1114330390357 -46 385088559;23898863709119 -51 385088556;907428\
    2458799 -48 385088555;-21175245839057 -51 385088554;-11251470608887 -51 385088551;69727851\
    68693 -51 385088550;7908768089293 -50 385088549;15664765948655 -51 385088547;-514081228857\
    1 -50 385088546;116615807190735 -51 385088545;-4927899196323 -50 385088530;12915082940161 \
    -50 385088524;-5781250243647 -49 385088523;9422742779339 -51 385088522;33122632069205 -51 \
    385088518;-8122068694903 -51 385088517;-24470115599911 -50 385088515;-67149171073743 -51 3\
    85088513;41679320490949 -52 385088512;11851642633311 -51 385088082;24373693139099 -50 3850\
    87890;-90990181973129 -51 385087888;39523492503957 -51 385087887;13809815091047 -48 385087\
    885;5231993559023 -48 385087884;56866759041731 -51 385087858;77602110912675 -51 385087852;\
    -2285006733349 -47 385087851;-383243233777 -51 385087826;3228793066397 -50 385087820;22180\
    121915947 -51 385087819;-4795369226107 -51 385087698;97338771928733 -51 385087695;-6992200\
    998393 -50 385087692;57319044108385 -51 385087691;-828779598375 -51 385087690;-34366661426\
    95 -49 385087687;-12865249481815 -50 385087686;-6979118864377 -49 385087666"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 2526).take 478) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.rows).drop 478).take 478 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 478 478 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice036.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1641).take 344) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.rows).drop 105).take 344 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 105 344 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice015.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 822
    (certificateNumeral% "903510058625261172250039060785021051416873838173931887990872236073788\
    7822566091674955282309035907289949826016355714818758125264763305332005531241338286201959\
    7438734984533311250545582791193421679950449163896348426921114762168019268742475384913833\
    206503919041644001611103661235374793251199377844775396986322944")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 2526).take 478)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1641).take 344) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-13417488265291 -49 385087660;-347690\
    0183735 -49 385087659;1424249854619 -47 385087654;-12791645408373 -51 385087602;-958034673\
    69175 -51 385087597;20541820217967 -51 385087596;5963554232201 -48 385087595;108999165450\
    9 -51 385087594;21428812412595 -49 385087590;-16170359109707 -51 385087589;-2246048834425\
    3 -50 385087588;-14028615954897 -51 385087587;3507543043453 -47 385087538;-24772513453529 \
    -50 385087535;62836078099 -50 385087532;67924347229095 -51 385087531;-9339410960613 -50 38\
    5087530;16473479059083 -50 385087527;-647141714723 -45 385087526;11120561492423 -50 385087\
    525;-41969950321565 -50 385087523;5431302758143 -48 385087522;21146429987207 -51 385087521\
    \x3b6574167797613 -51 385085010;52839767168287 -50 385084914;-11856036557 -39 385084912;90\
    83489286157 -49 385084911;-38774323527419 -51 385084818;9268197582027 -51 385084816;-35268\
    014235821 -51 385084815;-1015521266453 -49 385084813;-160965409867 -49 385084812;-10707323\
    379845 -51 385084786;-8312242322205 -51 385084783;-38245095845423 -51 385084780;2863062271\
    1075 -51 385084779;2148505898187 -47 385084754;38427395905399 -51 385084751;-164561586674\
    5 -49 385084748;-17512602439487 -51 385084747;-20591342096691 -51 385084658;3852111976247\
    1 -51 385084655;-41334217405105 -51 385084652;-32713124771351 -51 385084651;8777087172851 \
    -49 385084650;-6967816072191 -49 385084647;19870849071685 -50 385084626;22151737521815 -5\
    1 385084623;11966589146657 -49 385084620;-8249372146407 -51 385084619;-2267834792845 -50 3\
    85084618;-10402490646251 -50 385084615;-44202080114863 -51 385084614;7119001559965 -49 385\
    084594;39581419888113 -51 385084591;-868881479605 -50 385084588;-2864043899167 -51 3850845\
    87;-15383658486011 -50 385084583;2956407113435 -49 385084582;-29015304803143 -51 385084530\
    \x3b12016165259401 -50 385084528;-3257650056541 -49 385084527;14975396715087 -51 385084525\
    \x3b-7069896033287 -49 385084524;-41725932075911 -51 385084523;-40756679242141 -50 3850845\
    22;-38797747224883 -51 385084519;484083192813 -49 385084518;77837957988815 -51 385084517;-\
    22391725594893 -51 385084516;1179335188139 -50 385084515;-72455411565417 -51 385084466;-64\
    443397202909 -51 385084463;-252393340821 -43 385084460;-2907626006125 -51 385084459;-50135\
    7986307 -49 385084458;14545452282131 -50 385084455;433939107573 -50 385084454;-16424598259\
    871 -51 385084453;436262819817 -45 385084451;-28300156083795 -51 385084449;-2201425388877 \
    -51 385084434;-71124629456695 -51 385084431;2064392181821 -47 385084428;24141612713535 -5\
    1 385084427;31646534553427 -51 385084426;-21048964757927 -50 385084423;-145974319933 -47 3\
    85084422;648230612975 -46 385084421;-11612820454775 -50 385084419;-1678024635763 -50 38508\
    4417;4028080431567 -49 385084416;-9295408504745 -50 385083986;-12655060149447 -51 38508389\
    0;15352192626761 -50 385083888;-6558542162813 -49 385083887;16857430550515 -51 385083794;8\
    733088387851 -51 385083792;-16289179202129 -49 385083791;9565070452473 -49 385083789;38745\
    025357363 -51 385083788;-16155736171231 -51 385083762;46787076995839 -51 385083759;-196886\
    62435831 -51 385083756;819280036273 -51 385083755;2428690400493 -48 385083730;170085254961\
    95 -51 385083727;2761413484701 -50 385083724;7509816486147 -51 385083723;3300304112225 -5\
    1 385083634;24767332910553 -51 385083631;50288697320013 -51 385083628;-7180265209487 -51 3\
    85083627;3690808629469 -50 385083626;12716071447967 -51 385083623;4907578231437 -49 385083\
    602;21389490769235 -51 385083599;-2326933666607 -50 385083596;29183975329993 -51 385083595\
    \x3b1782451008129 -51 385083594;-36884401137073 -51 385083591;-9946909921043 -51 385083590\
    \x3b-11996068170169 -51 385083570;-83715362277893 -51 385083567;62010683435801 -51 3850835\
    64;17453874618539 -51 385083563;-5165941372911 -49 385083559;6558484377071 -51 385083558;-\
    4794186258931 -51 385083506;-44533785273229 -51 385083504;2646799730275 -50 385083503;-114\
    49958044983 -51 385083501;14625625117081 -51 385083500;-576921644325 -49 385083499;5806796\
    774683 -51 385083498;-10771086572049 -50 385083495;20592482292507 -51 385083494;-267513751\
    6837 -51 385083493;-2523299155867 -50 385083492;-26059010548909 -51 385083491;-16101060995\
    469 -50 385083442;1031030467179 -48 385083439;338711278465 -48 385083436;-17787551760229 -\
    51 385083435;2244324625095 -49 385083434;8295701111097 -51 385083431;860506301435 -50 3850\
    83430;-13609884649547 -50 385083429;-30526703628065 -51 385083427;-6369523726453 -51 38508\
    3425;-77861575492271 -51 385082768;-16619685175629 -51 385082765;1388416955559 -47 3850827\
    64;296868770605 -48 385082738;8423269415579 -51 385082732;6228640583709 -51 385082731;-256\
    27472663 -48 385082546;-19012913895673 -51 385082540;2724397801433 -51 385082539;109619307\
    23977 -51 385082482;20484186346855 -51 385082477;1933249282687 -46 385082476;662508777486\
    5 -51 385082475;-2100616910699 -48 385082474;5804884207053 -51 385082470;-1384294362075 -5\
    0 385082469;-1468900914279 -50 385082468;16385524134067 -51 385082467;2307526891357 -48 38\
    5082380;2722128534611 -51 385082379;-1517071622411 -50 385082373;-416340510851 -51 3850823\
    71;498234159695 -50 385081744;-13098731204661 -50 385081741;-2120441358637 -48 385081740;3\
    365716786447 -50 385081714;-22856474833747 -51 385081708;2480390848717 -49 385081707;14308\
    44790643 -50 385081522;-409762462439 -48 385081516;-6086876530821 -51 385081515;2589633685\
    057 -51 385081458;7154341355389 -49 385081453;21958833717203 -51 385081452;-1374182165699\
    5 -50 385081451;-70083187025 -47 385081450;28965765341437 -51 385081446;-5541459264225 -5\
    1 385081445;26574204857 -51 385081444;-6713936576607 -50 385081443;-11625463802333 -49 385\
    072722;54626730747243 -51 385072562;-510193592217 -46 385072560;-5214462193391 -49 3850725\
    57;35980909569043 -51 385072530;-44117062750101 -51 385072528;17761183211213 -50 385072527\
    \x3b-94154601126771 -51 385072525;-34691880343985 -51 385072524;1956429547845 -47 38507249\
    8;-50894296288571 -51 385072493;-119200677210879 -51 385072492;29493297832143 -50 38507249\
    1;-12744502753459 -51 385072466;8741047935469 -50 385072461;3911141963359 -49 385072460;-3\
    520404217031 -51 385072459;6000656420809 -49 385072458;-15608101880039 -50 385072338;-7754\
    5572126511 -51 385072336;-49477966282587 -51 385072335;23701322222919 -51 385072333;-16583\
    100945149 -51 385072332;16088528100915 -49 385072331;-89952602045999 -51 385072330;2500560\
    4427163 -51 385072327;21606108633077 -51 385072326;-659373579445 -47 385072306;-9407060032\
    8555 -51 385072301;-35555846769981 -51 385072300;-32350194620873 -51 385072299;-2156770626\
    805 -49 385072298;6125669525181 -51 385072294;7885558345481 -50 385072293;6328606703831 -5\
    0 385072242;-54070151722515 -50 385072237;-8451073361605 -51 385072236;4727104357485 -50 3\
    85072235;-7946893704253 -49 385072234;30577860035623 -50 385072230;28271894809513 -51 3850\
    72229;-6750048779043 -50 385072227;24950101331109 -50 385072178;729924450829 -46 385072176\
    \x3b-1230149015887 -47 385072175;1190820819429 -51 385072173;16692398659591 -51 385072172;\
    11203012658903 -49 385072171;-34277170774159 -50 385072170;9134547222841 -48 385072167;140\
    31253092949 -51 385072166;-39138953720311 -51 385072165;1292316382815 -46 385072163;-74336\
    14192511 -51 385072162;10112240617175 -50 385072161;2782655174279 -47 385072146;-255836196\
    68215 -50 385072141;27942132885507 -50 385072140;5083778590289 -51 385072139;-199193470570\
    51 -51 385072138;-31300542239891 -51 385072134;-448909681949 -47 385072133;-3312437314923\
    7 -51 385072131;26323423150835 -51 385072129;-33159145049657 -51 385072128;-7159891580261 \
    -50 385068562;858820832453 -50 385068560;3571112839835 -50 385068528;-8565481970831 -51 38\
    5068527;-669447053905 -50 385068464;14518228076617 -51 385068463;-14654826182703 -51 38506\
    8461;-3456240084185 -51 385068402;17443660515605 -50 385068400;-20823073779327 -49 3850683\
    99;-748059814211 -47 385068397;5772715832073 -50 385068396;18358721481735 -51 385068395;-9\
    039864543945 -49 385068210;692691523897 -47 385068208;1874489986619 -50 385068207;20659475\
    491531 -50 385068205;930050632677 -47 385068204;269367315385 -50 385068203;33801489738009 \
    -51 385068146;25998056218205 -51 385068144;12394262911587 -49 385068143;-31276934200213 -5\
    1 385068141;-41318857511135 -51 385068140;-18737991079013 -49 385068139;6807601907713 -50 \
    385068138;-8625499611267 -49 385068135;-50936698163921 -51 385068133;4825334398309 -51 385\
    068131;-742322813877 -45 385068082;-76410752735057 -51 385068080;-16668515413837 -49 38506\
    8079;3109254736773 -51 385068077;-320152007925 -49 385068076;1806745634227 -47 385068075;1\
    8756974784153 -50 385068074;-36310761048247 -51 385068071;4529658381363 -51 385068070;1808\
    18950997 -48 385068069;-22932824621023 -51 385068067;-9408932732753 -51 385068065;13288745\
    86959 -46 385068048;4896736749049 -51 385068047;-4755179691327 -51 385068045;1583502687505\
    7 -51 385068043;-2545074230161 -49 385068037;1983121147379 -51 385068035;-9589113554657 -5\
    1 385068033;10941989861467 -51 385068032;-668742125625 -47 385064530;11962640801661 -51 38\
    5064338;14056434083151 -50 385064336;-9765878258423 -50 385064335;39503936174425 -51 38506\
    4333;26394895681781 -51 385064332;618187385923 -51 385064306;-43297001557261 -51 385064300\
    \x3b25843273770285 -51 385064299;-5119550744655 -51 385064114;-45084355176405 -51 38506410\
    8;-3651066207631 -49 385064107;-13245041609173 -51 385064106;70066012218769 -52 385064101;\
    -8715119634567 -51 385063986;864229461861 -47 385063983;68765167328879 -51 385063980;29426\
    63306615 -49 385063979;-11488139070697 -49 385063978;-24424656545327 -51 385063975;4316780\
    5026741 -51 385063974;5951009176745 -50 385063973;-7698970463073 -50 385063970;11195062289\
    4449 -51 385063969;10376493571807 -51 385063954;6597943143205 -50 385063948;1126712214718\
    5 -50 385063947;-5083583166013 -49 385063941;9981610941 -40 385063937;23468247728113 -52 3\
    85063936;19569593261223 -49 384957936;1835842682267 -46 384957935;6898896784589 -51 384957\
    810;16295309334901 -51 384957807;19124885337623 -50 384957804;25011429040643 -51 384957803\
    \x3b-2776460323079 -48 384957775;-31299933903675 -51 384957771;33461656289567 -51 38495764\
    7;21136214493627 -50 384957643;-6084549755465 -50 384957642;-10139482065763 -50 384957638;\
    -6725530768975 -51 384957615;-39207290477 -47 384957611;2418405953495 -50 384957606;-16772\
    870619819 -49 384957522;45105452808517 -51 384957519;65579371441155 -51 384957516;-3574398\
    4463 -43 384957515;1842032668451 -49 384957514;11750579809523 -51 384957510;1180046544391\
    1 -51 384957509;-3000204182273 -51 384957507;22853535705719 -50 384957506;-43816018040765 \
    -51 384957487;18440034458811 -51 384957483;223718186693 -51 384957482;15289206708119 -51 3\
    84957478;-9623536818887 -51 384957477;8367381368461 -51 384957474;-18890046292053 -51 3849\
    57473;-4619982542969 -48 384957455;9508587633827 -49 384957451;-17837231380683 -51 3849574\
    50;394705582499 -50 384957446;14183775479417 -51 384957445;-11147170390929 -51 384957442;-\
    5471491355793 -49 384957441;18259320544685 -51 384957440;37260423460693 -51 384956912;-213\
    07961014491 -50 384956911;11978772433497 -51 384956591;27172171822337 -51 384956582;151353\
    41303395 -50 384956498;70930940855099 -50 384956495;-57753848300801 -51 384956492;-1972431\
    01013 -50 384956491;40823864501857 -51 384956486;64644749374357 -51 384956485;-19561826759\
    145 -51 384956483;-84730222034417 -51 384956482;-2254830569189 -51 384956463;1229668333742\
    1 -51 384956453;-49951721185545 -51 384956450;-2296776500045 -50 384956449;10975887441647 \
    -51 384955888;29371416865 -50 384955887;1274735427109 -48 384955762;-23294887942573 -51 38\
    4955759;-29190536172833 -51 384955756;-245381263725 -50 384955755;-959811264419 -51 384955\
    599;-20668702334935 -51 384955595;-7727746284431 -51 384955567;-20452382978381 -51 3849555\
    63;-764595393095 -50 384955558;9078093656363 -51 384955474;-22652523408545 -51 384955471;2\
    9414596109517 -51 384955468;2465779483901 -51 384955467;-7597115491931 -50 384955462;-3231\
    4184618167 -51 384955461;24233523030777 -51 384955459;9383689203461 -50 384955458;45281266\
    86261 -51 384955407;3213710031907 -49 384955403;9095569968449 -51 384955397;-113270066023 \
    -50 384955394;-10306409460513 -51 384954864;-26511266528615 -51 384954863;230561429605 -5\
    0 384954543;4150210775227 -50 384954534;-2981334175623 -49 384954450;16734330230473 -51 38\
    4954447;7362153604955 -50 384954444;8736101506469 -50 384954443;-5199619576885 -50 3849544\
    38;-558378943977 -47 384954437;5526996419083 -51 384954435;-1442103505027 -49 384954434;-4\
    361621010573 -50 384941586;-2347830174327 -47 384941584;22648071625217 -50 384941552;-1435\
    018859477 -50 384941551;2546654117685 -47 384941488;1023909533785 -51 384941487;9417566561\
    87 -50 384941485;-61194526078809 -51 384941426;-15110222170345 -50 384941424;-409451594115\
    27 -51 384941423;-6400198889777 -51 384941421;-7433465320739 -48 384941420;-244666155973 -\
    51 384941419;-876269363693 -49 384941392;-591503006527 -49 384941391;-11848678196877 -51 3\
    84941389;1913245835949 -51 384941387;-34530984646371 -51 384941264;-18360745992147 -51 384\
    941263;15677608359299 -51 384941261;382825773347 -46 384941259;8004427783799 -51 384941258\
    \x3b-16624325377371 -51 384941254;-34313093897953 -51 384941232;-5949290962911 -51 3849412\
    31;2815609388781 -49 384941229;33433182489459 -51 384941227;-2998509869675 -48 384941222;-\
    343063681441 -49 384941138;-30564424595771 -51 384941136;-19519720195183 -51 384941135;-16\
    558349003675 -50 384941133;-6090477265007 -48 384941132;-7842653589857 -50 384941131;-6227\
    406832835 -51 384941130;-13217434897971 -51 384941126;6021227905251 -50 384941125;13117381\
    457067 -51 384941123;-38523515355017 -51 384941122;1025943819093 -48 384941104;36043727215\
    19 -48 384941103;5545762522505 -50 384941101;-3446294674321 -51 384941099;-3029182059091 -\
    50 384941098;15543707381461 -50 384941094;-8927042552065 -49 384941093;12068681875821 -50 \
    384941090;11018452140245 -50 384941089;39103703255681 -51 384941072;14294703146961 -51 384\
    941071;-1156812670423 -48 384941069;-11611799095879 -49 384941067;-6783929104399 -51 38494\
    1066;-1535896770287 -51 384941062;2532857028723 -50 384941061;17810706375991 -51 384941058\
    \x3b10098250619063 -51 384941057;7967830685331 -51 384941056;12955604119579 -51 384939538;\
    -3042263462349 -51 384939536;4983641262041 -49 384939504;6929298831781 -50 384939503;-2334\
    812684807 -48 384939440;-1143914394755 -48 384939439;-4147224786859 -50 384939437;-2390313\
    2452199 -51 384939378;-2621653972997 -51 384939376;-18896703030251 -50 384939375;-12018431\
    926163 -51 384939373;15116791547303 -51 384939372;-44724287038711 -51 384939371;1001436465\
    2817 -51 384939216;-14256757654819 -51 384939215;-7634334939145 -50 384939213;-11286544713\
    945 -49 384939211;-14088937676711 -51 384939184;-5622477504261 -50 384939183;399000377521\
    3 -51 384939181;1797694534025 -49 384939179;11190873745315 -51 384939174;3542253101811 -4\
    7 384939090;1360200446583 -49 384939088;7711781450973 -50 384939087;-4781182269477 -50 384\
    939085;13156859363157 -51 384939084;-17547060968841 -51 384939083;5082348975119 -49 384939\
    078;7614957167087 -50 384939077"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 3004).take 444) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0976Slice006.rows).drop 444).take 444 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 444
    444 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0976Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0976Slice036.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1985).take 312) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0977Slice004.rows).drop 449).take 312 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 449 312 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0977Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0977Slice015.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 756
    (certificateNumeral% "256068274113955872324505835931973534803300134462966490766944552320963\
    8559884941125118553563305294917272527185276323215293760371482537635108986526130471557301\
    5704337180632478938667271450370080860677234381200776866560228677420614664046646786487420\
    805233079055076439548467239899328746013469354")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0976.rows.drop 3004).take 444)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0977.rows.drop 1985).take 312) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006
end
end
