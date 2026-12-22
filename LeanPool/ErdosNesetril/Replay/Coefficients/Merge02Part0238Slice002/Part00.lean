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

/-! Verify an ordered batch of coefficient merge pages. -/

@[expose] public section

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
