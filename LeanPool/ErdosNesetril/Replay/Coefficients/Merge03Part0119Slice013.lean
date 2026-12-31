/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0233
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0239
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0481Slice015
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0482Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0482Slice034
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0482Slice058
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0485Slice012
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0485Slice041
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0486Slice011
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0486Slice038
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0487Slice007
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0487Slice033
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0487Slice057
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0005Slice005
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0005Slice030

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge03Part0119Slice013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 7680).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 8192).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 8704).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 9216).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 9728).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "860742681652335 -51 2994345;938977390\
    74005 -51 2994341;149278404021781 -49 2994283;36017691747367 -47 2994281;329822832746787 -\
    51 2994280;-5617137119843 -49 2994277;398181050076915 -50 2994275;452996889199647 -51 2994\
    251;969892462336843 -51 2994249;1167251427429327 -51 2994248;40577078316443 -50 2994246;-3\
    33545297652185 -51 2994245;316082339121565 -51 2994243;43272877312323 -49 2994242;69258932\
    9821 -44 2992299;-453249204647347 -51 2992297;341228713134843 -51 2992293;-2692239281111 -\
    48 2992235;162385731629483 -50 2992233;1730504345965 -48 2992229;-8643817155239 -51 299217\
    1;-317374408862279 -51 2992169;35308051795943 -50 2992168;-50833866972689 -51 2992166;-317\
    0856339111 -51 2992165;-1538009567279 -47 2992163;-87269274540943 -51 2992161;290969724088\
    475 -50 2943339;390981800139667 -51 2943243;48732447717873 -48 2943241;-38889034904645 -4\
    8 2943240;140283542639957 -50 2943147;37791609701829 -50 2943144;-63691272784897 -50 29430\
    83;66052422578213 -49 2943081;-93593978048695 -51 2943080;63890070629619 -51 2943077;76879\
    2031037 -48 2943076;-163712809271857 -51 2943075;-100953418679899 -50 2943019;546037941784\
    75 -51 2943016;130597168749725 -51 2943013;-26467925016757 -51 2943011;-245040904251497 -5\
    1 2943009;-7544777246201 -51 2930987;136755433607961 -49 2930985;-12129364376195 -50 29309\
    55;-104317966091527 -50 2930953;350160228079153 -51 2930952;5755635603625 -48 2930859;-149\
    20580591457 -47 2930857;147564402440991 -50 2930856;63940492902887 -49 2930853;12053022678\
    7 -46 2930795;-29970700136341 -50 2930793;72094988886211 -49 2930792;309317887240831 -51 2\
    930789;435995639065173 -51 2930787;-10518248976747 -51 2930731;29916625622005 -49 2930729;\
    190620008305175 -51 2930728;249175022778605 -49 2930725;721417074153 -50 2930723;101442089\
    2050159 -52 2930722;-36206943873045 -49 2930721;80407448935523 -50 2927979;35818139607896\
    7 -51 2927915;-50076170372321 -51 2927913;132926154636701 -51 2927883;66447228793335 -51 2\
    927881;42431291493695 -51 2927787;36419051719 -43 2927785;28205696934247 -51 2927784;71147\
    198808853 -51 2927723;6340805561481 -49 2927721;23006480283817 -50 2927717;13154445346812\
    1 -50 2927659;120969033469721 -51 2927657;65114176809163 -51 2927656;9104051321519 -49 292\
    7653;63721172868469 -51 2927651;116609279455845 -51 2927649;50872824266481 -49 2927627;638\
    5283102391 -48 2927625;9412938124135 -49 2927624;4120075103901 -47 2927621;6709701271377 -\
    50 2927619;52640154895005 -51 2927617;13067166190565 -51 2927616;-74221947136543 -51 29269\
    55;-117697448517711 -50 2926891;-60490023569187 -51 2926889;-30948518807687 -51 2926859;-5\
    5626725583401 -51 2926857;3780705908583 -48 2926856;103648611221537 -51 2926763;-126873846\
    096933 -50 2926761;-36515928423265 -50 2926760;-273731046057323 -51 2926699;204124799439 -\
    43 2926697;-152692048935415 -50 2926696;-162948191934919 -50 2926693;-43578337520621 -50 2\
    926691;16851913805395 -51 2926635;81446458458539 -49 2926633;64723502834975 -51 2926632;13\
    3427470674619 -51 2926629;-8271015252933 -51 2926627;-96091941065081 -49 2926625;352527480\
    66215 -51 2615563;-11036327551421 -50 2615560;48105656098221 -51 2615531;13680843424399 -4\
    8 2615528;-61690766349991 -51 2615527;23578955561141 -51 2615496;93576613683459 -51 261549\
    5;37361366759139 -51 2615435;122385690087467 -50 2615432;-140928072298559 -51 2615431;4458\
    1215318009 -51 2615430;-40314978616953 -48 2615429;5046964313361 -48 2615428;-441852898449\
    53 -51 2615403;-15301101184941 -51 2615400;775383533463 -45 2615399;2493819800533 -50 2615\
    398;-175364259820049 -51 2615396;52888829928965 -51 2615395;991845236127 -47 2615336;-1688\
    096700511 -51 2615335;39419482178303 -51 2615332;-17482232078605 -50 2615331;-317772399153\
    7 -51 2613515;2606455203945 -48 2613512;5191086583713 -51 2613451;20206721039695 -51 26134\
    48;183495439309185 -50 2613447;25163570497181 -51 2613446;9106605743667 -48 2613387;-20711\
    5384068361 -51 2613384;-173783268424539 -50 2613382;428567273246705 -51 2613381;-227234596\
    5755 -48 2613380;-11320344903889 -51 2613355;-9063525873105 -50 2613352;-4592154349673 -4\
    9 2613350;4153108197187 -51 2613348;3726058039771 -51 2613347;-5258224656721 -49 2611467;-\
    96292078242499 -51 2611464;-7098359264501 -51 2611403;78890722626151 -50 2611400;-49706721\
    187749 -51 2611399;23663565079323 -49 2611398;11024240202307 -49 2611339;-56987815475715 -\
    51 2611336;-59836440615753 -51 2611334;-47894673022299 -49 2611333;65217710921751 -51 2611\
    332;2888654369121 -50 2611243;20471309096157 -49 2611240;-21614757390103 -49 2611239;60896\
    111274425 -50 2611238;38309035884855 -51 2611236;-6721630368735 -50 2611234;4089915408277 \
    -47 2611233;588806936075 -44 2607371;70048448126281 -50 2607368;5309201612253 -48 2607336;\
    6284313829173 -51 2607307;18012225042071 -51 2607304;34965433195763 -51 2607303;6548268214\
    13 -47 2607302;2800597687105 -47 2607243;6346026028861 -51 2607240;42032449471847 -50 2607\
    239;35093961129867 -51 2607238;342686473230669 -51 2607237;-44206801450673 -50 2607236;335\
    8677557361 -49 2607147;58322074121115 -51 2607144;-1724904965939 -51 2607143;2700697697042\
    5 -51 2607142;22565338147855 -50 2607140;-22884969678925 -51 2607137;24682660338445 -50 24\
    86539;-239055417811827 -51 2486536;546415222698025 -51 2486472;-228766126871547 -50 248647\
    0;126895955939905 -51 2486408;531899917698247 -50 2486406;-240857895033089 -50 2486405;300\
    645638425609 -51 2486404;-115895444664739 -50 2486347;-98627912596433 -51 2486344;28061382\
    9888729 -50 2486342;-162086440829327 -51 2486340;-13712846602569 -49 2486339;-221083886584\
    361 -51 2486338;9827171827651 -49 2480395;194305783288619 -51 2480392;4145371206685 -51 24\
    80331;-5923344743425 -50 2480328;126418167336649 -51 2480326;44919012262405 -50 2480267;40\
    359120284899 -51 2480264;21397746604867 -48 2480262;258342168347117 -51 2480261;-194612854\
    1767 -49 2480260;4741577795655 -49 2480200;7922771301191 -51 2480198;23630509149443 -48 24\
    80196;5110787137513 -47 2480171;39840050513065 -51 2480168;142467690201695 -51 2480166;204\
    359340993153 -51 2480164;31256799225125 -50 2480162;184706520984287 -51 2480161;1129360462\
    4213 -48 2478443;5115478021865 -50 2478347;160992130787889 -52 2478344;92525223742529 -51 \
    2478283;113888799063583 -51 2478280;232068258985445 -52 2478278;2517086024261 -48 2478219;\
    153097190689283 -50 2478216;-38627142728257 -50 2478214;417813697495291 -51 2478213;-23451\
    138835339 -51 2478212;-88514967764423 -51 2478155;-65128223112187 -50 2478152;560560608138\
    65 -50 2478150;-564501693535 -43 2478148;85736588078183 -50 2478146;-43529142431355 -51 24\
    75371;-34638174690457 -51 2475275;194342493023203 -51 2475211;-5987552423089 -50 2475208;1\
    4003225348671 -48 2475206;733846604036109 -51 2475147;25614300972237 -51 2475144;189924798\
    699583 -51 2475142;-35194885056983 -51 2475141;-54461551739603 -50 2475140;64078326772127 \
    -49 2475019;62646410043141 -50 2475016;53581618381507 -51 2475014;78323403429611 -51 24750\
    12;-44018180915473 -50 2475008;159250419077737 -51 2411787;361442204570597 -51 2411784;263\
    993854251299 -51 2411656;12887109679515 -48 2411653;63127624342107 -51 2411531;74181261723\
    349 -51 2411528;-79076829106041 -51 2411524;-13060144571239 -51 2411521;81863918463005 -5\
    0 2411520;-122869111270707 -50 1030313;2519835689610975 -52 1030309;746726638708537 -51 10\
    30185;668427450523411 -51 1030183;125840698519137 -51 1030182;46927591218693 -51 1030181;1\
    19000893564693 -48 1030178;112389953913047 -49 1030177;-37176840340823 -47 514312;27680932\
    560215 -47 514248;-254253205497689 -51 514247;-320443080548233 -51 514246;56693514760287 -\
    48 514184;-149221007808841 -49 514182;-619976476624611 -50 514181;-27993346558807 -51 5141\
    80;245156104783467 -51 514088;-333504849993411 -51 514087;-121170367508477 -51 514086;-139\
    968859981705 -51 514084;-67772959110195 -50 514082;-190083326927645 -50 514081;-1944046366\
    92765 -51 510087;155065986829613 -50 510085;-275917945189 -47 510084;-208836016355265 -51 \
    509991;-11576860115337 -51 509990;-35029193610329 -51 509988;-55034630887281 -51 509985;12\
    1833157858295 -50 256231;-136476904359015 -51 256199;123952508003733 -50 256198;-836341251\
    21115 -50 256103;27644590136107 -49 256102;853997201236301 -52 256100;63940492902887 -49 2\
    56099;-842052970463 -46 256039;23802204812743 -49 256038;116437144384449 -51 256035;262030\
    682608759 -51 256033;-11449894327749 -52 27034790381224448;12951028656363 -52 270347903812\
    23944;4943471966107 -52 27034790379126848;24892276089287 -52 27034790043582528;-8485306173\
    291 -52 27034790043582472;-2447025977665 -52 27034790041485320;13128048387987 -52 27034790\
    033096712;5412782865015 -50 27034789848547840;-6950711483755 -51 27034789848547336;2172329\
    0368535 -52 27034789842256384;7880765699133 -51 27034789842255936;3262309063679 -50 270347\
    89842255880;11698018991159 -52 27034789840159232;4935311706033 -52 27034789840158728;77078\
    2107337 -52 27034789835964480;5686498501995 -52 27034789835964424;3436043823277 -51 270347\
    89833867776;26350302794881 -52 27034789833867272;6886869704713 -52 27034789831770624;28430\
    10429969 -51 27034789831770120;7795750882565 -51 27034789827575872;-7791195336377 -52 2703\
    4789827575816;1023747802201 -49 27034789825479168;1467191184753 -49 27034789825478664;-296\
    37646697 -52 27034789775147072;-3804842411103 -52 27034789775147016;-2728562260439 -52 270\
    34789764661256;2131260061913 -52 27034789758370304;-8156158418539 -51 27034789758369800;-7\
    437826857901 -52 27034788233740800;8550654511813 -52 27034788233740296;5837852941033 -50 2\
    7034788231643200;771227499815 -51 27034787896098880;1264870784799 -50 27034787896098824;69\
    21629940855 -52 27034787894001672;-4275502234471 -52 27034787885613064;-2514655496533 -49 \
    27034787701064192;-2775961234827 -50 27034787701063688;13577517448431 -52 2703478769477273\
    6;550674190311 -48 27034787694772288;-2799619308797 -52 27034787694772232;1986257082757 -5\
    0 27034787692675584;3207183818169 -51 27034787692675080;16687660930413 -52 270347876884808\
    32;-483146485569 -49 27034787688480776;550593614007 -51 27034787686384128;5224297158291 -5\
    1 27034787686383624;-3578196086121 -51 27034787684286976;6257036554697 -51 270347876842864\
    72;-104769838973 -46 27034787680092224;910721782967 -50 27034787680092168;-4585525225103 -\
    52 27034787677995520;-300865044117 -52 27034787677995016;4339551933273 -51 270345155746202\
    24;-5844939300781 -51 27034515574620168;2409665587357 -49 27034515570426368;1262033407873\
    1 -52 27034515570425864;-21891655510093 -52 27034515503317504;1695046908141 -50 2703451550\
    3317056;1769076199215 -50 27034515503317000;4860723994313 -51 27034515501219904;3432951290\
    9745 -52 27034515436208640;-13457539220401 -52 27034515436208192;11167663691623 -51 270345\
    15436208136;11064054698537 -52 27034515434111040;2255533199489 -52 27034515434110984;61667\
    24222699 -52 27034515432013888;6537273752569 -51 27034515239076352;-9388984234145 -52 2703\
    4515239075904;-3289788267253 -51 27034515239075848;-907418131591 -50 27034515234882048;662\
    5766380183 -52 27034515234881600;3718200263899 -52 27034515234881544;803913445393 -48 2703\
    4515232784896;4948934303803 -52 27034515232784448;8461221067063 -51 27034515232784392;1989\
    451150499 -51 27034515230687744;-4362384248853 -51 27034515230687296;1200019052925 -49 270\
    34515226492992;6286396157229 -51 27034515224396288;1931119436201 -52 27034515224395840;-19\
    79375353559 -50 27034515167773184;-38843246064895 -52 27034515167772736;23793728157313 -5\
    2 27034515167772680;3377613840329 -51 27034515165675584;1798823199477 -52 2703451516567552\
    8;11092940209931 -52 27034515163578432;-3896706047291 -52 27034515163578376;22728291331 -4\
    8 27034515157287424;11966627596173 -52 27034515157286976;-12792408118881 -52 2703451515728\
    6920;17443831867697 -52 27034515155189824;3068882375841 -51 27034515155189768;190517681461\
    77 -52 27034515100664320;7467115964403 -52 27034515100663872;-5040847304739 -52 2703451510\
    0663816;-8124067658721 -51 27034515098566720;5643834742125 -52 27034515098566664;678820474\
    4245 -52 27034515096469568;5225232587 -42 27034515096469512;-16713731897029 -52 2703451509\
    0178560;5686498501995 -52 27034515090178112;-278741478791 -51 27034515090178056;-379074251\
    01 -47 27034515088080960;3687859748541 -51 27034515088080904;-2093365235413 -50 2703451508\
    5983808;2020565489443 -51 27034515085983752;6125519652293 -52 27034514970640896;-534732867\
    7865 -51 27034514970640448;6502264317063 -52 27034514970640392;-5867982580987 -52 27034514\
    966446592;-947251162597 -52 27034514966446144;1845599870475 -52 27034514966446088;-2163472\
    959773 -51 27034514964349440;7747363868259 -51 27034514964348992;496309771193 -52 27034514\
    964348936;21290539550757 -52 27034514962252288;-6759023225647 -51 27034514962251840;-72297\
    61012019 -52 27034514962251784;9939618247709 -52 27034514958057984;3677188234201 -50 27034\
    514958057536;-25793342956617 -52 27034514958057480;1156242582823 -51 27034514955960832;313\
    31021855931 -52 27034514955960384;-139884994321 -48 27034514955960328;4455724480687 -51 27\
    034514953863680;10551404387779 -52 27034514953863232;2055810323525 -49 27034514953863176;-\
    141885412131 -49 27034514951766528;-15190316775787 -51 27034514951766080;-7392190515823 -5\
    2 27034514951766024;827850059523 -48 27034514949668928;-5938555813203 -52 2703451494966887\
    2;1412076423441 -52 27034514947572224;1467191184753 -49 27034514947571776;15607260041123 -\
    52 27034514947571720;211797103211 -47 27034514899337728;-6977769866373 -51 270345148993372\
    80;1997383502041 -52 27034514899337224;-18099610484279 -52 27034514897240128;443825714231 \
    -47 27034514897240072;-939273993635 -52 27034514895142976;-6987563298487 -51 2703451488885\
    1968;939114071131 -51 27034514888851520;-1187825538909 -50 27034514886754368;-359329230504\
    5 -52 27034514886754312;24211831457 -48 27034514884657216;-36271296855 -46 270345148846571\
    60;-620682092487 -50 27034514880463360;-12287925249499 -52 27034514880462912;588896160774\
    1 -52 27034514880462856;-8025852983915 -52 27034513427136576;-63870865909 -45 270345134271\
    36520;-2840501135297 -51 27034513422942720;4007745396907 -52 27034513422942216;-8227834196\
    833 -52 27034513355833856;913662841617 -50 27034513355833408;-1470106543051 -52 2703451335\
    5833352;19557974207743 -51 27034513353736256;11495440533089 -52 27034513288724992;-8027377\
    50827 -52 27034513288724544;-5319348313627 -52 27034513288724488;14358759408745 -52 270345\
    13286627392;22616502967 -50 27034513286627336;-3891817178279 -51 27034513284530240;-928419\
    8244275 -51 27034513091592704;1334176368367 -52 27034513091592256;12843441109363 -52 27034\
    513091592200;14208635704907 -52 27034513087398400;10342355421651 -52 27034513087397952;-24\
    9126925709 -46 27034513087397896;10461309447 -45 27034513085301248;-1697009096633 -50 2703\
    4513085300800;-3786021210003 -50 27034513085300744;-4675885065739 -51 27034513083204096;-3\
    25211225745 -51 27034513083203648;-17901927420239 -52 27034513079009344;-10079672168027 -5\
    2 27034513076912640;-101749096211 -48 27034513076912192;5341366327669 -52 2703451302028953\
    6;-5837021287411 -51 27034513020289088;-3518167477187 -51 27034513020289032;2490380845147\
    3 -52 27034513018191936;-3250512604379 -51 27034513018191880;9492273615573 -52 27034513016\
    094784;-64680927245 -50 27034513016094728;587924008481 -51 27034513009803776;654452151571\
    3 -52 27034513009803328;-5350760424289 -52 27034513009803272;415652307709 -52 270345130077\
    06176;5540418570795 -52 27034513007706120;-1202234751645 -51 27034512953180672;36055863611\
    7 -52 27034512953180224;-8108809913527 -51 27034512953180168;-10541296315461 -52 270345129\
    51083072;10618599444763 -52 27034512951083016;-6927133900813 -52 27034512948985920;-827308\
    690683 -52 27034512948985864;-573941677067 -50 27034512942694912;-483146485569 -49 2703451\
    2942694464;-1491083327995 -50 27034512942694408;-3142399902061 -51 27034512940597312;-4958\
    100877185 -52 27034512940597256;-2197392420989 -52 27034512938500160;5938448790331 -52 270\
    34512938500104;-26374809941397 -52 27034512823157248;3180726062787 -50 27034512823156800;3\
    969189565857 -52 27034512823156744;19785506518011 -52 27034512818962944;-726886352521 -49 \
    27034512818962496;-33842967608633 -52 27034512818962440;3421521604463 -50 2703451281686579\
    2;-25567978919 -51 27034512816865344;-7353195936509 -52 27034512816865288"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 10240).take 298) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows).drop 0).take 298 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 298 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 10240).take 298)
      (EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.take 214) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "13585776838801 -52 27034512814768640;\
    170393702483 -46 27034512814768192;-27826021667017 -52 27034512814768136;1103738309099 -5\
    0 27034512810574336;1280508047891 -49 27034512810573888;7385581426599 -52 2703451281057383\
    2;6027717416917 -52 27034512808477184;951222415769 -49 27034512808476736;597105420769 -51 \
    27034512808476680;-18331414359737 -52 27034512806380032;16336957443793 -52 270345128063795\
    84;-6921054558123 -52 27034512806379528;-165734201781 -49 27034512804282880;-120503262337\
    7 -50 27034512804282432;7030950995317 -51 27034512804282376;-8720018608359 -52 27034512802\
    185280;-5509636571767 -52 27034512802185224;-4140550364059 -52 27034512800088576;-30086504\
    4117 -52 27034512800088128;-2053052269457 -52 27034512800088072;-3067721374169 -52 2703450\
    6917577216;-806203716545 -52 27034506917576768;-22253329118283 -52 27034506913382912;-1713\
    808706689 -52 27034506913382408;13067644767401 -52 27034506911285760;199931680201 -46 2703\
    4506911285312;-12383326885323 -51 27034506582032896;2963869684487 -52 27034506582032448;46\
    62583903445 -51 27034506582032392;1281407018219 -49 27034506577838592;-2992534303377 -51 2\
    7034506577838144;-664132237977 -48 27034506577838088;-9232499578857 -52 27034506575741440;\
    5612771939747 -52 27034506575740992;-8575891238867 -52 27034506575740936;6530095702611 -5\
    2 27034506573644288;3281576688205 -51 27034506573643784;1095414122691 -49 2703450656525568\
    0;1397493756551 -51 27034506565255176;-139067234761 -49 27034506514924032;822683658123 -4\
    8 27034506514923528;-15683850124833 -52 27034506510729728;-7356997167521 -50 2703450651072\
    9224;-79057613517 -46 27034506508632576;27725384886291 -52 27034506508632072;-60849743203 \
    -45 27034506506535424;-1835602715395 -52 27034506506534920;-8054320125289 -52 270345064981\
    46816;-11318667230605 -52 27034506498146312;912205667193 -51 27034506496049664;-4683761005\
    975 -50 27034506496049160;-1096975998491 -51 27034506380706304;-15846040859271 -52 2703450\
    6380705856;206146513625 -49 27034506380705800;-3486431814345 -50 27034506376512000;4290866\
    056541 -50 27034506376511552;1258076554215 -51 27034506376511496;2789833098091 -52 2703450\
    6374414848;419689683645 -51 27034506374414400;-8835626481135 -52 27034506374414344;6706976\
    684583 -51 27034506372317696;-7018418658867 -51 27034506372317248;325136266629 -48 2703450\
    6372317192;407969002641 -48 27034506368123392;24744617184507 -52 27034506368122944;2596959\
    266153 -52 27034506366026240;1210684746133 -52 27034506366025736;11405229714237 -52 270345\
    06363929088;-2325816222879 -50 27034506363928584;819659608351 -50 27034506361831936;368091\
    4988883 -50 27034506361831432;-192638926725 -50 27034506357637632;-11988980290143 -52 2703\
    4506357637128;-3839769778845 -52 27034506313597440;1216055540259 -52 27034506313596936;277\
    6994712903 -52 27034506307305984;1881472937321 -51 27034506307305536;3495953243697 -51 270\
    34506307305480;1686972767467 -52 27034506296820224;-3359136739285 -51 27034506296819720;98\
    1430982183 -51 27034506294723072;-3275546223821 -51 27034506294722568;1158049248211 -51 27\
    034506290528768;-8779695133979 -52 27034506290528264;-2793967215017 -51 27034504770093568;\
    2237929210147 -52 27034504770093120;3808987535641 -51 27034504765899264;-18819615669823 -5\
    2 27034504765898760;-3041679231677 -51 27034504763802112;-446967322989 -49 270345047638016\
    64;-36526258162421 -52 27034504434549248;-1141418109891 -52 27034504434548800;110314035161\
    95 -52 27034504434548744;3121744070319 -52 27034504430354944;-1670996475359 -50 2703450443\
    0354496;3829235415499 -51 27034504430354440;18038597905817 -52 27034504428257792;-11824086\
    073347 -52 27034504428257344;-31050702183059 -52 27034504428257288;3798666056385 -51 27034\
    504426160640;-1986060594493 -51 27034504426160136;-41049807921 -50 27034504417772032;15323\
    474846237 -52 27034504417771528;-3076391733911 -51 27034504367440384;-7203378265733 -52 27\
    034504367439880;5975906581583 -52 27034504363246080;-608419875707 -48 27034504363245576;88\
    225619399 -52 27034504361148928;3901085302551 -50 27034504361148424;-3335176914055 -50 270\
    34504359051776;5920348038593 -52 27034504359051272;-3943572910671 -51 27034504350663168;-6\
    587570336693 -51 27034504350662664;-1422884030939 -52 27034504348566016;13658413790937 -5\
    2 27034504348565512;-1433181320323 -49 27034504233222656;14865668369223 -52 27034504233222\
    208;4450892704065 -50 27034504233222152;-1300545443051 -50 27034504229028352;502959425727\
    7 -51 27034504229027904;10495453094439 -52 27034504229027848;2258980432173 -50 27034504226\
    931200;-3847902119125 -52 27034504226930752;-344496956113 -52 27034504226930696;1374065471\
    123 -51 27034504224834048;4511773633181 -51 27034504224833600;3170565768309 -50 2703450422\
    4833544;-34895315429 -48 27034504220639744;-3285459822419 -51 27034504220639296;-104154848\
    10779 -52 27034504218542592;-3441239572971 -51 27034504218542088;-154974133103 -46 2703450\
    4216445440;5725365528413 -51 27034504216444936;-13090370182043 -52 27034504214348288;-2712\
    889659903 -52 27034504214347784;-31391012025 -45 27034504210153984;-1127147503565 -52 2703\
    4504210153480;997974324773 -49 27034497987904000;-12394951976403 -51 27034497987903552;121\
    07623278427 -52 27034497983709248;6166724222699 -52 27034497975320640;2172745720445 -51 27\
    034497782415360;-246242919881 -47 27034497782386688;-95953847619 -48 27034497782383104;-70\
    1858580065 -48 27034497782382656;1806583336867 -50 27034497778188352;-5587247517285 -51 27\
    034497774026752;-3685360518565 -51 27034497773998080;1989451150499 -51 27034497773994496;-\
    4362384248853 -51 27034497773994048;5749933519397 -52 27034497769832448;2490359530525 -51 \
    27034497769803776;1200019052925 -49 27034497769799744;6286396157229 -51 27034497767703040;\
    1931119436201 -52 27034497767702592;-4088382827183 -51 27034497719472128;792193433753 -49 \
    27034497719468544;-7989999471257 -52 27034497719468096;-8839981421473 -52 2703449771737094\
    4;-6447346270287 -52 27034497706917888;-6170841023799 -52 27034497706889216;-939273993635 \
    -52 27034497706885184;4835100161483 -51 27034497700626432;4682130642055 -52 27034497700597\
    760;-6987563298487 -51 27034497700594176;939114071131 -51 27034497700593728;4777976022519 \
    -52 27034497698500608;6220743053825 -51 27034378269884424;4339551933273 -51 27034378068558\
    336;-2541881324039 -51 27034378068557888;11607713364545 -52 27034378068557832;-39944149120\
    57 -52 27034378064364032;-41203679179 -43 27034378064363528;2409665587357 -49 270343780622\
    66880;1077694236979 -48 27034378062266432;4955176296855 -52 27034378062266376;-30718669421\
    07 -52 27034378001449472;-5613503011373 -51 27034378001448968;9924784677397 -51 2703437799\
    5158016;4464775399149 -49 27034377995157568;-2037227263295 -50 27034377995157512;-15232460\
    75805 -52 27034377800122880;-25702743375387 -52 27034377800122376;-2300942053125 -51 27034\
    377793831424;-10985991675757 -52 27034377793830976;3337248981483 -52 27034377793830920;-10\
    00133110459 -50 27034377785442312;-3988427054273 -50 27034377733014016;17492639384489 -51 \
    27034377733013512;-317580513195 -52 27034377726722560;12652860990395 -52 27034377726722112\
    \x3b27552067309469 -52 27034377726722056;1432342909169 -52 27034377724625408;-15851174451\
    7 -52 27034377724624904;-1352712686501 -50 27034377718333952;-12792408118881 -52 270343777\
    18333448;2157891739855 -51 27034377716236800;200184149999 -51 27034377716236296;7467115964\
    403 -52 27034377598796288;3399634107465 -50 27034377598795840;8097858256103 -51 2703437759\
    8795784;-14550580503615 -52 27034377594601984;-1872902793595 -52 27034377594601536;-282236\
    6642309 -52 27034377594601480;19051768146177 -52 27034377592504832;-17643688742727 -52 270\
    34377592504384;-14024469673757 -52 27034377592504328;11531211464131 -52 27034377590407680;\
    845500002357 -52 27034377590407232;-2897567247931 -52 27034377590407176;-62476167321 -52 2\
    7034377584116224;-2238340448743 -50 27034377584115776;-44676200362255 -52 2703437758411572\
    0;3652345924609 -52 27034377582019072;25351936426837 -52 27034377582018624;16414920890895 \
    -52 27034377582018568;-22589438215197 -52 27034377579921920;-2623866720233 -50 27034377579\
    921416;-2093365235413 -50 27034377577824768;6003752694109 -51 27034377577824320;3888467072\
    89 -47 27034377577824264;-2636654833857 -51 27034377531687424;485101874583 -51 27034377531\
    686920;-8289548725645 -51 27034377525395968;3882195395077 -51 27034377525395520;3099049352\
    053 -51 27034377525395464;8451142764401 -51 27034377523298816;13312317257923 -52 270343775\
    23298312;-10309536000305 -52 27034377517007360;-16052014535 -49 27034377517006856;20245792\
    56661 -52 27034377514910208;16680746281985 -52 27034377514909704;-1740492054905 -51 270343\
    77510715904;6261931407477 -52 27034377510715456;-3017542799755 -50 27034377510715400;-6777\
    905994167 -52 27034377508618752;15607260041123 -52 27034377508618248;-1080348925193 -51 27\
    034377464578560;268001717149 -52 27034377464578056;-8790031583381 -52 27034377458287104;26\
    30167760699 -51 27034377458286656;24387071377973 -52 27034377458286600;-1843443722881 -52 \
    27034377449897992;-2022739895197 -52 27034377447801344;-14214338530415 -52 270343774478008\
    40;4411780890891 -52 27034377443607040;-4905798431577 -50 27034377443606592;-445274707248\
    1 -52 27034377443606536;-4613988431861 -52 27034377441509888;7737862434687 -51 27034377441\
    509384;5522073771651 -51 27034376122400776;-984089653025 -50 27034375853965824;14398777237\
    863 -52 27034375853965320;-5074664726943 -52 27034375585562624;-18694301854645 -52 2703437\
    5585530368;1226660439169 -49 27034375585529864;901623735967 -50 27034375577141760;64636251\
    96177 -51 27034375577141256;2941170274339 -51 27034375570850304;-5350760424289 -52 2703437\
    5570849800;1172788635545 -50 27034375568753152;-12282419397419 -52 27034375568752648;-8025\
    852983915 -52 27034375451344896;360558636117 -52 27034375451312640;1410419822963 -50 27034\
    375451312192;-996910655067 -50 27034375451312136;3206748821477 -52 27034375447118336;13971\
    944386911 -52 27034375447117832;-1202234751645 -51 27034375445021184;3234568999755 -50 270\
    34375445020736;-955894324895 -48 27034375445020680;15777807864007 -52 27034375442956288;11\
    671045078497 -52 27034375442924032;1149468036855 -51 27034375442923584;28274279154271 -52 \
    27034375442923528;6929053227203 -51 27034375436664832;160704426163 -47 27034375436632576;-\
    3561648811087 -52 27034375436632128;-11713764018235 -52 27034375436632072;10881308677453 -\
    52 27034375434567680;-2461915469723 -52 27034375434535424;-52677451609193 -52 270343754345\
    34976;-22516891250507 -51 27034375434534920;1233120968015 -52 27034375432470528;-264469300\
    793 -47 27034375432438272;-2931784246291 -49 27034375432437768;-2840501135297 -51 27034375\
    430373376;-2197392420989 -52 27034375430341120;-5488381386221 -51 27034375430340672;-43837\
    560683 -44 27034375430340616;1313838438987 -49 27034375384203776;-10627075368297 -52 27034\
    375384203272;2385885900045 -52 27034375375815168;-5591100141049 -52 27034375375814664;1389\
    450132127 -52 27034375367458816;-11175022187495 -52 27034375367426560;14825296641157 -52 2\
    7034375367426056;9364017368733 -51 27034375363264512;-3340622528335 -52 27034375363232256;\
    6082386483599 -51 27034375363231808;-2826929085967 -48 27034375363231752;111243715261 -50 \
    27034375361135104;-2053052269457 -52 27034375361134600;15338128297067 -52 2703437397491712\
    8;-18492560575725 -52 27034373773590592;9508545986481 -52 27034373773590536;1510910937319\
    1 -51 27034373769396232;1053276755091 -52 27034373767299136;861911979845 -49 2703437376729\
    9080;1735559496691 -50 27034373706481672;6074927681539 -52 27034373700190272;-754455464958\
    1 -52 27034373700190216;-6612635244085 -51 27034373505155080;5875314081577 -51 27034373498\
    863680;-569292180939 -52 27034373498863624;2186977811829 -51 27034373490475016;50335467261\
    45 -51 27034373438046216;-8163852653727 -52 27034373431754816;-27827161654443 -52 27034373\
    431754760;13130498269867 -52 27034373429657608;766729271705 -49 27034373421269000;-1599731\
    598871 -52 27034373303828544;4480928850103 -51 27034373303828488;-13938220917659 -52 27034\
    373299634240;-2223329169947 -52 27034373299634184;-6096247562333 -52 27034373297537088;-11\
    52322757033 -49 27034373297537032;-30465156525 -44 27034373295439936;-343329386665 -51 270\
    34373295439880;-763430768923 -50 27034373289148480;-5948236427317 -52 27034373289148424;10\
    420861397417 -52 27034373287051328;-1732708463901 -49 27034373287051272;2277467237849 -51 \
    27034373284954120;343676628427 -52 27034373282857024;-3367861811945 -52 27034373282856968;\
    11710529245489 -52 27034373169610760;-2034388179279 -48 27034373163319360;-6868656733 -52 \
    27034373163319304;-5776387157351 -52 27034373154930696;-509966071141 -50 27034373152833544\
    \x3b211492770649 -52 27034373148639296;486971145163 -49 27034373148639240;9487311568211 -5\
    1 27034371827433480;4175842385463 -49 27034371558998024;-20278764613593 -51 27034371290562\
    568;6389647050823 -51 27034371282173960;-3020392583733 -51 27034371273785352;1600605481508\
    5 -51 27034371156344896;-18772979372963 -51 27034371156344840;2531872702109 -50 2703437115\
    2150536;9432031069839 -51 27034371150053440;4091559330383 -51 27034371150053384;-101267304\
    14781 -52 27034371147956288;-33753440726661 -52 27034371147956232;5915631303133 -51 270343\
    71141664832;117621446253 -51 27034371141664776;-2672382788035 -51 27034371139567680;-19695\
    29489545 -48 27034371139567624;-12505904897881 -51 27034371137470472;-2475152971621 -49 27\
    034371135373376;-2722667770053 -49 27034371135373320;-12892154998245 -52 27034360821580288\
    \x3b2963869684487 -52 27034360821579840;3315974842083 -52 27034360813195264;1018642761217 \
    -49 27034360813191169;8615195900929 -52 27034360553177088;-2992534303377 -51 2703436055314\
    8416;-11874498772401 -52 27034360553144832;4662583903445 -51 27034360553144384;-1055557474\
    413 -52 27034360548950528;-8575891238867 -52 27034360548950080;-815665920397 -51 270343605\
    44759808;6530095702611 -52 27034360544756224;3281576688205 -51 27034360544755776;125185616\
    3061 -48 27034360544755713;12946138561063 -52 27034360536371200;1095414122691 -49 27034360\
    536367616;1397493756551 -51 27034360536367168;6080131640897 -52 27034360536367105;-1390672\
    34761 -49 27034360418927104;16911090795257 -52 27034360418926656;16287031888437 -52 270343\
    60418926600;-163096787 -51 27034360414765056;-7018418658867 -51 27034360414736384;-7905761\
    3517 -46 27034360414732800;3772584464785 -50 27034360414732352;7549636699945 -51 270343604\
    14732296;10156677874409 -52 27034360410570752;-40369134363199 -52 27034360410542080;-60849\
    743203 -45 27034360410538496;-1835602715395 -52 27034360410538048;-380491731683 -46 270343\
    60410537985;407969002641 -48 27034360404247040;32885216282621 -52 27034360404246592;-80195\
    33083131 -51 27034360404246529;-12611771653997 -52 27034360402182144;10354738541569 -51 27\
    034360402153472;-8054320125289 -52 27034360402149888;-11318667230605 -52 27034360402149440\
    \x3b5738843592957 -52 27034360402149377;6141702778253 -52 27034360397959168;912205667193 -\
    51 27034360397955584;-4683761005975 -50 27034360397955136;-3402826088483 -51 2703436039795\
    5073;-12350629871391 -52 27034360343461888;-7584120169039 -52 27034360343433216;3353569890\
    685 -50 27034360343429632;325136266629 -48 27034360343429184;9541863476703 -52 27034360343\
    429121;-377675404891 -51 27034360335073280;-1574591021203 -49 27034360335044608;1140522971\
    4237 -52 27034360335041024;-2325816222879 -50 27034360335040576;-862063379247 -51 27034360\
    335040513;2596959266153 -52 27034360330878976;-2903106647491 -52 27034360330850304;8196596\
    08351 -50 27034360330846720;3680914988883 -50 27034360330846272;-4739487085443 -52 2703436\
    0330846209;-192638926725 -50 27034360328749568;-11988980290143 -52 27034360328749120;-2044\
    235526111 -50 27034360284741632;5612771939747 -52 27034360284712960;-3839769778845 -52 270\
    34360284709376;-6336398082771 -51 27034360284708928;-938120867905 -51 27034360284708872;16\
    36060244823 -52 27034360280547328;-664132237977 -48 27034360280518656;215503525311 -51 270\
    34360280515072;8077496921997 -52 27034360280514624;24015634833295 -52 27034360280514568;23\
    45987662281 -52 27034360278417920;-1039438911 -48 27034360278417472;-10248970252195 -51 27\
    034360278417409;-3067721374169 -52 27034360276353024;-17344183131523 -52 27034360276324352\
    \x3b-7698894227369 -52 27034360276320257;-15683850124833 -52 27034360270061568;-1562384551\
    181 -49 27034360270032896;-9065143937281 -52 27034360270028864;-1384904717689 -51 27034360\
    270028808;-166937316081 -48 27034360270028801;-22253329118283 -52 27034360267964416;-73359\
    09086715 -51 27034360267935744;1686972767467 -52 27034360267932160;-3359136739285 -51 2703\
    4360267931712;-7819849766131 -51 27034360267931649;3545183907873 -52 27034360263770112;-51\
    05583155319 -52 27034360263741440;981430982183 -51 27034360263737856;-3275546223821 -51 27\
    034360263737408;-23322775135041 -52 27034360263737345;-1333955603383 -52 27034360261672960\
    \x3b-3458339159595 -51 27034360261644288;1158049248211 -51 27034360261640704;-877969513397\
    9 -52 27034360261640256;-408187482699 -50 27034360261640193;13067644767401 -52 27034360259\
    575808;104372309221 -49 27034360259547136;10699603516839 -52 27034360259543041;12010385886\
    3 -52 27034356249792512;699548050995 -48 27034356249788417;-7931154612093 -52 270343562414\
    32576;-8704898528579 -52 27034356241403904;-25878351869433 -52 27034356241399809;-72972931\
    23285 -52 27034356115603456;-4227715462475 -52 27034356115574784"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "3203624025585 -50 2703435\
    6115570689;19423042005533 -52 27034356109279296;18365288972147 -52 27034356109279233;-9324\
    03126099 -49 27034356107214848;3097572113007 -50 27034356107186176;-18734568289183 -52 270\
    34356107182081;7026566876027 -51 27034356102988288;4527690386535 -52 27034356102987777;-95\
    8491351801 -50 27034355985547776;1966361075863 -50 27034355985547328;7059314471425 -52 270\
    34355985547272;5079693787353 -52 27034355983450176;-2377745597563 -52 27034355983450113;-6\
    57607390701 -50 27034355972997120;-7879898648279 -52 27034355972968448;18262039501689 -51 \
    27034355972964353;1588251420055 -52 27034355968802816;29721206213635 -52 27034355968774144\
    \x3b-559487744633 -52 27034355968770560;-1350196452169 -51 27034355968770056;238122913685\
    7 -50 27034355968770049;11732098919619 -52 27034355964579840;2340607982421 -52 27034355964\
    575745;4982563082407 -52 27034309344887296;1136490384023 -51 27034309344886792;56815178476\
    03 -52 27034309342789696;33685465425 -46 27034309275680832;-10404442252669 -52 27034309275\
    680776;155010995863 -48 27034308812210688;4067006651647 -50 27034308812210184;234762331744\
    7 -52 27034308805919232;3822906866535 -52 27034308805918784;-5940563775757 -52 27034308805\
    918728;-4505138166731 -52 27034308803822080;17644511022011 -52 27034308803821576;493539850\
    37 -46 27034308791238720;-6131615385817 -52 27034308791238664;1991593602333 -50 2703430878\
    9142016;388846707289 -47 27034308789141512;11965707182771 -51 27034308738809920;1100890861\
    7197 -50 27034308738809864;1869097151387 -51 27034308736712712;-5310523112685 -51 27034308\
    728324104;674386202167 -52 27034308722033152"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 214).take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2722900096729 -49 27034308722032648;-\
    1434349112921 -50 27034308719935496;-2668884519511 -52 27034292165018112;8829757960699 -5\
    2 27034292165017664;7442860822851 -52 27034292162920512;6074927681539 -52 2703429209790924\
    8;-7544554649581 -52 27034292097908800;1735559496691 -50 27034292095811648;-1362338116773 \
    -51 27034292095811585;3541923892685 -50 27034292093714433;-15831861724869 -52 270342916323\
    41504;9956461248643 -52 27034291632341056;416849346159 -52 27034291628147200;-103641404982\
    29 -52 27034291628146752;-927836095497 -52 27034291626050048;6996967176207 -52 27034291626\
    049600;-1649832750749 -51 27034291626049537;-30465156525 -44 27034291623952896;-3433293866\
    65 -51 27034291623952448;2727113945005 -51 27034291623952385;2277467237849 -51 27034291611\
    369536;-373552207025 -50 27034291611369473;343676628427 -52 27034291609272832;-33678618119\
    45 -52 27034291609272384;-3633034863839 -52 27034291609272321;-37961525289381 -52 27034291\
    561038336;-19851396654869 -52 27034291561037888;2745799194817 -50 27034291558944768;245980\
    3898665 -49 27034291558940736;4384853033993 -52 27034291558940673;10893797512699 -51 27034\
    291556847616;13130498269867 -52 27034291556843584;-2299600487025 -51 27034291556843521;-50\
    9966071141 -50 27034291548454976;-910506878043 -49 27034291548454913;1130404394685 -49 270\
    34291542167552;5316177084033 -51 27034291542163968;-622868659369 -48 27034291542163520;-53\
    690906634747 -52 27034291542163457;-1108392760079 -49 27034291540070400;766729271705 -49 2\
    7034291540066368;8194742870383 -52 27034291540066305;25323800580631 -52 27034283503779841;\
    -13339733845671 -51 27034283034017793;23598414542429 -51 27034283019337729;2550260467769 -\
    50 27034282975297544;-2952416149669 -51 27034282969006144;-6033202817353 -52 2703428296900\
    6081;398185092673 -46 27034282966913024;254416276407 -51 27034282966908929;-2118482236969\
    5 -51 27034282958520321;574333406949 -49 27034282952232960;-22388793272961 -51 27034282952\
    228872;4829506227885 -51 27034282952228865;70067101545179 -52 27034282950135808;4830929584\
    2637 -52 27034282950131713;-12438053163615 -51 27034240361168904;19099449246965 -52 270342\
    40348590080;19504389324841 -51 27034240348586048;15562734546285 -51 27034240348585992;2428\
    8246393161 -51 27034240346489344;3310245939479 -51 27034240279380480;-9547050486477 -51 27\
    034240279379976;11629174359501 -51 27034240277282824;-13561696589 -49 27034240019337216;81\
    23826711647 -49 27034240019333184;-6761337940627 -51 27034240019333128;2980114541079 -48 2\
    7034240010948608;3598749451085 -51 27034240010945024;-4050261514319 -51 27034240010944520;\
    11158470897429 -51 27034240008851456;9573192564695 -50 27034240008847368;6914524751621 -5\
    1 27034240002556416;9551484841877 -49 27034240002555912;26363209689481 -52 270342400004628\
    48;50690813163733 -52 27034240000458760;-8596275488611 -51 27034223181300224;-220010837422\
    9 -49 27034223181299776;69535815347 -51 27034223170818048;-8093305088147 -51 2703422317081\
    4464;191899399341 -48 27034223170814016;6019447731427 -51 27034223168720896;-242201291011\
    9 -51 27034223168716864;2935646322163 -51 27034223166620160;758404411025 -47 2703422310370\
    9184;-7814016392375 -51 27034223103705152;10748614966779 -51 27034223099511296;-6411796801\
    433 -50 27034223099510848;1401417784111 -50 27034223097413696;-26943625619 -43 27034222841\
    565184;11570945537167 -50 27034222841561600;-7667278265707 -50 27034222841561152;865210254\
    8179 -51 27034222839468032;434280842077 -50 27034222839464000;646735713717 -48 27034222835\
    273728;2058541615391 -51 27034222835269696;-3401766854965 -49 27034222831079424;2524061487\
    0783 -51 27034222831075840;-5948553727979 -51 27034222831075392;-2288703530533 -50 2703422\
    2828982272;23575640819987 -51 27034222828978240;-99598294321 -44 27034222822687232;4146042\
    16091 -51 27034222822686784;4027246055909 -51 27034222820593664;-14553862269679 -51 270342\
    22820589632;6759968260047 -52 27034215061127176;5331520387559 -52 27034214658474048;108537\
    71121085 -51 27034214658473992;-4238244477123 -51 27034214654280192;-27727563969565 -52 27\
    034214654279688;-5059895842057 -52 27034214652182592;-505244118625 -48 27034214652182536;2\
    296037490959 -48 27034214647992320;21020090088255 -51 27034214647988736;-7043147134127 -5\
    0 27034214647988232;4622773712933 -52 27034214645891136;4955176296855 -52 2703421464589108\
    0;-6891803316757 -52 27034214591365128;-408116213027 -48 27034214578786304;-1173577834487\
    7 -51 27034214578782720;5918790919679 -52 27034214578782272;5701788932913 -52 270342145787\
    82216;34349887169299 -52 27034214576685568;495847506931 -51 27034214511677440;-40221320527\
    27 -49 27034214511673856;17503969791153 -51 27034214509576704;46133731011119 -52 270342145\
    07479552;-24617877649467 -52 27034214255820808;-668061801693 -50 27034214249533440;-895556\
    0819269 -51 27034214249529856;135695736055 -50 27034214249529408;-26980599241853 -52 27034\
    214249529352;-16595355521095 -51 27034214243241984;2821067541221 -51 27034214243238400;-18\
    38023992457 -49 27034214243237952;-13585193152643 -52 27034214243237896;-1943918569687 -5\
    1 27034214241144832;-9359733502773 -51 27034214241141248;263717974107 -49 2703421424114074\
    4;1404349749941 -49 27034214239047680;2699819920799 -51 27034214239044096;-1475328503147 -\
    50 27034214232752640;-1843443722881 -52 27034214232752136;38762986265183 -52 2703421423065\
    9072;279894494475 -45 27034214230655488;-1000133110459 -50 27034214230654984;-44111194168\
    3 -49 27034210560639488;6392441709719 -50 27034210560638984;5522073771651 -51 270342105585\
    41888;1744468664287 -49 27034210296398336;-12599334653151 -51 27034210296397832;2325097074\
    3871 -51 27034210290106880;-3694676182393 -49 27034210290106432;-955894324895 -48 27034210\
    290106376;311302223685 -47 27034210283814976;-8092008216799 -50 27034210283814920;-3269212\
    02495 -46 27034210281718272;-43837560683 -44 27034210281717768;18188594964729 -52 27034210\
    222997568;1068467637933 -51 27034210222997512;2327887675577 -51 27034210214609408;48281799\
    392505 -52 27034210214608904;801107732407 -49 27034209954562112;-3149580059019 -50 2703420\
    9954562056;-3971903435829 -49 27034209946173952;-2334389325815 -50 27034209946173448;65929\
    87050667 -51 27034209944076296;-8911418984107 -51 27034209935687688;4435338631381 -52 2702\
    5994288202240;4431524843023 -52 27025994288201736;-8129429240427 -52 27025994286105088;823\
    635821287 -48 27025994286104640;-38344609421517 -52 27025993950560768;-11997812678021 -51 \
    27025993950560320;-5123431450943 -50 27025993950560264;759473702389 -50 27025993948463616;\
    12587595252385 -52 27025993948463112;18793265623855 -52 27025993940075008;22679307549747 -\
    52 27025993940074504;-1112259649409 -51 27025993818440192;5204764577341 -50 27025993818439\
    744;419017850035 -52 27025993818439688;7801822029595 -52 27025993816343040;18143585719015 \
    -52 27025993816342592;-9898283188017 -52 27025993814245888;-8064835996351 -52 270259938142\
    45440;2080584243261 -51 27025993814245384;-2346772024829 -51 27025993812148736;56549450351\
    83 -52 27025993812148232;-359813829015 -49 27025993810051584;918565022643 -49 270259938100\
    51136;2829714287247 -50 27025993805857280;-1588457627623 -52 27025993805856832;1570699695\
    1 -44 27025993805856776;-9955429066161 -52 27025993803760128;136442321563 -52 270259938037\
    59624;-6541902266533 -52 27025993801662976;10647112611589 -52 27025993801662528;2732893645\
    419 -52 27025993749234176;1385780682605 -49 27025993749233728;76692107849 -47 270259937492\
    33672;-834401923111 -51 27025993747137024;-27756382641799 -52 27025993747136520;-687464747\
    8361 -52 27025993742942720;9715292528185 -52 27025993742942272;-9698087242183 -52 27025993\
    742942216;366148315653 -51 27025993740845568;1768402147431 -49 27025993740845064;101894786\
    8551 -52 27025993738748416;8727770854063 -52 27025993738747912;-378032529289 -48 270259937\
    34554112;9124194253773 -51 27025993734553664;-7948377622517 -52 27025993734553608;33462061\
    05209 -52 27025993732456960;1222321367079 -52 27025993732456456;3624979281661 -51 27025993\
    682125312;772840536969 -50 27025993682124864;-11019612394373 -52 27025993682124808;-230983\
    362989 -52 27025993671639552;2284873068247 -51 27025993671639048;-421049207085 -50 2702599\
    3667445248;5483192976359 -52 27025993667444800;8754941719655 -52 27025993667444744;1128648\
    409003 -49 27025993665348096;-759841469007 -49 27025993665347592;-2466482064479 -51 270259\
    92140718592;4660969012085 -51 27025992140718088;914733567559 -49 27025992138621440;-278463\
    024359 -50 27025992138620992;-3902634050833 -51 27025991803077120;-14842811217505 -52 2702\
    5991803076672;5822017843789 -51 27025991803076616;9932656258307 -51 27025991800979968;1802\
    392638357 -48 27025991800979464;6282565245069 -52 27025991792591360;10591126026259 -52 270\
    25991792590856;3481259536783 -50 27025991670956544;-50314939173761 -52 27025991670956096;8\
    088225323531 -52 27025991670956040;-1818062154529 -50 27025991668859392;160065137579 -50 2\
    7025991668858944;3187247908091 -52 27025991666762240;-6948630724259 -51 27025991666761792;\
    -11051314188673 -52 27025991666761736;401238414803 -49 27025991664665088;3623543699531 -5\
    1 27025991664664584;3124933045673 -52 27025991662567936;-3507619584651 -50 270259916625674\
    88;4933127115241 -51 27025991658373632;18397083437923 -52 27025991658373184;-252311896691 \
    -47 27025991658373128;-11717494160405 -52 27025991656276480;2530657669741 -51 270259916562\
    75976;92324877681 -47 27025991654179328;-10514498548179 -51 27025991654178880;-26399342254\
    41 -52 27025991601750528;927477502155 -50 27025991601750080;13617912708547 -52 27025991601\
    750024;5937792245693 -52 27025991599653376;-6374099719655 -51 27025991599652872;1842883193\
    81 -51 27025991595459072;-8132316110111 -52 27025991595458624;1050380131299 -51 2702599159\
    5458568;-8480216017301 -51 27025991593361920;14201439783093 -52 27025991593361416;14429048\
    527861 -51 27025991591264768;-7814009957135 -52 27025991591264264;-6222144330233 -52 27025\
    991587070464;-6658956127995 -52 27025991587070016;4456968221885 -52 27025991587069960;1326\
    137358325 -50 27025991584973312;424206184887 -50 27025991584972808;-1087733411765 -52 2702\
    5925568725504;269514605595 -48 27025925568725000;4362213150075 -50 27025925566628352;29980\
    971889605 -52 27025925566627904;157474932023 -51 27025925499519488;-12618043516049 -52 270\
    25925499519040;-8615982199885 -50 27025925499518984;18946762171685 -52 27025925367398912;4\
    210400156153 -50 27025925367398464;7942914508525 -52 27025925365301760;572073293273 -49 27\
    025925365301312;-3020038298215 -50 27025925231084032;-8552047985699 -51 27025925231083584;\
    -12211971940659 -51 27025925231083528;244170067353 -47 27025925228986880;4908729443767 -5\
    1 27025925228986376;-6508912617881 -51 27025925224792576;-11794935870203 -52 2702592522479\
    2128;1076238871763 -52 27025925220598272;9854499446155 -51 27025925220597768;1477164143232\
    9 -52 27025925098963456;-20499734406945 -52 27025925098963008;14370530406981 -52 270259250\
    98962952;3723504876467 -52 27025925096866304;-8412521449909 -51 27025925096865856;-7676806\
    421239 -52 27025925094769152;-11043822517281 -51 27025925094768704;-1134259895301 -51 2702\
    5925094768648;-19060438402195 -52 27025925092672000;-922758612453 -50 27025925092671496;51\
    54713370883 -51 27025925090574848;2043870143093 -51 27025925090574400;-1240706788865 -52 2\
    7025925086380544;-3003294182977 -52 27025925086380096;1107386333757 -52 27025925086380040;\
    -368583578637 -50 27025925084283392;3867422034661 -52 27025925084282888;-385091808123 -47 \
    27025925082186240;-8792139613759 -52 27025925082185792;1176072369039 -49 27025925029757440\
    \x3b3456808364361 -52 27025925029756992;17667377647617 -52 27025925029756936;585241038736\
    1 -51 27025925027660288;-1993428169597 -50 27025925027659784;1825803718133 -50 27025925023\
    465984;-1764137898285 -50 27025925023465536;1890990857147 -52 27025925019271680;-108786840\
    6535 -48 27025925019271176;8952694787195 -51 27025925015077376;-3823602539947 -52 27025925\
    015076928;6095071065255 -52 27025925015076872;16955386395325 -52 27025925012980224;7131128\
    55703 -52 27025925012979720;-304861107377 -52 27025924962648576;-6333111894459 -52 2702592\
    4962648128;-6730252931127 -52 27025924962648072;3409742655109 -52 27025924952162816;900546\
    0161763 -52 27025924952162312;48273021569 -43 27025924947968512;-7571985983199 -52 2702592\
    4947968064;-148641594637 -48 27025924947968008;2413139782515 -51 27025924945871360;-101460\
    33592075 -52 27025924945870856;4761454181189 -51 27025923421241856;-6547361879835 -51 2702\
    5923421241352;-4341617781201 -51 27025923419144704;-6219372687807 -52 27025923419144256;86\
    7220070315 -50 27025923352035840;-144161271467 -48 27025923352035392;-35939744396825 -52 2\
    7025923352035336;-10713596641855 -52 27025923219915264;-7578173821549 -51 2702592321991481\
    6;-958300715377 -49 27025923217818112;-1571239572263 -48 27025923217817664;14846720853193 \
    -52 27025923083600384;-19245013892471 -52 27025923083599936;-33218474334667 -52 2702592308\
    3599880;-2630491988033 -51 27025923081503232;-927613471721 -49 27025923081502728;193967657\
    01069 -52 27025923077308928;4669187583611 -50 27025923077308480;13793792757339 -52 2702592\
    3073114624;2915905482897 -50 27025923073114120;9262063879301 -52 27025922951479808;2138406\
    08511 -47 27025922951479360;-139617558947 -50 27025922951479304;-8825230371685 -52 2702592\
    2949382656;-7915284947535 -52 27025922949382208;-19474981041189 -52 27025922947285504;-596\
    2949307389 -51 27025922947285056;1572983146395 -49 27025922947285000;-1028804351895 -51 27\
    025922945188352;5475457285983 -52 27025922945187848;-937285332989 -52 27025922943091200;25\
    6137473855 -47 27025922943090752;1765898853521 -51 27025922938896896;-24618164566255 -52 2\
    7025922938896448;-4187879849867 -52 27025922938896392;-1213953477467 -49 27025922936799744\
    \x3b9016650772943 -52 27025922936799240;-517622314497 -49 27025922934702592;5609903259433 \
    -51 27025922934702144;19015585301607 -52 27025922882273792;1934172309287 -52 2702592288227\
    3344;3655824543179 -51 27025922882273288;3184752938243 -52 27025922880176640;-201683040534\
    1 -49 27025922880176136;18106275832283 -52 27025922875982336;-3905693146999 -51 2702592287\
    5981888;-9736893475439 -51 27025922871788032;-3216695033229 -50 27025922871787528;67862486\
    11401 -50 27025922867593728;776324438715 -49 27025922867593280;169027469607 -52 2702592286\
    7593224;-22978578124585 -52 27025922865496576;-1666836325935 -52 27025922865496072;-517925\
    634575 -51 27025921273761792;-3891817178279 -51 27025921271664640;8957018487345 -51 270259\
    20936148992;1273599250475 -50 27025920936120320;-362907480997 -50 27025920804028416;-75628\
    28141023 -52 27025920803999744;-4675885065739 -51 27025920801931264;-325211225745 -51 2702\
    5920801902592;-7565501310659 -50 27025920799834112;11412880421885 -52 27025920799805440;-9\
    466951656373 -52 27025920797708288;-17901927420239 -52 27025920795611136;1652388778745 -5\
    2 27025920791445504;915860488785 -49 27025920791416832;442135007097 -49 27025920789348352;\
    -1419407495215 -51 27025920789319680;-10079672168027 -52 27025920787251200;-101749096211 -\
    48 27025920787222528;7006968428243 -52 27025920667684864;-2023128306947 -52 27025920657227\
    776;-4896003145345 -52 27025920657199104;4180026607891 -52 27025920653033472;-782497969467\
    3 -51 27025920653004800;7882268325677 -51 27025920648810496;-24681113964189 -52 2702571934\
    3186432;-44866597662517 -52 27025719343185984;-9608616228159 -52 27025719343185921;-657805\
    921535 -51 27025719338995712;-3518934431471 -52 27025719338992128;14079238059227 -52 27025\
    719338991680;7296897975047 -52 27025719338991617;2469042857969 -51 27025719208972288;-1003\
    9713772387 -52 27025719208968704;32445796363717 -51 27025719208968256;341811366223 -52 270\
    25719208968193;1588478262895 -52 27025719206871552;-1216808439027 -51 27025719206871104;48\
    67471529821 -52 27025719204777984;2355812957597 -50 27025719204774400;3966170897423 -52 27\
    025719204773952;11670142840247 -52 27025719204773889;2979370951149 -51 27025719200583680;3\
    40697831075 -49 27025719200580096;12158217713841 -52 27025719200579648;-1414718266469 -51 \
    27025719137669120;-23500500618015 -51 27025719137665536;-12125186222647 -51 27025719137665\
    088;28877766934683 -52 27025719137665025;-74105499687 -45 27025719133474816;8085248518383 \
    -51 27025719133471232;39478436702003 -52 27025719133470784;4881599756251 -49 2702571913347\
    0721;1440150217285 -51 27025719131374080;6071254230523 -52 27025719131373632;-357224900565\
    1 -50 27025719007645696;-12365416703 -48 27025719007642112;25098241949111 -52 270257190076\
    41664;113067470147 -50 27025719007641608;12738606602601 -52 27025719007641601;69161544372\
    1 -51 27025719005548544;16096222711397 -52 27025719005544960;-13593667148739 -52 270257190\
    05544512;4547792118523 -49 27025719005544456;-5549505965781 -49 27025719003451392;-1060123\
    650251 -48 27025719003447808;-18027185951041 -52 27025719003447360;-1191785981261 -51 2702\
    5719003447304;-31695344815607 -52 27025719003447297;-27051369580049 -52 27025718999257088;\
    -2346772024829 -51 27025718999253504;-9883792279561 -52 27025718999253056;-18099654827689 \
    -52 27025718999252993;-35024526404521 -52 27025718997159936;8458208281259 -52 270257189971\
    56352;-23524538128203 -52 27025718997155904;1188157819729 -48 27025718997155848;-863590107\
    609 -48 27025718997155841;-569884887199 -52 27025718995059200;15706996951 -44 270257189950\
    58752;-6651430729679 -52 27025718995058689;8290323948973 -50 27025718992965632"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-5102335842\
    3 -48 27025718992962048;22679307549747 -52 27025718992961600;1381956370211 -49 27025718992\
    961544;1960928044463 -51 27025718992961537;21594044485735 -52 27025718936342528;-607841167\
    8229 -51 27025718936338944;219916450571 -51 27025718936338496;-1016146226231 -50 270257189\
    36338440;-305812192487 -49 27025718936338433;9956569839109 -52 27025718932148224;-13796394\
    2825 -50 27025718932144640;21999630891175 -52 27025718932144192;18504031697269 -52 2702571\
    8930047488;-1490769201111 -52 27025718930047040;-11251907966261 -52 27025718930046977;4421\
    30152947 -50 27025718925856768;-2023605853429 -51 27025718925853184;-363003826515 -50 2702\
    5718925852736;-2645001518731 -51 27025718925852680;217943854307 -50 27025718925852673;-654\
    1902266533 -52 27025718923756032;10647112611589 -52 27025718923755584;-2097567403759 -52 2\
    7025718806319104;13099165437511 -52 27025718806315520;-7546985890045 -50 27025718806315072\
    \x3b-1804592984411 -52 27025718806315016;-8606143172163 -51 27025718806315009;-13343914205\
    699 -52 27025718804221952;-4962129365255 -52 27025718804218368;-934939628225 -48 270257188\
    04217920;18767824075743 -52 27025718804217864;-18228956698723 -52 27025718802124800;111841\
    16201345 -52 27025718802121216;-1300624535653 -51 27025718802120768;2388791169071 -52 2702\
    5718802120705;151852342057 -48 27025718797930496;-3665365754685 -52 27025718797926912;-496\
    4441898399 -52 27025718797926464;-7485841523105 -52 27025718797926401;-22838458204565 -52 \
    27025718795833344;-5018701004003 -51 27025718795829760;35015175325065 -52 2702571879582931\
    2;20253344033697 -52 27025718795829249"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 726).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.rows).drop 214).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 214 512
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 726).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-26774037537491 -52 27025718793736192\
    \x3b1497438887229 -50 27025718793732608;-3378631486023 -52 27025718793732160;-377364821992\
    3 -51 27025718793732104;2641692922489 -50 27025718793732097;2204746734063 -52 270257187916\
    39040;-1050835461187 -50 27025718791635456;8741356286859 -51 27025718791635008;10338131161\
    269 -52 27025718791634952;-16877731100067 -52 27025718791634945;6551203149519 -51 27025718\
    789541888;4142536171799 -51 27025718789538304;23731581483905 -52 27025718789537856;1592376\
    375491 -52 27025718789537800;216068568757 -50 27025718789537793;1189384108717 -49 27025718\
    787441152;-759841469007 -49 27025718787440704;3976043496279 -52 27025718787440641;84366257\
    8255 -51 27025718785347584;1222321367079 -52 27025718785343552;30858598173 -46 27025718785\
    343489;6960474048447 -51 27025715182440448;-7636822413547 -52 27025715182436416;1203749142\
    1029 -52 27025715115331584;1886878931213 -51 27025715115328000;-6294429173985 -51 27025715\
    115327552;10708930349673 -52 27025715113234432;13030743521389 -52 27025715113230848;-61531\
    7924615 -51 27025715113230400;492810303945 -48 27025715048222720;-2874286583591 -52 270257\
    15048219136;-14050947938137 -52 27025715048218688;5835918219911 -52 27025715048218625;3725\
    561803869 -52 27025715046125568;7057405486507 -52 27025715046121984;-1058355618641 -48 270\
    25715046121536;-282478692045 -49 27025715044028416;-1090546780441 -51 27025715044024832;84\
    83456554595 -52 27025715044024384;-3981145490181 -51 27025715044024321;-11111635173295 -5\
    1 27025714914004992;3400501978711 -51 27025714914001408;-371657100723 -47 2702571491400096\
    0;-3225544584185 -52 27025714914000897;-18471377296945 -52 27025714911907840;598983036841 \
    -47 27025714911904256;-7932330334649 -50 27025714911903808;5099456332195 -51 2702571490981\
    0688;1257083775721 -49 27025714909807104;3903737737447 -49 27025714909806656;-115216545627\
    93 -51 27025714909806593;-3796588350691 -52 27025714905616384;330716895297 -52 27025714905\
    612800;-2945493632701 -52 27025714905612352;-345339635035 -49 27025714846896128;4500625268\
    135 -52 27025714846892544;8299825382615 -52 27025714846892096;4513480513993 -51 2702571484\
    4798976;-5785726177557 -52 27025714844795392;5531296673813 -50 27025714844794944;110497929\
    84491 -52 27025714842701824;-1367382159811 -49 27025714842698240;-4551004153667 -51 270257\
    14842697792;-32130011296247 -52 27025714842697729;-16337648331157 -52 27025714838507520;28\
    52370973289 -50 27025714838503936;-37454891112967 -52 27025714838503488;-21673098962373 -5\
    2 27025714838503425;-125984396647 -52 27025714836410368;-9158465041607 -52 270257148364067\
    84;9209317528841 -51 27025714836406336;221424240977 -47 27025714779787264;-573630282413 -4\
    8 27025714779783680;-10408593638283 -50 27025714779783232;-2972274778737 -51 2702571477978\
    3169;401238414803 -49 27025714777690112;-20429228884327 -52 27025714777686528;170955312654\
    47 -51 27025714777686080;-11699703142861 -52 27025714775592960;-4357051892559 -50 27025714\
    775589376;2505910376165 -50 27025714775588928;11863904569639 -52 27025714775588865;6578323\
    541867 -51 27025714771398656;-8854465664555 -52 27025714771395072;10307785968733 -52 27025\
    714771394624;3016712451775 -50 27025714771394561;-8136691766855 -52 27025714769301504;-148\
    52668393661 -52 27025714769297920;-7736222682525 -52 27025714769297472;-1975477048991 -49 \
    27025714769297409;-1633641215123 -52 27025714767204352;5895496267997 -51 27025714767200257\
    \x3b8201683221925 -51 27025714712678400;2610442652133 -48 27025714712674368;3785038173659 \
    -52 27025714712674305;-246419399849 -47 27025714710581248;-16277995582199 -52 270257147105\
    77216;-22861437034221 -52 27025714708484096;-12672784751229 -52 27025714708480064;-4752099\
    123719 -52 27025714708480001;-1480850578575 -49 27025714704289792;826599750835 -51 2702571\
    4704285760;-18952006808551 -51 27025714704285697;-13458142232201 -52 27025714702192640;-17\
    673179374147 -52 27025714702188608;28456472415831 -52 27025714702188545;1176406510511 -51 \
    27025714700095488;-252311896691 -47 27025714700091456;-5950522290123 -49 27025714700091393\
    \x3b11148648762821 -52 27025714697998336;10591126026259 -52 27025714697994304;109676715355\
    99 -52 27025714697994241;7812186071151 -52 27025714645569536;-205770104199 -47 27025714645\
    565952;12764545496017 -51 27025714645565504;-3135718899979 -52 27025714645565441;669038001\
    879 -51 27025714643472384;-3293630937439 -52 27025714643468800;-12848263337343 -51 2702571\
    4643468352;3882493115155 -51 27025714641375232;-4119322820463 -51 27025714641371648;-55246\
    770167763 -52 27025714641371200;5247131487503 -52 27025714641371137;-2599209026877 -52 270\
    25714637180928;6539412378759 -51 27025714637177344;17623785362015 -52 27025714637176896;19\
    77219321381 -51 27025714635083776;5569220855207 -50 27025714635080192;8976277162855 -51 27\
    025714635079744;-486404478411 -48 27025714635079681;-5979559318965 -52 27025714632986624;2\
    530657669741 -51 27025714632982592;10729768226455 -52 27025714632982529;-2076343966845 -5\
    0 27025714630889472;18397083437923 -52 27025714630885440;7700043112051 -52 270257146308853\
    77;92324877681 -47 27025714628792320;-10514498548179 -51 27025714628788288;3796606388147 -\
    51 27025714511351808;1710488451703 -50 27025714511348224;-37695250843957 -52 2702571451134\
    7776;-3572463349077 -52 27025714511347713;-15218971635131 -52 27025714509254656;8090490399\
    165 -52 27025714509251072;-8095635986429 -52 27025714509250624;8235811725935 -52 270257145\
    07157504;791755648335 -49 27025714507153920;15709674802095 -51 27025714507153472;-17476457\
    537703 -51 27025714507153409;-6319139547767 -52 27025714502963200;270012582531 -52 2702571\
    4502959616;-4593478316581 -50 27025714502959168;-12187301683023 -52 27025714502959105;-100\
    47659558059 -51 27025714500866048;-2670135427409 -51 27025714500862464;12318513919099 -52 \
    27025714500862016;-5704917481743 -52 27025714500861953;11780953570365 -51 2702571449876889\
    6;4456968221885 -52 27025714498764864;2219837491975 -52 27025714498764801;4093363173245 -4\
    9 27025714496671744;-7814009957135 -52 27025714496667712;-1759141857869 -52 27025714496667\
    649;9588934296885 -52 27025714494574592;-6658956127995 -52 27025714494570560;-976955011677\
    7 -52 27025714494570497;10400518598501 -51 27025714490380288;424206184887 -50 270257144903\
    76256;-1134539921231 -52 27025714490376193;1916791580203 -51 27025712900735488;-3997151906\
    6079 -52 27025712900735040;6408648922099 -52 27025712896541184;5535970525113 -52 270257128\
    96540736;-1292945612887 -52 27025712766521344;-9188350697651 -52 27025712766517760;3850314\
    394287 -51 27025712766517312;-12623343706295 -51 27025712764420608;-4737920678923 -51 2702\
    5712764420160;13092702451137 -52 27025712762327040;-13893399363441 -52 27025712762323456;1\
    6068726850003 -52 27025712762323008;-2100942015461 -50 27025712758132736;-3479325322221 -5\
    2 27025712758129152;-616819179667 -50 27025712758128704;12944949357075 -51 270257126952181\
    76;4642409661137 -52 27025712695214592;-783107781423 -47 27025712695214144;-435649951553 -\
    49 27025712691023872;-26441043635081 -52 27025712691020288;-1296974268055 -52 270257126910\
    19840;18317853853019 -51 27025712688923136;-1959916264735 -50 27025712688922688;4111850439\
    955 -52 27025712565194752;2164033999291 -52 27025712565190720;4476842420045 -52 2702571256\
    3097600;-2876134781959 -50 27025712563093568;-1061033774649 -49 27025712561000448;-7933205\
    995773 -50 27025712560996416;5490423088891 -52 27025712556806144;488410038277 -49 27025712\
    556802112;-10873801479 -44 27025712554708992;115124572379 -49 27025712554704960;-673689774\
    001 -51 27025712493891584;-577779914053 -48 27025712493888000;-8888184044701 -52 270257124\
    93887552;-8241424498323 -52 27025712489697280;-227725574477 -50 27025712489693696;55929274\
    52527 -51 27025712489693248;-3838052906787 -52 27025712487596544;-6460804751185 -50 270257\
    12487596096;-6537883391471 -52 27025710417711104;-8910585653721 -52 27025710417707520;-457\
    27429885949 -52 27025710417707016;26531791553231 -52 27025710417707009;1576609959715 -51 2\
    7025710413545472;-23445811644741 -52 27025710413516800;-6167170027757 -52 2702571041351321\
    6;-9259862849299 -52 27025710413512768;-7889710768989 -52 27025710413512712;1425358696083\
    1 -50 27025710413512705;-2757249553105 -50 27025710409322496;5799789159747 -50 27025710409\
    318408;-30781670018207 -52 27025710409318401;-89319871271 -51 27025710405156864;-352182110\
    1181 -50 27025710405124608;-14716424061367 -52 27025710405124097;-468442795921 -52 2702571\
    0403059712;-1670560329365 -49 27025710403031040;-272653194755 -48 27025710403027456;680582\
    67155 -45 27025710403026952;34426001843 -43 27025710403026945;-9172388948003 -52 270257102\
    14316032;789187635005 -49 27025710214287360;1237347509909 -52 27025710214283776;-566792943\
    8713 -51 27025710214283328;-7450570139201 -52 27025710214283272;-440446437397 -48 27025710\
    214283265;-6236925666469 -52 27025710203830272;-8150877757413 -51 27025710203801600;776980\
    0039441 -52 27025710203798016;14217518587483 -50 27025710203797512;5940015639019 -52 27025\
    710203797505;-33871635811 -49 27025710201733120;-4071138723467 -52 27025710201704448;-4972\
    996107127 -52 27025710201700864;-15390265673753 -51 27025710201700360;-17743549386337 -52 \
    27025710201700353;962565992645 -49 27025710197538816;-2315033457993 -50 27025710197506560;\
    41475041627365 -52 27025710197506049;-5822321696869 -51 27025710195412992;6336370815515 -5\
    2 27025710195408897;6445607343863 -50 27025650623709696;-1966948675333 -48 270256506237092\
    48;61654275610999 -51 27025650623709185;187197177312063 -51 27025650623709184;219418065919\
    49 -51 27025650619518976;1501076834585 -48 27025650619515392;1906767430237 -51 27025650619\
    514944;21990164496857 -51 27025650619514888;149737063128213 -52 27025650619514881;76850508\
    695489 -51 27025650619514880;7973944798483 -48 27025650489495552;-39928223153933 -52 27025\
    650489491968;-123256837042853 -52 27025650489491520;7989495544391 -51 27025650489491464;-1\
    24885471921725 -52 27025650489491457;-143730060854565 -51 27025650489491456;6847683266489\
    7 -52 27025650487394816;-15995946899461 -51 27025650487394368;-9497309637525 -49 270256504\
    87394305;-31098215048483 -51 27025650487394304;77821357109953 -52 27025650485301248;-30631\
    694520357 -50 27025650485297664;3761644108881 -51 27025650485297216;7019990132871 -49 2702\
    5650485297160;-5111427572001 -51 27025650485297153;-43071630371039 -51 27025650485297152;5\
    7820332841745 -51 27025650481106944;-33275153687365 -51 27025650481103360;49652242899799 -\
    52 27025650481102912;31898926841835 -51 27025650481102856;-19379091712615 -51 270256504811\
    02849;86026609054807 -51 27025650481102848;833804751089 -48 27025650288168960;691292979357\
    03 -51 27025650288165376;1967918392543 -48 27025650288164928;118785464508651 -52 270256502\
    88164872;-124806356686745 -52 27025650288164865;22339142734703 -50 27025650288164864;23223\
    039461601 -51 27025650286071808;4371594556311 -48 27025650286068224;17235390796493 -50 270\
    25650286067776;14070617151187 -52 27025650286067720;-3011341214005 -51 27025650286067713;-\
    39694229360547 -51 27025650286067712;139806042367585 -52 27025650283974656;-4214831649943\
    1 -52 27025650283971072;-6531358094055 -51 27025650283970624;-142830967021451 -52 27025650\
    283970568;-16289946251927 -52 27025650283970561;57412861823091 -50 27025650283970560;81656\
    173553471 -52 27025650279780352;-20158619445727 -52 27025650279776768;15418215565113 -50 2\
    7025650279776320;9291489259747 -50 27025650279776264;-20431921740037 -51 27025650279776257\
    \x3b3901121993667 -49 27025650279776256;40797464517 -44 27025650275582464;1107386333757 -5\
    2 27025650275582016;8966311068541 -52 27025650275581953;-10333662196231 -52 27025650273488\
    896;-2756642279507 -50 27025650273485312;9854499446155 -51 27025650273484864;-624304407145\
    1 -52 27025650273484808;-6394078159669 -50 27025650273484801;5592919510269 -51 27025650216\
    865792;72742441478977 -52 27025650216862208;-59849294335811 -52 27025650216861760;10605366\
    6494749 -52 27025650216861704;41609661689749 -51 27025650216861697;135266227379441 -51 270\
    25650216861696;-52640450140901 -52 27025650212671488;-9415208828943 -51 27025650212667904;\
    -13236374284843 -51 27025650212667456;1483157116905 -49 27025650212667400;876021329253 -5\
    0 27025650212667393;-49721700046293 -51 27025650212667392;169614739633 -48 270256502063800\
    32;-6790825438497 -51 27025650206376448;216031962921 -50 27025650206376000;-6843129001325 \
    -52 27025650206375944;2665972013651 -50 27025650206375937;-385091808123 -47 27025650204279\
    296;-8792139613759 -52 27025650204278848;2493391990867 -49 27025650086842368;9822644336764\
    5 -52 27025650086838784;-30883016192871 -52 27025650086838336;50783475770179 -51 270256500\
    86838280;3238996911553 -52 27025650086838273;60386327081619 -51 27025650086838272;24572172\
    65345 -51 27025650084745216;-94258911747181 -52 27025650084741632;16711997383107 -52 27025\
    650084741184;11825949516119 -52 27025650084741128;15912445606795 -51 27025650084741121;-13\
    239589765775 -49 27025650084741120;72541766715969 -52 27025650082648064;-21994828946607 -5\
    1 27025650082644480;41793935096271 -52 27025650082644032;-1197036341421 -47 27025650082643\
    976;49541288528653 -52 27025650082643969;103398469681563 -51 27025650082643968;-9268788104\
    5473 -52 27025650078453760;-2089623285161 -49 27025650078450176;-44818493736151 -52 270256\
    50078449728;5279410573509 -49 27025650078449672;-69327333733 -48 27025650078449665;-401253\
    96685409 -51 27025650078449664;76073517755 -47 27025650074259456;-1967071007275 -50 270256\
    50074255872;7550265613509 -51 27025650074255424;-6147734605797 -50 27025650074255368;-3497\
    5992475601 -52 27025650074255361;-1109707503263 -52 27025650072162304;19227783306383 -51 2\
    7025650072158720;-309127500293 -46 27025650072158272;2912991464529 -51 27025650072158216;-\
    15859546953865 -52 27025650072158209;13219757685269 -52 27025650070065152;12590394236591 -\
    51 27025650070061568;-5697794261573 -51 27025650070061120;4432790337071 -51 27025650070061\
    064;-3571291769519 -51 27025650070061057;4866722066375 -52 27025650067964416;-101460335920\
    75 -52 27025650067963968;5964988840681 -52 27025650067963905;-1438831141613 -49 2702565006\
    5870848;713112855703 -52 27025650065866816;-514090632005 -50 27025650065866753;26913693445\
    59 -49 27025646462963712;137394785476587 -51 27025646462960128;-4760995280169 -48 27025646\
    462959680;84563956284265 -51 27025646462959624;73000678288179 -51 27025646462959617;523845\
    961430631 -51 27025646462959616;3798666056385 -51 27025646395883520;428806810069 -47 27025\
    646395854848;-66998322871209 -51 27025646395851264;-91634963499883 -51 27025646395850816;4\
    153700588619 -51 27025646395850760;27546057257641 -51 27025646395850753;-37171292184141 -4\
    7 27025646395850752;-41049807921 -50 27025646393786368;78207080789461 -52 2702564639375769\
    6;32957123343513 -50 27025646393754112;10215907036683 -49 27025646393753664;-669904705827\
    9 -49 27025646393753608;-11836625222503 -50 27025646393753601;180596389353437 -51 27025646\
    393753600;-25859186204829 -52 27025646328774656;211305186928011 -52 27025646328745984;1372\
    12286138263 -51 27025646328742400;-19830246265717 -52 27025646328741952;44429305657161 -5\
    0 27025646328741896;210845683159623 -51 27025646328741889;18385477436497 -46 2702564632874\
    1888;-1333383994699 -49 27025646326677504;-177017601262715 -51 27025646326648832;138206974\
    69387 -50 27025646326645248;29609740676521 -50 27025646326644800;-15189370169163 -50 27025\
    646326644744;-3921476352167 -46 27025646326644737;-103649771429527 -51 27025646326644736;-\
    7758881057971 -51 27025646324551680;-25300042298033 -51 27025646324548096;-1059554236685 -\
    47 27025646324547648;-53196016004117 -51 27025646324547592;44953382595853 -50 270256463245\
    47585;127609527150469 -51 27025646324547584;-3335176914055 -50 27025646194556928;-93369297\
    064663 -51 27025646194528256;-111709746833095 -51 27025646194524672;-19771018106941 -49 27\
    025646194524224;-24508028864583 -51 27025646194524168;1798236520181 -47 27025646194524161;\
    -286832476462459 -51 27025646194524160;-3943572910671 -51 27025646192459776;-4434901901320\
    7 -51 27025646192431104;6440760757903 -48 27025646192427520;-5639721793549 -51 27025646192\
    427072;-35422544129485 -51 27025646192427016;-8993737549051 -51 27025646192427009;94722711\
    800615 -50 27025646192427008;-3076391733911 -51 27025646190362624;-209290209982927 -52 270\
    25646190333952;32230571336319 -50 27025646190330368;-15753821807455 -49 27025646190329920;\
    -15146192018775 -50 27025646190329864;-13656378530813 -51 27025646190329857;-2653024220420\
    51 -51 27025646190329856;-1422884030939 -52 27025646186168320;100314969213303 -52 27025646\
    186139648;2785426556235 -47 27025646186136064;9465396037057 -52 27025646186135616;-6084867\
    8574305 -51 27025646186135560;-11945644482795 -51 27025646186135553;69828411754405 -51 270\
    25646186135552;3996834159855 -52 27025646060339200;-800743089889 -52 27025646060310528;882\
    1782965307 -47 27025646060306944;51336834102345 -51 27025646060306496;-68100231511043 -51 \
    27025646060306440;58370176644283 -51 27025646060306433;-55709397638677 -51 270256460603064\
    32;6472820368337 -51 27025646058242048;-127780210027139 -52 27025646058213376;238836605491\
    069 -51 27025646058209792;82756668345585 -52 27025646058209344;-42684512091217 -51 2702564\
    6058209288;1205499391259 -51 27025646058209281;222997204333575 -51 27025646058209280;-9641\
    7756082509 -51 27025646056116224;15570538759663 -49 27025646056112640"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-16411548850111 -49 \
    27025646056112192;-85175193431273 -51 27025646056112136;75746270887933 -51 270256460561121\
    29;37011910167871 -49 27025646056112128;88225619399 -52 27025646051950592;-16287945865247 \
    -48 27025646051921920;75994062462999 -51 27025646051918336;-28738372298229 -51 27025646051\
    917888;-2162618159763 -46 27025646051917832;6289392545725 -50 27025646051917825;-917729461\
    839 -44 27025646051917824;-665979113583 -51 27025646047727616;2337392541739 -51 2702564604\
    7723521;16328082136907 -50 27025645993201664;-44445882212015 -51 27025645993198080;-293449\
    37976411 -50 27025645993197632;37587975590007 -51 27025645993197576;-25153445491379 -52 27\
    025645993197569;-4433779790637 -46 27025645993197568;19309796574317 -52 27025645991133184;\
    -8774348183739 -52 27025645991104512;-38078869056319 -51 27025645991100928;-3958968368870\
    3 -51 27025645991100480;2134924005565 -47 27025645991100424;-1517790748715 -47 27025645991\
    100417;-25247242047841 -51 27025645991100416;-14140115207597 -52 27025645989036032;-770760\
    35219435 -52 27025645989007360;-46998220786739 -51 27025645989003776;-38442832872203 -52 2\
    7025645989003328;16803523132137 -51 27025645989003272;-87109130152283 -51 2702564598900326\
    5;14819104608393 -50 27025645989003264;-34895315429 -48 27025645984841728;-14437279324087\
    3 -52 27025645984813056;-29734141275289 -50 27025645984809472;-111633448499271 -52 2702564\
    5984809024;1698225026201 -50 27025645984808968;-9638605487545 -50 27025645984808961;298005\
    11113305 -51 27025645984808960;7997928063887 -52 27025645980647424;14542553263803 -51 2702\
    5645980618752;-4187879849867 -52 27025645980614720;4750754805685 -50 27025645980614657;243\
    37942415417 -52 27025645978521600;2915905482897 -50 27025645978517568;4602598350205 -49 27\
    025645978517505;-16561665632071 -52 27025645926121472"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 10538).take 200) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows).drop 298).take 200 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 298 200
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 1238).take 409) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.rows).drop 214).take 409 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 214
    409 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 609
    (certificateNumeral% "365842063372427506175946280131609530508081168248813550466655148825824\
    6469991371003078045292128678321295798707210335653692849253058678370930499057312593242870\
    1368074748623477229693675458950403459419392660590648991898747655349409787146834412286335\
    0773290112618356254786931203406423029156393241387640116565")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 10538).take 200)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 1238).take 409) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1825048218143 -52 27025645926092800;\
    -97504113503355 -51 27025645926089216;6027972709073 -50 27025645926088768;3627964951473 -4\
    9 27025645926088712;30844267143833 -51 27025645926088705;-67742224308095 -49 2702564592608\
    8704;-154974133103 -46 27025645924024320;-12058821300999 -52 27025645923995648;-9647713388\
    79 -50 27025645923992064;-6032747300539 -51 27025645923991616;-364419914215 -49 2702564592\
    3991560;-21659397365575 -51 27025645923991553;7245852048723 -48 27025645923991552;26746646\
    45013 -52 27025645921927168;-298685096413985 -52 27025645921898496;-9488933559869 -48 2702\
    5645921894912;-1134549329077 -47 27025645921894464;16357859611883 -50 27025645921894408;-2\
    4235266300515 -51 27025645921894401;-13247361799293 -47 27025645921894400;-13090370182043 \
    -52 27025645917732864;-1805107735735 -46 27025645917704192;-1829141001665 -49 270256459177\
    00608;-60473324097419 -52 27025645917700160;-41880025185133 -51 27025645917700104;25452367\
    897539 -51 27025645917700097;10582887270483 -50 27025645917700096;177566486075 -51 2702564\
    5913538560;-12776193025005 -52 27025645913509888;9016650772943 -52 27025645913505856;-6178\
    174147485 -50 27025645913505793;-10415484810779 -52 27025645911441408;-637349740321 -50 27\
    025645911412736;-24618164566255 -52 27025645911408704;-117603397687 -51 27025645911408641;\
    -31391012025 -45 27025645909344256;-5268126019541 -52 27025645909315584;5609903259433 -51 \
    27025645909311552;5092957169143 -52 27025645791903744;-62245410898045 -51 2702564579187507\
    2;-1292737772123 -51 27025645791871488;-1503935406905 -48 27025645791871040;-2832023543131\
    3 -51 27025645791870984;15884392719455 -51 27025645791870977;-66751790854135 -51 270256457\
    91870976;-13673282649 -46 27025645789806592;-66696547816703 -52 27025645789777920;16307429\
    737947 -50 27025645789774336;201710939331 -51 27025645789773888;10193472530093 -51 2702564\
    5789773832;14833096309957 -50 27025645789773825;30590234711613 -51 27025645789773824;-2793\
    967215017 -51 27025645787709440;-80520127272849 -51 27025645787680768;-6941788752605 -50 2\
    7025645787677184;-166868162329 -44 27025645787676736;-23507462344881 -51 27025645787676680\
    \x3b13659469598779 -49 27025645787676673;-18371495302723 -50 27025645787676672;59759065815\
    83 -52 27025645783515136;-120981241085157 -51 27025645783486464;-4981558689833 -51 2702564\
    5783482880;-95925550982177 -52 27025645783482432;-7238764636595 -50 27025645783482376;6635\
    707744629 -50 27025645783482369;-59398731099355 -50 27025645783482368;3808987535641 -51 27\
    025645779320832;-322106546455 -45 27025645779292160;169027469607 -52 27025645779288128;-74\
    43311235217 -49 27025645779288065;4340394378271 -51 27025645777223680;-24377314847239 -52 \
    27025645777195008;-3216695033229 -50 27025645777190976;-8261795416875 -50 2702564577719091\
    3;-13200109836091 -52 27025645775126528;9005685573 -49 27025645775097856;776324438715 -49 \
    27025645775093824;12138439543 -45 27025645775093761;-3041679231677 -51 27025645770932224;4\
    3597270666803 -52 27025645770903552;-1666836325935 -52 27025645770899520;-1796891309727 -5\
    1 27025645770899457;-31477559247865 -49 27025644181258304;-7774235927549 -51 2702564418125\
    8241;604781600530945 -51 27025644181258240;57980238356531 -51 27025644177064000;1731763520\
    01401 -50 27025644177063944;600844876208395 -51 27025644177063937;568356394375229 -51 2702\
    5644177063936;22675670631913 -49 27025643845746688;94203772891971 -49 27025643845718016;-8\
    5858067063167 -48 27025643845714432;-93563997365499 -50 27025643845713984;215729577783457 \
    -51 27025643845713928;-275290752182665 -51 27025643845713921;-1552438019280233 -51 2702564\
    3845713920;-248298774149245 -51 27025643843616832;-28867071683589 -49 27025643843616776;-2\
    05047656967959 -51 27025643843616769;-167706584788301 -51 27025643843616768;-4174010866772\
    15 -51 27025643841552384;138599896115527 -51 27025643841523712;-349201535211889 -51 270256\
    43841520128;14001903489091 -48 27025643841519680;-164898258633145 -51 27025643841519624;-5\
    14014373718077 -50 27025643841519617;-656038056109013 -50 27025643841519616;7153033375197 \
    -50 27025643837325376;256174676983537 -50 27025643837325320;-487849226372521 -51 270256438\
    37325313;666222487310175 -51 27025643837325312;-157338797019023 -51 27025643833163776;-216\
    894177986819 -51 27025643833131520;-154397713919511 -50 27025643833131009;46346577029265 -\
    51 27025643833131008;9498987770295 -49 27025643831066624;-61867796175053 -51 2702564383103\
    7952;-156170818645785 -51 27025643831034368;127880600804989 -49 27025643831033864;-1050346\
    25345415 -51 27025643831033857;935263952782267 -51 27025643831033856;29609560320599 -50 27\
    025643774410816;-171677066054977 -50 27025643774410760;-741748653319667 -51 27025643774410\
    753;-855100994076437 -50 27025643774410752;-6331669640695 -50 27025643763957760;2012079639\
    87361 -51 27025643763929088;8000198960099 -46 27025643763925504;-371967837012973 -50 27025\
    643763925000;-26490788376907 -49 27025643763924993;-66217814736493 -49 27025643763924992;2\
    15121726392299 -51 27025642033775104;-27359975775643 -51 27025642033774656;20586354383202\
    3 -52 27025642033774593;35312618359289 -47 27025642033774592;9835905642525 -52 27025642029\
    613056;30549909506229 -48 27025642029584384;9840765126097 -49 27025642029580800;4470015112\
    463 -50 27025642029580352;32636010034815 -50 27025642029580296;32728953792869 -50 27025642\
    029580289;568681220674903 -51 27025642029580288;-3869872574569 -50 27025641899589632;63092\
    901168651 -52 27025641899560960;62297040204231 -51 27025641899557376;-3121269259841 -48 27\
    025641899556928;14523456870087 -51 27025641899556872;-5516126568643 -50 27025641899556865;\
    -184052995956771 -51 27025641899556864;-920592762727 -52 27025641897492480;79330283480979 \
    -50 27025641897460224;30842880411499 -50 27025641897459776;-8012601066465 -52 270256418974\
    59713;-261860625249 -46 27025641897459712;-7470620659489 -51 27025641895395328;61411938902\
    33 -46 27025641895366656;-3858621713725 -49 27025641895363072;75927638759449 -51 270256418\
    95362624;29984382562631 -51 27025641895362568;-117824593540935 -51 27025641895362561;15141\
    183797205 -48 27025641895362560;-5179986318257 -50 27025641891201024;7775428076909 -47 270\
    25641891172352;19232010053381 -50 27025641891168768;66921961316331 -51 27025641891168320;1\
    670970642783 -47 27025641891168264;-94668610060369 -52 27025641891168257;40342737287723 -5\
    1 27025641891168256;-5246617596505 -52 27025641698263040;-11527344824869 -49 2702564169823\
    4368;-8573611366831 -52 27025641698230784;14049055404781 -50 27025641698230336;-1656236040\
    3449 -49 27025641698230280;4032584739129 -51 27025641698230273;-62188406798247 -50 2702564\
    1698230272;8769992748705 -52 27025641696165888;24764347874425 -50 27025641696137216;738673\
    6050347 -50 27025641696133632;80029962036523 -51 27025641696133184;8468154145161 -49 27025\
    641696133128;86815992621017 -52 27025641696133121;-10265661141271 -50 27025641696133120;-5\
    189632149677 -51 27025641694068736;-32808363351039 -52 27025641694040064;-56856230957659 -\
    52 27025641694036480;13670601397725 -51 27025641694036032;-12759954017227 -51 270256416940\
    35976;14975525316673 -52 27025641694035969;-7732418790071 -47 27025641694035968;-401148877\
    7221 -52 27025641689874432;-4706195924889 -49 27025641689845760;75028951157265 -51 2702564\
    1689842176;97846054844209 -51 27025641689841728;114503931473759 -52 27025641689841672;-154\
    09055998391 -50 27025641689841665;-44596460504559 -51 27025641689841664;8502426342499 -52 \
    27025641685680128;-9943037182435 -52 27025641685647872;-2484632320763 -49 2702564168564736\
    1;969873223923 -51 27025641683582976;-40600221787 -52 27025641683554304;-20182211295079 -5\
    2 27025641683550720;-215625347629 -50 27025641683550216;22138129228065 -52 270256416835502\
    09;52336821093 -45 27025641496936448;56742808002183 -52 27025641496907776;-30112939011121 \
    -52 27025641496904192;34501474127801 -51 27025641496903744;-53023829229213 -51 27025641496\
    903688;-663323002837 -52 27025641496903681;30294184043253 -50 27025641496903680;-941747612\
    1123 -52 27025641494839296;68997162249871 -51 27025641494810624;36361773650745 -52 2702564\
    1494807040;27583360688941 -50 27025641494806592;7620463566549 -50 27025641494806536;324858\
    53168953 -51 27025641494806529;-53641739959291 -51 27025641494806528;-14667977216425 -52 2\
    7025641492742144;7417613008035 -48 27025641492713472;21750051002073 -50 27025641492709888;\
    33664700887919 -51 27025641492709440;3988458435539 -48 27025641492709384;645013281435 -46 \
    27025641492709377;-40507411013155 -51 27025641492709376;-4693501221621 -51 270256414885478\
    40;125197226451571 -52 27025641488519168;62103914072505 -51 27025641488515584;127866890950\
    79 -48 27025641488515136;19751317763159 -50 27025641488515080;-3989746221313 -48 270256414\
    88515073;40811211773439 -51 27025641488515072;-2551303336265 -50 27025641484353536;-281287\
    5292955 -52 27025641484324864;-5010973824817 -52 27025641484321280;-3951836243453 -50 2702\
    5641484320776;2656771749333 -52 27025641484320769;-15400944321193 -52 27025641482256384;-3\
    754196413247 -51 27025641482227712;-5747047568263 -52 27025641482224128;-16461872126475 -5\
    2 27025641482223624;2605506655261 -51 27025641482223617;-23450166206129 -52 27025641478062\
    080;8844399230093 -52 27025641478029824;-11753346354197 -51 27025641478029313;-81866685256\
    47 -51 27025641475964928;-6305455476313 -51 27025641475936256;-18024681596645 -52 27025641\
    475932161;101618653863495 -50 27025637805920256;-851868363819 -46 27025637805916672;529214\
    8538093 -48 27025637805916168;-81343236757551 -49 27025637805916161;-50972868682599 -51 27\
    025637805916160;277916102359903 -51 27025637803851776;37805496444915 -51 27025637803823104\
    \x3b207128938719443 -51 27025637803819520;314530563446479 -51 27025637803819072;-602700417\
    02111 -51 27025637803819016;-142847431465003 -51 27025637803819009;238261958974575 -50 270\
    25637803819008;157490296557975 -51 27025637470404608;61418529074109 -49 27025637470375936;\
    -110912436487567 -50 27025637470372352;40867905034615 -51 27025637470371904;-1900556573697\
    41 -51 27025637470371848;-346915332676671 -51 27025637470371841;-100492812330097 -49 27025\
    637470371840;309810006723711 -51 27025637468307456;100175701012601 -50 27025637468278784;1\
    6363399386853 -47 27025637468275200;65396484533793 -50 27025637468274752;-25325889597155 -\
    50 27025637468274696;-89953441243083 -50 27025637468274689;2085744485999805 -51 2702563746\
    8274688;38184307714995 -50 27025637466181632;40159263200647 -51 27025637466178048;41554500\
    860325 -50 27025637466177544;-391306254820473 -51 27025637466177537;-161029873157261 -50 2\
    7025637466177536;132520912817041 -51 27025637457821696;-5172806174485 -50 2702563745779302\
    4;89637542875727 -51 27025637457789440;80684461786611 -51 27025637457788992;-3480191047398\
    1 -51 27025637457788936;221095468163589 -51 27025637457788929;456471229152885 -51 27025637\
    457788928;508399864493199 -51 27025637403295744;787936729579101 -52 27025637403267072;2058\
    4308853547 -50 27025637403263488;-102391031935931 -51 27025637403263040;52676712548761 -5\
    1 27025637403262984;-718363469468435 -52 27025637403262977;237809048668583 -51 27025637403\
    262976;843390561837675 -52 27025637401198592;146469290189559 -51 27025637401169920;2183985\
    89459595 -51 27025637401166336;68518709840285 -49 27025637401165888;-55022242979931 -49 27\
    025637401165832;-1203100312856855 -52 27025637401165825;196001465969553 -50 27025637401165\
    824;484005563313551 -51 27025637399101440;234753077348351 -51 27025637399072768;1512950646\
    88071 -51 27025637399069184;-2900471580285 -50 27025637399068736;8755220591439 -50 2702563\
    7399068680;-492353101230001 -51 27025637399068673;535057684233269 -50 27025637399068672;51\
    5485395191097 -51 27025637394878464;858669473241 -48 27025637394874880;-1442948929375 -47 \
    27025637394874376;-192747847662457 -51 27025637394874369;25005678545671 -47 27025637394874\
    368;151435312281513 -50 27025637390712832;6437427031235 -49 27025637390684160;-35948977556\
    819 -50 27025637390680576;18558222549827 -50 27025637390680128;8651518259217 -50 270256373\
    90680072;-93641457075193 -51 27025637390680065;10819249486725 -49 27025637390680064;519118\
    023207727 -51 27025637388615680;-1264333658815 -51 27025637388587008;-46594655678767 -51 2\
    7025637388583424;-28803783805 -49 27025637388582976;128723893820911 -51 27025637388582920;\
    -74727135487893 -50 27025637388582913;376642811654247 -51 27025637388582912;13605323780444\
    5 -50 27025637199872000;216660754622539 -51 27025637199843328;736013793283811 -51 27025637\
    199839744;83428628360925 -51 27025637199839296;-132817435779041 -51 27025637199839240;-480\
    835017644421 -52 27025637199839233;316216081956749 -50 27025637199839232;74648380273855 -4\
    9 27025637189386240;19586750138085 -51 27025637189357568;222070079771385 -51 2702563718935\
    3984;-85139795148637 -50 27025637189353536;17425722527671 -49 27025637189353480;-126845754\
    162891 -51 27025637189353473;319485638191549 -51 27025637189353472;226316462852127 -50 270\
    25637187289088;-9627856885913 -50 27025637187260416;186501039158577 -51 27025637187256832;\
    -44919204697457 -51 27025637187256384;20728529576927 -48 27025637187256328;-19507097696448\
    3 -51 27025637187256321;292130036134909 -51 27025637187256320;9616453989331 -51 2702563718\
    0968960;7320351596565 -51 27025637180964865;17478973052431 -46 27025635251585088;-16454610\
    5322573 -50 27025635251585032;-295411346318691 -51 27025635251585025;-260128114410575 -51 \
    27025635251585024;1798280301263781 -51 27025635247390728;-10674924140553 -51 2702563524739\
    0721;3647118040435543 -51 27025635247390720;-119435636788909 -50 27025635243229184;-331468\
    991519691 -51 27025635243196928;315959835576631 -51 27025635243196480;252564541583949 -51 \
    27025635243196417;-601545587214533 -50 27025635243196416;91257258856331 -49 27025635241099\
    328;717285466631267 -51 27025635241099272;-3946266983137 -47 27025635241099265;-8456561532\
    5903 -51 27025635241099264;-8374179808381 -50 27025444331061760;-8661546152695 -50 2702544\
    4331061256;-6620619820697 -51 27025444328964608;-4322771388211 -51 27025444328964160;26989\
    110101639 -52 27025444324773888;15562734546285 -51 27025444324770304;12129927095581 -51 27\
    025444324769800;-332612800893 -49 27025444322676736;10837145100017 -51 27025444322672704;-\
    2621591371675 -50 27025444255567872;19504389324841 -51 27025444255564288;9141931617565 -5\
    1 27025444255563840;9322533676163 -50 27025444255563784;24288246393161 -51 270254442534671\
    36;12641497946853 -51 27025444188459008;-1964586259653 -48 27025444188455424;209706134025 \
    -49 27025444188454976;-9721301256391 -51 27025444188454920;-1004880856069 -49 270254441863\
    58272;-7265504540573 -50 27025444186357768;6264532662571 -50 27025444184261120;1816369500\
    5 -44 27025444184260616;10328607798951 -50 27025444056338432;2518234366845 -50 27025444056\
    334848;-1833331768545 -51 27025444056334400;1782757542611 -51 27025444056334344;-317382238\
    765 -50 27025444054241280;990176392645 -48 27025444054237696;6232057173141 -51 27025444054\
    237248;-15639241095775 -51 27025444052140544;9000483898867 -50 27025444052140096;265990583\
    4527 -51 27025444052140040;8539776016025 -51 27025444050043392;-3524896606945 -49 27025444\
    050042944;-83840835379 -45 27025444050042888;19319460215393 -51 27025444047946240;15231105\
    03727 -50 27025444047945736;1201578328683 -51 27025444045849088;1025262876545 -50 27025444\
    045848640;7710031466805 -51 27025443926315008;8262732452017 -50 27025443926311424;-2238851\
    6445343 -51 27025443926310976;-38451051801357 -51 27025443926310920;2198026259227 -49 2702\
    5443920023552;-4050261514319 -51 27025443920019968;-9141784176791 -51 27025443920019520;-2\
    973918371543 -50 27025443920019464;3891401006263 -49 27025443917926400;3598749451085 -51 2\
    7025443917922816;3914772970711 -51 27025443917922312;-4830521287733 -50 27025443915829248;\
    6236079861507 -50 27025443915825664;1077630635439 -48 27025443915825160;-22541225282111 -5\
    1 27025443911634944;2486897289219 -50 27025443911631360;-21177211940499 -51 27025443911630\
    912;-2537552882137 -48 27025443911630856;11475209210779 -51 27025443909534208;-52349666435\
    23 -50 27025443909533704;-9704631189663 -52 27025443907440640;50690813163733 -52 270254439\
    07437056;6658027942563 -51 27025443907436552;-162664074333 -47 27025440036098048;-94984741\
    73167 -50 27025440036093960;214241639171 -49 27025440034000896;-33185499393813 -51 2702544\
    0033996864;-4124681987251 -50 27025440029806592;-6615522224727 -51 27025440029802504;16040\
    568008521 -51 27025440027709440;2111675036377 -51 27025440027705408;-1531171556031 -49 270\
    25439960600576;2204509092345 -49 27025439960596544;37760567366977 -51 27025439960596488;-7\
    437051626347 -51 27025439899783168;17581369272929 -51 27025439899779136;28495860375909 -5\
    1 27025439893491712;-6579540160033 -50 27025439893487680;-6405637768181 -49 27025439893487\
    624;13349433016917 -51 27025439891394560;-3674872128927 -51 27025439891390472;276268616689\
    9 -51 27025439889297408;6410910857443 -51 27025439889293320;5573276987367 -51 270254397676\
    62592;-6705987144961 -50 27025439767658504;278422524421 -45 27025439765565440;-12742323825\
    707 -51 27025439765561408;1510139519001 -51 27025439761371136;773704822635 -51 27025439761\
    367104;-2309469648653 -50 27025439761367048;2862871589061 -51 27025439759273984;1937951799\
    361 -49 27025439759269952;-9982923395845 -51 27025439757176832;8957388360119 -51 270254397\
    57172800;-866323505023 -50 27025439757172744;-10867852950075 -51 27025439755079680"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-528107\
    5980513 -49 27025439755075648;7646835825119 -51 27025439755075592;408849526585 -50 2702543\
    9752982528;1276648178359 -49 27025439752978440;-138628365999 -51 27025439750885376;7693280\
    78417 -51 27025439750881344;675889032677 -47 27025439631347712;-2340359927765 -50 27025439\
    631343680;3009291716251 -50 27025439625056256;798621015909 -48 27025439625052224;437196677\
    6395 -51 27025439625052168;365179253957 -46 27025439622959104;23167961707033 -51 270254396\
    22955016;-10922591879085 -51 27025439620861952;3681806436725 -50 27025439620857864;-270535\
    03936895 -51 27025439616667648;2939715308397 -51 27025439616663616;-451437021733 -51 27025\
    439616663560;-16239761667371 -51 27025439612473344;2662891405875 -50 27025439612469256;-25\
    71537402845 -50 27025437888610816;15109109373191 -51 27025437886513664;-1628274227123 -50 \
    27025437882322944;1145558441965 -52 27025437882319360;1053276755091 -52 27025437880225792;\
    861911979845 -49 27025437880222208;-4123892889897 -50 27025437813116928;2643678549781 -52 \
    27025437813113344;986908434277 -49 27025437811016192;-2903130654251 -51 27025437613887488;\
    -1741358760453 -49 27025437613883904;5875314081577 -51 27025437611790336;-569292180939 -5\
    2 27025437611786752;-11126078979711 -52 27025437609689600;-5776387157351 -52 2702543760549\
    5296;2186977811829 -51 27025437603398144;-16977470517705 -52 27025427218333696;62553233483\
    63 -51 27025427218300992;-3518934431471 -52 27025427212042240;14079238059227 -52 270254272\
    12009536;5704553353209 -52 27025427151224832;-8596275488611 -51 27025427151196160;-5151822\
    537685 -50 27025427151192576;-44032279218539 -52 27025427151192128;581663715205 -50 270254\
    27149127680;280885522145 -47 27025427149095424;4503938937921 -52 27025427149094976;2355812\
    957597 -50 27025427144933376;6831755248647 -51 27025427144904704;191899399341 -48 27025427\
    144901120;-616463573093 -50 27025427144900672;340697831075 -49 27025427142836224"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 10738).take 287) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows).drop 498).take 287 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 498 287 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 1647).take 308) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.rows).drop 111).take 308 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 111
    308 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 595
    (certificateNumeral% "421252547912696273660890052627288363454781596311072998931142182464663\
    0689206681416825104462775884798320843311597505174845590109702412857211270172742640939266\
    47360692231485143610971074038557626364199653419291170")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 10738).take 287)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 1647).take 308) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15472332207169 -51 27025427142807552\
    \x3b8104874743827 -51 27025427142803520;11184116201345 -52 27025427077824512;-123542550292\
    31 -51 27025427077795840;-8093305088147 -51 27025427077792256;24934635465005 -52 270254270\
    77791808;-3665365754685 -52 27025427075727360;817980882799 -49 27025427075698688;-24220129\
    10119 -51 27025427075695104;-19809123945297 -52 27025427075694656;2935646322163 -51 270254\
    27073597952;-37093802463519 -52 27025427010715648;2823111587175 -49 27025427010686976;-781\
    4016392375 -51 27025427010683392;-41810585455913 -51 27025427010682944;268864474229 -48 27\
    025427008618496;3738520679045 -51 27025427008589824;-8006754821661 -51 27025427008586240;7\
    3975983592681 -52 27025427008585792;1723721068367 -51 27025427006521344;-15851054724167 -5\
    1 27025427006489088;-4754528266671 -51 27025427006488640;6187332470403 -51 270254270043919\
    36;3102585902119 -50 27025427004391488;-2670573244345 -52 27025426876497920;1039421591160\
    7 -50 27025426876469248;-7667278265707 -50 27025426876465664;34282464026057 -52 2702542687\
    6465216;3743226072409 -52 27025426874400768;-2781505780109 -50 27025426874372096;371431219\
    41 -46 27025426874368512;-19330668524019 -52 27025426874368064;-3357324645807 -52 27025426\
    872303616;9843877089061 -50 27025426872271360;-13875692361757 -51 27025426872270912;592234\
    1864031 -52 27025426870206464;15877789003427 -51 27025426870174208;3842522585509 -51 27025\
    426870173760;14088171142725 -52 27025426866012160;240040159655 -50 27025426865979904;32827\
    24171811 -52 27025426865979456;-2425126117361 -49 27025426748571648;-26943625619 -43 27025\
    426748542976;22492285042025 -51 27025426748539392;-16929332637921 -50 27025426748538944;44\
    67045150747 -50 27025426746474496;1803736477121 -51 27025426746445824;-6455304761741 -51 2\
    7025426746442240;-1901793798967 -49 27025426746441792;-23500500618015 -51 2702542674228019\
    2;1144487257053 -50 27025426742251520;2058541615391 -51 27025426742247936;-55258367439713 \
    -52 27025426742247488;8085248518383 -51 27025426740183040;-13283784185507 -50 270254267401\
    54368;-5948553727979 -51 27025426740150784;46465717575171 -52 27025426740150336;-501870100\
    4003 -51 27025426738085888;-3056939134757 -51 27025426738057216;25240614870783 -51 2702542\
    6738053632;39381548334873 -52 27025426738053184;-14814726762987 -52 27025426735988736;-164\
    69874010733 -51 27025426735960064;18832215979733 -51 27025426735956480;18011692224233 -51 \
    27025426735956032;-1969116405507 -50 27025426731794432;1118009253979 -51 27025426731765760\
    \x3b2712185323879 -49 27025426731762176;443756228419 -48 27025426731761728;-1919773996295\
    5 -52 27025426729697280;5263825564839 -50 27025426729665024;-144635276887 -50 270254267296\
    64576;1440150217285 -51 27025426727600128;747432381887 -51 27025426727571456;-145538622696\
    79 -51 27025426727567872;28321669844961 -52 27025426727567424;-10743452887041 -51 27025423\
    124692992;28625330448541 -52 27025423124660736;-45100203567843 -51 27025423124660288;13240\
    921829827 -48 27025423124660232;94135925342393 -51 27025423124660225;87040965688421 -49 27\
    025423124660224;-24535761892221 -49 27025423057584128;-190832623220123 -52 270254230575518\
    72;-27371302956051 -50 27025423057551424;53332812766955 -52 27025423057551368;192766930537\
    61 -49 27025423057551361;-34260756258527 -49 27025423057551360;-13676191209381 -50 2702542\
    3055486976;3673090664261 -47 27025423055454720;-7932772568903 -49 27025423055454272;-10953\
    154449015 -51 27025423055454216;-947108521595 -51 27025423055454209;48976467460893 -51 270\
    25423055454208;-63519788516841 -51 27025422923366400;7585433951721 -49 27025422923334144;3\
    451012857329 -48 27025422923333696;5284402483179 -46 27025422923333640;-715786811025 -51 2\
    7025422923333633;333712880207395 -51 27025422923333632;-15284734553275 -49 270254229212692\
    48;-248299849385 -47 27025422921240576;-286026227041531 -52 27025422921236992;-18392862968\
    8823 -52 27025422921236544;23599225616761 -51 27025422921236488;11215481919679 -51 2702542\
    2921236481;-246866098438691 -51 27025422921236480;-1090546780441 -51 27025422917074944;129\
    46138561063 -52 27025422917042688;8483456554595 -52 27025422917042240;6080131640897 -52 27\
    025422917042184;53152150349525 -52 27025422856257536;869906297961 -52 27025422856225280;-4\
    735318184465 -51 27025422856224832;39363761540587 -52 27025422856224776;-14744654114557 -5\
    1 27025422856224769;-63450822788265 -51 27025422856224768;45570936584849 -51 2702542285416\
    0384;-1333147907863 -51 27025422854131712;-6682217187615 -50 27025422854128128;56615498989\
    223 -52 27025422854127680;9629920126133 -51 27025422854127624;-4314530939253 -50 270254228\
    54127617;20508514078113 -51 27025422854127616;1257083775721 -49 27025422849966080;-1342379\
    298673 -51 27025422849937408;-3761101688489 -52 27025422849933824;5213150267207 -51 270254\
    22849933376;-862063379247 -51 27025422849933320;330716895297 -52 27025422847868928;-156101\
    2074605 -50 27025422847840256;37153902245 -45 27025422847836224;-8544917720527 -51 2702542\
    2789148672;-26245260096247 -51 27025422789116416;5296389301623 -51 27025422789115968;-2435\
    0635216605 -52 27025422789115912;-6358936279809 -50 27025422789115905;30275800458175 -49 2\
    7025422789115904;-15406771325313 -51 27025422787051520;-41444767497855 -51 270254227870192\
    64;-25987961671687 -51 27025422787018816;-5866221723361 -50 27025422787018760;-27500700339\
    87 -51 27025422787018753;-28585611095625 -50 27025422787018752;791755648335 -49 2702542278\
    2857216;2160461615481 -49 27025422782828544;-12958009466741 -52 27025422782824960;94956889\
    032809 -52 27025422782824512;-7819849766131 -51 27025422782824456;270012582531 -52 2702542\
    2780760064;-102121580991 -48 27025422780731392;-2358207856905 -50 27025422780727808;-71038\
    548180025 -52 27025422780727360;-408187482699 -50 27025422780727304;-1495081132387 -49 270\
    25422778630656;10699603516839 -52 27025422778630152;4675294163399 -50 27025422722039808;84\
    06831903977 -46 27025422722007552;-7618696243265 -52 27025422722007104;5765695494247 -46 2\
    7025422722007048;5254057107139 -46 27025422722007041;599097210676575 -51 27025422722007040\
    \x3b-60467594312121 -50 27025422719942656;-2890478728953 -51 27025422719913984;19445844534\
    3473 -51 27025422719910400;-16843974252733 -52 27025422719909952;-6739111379741 -49 270254\
    22719909896;61485887806041 -51 27025422719909889;5254163223221 -51 27025422719909888;23285\
    9824894887 -52 27025422715748352;265169924067 -49 27025422715719680;-19862020785655 -49 27\
    025422715716096;-2397768840647 -48 27025422715715648;37639504392449 -51 27025422715715592;\
    118516375314003 -51 27025422715715585;264532348811925 -51 27025422715715584;-992393950211 \
    -48 27025422713651200;-10705883232267 -50 27025422713622528;-34614590451663 -51 2702542271\
    3618944;50627640487005 -51 27025422713618496;11647362555001 -51 27025422713618440;-4059468\
    3712987 -51 27025422713618433;-16611219793005 -51 27025422713618432;54916826389223 -51 270\
    25422711554048;3259209782857 -49 27025422711525376;8194754915031 -49 27025422711521792;-27\
    819529853537 -50 27025422711521344;53213450760619 -51 27025422711521288;51248993425 -48 27\
    025422711521281;-368415204835 -51 27025422711521280;1234734850975 -47 27025422709456896;-2\
    237927957223 -50 27025422709428224;-1557713765939 -48 27025422709424640;-439137816673 -47 \
    27025422709424192;-126959483278385 -51 27025422709424136;172836029801203 -51 2702542270942\
    4129;437814754422793 -51 27025422709424128;-319712943882111 -52 27025422587822080;-1859607\
    90096809 -52 27025422587789824;-60165698522609 -50 27025422587789376;15382325685081 -49 27\
    025422587789320;8383048526229 -49 27025422587789313;-73261660234113 -50 27025422587789312;\
    -95680920150103 -52 27025422585724928;7498691123623 -51 27025422585696256;-19176582058411 \
    -48 27025422585692672;-132518529440043 -52 27025422585692224;-8294441841299 -51 2702542258\
    5692168;-4786348419737 -51 27025422585692161;-22715071651857 -49 27025422585692160;-422821\
    33351627 -52 27025422581530624;-714757232971 -51 27025422581501952;-113598580477583 -52 27\
    025422581498368;-36507654136879 -52 27025422581497920;92051252797977 -52 27025422581497864\
    \x3b74009600754205 -51 27025422581497857;-141223747025691 -51 27025422581497856;2578822275\
    117 -49 27025422579433472;-10886662127803 -51 27025422579404800;2288690582197 -51 27025422\
    579401216;-12169089693789 -51 27025422579400768;19327340800099 -51 27025422579400712;-4958\
    481627029 -51 27025422579400705;5022969042979 -49 27025422579400704;133801353579401 -52 27\
    025422577336320;89902206819 -48 27025422577307648;-13717773173255 -51 27025422577304064;36\
    246924621733 -51 27025422577303616;-13567051333509 -50 27025422577303560;6446397583997 -5\
    0 27025422577303553;31630232858767 -51 27025422577303552;-126747095954057 -51 270254225752\
    39168;-1048787634013 -49 27025422575210496;-12597367582363 -49 27025422575206912;-10354379\
    9722407 -51 27025422575206464;37871101578179 -51 27025422575206408;441158969097 -46 270254\
    22575206401;-218812888558249 -51 27025422575206400;-14617990060261 -52 27025422571044864;-\
    2055571184309 -50 27025422571016192;-16906537094445 -50 27025422571012608;-3857205616713 -\
    48 27025422571012160;1875864308397 -48 27025422571012104;3532914751349 -48 270254225710120\
    97;14789612047591 -51 27025422571012096;49706960515869 -52 27025422453604352;-931000762350\
    1 -51 27025422453572096;-15445101895387 -52 27025422453571648;-67001135750879 -51 27025422\
    453571592;3158813249307 -50 27025422453571585;-27292598607835 -48 27025422453571584;608272\
    2126759 -48 27025422451507200;2465687173953 -51 27025422451478528;79098338810097 -51 27025\
    422451474944;119289753626529 -52 27025422451474496;-22504156985577 -51 27025422451474440;-\
    36766940837903 -51 27025422451474433;171412012363057 -51 27025422451474432;-1367382159811 \
    -49 27025422447312896;-5568178549543 -50 27025422447284224;1773006428487 -51 2702542244728\
    0640;-9408554200965 -52 27025422447280192;5738843592957 -52 27025422447280136;285237097328\
    9 -50 27025422445215744;3923045212589 -50 27025422445187072;-514223924203 -49 270254224451\
    83488;-32911238221 -49 27025422445183040;-4739487085443 -52 27025422445182984;-26701354274\
    09 -51 27025422443118592;-6820359193201 -51 27025422443089920;-5944962522609 -52 270254224\
    43086336;211453566197 -50 27025422443085888;-23322775135041 -52 27025422443085832;-1402877\
    32268695 -52 27025422441021440;-1961197661639 -51 27025422440992768;-13498915393695 -51 27\
    025422440989184;-56247604898331 -52 27025422440988736;-6265313137401 -48 27025422440988680\
    \x3b-68307049453867 -51 27025422440988673;-133783091956719 -51 27025422440988672;-33436275\
    309063 -52 27025422436827136;-4975690295703 -51 27025422436798464;55495205767017 -52 27025\
    422436794880;30302749596749 -52 27025422436794432;-12238380203009 -51 27025422436794376;-6\
    530607540649 -49 27025422436794369;11818927754693 -49 27025422436794368;-9158465041607 -5\
    2 27025422432632832;8984971226041 -51 27025422432604160;6141702778253 -52 2702542243260057\
    6;-6636372170147 -52 27025422432600128;-3402826088483 -51 27025422432600072;-2949667212206\
    5 -49 27025420775882752;-226534496140053 -51 27025420775850496;-16314754732577 -51 2702542\
    0775850048;-228343869037857 -50 27025420775849992;16963054265199 -51 27025420775849985;-58\
    9421828960531 -51 27025420775849984;-262263003869623 -51 27025420769591296;-4793955142598\
    3 -48 27025420769562624;37259611848339 -50 27025420769558592;-275013396678091 -51 27025420\
    769558536;-109615310317693 -51 27025420769558529;-148953759231473 -51 27025420769558528;-1\
    29931999771455 -51 27025420708773888;66104329376911 -51 27025420708745216;-23260127768056\
    9 -51 27025420708741632;28908556307245 -51 27025420708741184;-225653023413539 -51 27025420\
    708741128;-78192176453413 -51 27025420708741121;165582609817767 -51 27025420708741120;-278\
    43628451215 -50 27025420706676736;-174222338973759 -51 27025420706644480;-45976554947089 -\
    50 27025420706644032;-17009193558975 -51 27025420706643976;27906554361085 -50 270254207066\
    43969;-32075091137929 -51 27025420706643968;-3607252225135 -46 27025420702482432;-44727711\
    609869 -48 27025420702453760;4091559330383 -51 27025420702450176;-78293299201547 -50 27025\
    420702449728;-71431630669031 -51 27025420702449672;121760812668837 -51 27025420702449665;-\
    12183952326625 -47 27025420702449664;-59608332632123 -51 27025420700385280;-6073483774676\
    7 -51 27025420700356608;-2722667770053 -49 27025420700353024;-17373547921689 -50 270254207\
    00352576;9363483443555 -51 27025420700352520;4316335303343 -50 27025420700352513;273474196\
    35267 -51 27025420700352512;-2650682108783 -46 27025420635373568;-69869958166529 -51 27025\
    420635344896;3699980066685 -51 27025420635341312;33261438167441 -51 27025420635340864;-181\
    01403216875 -49 27025420635340808;-15428877948825 -49 27025420635340801;-192955798648863 -\
    51 27025420635340800;11187925136187 -49 27025420633276416;-28539610371317 -51 270254206332\
    47744;-702279982489 -46 27025420633244160;-220044741207 -49 27025420633243712;-50241591552\
    47 -51 27025420633243656;9225007546187 -51 27025420633243649;23515071328101 -51 2702542063\
    3243648;9487311568211 -51 27025420631147008;-224501335754947 -51 27025420568264704;1843708\
    04979561 -51 27025420568236032;337802327575997 -52 27025420568232448;-159871103140837 -51 \
    27025420568232000;168818573913775 -51 27025420568231944;32905026553587 -49 270254205682319\
    37;-1389173474986691 -50 27025420568231936;-115830263742457 -50 27025420566167552;45584200\
    2470989 -52 27025420566138880;84365278367119 -51 27025420566135296;1208177938159 -47 27025\
    420566134848;40915533599223 -49 27025420566134792;18630455850887 -49 27025420566134785;-37\
    3810428374669 -51 27025420566134784;-8533571882399 -49 27025420564070400;-416484958199 -4\
    6 27025420564038144;1524305783113 -51 27025420564037696;-2014739938129 -51 270254205640376\
    40;-14081184722017 -51 27025420564037633;-78900599001429 -49 27025420564037632;-3136789132\
    49303 -51 27025420561973248;-106228591420835 -50 27025420561940992;-3055010584265 -49 2702\
    5420561940544;-183299306387777 -51 27025420561940488;-216065670098721 -51 2702542056194048\
    1;-6952384833851 -47 27025420561940480;166494445300367 -51 27025420434046976;-100566554497\
    03 -51 27025420434018304;40775709763235 -51 27025420434014720;6428290701101 -46 2702542043\
    4014272;-47564102320139 -49 27025420434014216;11122889873089 -49 27025420434014209;1486908\
    82641159 -50 27025420434014208;-57501027746955 -50 27025420431949824;48641355854147 -51 27\
    025420431921152;928036595453 -49 27025420431917568;-732669812557 -51 27025420431917120;-39\
    791182469119 -51 27025420431917064;14181450880067 -49 27025420431917057;50028557904321 -4\
    9 27025420431917056;20460567757845 -51 27025420429852672;7586807513679 -51 270254204298204\
    16;10048913774653 -48 27025420429819968;18724123882833 -51 27025420429819912;999030970134\
    5 -51 27025420429819905;44999651505619 -50 27025420429819904;-240041529109141 -50 27025420\
    427755520;-23833214027031 -51 27025420427723264;-133236663420541 -51 27025420427722816;-17\
    50442832637 -49 27025420427722760;-32833485445463 -51 27025420427722753;-232088921178157 -\
    51 27025420427722752;-37264972065265 -49 27025420423561216;-5421124112473 -50 270254204235\
    28960;-36813307479417 -51 27025420423528512;34822537443019 -51 27025420423528456;-35329658\
    78829 -48 27025420423528449;39383349341433 -51 27025420423528448;876986111773 -51 27025375\
    611584520;11909167168163 -51 27025375605297152;113053513507 -46 27025375605293064;12464998\
    544805 -51 27025375603195968;-28689909354343 -51 27025375468978240;-9065711833601 -50 2702\
    5375468978184;31032512334765 -51 27025375464783880;930301364625 -50 27025375206838272;-102\
    3054132721 -51 27025375206834688;455046796901 -49 27025375206834240;7197050411627 -50 2702\
    5375206834184;-12689371004155 -50 27025375200546816;24275208537119 -51 27025375200542784;2\
    2234688306551 -51 27025375200542728;14451758888471 -51 27025375196352512;-1370553232751 -4\
    8 27025375196348928;-2898491771423 -50 27025375196348424;14856934480645 -51 27025375192154\
    176;15105652000541 -51 27025375192154120;-6575686366363 -51 27025375190057472;-12214290776\
    67 -51 27025375190056968;4262221510001 -51 27025375187963904;6877219820109 -50 27025375187\
    959816;-3486273671161 -52 27025358498856960;50503125861 -44 27025358498824256;696047404844\
    7 -51 27025358492565504;-7636822413547 -52 27025358492532800;7624543051567 -52 27025358431\
    748096;-15275036230097 -51 27025358431715840;3314921876095 -50 27025358431715392;-17868570\
    41915 -52 27025358429650944;-1246542803737 -51 27025358429618688;-20956864420085 -52 27025\
    358429618240;12037491421029 -52 27025358425456640;-8534587885123 -51 27025358425427968;273\
    9136406673 -49 27025358425423936;10708930349673 -52 27025358423359488;4501827350883 -50 27\
    025358423330816;-3339480513561 -49 27025358423326784;-3836475883779 -52 27025358291238912;\
    -2714498073059 -50 27025358291210240;-14762487739823 -50 27025358291206208;13832464626307 \
    -52 27025358289141760;-8917978074569 -50 27025358289113088;-12424528925235 -51 27025358289\
    109504;-4386275483389 -51 27025358289109056;-2840535790447 -51 27025358284915200;152987354\
    81493 -51 27025358284914752;-1476918490651 -49 27025358157021184;-669092872759 -51 2702535\
    8156992512;22249735603975 -52 27025358156988480;-6899168852853 -51 27025358154924032;49981\
    07846935 -50 27025358154895360;5884219396959 -49 27025358154891776;-20070361596025 -51 270\
    25358154891328;4272623502265 -51 27025358150729728;895863958453 -48 27025358150697472"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-203\
    4479720405 -49 27025358150697024;-11114456891163 -52 27025358146535424;117916075403 -44 27\
    025358146503168;3379476401941 -52 27025358146502720;-15974608460709 -51 27025358029094912;\
    -227814916105 -51 27025358029062656;-14830578018783 -51 27025358029062208;-20388732564037 \
    -52 27025358026997760;-5866399956147 -50 27025358026969088;-4263764126847 -51 270253580269\
    65504;24570046333033 -52 27025358026965056;-345339635035 -49 27025358022803456;-2127989450\
    797 -50 27025358022774784;10385197097117 -51 27025358022770752;4513480513993 -51 270253580\
    20706304;-8827725380755 -51 27025358020677632;-11652273791135 -52 27025358020673600;154645\
    1480615 -51 27025358016512000;-33796306637081 -51 27025358016483328;-73584066311 -47 27025\
    358016479744;-45784597093771 -52 27025358016479296;551337800661 -49 27025358012317696;2114\
    7073069729 -51 27025358012289024;-49473225389 -45 27025358012285440;-18368542844543 -51 27\
    025358012284992;-741791191643 -51 27025358010220544;-6448069286983 -51 27025358010188288;-\
    3040074374013 -51 27025358010187840;-125984396647 -52 27025358008123392;-4164159798635 -5\
    0 27025358008094720;36743502513917 -52 27025358008090688;-20923621230959 -50 2702535440521\
    6256;-28653628335649 -51 27025354405183552;321824340025679 -51 27025354405183496;129086650\
    700865 -51 27025354405183489;579947527902145 -51 27025354405183488;-17158587862195 -52 270\
    25354203889664;-46847901386517 -50 27025354203860992;149385414352583 -51 27025354203857408\
    \x3b23998125572531 -52 27025354203856960;-97252115237285 -51 27025354203856904;16235051519\
    3961 -50 27025354203856897;-526154827426121 -51 27025354203856896;-8740428881975 -49 27025\
    354201792512;6170398770181 -49 27025354201759808;75464903279507 -51 27025354201759752;-230\
    1836133843 -50 27025354201759745;23838201259883 -51 27025354201759744;-18561490775033 -52 \
    27025354197598208;32196140359903 -50 27025354197569536;-16654634738807 -51 270253541975659\
    52"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11025).take 283) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows).drop 273).take 283 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 273 283 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 1955).take 320) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.rows).drop 419).take 320 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 419 320
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 603
    (certificateNumeral% "564524343186178887217767658301241072107731965602035600454827547400215\
    1358395995807282197408051894620098744252790799585125600060869466465743693748620011206611\
    7750441807813522063509210601167895614029994252038448083031333923757637763112059846031950\
    54285250106104137031046018522710153760312464484401394587358549")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11025).take 283)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 1955).take 320) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5535970525113 -52 27025354197565504;5\
    6442733776775 -49 27025354197565448;-1733379403055 -48 27025354197565441;26880235402079 -4\
    8 27025354197565440;96647101787067 -52 27025354136780800;-22710369641593 -51 2702535413674\
    8096;-17081416960551 -48 27025354136748040;-19391251137443 -51 27025354136748033;-11824011\
    4884895 -50 27025354136748032;72119388681571 -52 27025354130489344;-56906478883477 -52 270\
    25354130460672;-27411227376379 -51 27025354130457088;23300278625603 -52 27025354130456640;\
    29708968735921 -49 27025354130456584;-36248519958435 -50 27025354130456577;70859468409273 \
    -50 27025354130456576;-3479325322221 -52 27025354128392192;-8989538717251 -50 270253541283\
    59488;53365886945761 -50 27025354002563072;-68039343383947 -51 27025354002530368;108652931\
    78209 -46 27025354002530312;413997988957469 -51 27025354002530305;846931365296031 -51 2702\
    5354002530304;-70885396064133 -49 27025353996271616;-177744753620423 -52 27025353996242944\
    \x3b-3228658697637 -51 27025353996239360;-134794599816005 -52 27025353996238912;3137290807\
    913 -50 27025353996238856;18141607626463 -50 27025353996238849;93887012205901 -49 27025353\
    996238848;-92294065244961 -52 27025353994174464;36176750967851 -52 27025353994141760;-8892\
    38605711 -47 27025353994141704;-30562220138641 -49 27025353994141697;-35306393874565 -49 2\
    7025353994141696;-44215773281361 -50 27025353989980160;-15452263995007 -51 270253539899474\
    56;-14604203946955 -49 27025353989947400;125220720055443 -51 27025353989947393;34818527067\
    2879 -51 27025353989947392;-463038162707157 -52 27025353734127616;-86253995666651 -51 2702\
    5353734098944;-74670427509899 -50 27025353734095360;-24448980035751 -50 27025353734094912;\
    -25364827201385 -51 27025353734094856;40442997735963 -49 27025353734094849;-3483214008999\
    1 -47 27025353734094848;-53088251291373 -49 27025353732030464;-102168275451657 -52 2702535\
    3732001792;-32270835340131 -51 27025353731998208;-73435980828695 -51 27025353731997760;458\
    44209566549 -51 27025353731997704;5625907110179 -50 27025353731997697;-147885542181813 -5\
    0 27025353731997696;-95019249761095 -50 27025353727836160;11873321402223 -52 2702535372780\
    7488;-28184006287975 -50 27025353727803904;1472851424119 -52 27025353727803456;12075428440\
    8555 -50 27025353727803400;2795864047131 -48 27025353727803393;86216180862865 -50 27025353\
    727803392;211784283342305 -52 27025353725739008;-1298731608249 -47 27025353725710336;-7645\
    730991081 -50 27025353725706752;-20923288093983 -52 27025353725706304;2075339753887 -49 27\
    025353725706248;-31333451107541 -50 27025353725706241;50288256256855 -49 27025353725706240\
    \x3b-725204839451929 -52 27025353721544704;-58500150925175 -50 27025353721516032;-27071695\
    160949 -50 27025353721512448;-18913513834659 -52 27025353721512000;14022281911359 -51 2702\
    5353721511944;-3061319298095 -49 27025353721511937;-20156515482389 -47 27025353721511936;-\
    840589733869 -51 27025353717350400;-69428290012991 -51 27025353717317696;-37885815123507 -\
    50 27025353717317640;18944935054885 -51 27025353717317633;-64984392757939 -50 270253537173\
    17632;-33003430034189 -51 27025353713156096;16221006992217 -51 27025353713127424;-40284919\
    56209 -51 27025353713123840;-5466730799017 -51 27025353713123392;18148543302145 -49 270253\
    53713123336;-19921351850653 -51 27025353713123329;13354033675777 -49 27025353713123328;-38\
    4494456143 -51 27023795262849088;-8380156449829 -51 27023794860195904;-14691932801867 -52 \
    27023794858098752;-421939142291 -51 27023794856001600;-335158294261 -47 27023794849710144;\
    -527577017755 -48 27023794847612992;-2463347410107 -50 27023794725978624;-15290567333307 -\
    52 27023794725978176;-18185214194831 -52 27023794721784320;15547074069639 -51 270237947217\
    83872;-1528883526431 -51 27023794719686720;-2917352685199 -52 27023794717590016;-154013920\
    70391 -52 27023794717589568;1580270780651 -50 27023794713395712;-2631375186599 -51 2702379\
    4713395264;9530613548513 -51 27023794711298112;-11422939408283 -52 27023794709201408;-2693\
    685796167 -50 27023794709200960;-1041490401877 -50 27023794658869312;-8077006974309 -52 27\
    023794646286400;1758418570895 -51 27023794642092544;-4246719667323 -52 27023794642092096;9\
    015816872839 -51 27023793115365440;14350656174035 -51 27023792712712256;-3421111342105 -5\
    2 27023792710615104;-2966814643537 -51 27023792708517952;1169696824431 -52 270237927022264\
    96;1192543635825 -52 27023792700129344;-2381784462855 -50 27023792578494976;-1540108661850\
    7 -52 27023792578494528;-2322293203081 -52 27023792574300672;5928002360171 -52 27023792574\
    300224;-11698461817373 -52 27023792572203072;-15145883602933 -52 27023792570106368;-106875\
    0531795 -50 27023792570105920;3776337957111 -52 27023792565912064;9194004142297 -52 270237\
    92565911616;337918366585 -48 27023792563814464;-129969756569 -46 27023792561717760;1001041\
    2032743 -52 27023792561717312;-7006187533513 -52 27023657823896064;13363676813433 -52 2702\
    3657823895616;-696322647201 -51 27023657689681920;-2796156561131 -51 27023657689678336;-95\
    1187172379 -51 27023657689677888;-9608616228159 -52 27023657689677832;341811366223 -52 270\
    23657689677825;-5490208965591 -52 27023657687584768;11670142840247 -52 27023657687580673;-\
    657805921535 -51 27023657685487616;7296897975047 -52 27023657685483528;387489072547 -49 27\
    023657555460608;-424381450279 -50 27023657555460160;623769924457 -50 27023657551269888;288\
    77766934683 -52 27023657551265800;4881599756251 -49 27023657551265793;-1471365064889 -48 2\
    7023657421246464;-4067903792311 -52 27023657421242880;27407284848391 -52 27023657421242432\
    \x3b-1191785981261 -51 27023657421242376;-1016146226231 -50 27023657421242369;255732411358\
    99 -52 27023657419149312;-6943718818407 -51 27023657419145728;-25280824048153 -52 27023657\
    419145280;4547792118523 -49 27023657419145224;-305812192487 -49 27023657419145217;-1236541\
    6703 -48 27023657417052160;-476475864445 -51 27023657417048576;7178358427765 -52 270236574\
    17048128;113067470147 -50 27023657417048072;1312396324101 -51 27023657412857856;-772111222\
    937 -51 27023657412854272;5902569424153 -52 27023657412853824;1188157819729 -48 2702365741\
    2853768;-11251907966261 -52 27023657412853761;5908217359303 -52 27023657410760704;-6960823\
    747757 -52 27023657410757120;-3581520553261 -50 27023657410756672;-2645001518731 -51 27023\
    657410756609;-51023358423 -48 27023657408663552;-4346709135297 -52 27023657408659968;29416\
    08207077 -51 27023657408659520;1381956370211 -49 27023657408659464;-349420314455 -52 27023\
    657354137600;-14854573818969 -52 27023657354134016;-7405254433829 -52 27023657354133568;12\
    738606602601 -52 27023657354133505;-11688815130765 -52 27023657349943296;-8737624629311 -5\
    1 27023657349939712;-1926551086485 -50 27023657349939264;-31695344815607 -52 2702365734993\
    9208;-18099654827689 -52 27023657349939201;-16799694489803 -52 27023657345748992;323254487\
    0119 -49 27023657345745408;15215734054389 -52 27023657345744960;-863590107609 -48 27023657\
    345744897;-10120221424399 -52 27023657341554688;-1852717828811 -48 27023657341551104;-2758\
    7236561861 -52 27023657341550656;-6651430729679 -52 27023657341550600;217943854307 -50 270\
    23657341550593;14368030172037 -52 27023657339457536;-12231726475115 -52 27023657339453952;\
    10571741457997 -51 27023657339453504;1960928044463 -51 27023657339453441;-946863854145 -5\
    0 27023657287025152;11276276080781 -52 27023657287024704;796960018007 -52 2702365728283443\
    2;-7508939077277 -51 27023657282830848;-1455293030437 -52 27023657282830400;-180459298441\
    1 -52 27023657282830344;18767824075743 -52 27023657282830337;-2658929346617 -51 2702365727\
    8636544;11712515013295 -52 27023657278636096;2882963663595 -51 27023657274445824;-50476115\
    03697 -52 27023657274442240;4579062044853 -52 27023657274441792;10338131161269 -52 2702365\
    7274441736;1592376375491 -52 27023657274441729;6220738911905 -52 27023657272348672;4944017\
    066319 -52 27023657272345088;8361067639345 -52 27023657272344640;-3773648219923 -51 270236\
    57272344577;-10221941621605 -52 27023657270247936;-17761493191567 -52 27023657270247488;74\
    7413466633 -52 27023657219919872;7705448349429 -52 27023657219916288;9405394354211 -51 270\
    23657219915840;-8606143172163 -51 27023657219915777;-10651040676917 -52 27023657215725568;\
    2388791169071 -52 27023657215721480;-7485841523105 -52 27023657215721473;-1093253718229 -5\
    0 27023657211531264;20253344033697 -52 27023657211527169;-7623110769829 -52 27023657207336\
    960;-1238219651269 -51 27023657207333376;16857380470143 -52 27023657207332928;264169292248\
    9 -50 27023657207332872;216068568757 -50 27023657207332865;148224858189 -49 27023657205239\
    808;-4375072587953 -51 27023657205236224;-3597726880257 -51 27023657205235776;-16877731100\
    067 -52 27023657205235713;30367849857 -48 27023657203142656;-5487011367553 -51 27023657203\
    139072;492205011151 -49 27023657203138624;3976043496279 -52 27023657203138561;-16588809486\
    99 -52 27023657201045504;30858598173 -46 27023657201041409;-4418482657301 -52 270236556764\
    12416;-636261695079 -50 27023655676411968;-7755212917033 -52 27023655542194688;-9104907699\
    135 -51 27023655542194240;2903049422225 -50 27023655407976960;227753945333 -50 27023655407\
    976512;-10383505818331 -52 27023655273759232;-13660567611611 -52 27023655273758784;1646201\
    307993 -51 27023655271662080;-6268713068257 -50 27023655271661632;-1795570721721 -51 27023\
    655269564928;-3385853434823 -52 27023655269564480;2768377048019 -50 27023655265370624;-415\
    4164301675 -50 27023655265370176;-5822204488927 -50 27023655263273472;-905479725395 -49 27\
    023655263273024;-43270302889 -46 27023655261176320;-1341494883 -46 27023655261175872;-9575\
    646188257 -52 27023655206650368;24802935094837 -52 27023655206649920;-17159213667387 -52 2\
    7023655202456064;3193902184033 -50 27023655202455616;5349127544133 -51 27023655198261760;2\
    3062142197 -49 27023655198261312;-16488941666057 -52 27023655194067456;28329654797015 -52 \
    27023655194067008;407177185233 -49 27023655191970304;-9569137543167 -52 27023655191969856;\
    7142017117511 -51 27023655139541504;-5885607915533 -50 27023655139541056;-4066882345675 -5\
    1 27023655135347200;-3877543877087 -51 27023655135346752;-11757189319935 -52 2702365513115\
    2896;10825044908769 -52 27023655131152448;-9356401137997 -52 27023655126958592;-1323906249\
    907 -47 27023655126958144;8560064727461 -51 27023655124861440;652953042399 -50 27023655124\
    860992;-17893284577647 -52 27023655122764288;-3683587760103 -51 27023655122763840;-4533714\
    643009 -51 27023653126307840;-3799449972411 -52 27023653126279168;-108631337563 -52 270236\
    53126275080;-1590315871041 -50 27023653126275073;-1555153827763 -51 27023653124182016;1731\
    3981294603 -52 27023653124177921;-11699703142861 -52 27023653122084864;11863904569639 -52 \
    27023653122080776;3293314894409 -51 27023653115822080;179310463795 -47 27023653115793408;-\
    12313540899131 -52 27023653115789313;-282478692045 -49 27023653113724928;-1633641215123 -5\
    2 27023653113696256;239293847227 -48 27023653113692168;24327598397 -52 27023653059170304;3\
    785038173659 -52 27023653059166209;618931166051 -52 27023653055004672;-4130506487405 -50 2\
    7023653054976000;-20555915515647 -52 27023653054971912;-22843242635839 -51 270236530549719\
    05;16366680810725 -52 27023653050781696;28456472415831 -52 27023653050777601;-283403692460\
    9 -50 27023653046616064;-1977352134605 -49 27023653046587392;-79734189617231 -52 270236530\
    46583304;-6986527925161 -51 27023653046583297;608260439719 -49 27023653044490240;109676715\
    35599 -52 27023653044486145;3779814409093 -52 27023652924952576;-3572463349077 -52 2702365\
    2924948481;3101293388861 -52 27023652912398336;4921623220981 -49 27023652912369664;-327330\
    77583431 -52 27023652912365576;-2744606474975 -49 27023652912365569;-825652349115 -51 2702\
    3652910301184;1944404165119 -51 27023652910272512;-1866014834903 -50 27023652910268417;774\
    8243881851 -51 27023652906078208;-1134539921231 -52 27023652906074113;46133731011119 -52 2\
    7023649233965056;495847506931 -51 27023648831340544;-4022132052727 -49 27023648831311872;-\
    4238244477123 -51 27023648829214720;2296037490959 -48 27023648820854784;21020090088255 -5\
    1 27023648820826112;1404349749941 -49 27023648697122816;2699819920799 -51 2702364869709414\
    4;-668061801693 -50 27023648692928512;-8955560819269 -51 27023648692899840;-1475328503147 \
    -50 27023648688705536;-16595355521095 -51 27023648684539904;2821067541221 -51 270236486845\
    11232;38762986265183 -52 27023648680345600;279894494475 -45 27023648680316928;175039697911\
    53 -51 27023648629985280;-408116213027 -48 27023648617431040;-11735778344877 -51 270236486\
    17402368;-1943918569687 -51 27023648613236736;-9359733502773 -51 27023648613208064;3434988\
    7169299 -52 27023648611110912;2057430281731 -52 27023589104418880;6532833865801 -51 270235\
    88970205184;38838057751 -52 27023588970201152;-2292056836697 -50 27023588970201096;-294956\
    10551623 -52 27023588970201089;757041228795 -50 27023588968108032;169371433751 -45 2702358\
    8968103937;8064836380579 -51 27023588966010880;15876204744435 -52 27023588966006792;-88465\
    92674487 -52 27023588701769728;1052901383959 -48 27023588701765696;-22737102400677 -52 270\
    23588701765640;-3340561013707 -52 27023588701765633;2134351776569 -52 27023588699672576;-2\
    164409290217 -51 27023588699668544;5181091999543 -52 27023588699668488;-32725902755 -51 27\
    023588699668481;399097228599 -47 27023588697575424;12026143892109 -52 27023588697571392;56\
    51790544663 -52 27023588697571336;-6053658281223 -51 27023588691283968;-2764790037431 -52 \
    27023588691279936;-6843129001325 -52 27023588691279873;-2756642279507 -50 2702358868918681\
    6;-2057481331071 -52 27023588689182784;-6243044071451 -52 27023588689182728;2540898146921 \
    -51 27023588567552000;4063929693335 -50 27023588567548416;10202789734683 -52 2702358856754\
    7968;236236100079 -52 27023588567547905;-29612669405343 -52 27023588563357696;-40046287903\
    65 -52 27023588563354112;-3150985771637 -51 27023588563353664;-5810230888265 -52 270235885\
    63353608;4303058501187 -52 27023588563353601;53319261581965 -52 27023588554969088;-2697290\
    543055 -51 27023588554965504;-2997834526979 -51 27023588554965056;14792293997599 -52 27023\
    588554965000;9764734364373 -51 27023588554964993;-11278026684209 -52 27023588552871936;-82\
    05185644769 -52 27023588552867904;-6147734605797 -50 27023588552867841;-5704950533997 -51 \
    27023588550774784;-330963326275 -49 27023588550771200;-15414820070003 -51 2702358855077075\
    2;-6394078159669 -50 27023588550770689;205447054839 -48 27023588500443136;5908397080765 -5\
    2 27023588500439104;-7814508829055 -52 27023588500439041;1453149655945 -49 270235884962488\
    32;13653919003343 -52 27023588496244744;-12560075503371 -51 27023588496244737;-22512793209\
    61 -52 27023588487860224;3932044196679 -49 27023588487856192;-34975992475601 -52 270235884\
    87856136;-3571291769519 -51 27023588487856129;-2960255859065 -52 27023588483665920;-409556\
    5002395 -51 27023588483662336;3353376301029 -51 27023588483661888;-309204941037 -47 270235\
    88483661825;-28466035528229 -52 27023588481568768;-514090632005 -50 27023588481564673;9875\
    958555267 -51 27023586956935232;15054628692603 -52 27023586822717504;6629759782817 -50 270\
    23586554282048;40532962080815 -52 27023586552184896;2559087972957 -51 27023586550087744;-8\
    543268760363 -50 27023586543796288;-269873334901 -48 27023586541699136;2460887579307 -51 2\
    7023586420064768;3779738297317 -49 27023586420064320;-40888025853593 -52 27023586415870464\
    \x3b-17405031622691 -51 27023586415870016;297585163617 -50 27023586407481856;1196334086031\
    5 -50 27023586407481408;45349138505667 -51 27023586405384256;-5439707772951 -51 2702358640\
    3287552;-20911406715765 -51 27023586403287104;26157778818751 -52 27023580380270592;3368221\
    512825 -49 27023580380266504;-13966602371657 -51 27023580380266497;1710502949915 -51 27023\
    580378173440;10473869535457 -50 27023580378169345;6023247221023 -51 27023580376076288;5127\
    137048213 -50 27023580376072200;8224042050663 -52 27023580111835136;-2975881875823 -49 270\
    23580111831048;5300611182773 -51 27023580111831041;7694343828371 -51 27023580109737984;-18\
    19739468351 -51 27023580109733896;-2995547842107 -51 27023580109733889;-8382288628693 -51 \
    27023580107640832;-5967000601085 -51 27023580107636744;-680017062289 -50 27023580101349376\
    \x3b-6178174147485 -50 27023580101345281;-665979113583 -51 27023580099252224;233739254173\
    9 -51 27023580099248136;384602065599 -51 27023579977617408;-28020525566237 -52 27023579977\
    613313;-13746551300771 -50 27023579973423104;-11546025572863 -49 27023579973419016;-111570\
    2554881 -51 27023579973419009;4956800122667 -50 27023579965034496;4750754805685 -50 270235\
    79965030408;-117603397687 -51 27023579965030401;5272074829039 -51 27023579960840192;460259\
    8350205 -49 27023579960836097;-2081303334343 -49 27023579910508544;-334641539995 -47 27023\
    579910504449;-2104851307851 -50 27023579906314240;-53162775735 -49 27023579906310152;-8226\
    069213473 -51 27023579906310145;-14994606082969 -50 27023579897925632;-7443311235217 -49 2\
    7023579897921544;12138439543 -45 27023579897921537;-263906444309 -50 27023579893731328;-82\
    61795416875 -50 27023579893727233;17537896843825 -50 27023579891634176;-1796891309727 -51 \
    27023579891630081;61652621134047 -50 27023578367033344;-7830797128407 -46 2702357836700467\
    2;-478533804732649 -51 27023578367001088;-257683997347147 -51 27023578367000640;-121122712\
    047441 -51 27023578367000577;-1000888899774861 -51 27023578367000576;248471311010017 -51 2\
    7023578232815616;-1183212468915563 -51 27023578232786944"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-246154776636469 -51 270235782327\
    83360;-226522268520299 -51 27023578232782912;-30874976006465 -50 27023578232782856;1639971\
    0857481 -50 27023578232782849;-359954431289101 -49 27023578232782848;-457703633185 -46 270\
    23578230718464;-38518802706857 -47 27023578230689792;55650328877225 -49 27023578230686208;\
    -41897162011275 -49 27023578230685760;26556592371631 -50 27023578230685697;-14858726558602\
    71 -51 27023578230685696;141800756439331 -51 27023578228621312;18997572687767 -48 27023578\
    228592640;-6144293531919 -46 27023578228589056;74614081675555 -51 27023578228588608;228312\
    929569301 -50 27023578228588552;683359190726113 -51 27023578228588544;11123205826449 -47 2\
    7023577964380160;-340942494187285 -51 27023577964351488;115597273809391 -51 27023577964347\
    904;-341230150386717 -51 27023577964347456;966371374653959 -51 27023577964347400;190011500\
    223103 -51 27023577964347393;9034030641857 -51 27023577964347392;518567580271077 -51 27023\
    577962283008;-58022188568923 -48 27023577962254336;73207414156727 -49 27023577962250752;-8\
    906463256271 -47 27023577962250304;431952498745049 -50 27023577962250248;-98369867368309 -\
    51 27023577962250241;363815750611955 -51 27023577962250240;247653677269119 -51 27023577960\
    185856;-143720603147395 -50 27023577960157184;-10629105520675 -50 27023577960153600;187454\
    78280589 -48 27023577960153152;404955802508755 -51 27023577960153096;-121068633204897 -51 \
    27023577960153088;98021155647183 -51 27023577953894400;-98502943157083 -51 270235779538657\
    28;110381334109505 -51 27023577953862144;5067283661617 -50 27023577953861696;1029224265004\
    43 -50 27023577953861633;435686090913519 -51 27023577953861632;298958140828747 -51 2702357\
    7951797248;-9823518728967 -47 27023577951768576;71340736345197 -50 27023577951764992;13264\
    639988289 -48 27023577951764544;600340388183473 -51 27023577951764488"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11308).take 136) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows).drop 44).take 136 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 44 136 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 2275).take 405) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows).drop 227).take 405 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 227 405 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 541
    (certificateNumeral% "115407701308356525283156467147629441082730594530344200247260110089240\
    3362598584013017180309395116715528846038342603306169974450988652266645641710749751573603\
    7422676574186265732027329580814094413616998709290842814418081727390048534502489191391548\
    432883316322858180769059703297")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11308).take 136)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 2275).take 405) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "522269035112811 -51 27023577951764480\
    \x3b-46491236492341 -51 27023577830162432;-277453957032415 -51 27023577830133760;-18521702\
    016443 -51 27023577830130176;-263903931188825 -51 27023577830129728;455412039335797 -51 27\
    023577830129665;-1487781679579 -45 27023577830129664;446835729441089 -51 27023577825968128\
    \x3b-14859956425753 -47 27023577825939456;7234638681797 -47 27023577825935872;-11654068308\
    5769 -49 27023577825935424;256372000121507 -51 27023577825935368;177497457416891 -51 27023\
    577825935361;-97830691745783 -50 27023577825935360;469973498156925 -51 27023577817579520;-\
    308590904243827 -50 27023577817550848;161107010307961 -50 27023577817547264;4517790002878\
    9 -50 27023577817546816;724057264774259 -51 27023577817546760;239649292471957 -51 27023577\
    817546753;469298242012511 -50 27023577817546752;26723210422505 -51 27023577813385216;-3342\
    4663119199 -49 27023577813356544;137185104893077 -50 27023577813352960;8235419452397 -51 2\
    7023577813352512;37075262986113 -49 27023577813352449;147486370155905 -51 2702357781335244\
    8;-171794424799 -50 27023245507035200;-4310306453147 -51 27023245372821504;-4104592549828\
    9 -52 27023245372817472;33340300242629 -52 27023245368627200;30976139709105 -51 2702324536\
    8623112;-6620619820697 -51 27023245238603776;-34663273243775 -52 27023245238600192;1595395\
    203389 -49 27023245238599744;3032502526101 -51 27023245234409472;12129927095581 -51 270232\
    45234405888;9322533676163 -50 27023245234405440;35062085258661 -51 27023245234405384;37569\
    833371371 -52 27023245232312320;9141931617565 -51 27023245232308288;22689677870181 -50 270\
    23245232308232;-332612800893 -49 27023245230215168;10837145100017 -51 27023245230211584;-6\
    169639590747 -51 27023245171494912;36932044136277 -52 27023245171490880;-3434456201045 -5\
    0 27023245167300608;-34134535314649 -52 27023245167296576;-326785652255 -45 27023245167296\
    520;727872396711 -50 27023245163106304;726367534015 -50 27023245163102720;-13925193884441 \
    -52 27023245163102272;-19266841993667 -51 27023245163102216;38406543576925 -52 27023245161\
    009152;6136223531383 -51 27023245161005120;60200372723311 -52 27023245161005064;1179780667\
    4317 -51 27023245104386048;-19634488084979 -51 27023245104382016;-1117446430007 -51 270232\
    45100191744;-421939142291 -51 27023245100187712;7133541505347 -50 27023245100187656;-57190\
    69186363 -51 27023245095997440;-2382062927941 -49 27023245095993856;6315477947135 -50 2702\
    3245095993408;48125311355691 -51 27023245095993352;-278463920979 -45 27023245093900288;-42\
    24062288155 -51 27023245093896256;-1610204712519 -48 27023245093896200;33033615822247 -52 \
    27023245091803136;-527577017755 -48 27023245091799104;30310766184389 -51 27023245091799048\
    \x3b990176392645 -48 27023244970168320;-51321228534655 -52 27023244970164736;-231445660048\
    23 -52 27023244970164288;-1255042237113 -47 27023244965974016;-18021415629185 -52 27023244\
    965970432;-80184149537167 -52 27023244965969984;500113260543 -46 27023244965969928;1355135\
    2972885 -51 27023244963876864;13709777689753 -51 27023244963873280;-3651578002859 -49 2702\
    3244963872832;4620739801535 -50 27023244963872776;-317382238765 -50 27023244961779712;1124\
    2552572155 -52 27023244961776128;-17723371190185 -52 27023244961775680;4721426311547 -49 2\
    7023244959682560;-2575107058205 -49 27023244959678976;111998701769 -47 27023244959678528;-\
    16694789142455 -51 27023244959678472;-3558398538179 -50 27023244957585408;4607037550143 -5\
    1 27023244957581824;338672489311 -50 27023244957581376;8734479614237 -50 27023244957581320\
    \x3b5653668869163 -49 27023244955488256;-27364960562347 -51 27023244955484224;701451167599\
    3 -50 27023244955484168;1201578328683 -51 27023244953391104;-10842379501363 -52 2702324495\
    3387520;-5528593523019 -50 27023244953387072;7764278253161 -51 27023244903059456;-89919327\
    2089 -50 27023244903055424;-66828564125 -45 27023244898865152;-2973918371543 -50 270232448\
    98861120;10690384402325 -50 27023244898861064;-279156200631 -46 27023244894670848;-9141784\
    176791 -51 27023244894667264;3914772970711 -51 27023244894666816;30349685477263 -51 270232\
    44894666760;-2173306755569 -49 27023244892573696;12589364137983 -50 27023244892569664;-924\
    4612363047 -51 27023244892569608;1917687590351 -51 27023244890476544;-44284760070077 -52 2\
    7023244890472512;15511924105135 -51 27023244890472456;4998499157751 -51 27023244886282240;\
    -19528750013281 -51 27023244886278656;2051449530345 -52 27023244886278208;4826295414229 -5\
    1 27023244886278152;1542567801459 -48 27023244884185088;6658027942563 -51 2702324488418105\
    6;34812058630571 -52 27023244884181000;1028128647317 -47 27023243359551552;2053202152481 -\
    51 27023243225333824;7715964211465 -52 27023243091116544;3762101721289 -52 270232430911160\
    96;24465653619527 -51 27023243024007232;-3421111342105 -52 27023243019812928;211515962524\
    9 -51 27023243015619072;1694215455961 -50 27023243015618624;10682379701945 -51 27023243013\
    521472;10514596136143 -51 27023242956898368;-2966814643537 -51 27023242952704064;-25656067\
    787409 -52 27023242948510208;8780163841899 -52 27023242948509760;-10705637087755 -52 27023\
    242946412608;1192543635825 -52 27023242944315456;-41221705868015 -52 27023242822681088;-16\
    861323832791 -51 27023242822680640;-269165562981 -51 27023242818486784;-202525873729 -47 2\
    7023242818486336;34559604382297 -52 27023242816389632;-12263506399259 -51 2702324281638918\
    4;-2992285675847 -52 27023242814292480;9837405242693 -50 27023242814292032;-6548689849280\
    9 -52 27023242812195328;14919086646419 -51 27023242812194880;162610597473 -46 270232428100\
    98176;-5413410182035 -52 27023242810097728;11536721074901 -51 27023242808000576;-181805285\
    37915 -51 27023242805903872;-315669432433 -52 27023242805903424;-6167170027757 -52 2702323\
    6782915584;-162664074333 -47 27023236782886912;-9498474173167 -50 27023236782883328;-78897\
    10768989 -52 27023236782882824;-272653194755 -48 27023236778721280;4496980731081 -51 27023\
    236778692608;-25725086873059 -52 27023236778688520;-6537883391471 -52 27023236715806720;26\
    531791553231 -52 27023236715773960;-3521821101181 -50 27023236711612416;3381251321415 -50 \
    27023236711583744;37760567366977 -51 27023236711580160;14445702724471 -50 2702323671157965\
    6;-1670560329365 -49 27023236709515264;34426001843 -43 27023236709482504;214241639171 -49 \
    27023236648669184;-33185499393813 -51 27023236648665600;-4972996107127 -52 270232366445035\
    52;-41295526483 -47 27023236644474880;-6615522224727 -51 27023236644471296;-5562053860317 \
    -48 27023236644470792;7769800039441 -52 27023236642406400;113139082117 -47 270232366423777\
    28;2204509092345 -49 27023236642374144;75681291314483 -51 27023236642373640;1604056800852\
    1 -51 27023236640280576;2111675036377 -51 27023236640276992;88923866349 -51 27023236581588\
    992;-7437051626347 -51 27023236581560320;17581369272929 -51 27023236581556736;-92598628492\
    99 -52 27023236581556232;1576609959715 -51 27023236577394688;-1233109661759 -51 2702323657\
    7366016;-6405637768181 -49 27023236577362432;30639324122203 -51 27023236577361928;-1415338\
    472945 -51 27023236575297536;18914758903399 -51 27023236575268864;-3674872128927 -51 27023\
    236575265280;-94804080617207 -52 27023236575264776;707044531737 -51 27023236573200384;4671\
    882809929 -48 27023236573171712;-6579540160033 -50 27023236573168128;-25921274204041 -51 2\
    7023236573167624;7476025824113 -51 27023236571074560;6410910857443 -51 27023236571070976;6\
    731068530519 -51 27023236571070472;-4099160633265 -51 27023236514480128;5573276987367 -51 \
    27023236514451456;-6705987144961 -50 27023236514447872;5799789159747 -50 27023236514447368\
    \x3b-8910585653721 -52 27023236510285824;3382905094065 -51 27023236510257152;-146379653086\
    125 -52 27023236510253064;-23623659377439 -52 27023236508188672;-424874031709 -48 27023236\
    508160000;-866323505023 -50 27023236508156416;1014422118145 -45 27023236508155912;-1767415\
    53565 -52 27023236506091520;-6562834159421 -50 27023236506062848;-2309469648653 -50 270232\
    36506059264;-3356110443637 -51 27023236506058760;-89319871271 -51 27023236503994368;-10382\
    148980205 -51 27023236503965696;7646835825119 -51 27023236503962112;-25223639439593 -52 27\
    023236503961608;-468442795921 -52 27023236501897216;7129224472485 -51 27023236501868544;-2\
    3337041025065 -52 27023236501864456;278422524421 -45 27023236380233728;-12742323825707 -5\
    1 27023236380230144;789187635005 -49 27023236376068096;7937226504971 -51 27023236376039424\
    \x3b773704822635 -51 27023236376035840;-9806453997151 -51 27023236376035336;-406445855081 \
    -48 27023236373970944;510347995067 -50 27023236373942272;8957388360119 -51 270232363739386\
    88;7299233179819 -52 27023236373938184;2862871589061 -51 27023236371845120;1937951799361 -\
    49 27023236371841536;-1251292371829 -49 27023236369776640;149351558319 -47 270232363697479\
    68;-5281075980513 -49 27023236369744384;10439986421043 -50 27023236369743880;-18715590849\
    5 -48 27023236367679488;-727706375341 -48 27023236367650816;1276648178359 -49 270232363676\
    47232;-11604998266343 -51 27023236367646728;-138628365999 -51 27023236363456512;7693280784\
    17 -51 27023236363452928;-2669255266707 -52 27023236313153536;675889032677 -47 27023236313\
    124864;-2340359927765 -50 27023236313121280;-440446437397 -48 27023236313120776;-815087775\
    7413 -51 27023236308959232;14230260890085 -51 27023236308930560;4371966776395 -51 27023236\
    308926976;4093842133537 -50 27023236308926472;-4071138723467 -52 27023236306862080;9262505\
    704165 -51 27023236306833408;23167961707033 -51 27023236306829824;30421518132587 -51 27023\
    236306829320;-2315033457993 -50 27023236304764928;1992568005209 -48 27023236304736256;7986\
    21015909 -48 27023236304732672;53084881711785 -52 27023236304732168;340440181179 -49 27023\
    236302667776;-17334036984355 -51 27023236302639104;3681806436725 -50 27023236302635520;-13\
    2387780695709 -52 27023236302635016;3773413308163 -52 27023236300570624;-6292899282143 -5\
    1 27023236300541952;-451437021733 -51 27023236300538368;58547176633777 -52 270232363005378\
    64;962565992645 -49 27023236296376320;-2834166465577 -47 27023236296347648;2939715308397 -\
    51 27023236296344064;23166679039927 -51 27023236296343560;-5822321696869 -51 2702323629427\
    9168;-34980500713413 -51 27023236294250496;2662891405875 -50 27023236294246912;19058445094\
    749 -52 27023236294246408;-8704898528579 -52 27023234769620992;-4037605237123 -50 27023234\
    769616960;20488644087 -49 27023234635431936;-82353992372401 -52 27023234635403264;68829818\
    203435 -52 27023234635399232;11986209489641 -51 27023234635399176;-3148310264679 -47 27023\
    234635399169;-82376173903901 -51 27023234635399168;2295331621017 -49 27023234631237632;154\
    350704819061 -50 27023234631208960;-20361134279695 -51 27023234631204928;52564827773677 -5\
    0 27023234631204872;-62493802765471 -51 27023234631204865;53810532793341 -48 2702323463120\
    4864;-9101066523681 -50 27023234568323072;-34656838487491 -52 27023234568294400;2215907691\
    0515 -49 27023234568290368;17948987012417 -51 27023234568290312;-18342633393149 -50 270232\
    34568290305;-167037981551991 -51 27023234568290304;-25286899181359 -50 27023234564128768;-\
    16379073184513 -48 27023234564100096;37402217377613 -52 27023234564096064;-21160264164549 \
    -48 27023234564096008;20995210659663 -48 27023234564096001;-479142763727599 -50 2702323456\
    4096000;7125845254179 -51 27023234562031616;264560584174161 -52 27023234562002944;61184040\
    9601073 -52 27023234561998912;-1236672011039 -48 27023234561998856;157535939383097 -51 270\
    23234561998849;692565147522793 -51 27023234561998848;-7879898648279 -52 27023234501185536;\
    6163605271637 -50 27023234501181504;-104993096929431 -51 27023234497019904;-24392451927069\
    9 -52 27023234496991232;159798649946125 -52 27023234496987200;-29127158739281 -49 27023234\
    496987144;2382135455547 -51 27023234496987137;-82090317393119 -51 27023234496987136;-42356\
    894709609 -51 27023234494922752;-25366307199347 -49 27023234494894080;74912280979551 -51 2\
    7023234494890048;-66405979337123 -51 27023234494889992;20813197488441 -49 2702323449488998\
    5;-2244502473519 -45 27023234494889984;11732098919619 -52 27023234492796928;2340607982421 \
    -52 27023234492792896;-4825437744691 -50 27023234434105344;-71888845759641 -50 27023234434\
    076672;-10257656627869 -49 27023234434072640;20114613411661 -51 27023234434072584;-5846469\
    962467 -51 27023234434072577;-30545928426703 -51 27023234434072576;-295382379029907 -51 27\
    023234429911040;-21735210146049 -49 27023234429882368;-40416538216489 -49 2702323442987833\
    6;-39765619620285 -50 27023234429878280;-34039631292665 -49 27023234429878273;-55164853336\
    2341 -51 27023234429878272;228055829201859 -51 27023234427813888;294324468523157 -51 27023\
    234427785216;241692015974371 -50 27023234427781184;-33448778898337 -50 27023234427781128;3\
    3781189760733 -49 27023234427781121;2029203585186825 -51 27023234427781120;-9862867861920\
    1 -51 27023234425716736;-23922748395651 -50 27023234425688064;80161460540527 -51 270232344\
    25684032;-4020328853129 -50 27023234425683976;26692482490379 -50 27023234425683969;2965345\
    6566193 -50 27023234425683968;508701565849131 -51 27023234423619584;21671027600195 -50 270\
    23234423590912;23376221753489 -51 27023234423586880;3413285424321 -51 27023234423586824;22\
    8477867678251 -51 27023234423586817;1176517489487933 -51 27023234423586816;-1140014297453 \
    -48 27023234366996480;-705313296951 -45 27023234366967808;15076035175777 -49 2702323436696\
    3776;-1052727641025 -48 27023234366963720;-9629350513331 -51 27023234366963713;-3134654524\
    171 -51 27023234366963712;-218612275539701 -51 27023234362802176;-69547650349965 -50 27023\
    234362773504;-54985498590349 -51 27023234362769472;-60440597248679 -50 27023234362769416;-\
    73481252126127 -51 27023234362769409;-123752912026641 -51 27023234362769408;-1669420778490\
    27 -51 27023234360705024;-76493751094121 -50 27023234360676352;128520044947255 -52 2702323\
    4360672320;-172325087656283 -51 27023234360672264;130675445053829 -51 27023234360672257;-1\
    67313306757517 -51 27023234360672256;-213935726161607 -51 27023234358607872;-1670777982275\
    19 -52 27023234358579200;-20559303821967 -52 27023234358575168;-60182565737071 -51 2702323\
    4358575112;-1640423628557 -49 27023234358575105;-53136286346203 -50 27023234358575104;1846\
    5330925203 -47 27023234356510720;-69281838558417 -51 27023234356482048;119760328052017 -5\
    1 27023234356478016;-125622888522171 -51 27023234356477960;19809680672475 -49 270232343564\
    77953;-40273195827143 -51 27023234356477952;-90550955438949 -51 27023234354413568;-5923433\
    8306709 -51 27023234354384896;5266746205615 -48 27023234354380864;-25338375259621 -50 2702\
    3234354380808;3222845178005 -50 27023234354380801;-38477250961897 -51 27023234354380800;30\
    97572113007 -50 27023234232750080;-2481623951427 -51 27023234232746048;-8051417716997 -51 \
    27023234228584448;165693381490169 -52 27023234228555776;-111116650513255 -52 2702323422855\
    1744;-22988935916101 -51 27023234228551688;-33455005128875 -50 27023234228551681;471165295\
    40875 -50 27023234228551680;112100047221885 -51 27023234226487296;84579445005059 -52 27023\
    234226458624;25461398489129 -52 27023234226454592;27631811792397 -51 27023234226454536;-12\
    66257829033 -47 27023234226454529;15229224152555 -49 27023234226454528;29721206213635 -52 \
    27023234224361472;744423547103 -52 27023234224357440;29797782184359 -51 27023234222292992;\
    54797143788583 -51 27023234222264320;-11479680213617 -50 27023234222260288;-9275591235679 \
    -48 27023234222260232;-43388952019927 -51 27023234222260225;109071183036001 -51 2702323422\
    2260224;74238037103811 -51 27023234220195840;-45399641046457 -52 27023234220167168;-476271\
    12273943 -51 27023234220163136;-41413830354021 -51 27023234220163080;-14204040458115 -51 2\
    7023234220163073;59753051202427 -50 27023234220163072;7026566876027 -51 27023234215972864;\
    4527690386535 -52 27023234215968832;3541923892685 -50 27023232622133312;-12381938778557 -5\
    2 27023232487948288;824133520257 -50 27023232487915584;301926962391 -50 27023232487915528;\
    -20182211295079 -52 27023232483753984;42358889649931 -52 27023232483725312;30032168586067 \
    -51 27023232483721224;970214161833 -51 27023232353730560;10893797512699 -51 27023232353698\
    304;-2299600487025 -51 27023232353697856;4583942367867 -51 27023232353697800;-784504237534\
    9 -51 27023232349536256;8361826294973 -51 27023232349507584;-1593670648843 -51 27023232349\
    504000;-10328083727501 -52 27023232349503552;-31242341071041 -50 27023232349503496;-501097\
    3824817 -52 27023232347439104;15265809498223 -51 27023232347410432;-910506878043 -49 27023\
    232347406400;12755751904373 -49 27023232347406344;-40600221787 -52 27023232345341952;-1108\
    392760079 -49 27023232345309696;8194742870383 -52 27023232345309248;22138129228065 -52 270\
    23232345309192;10726347172475 -52 27023232286621696;-4084123524505 -50 27023232286588936;1\
    339899152113 -51 27023232282427392;22867350529043 -51 27023232282398720;57091440598295 -5\
    2 27023232282394632;12143143584481 -52 27023232278233088;21076876376217 -51 27023232278204\
    416;-57130398791423 -52 27023232278200328;44716795232429 -52 27023232276107264;25474748825\
    795 -51 27023232276103176;518964638707 -49 27023232219512832;-1362338116773 -51 2702323221\
    9480128;-756483558701 -52 27023232219480072;20569090437041 -52 27023232215318528;865219364\
    2453 -51 27023232215289856;12862594212395 -52 27023232215285768;3590050527489 -51 27023232\
    211124224;-11004877378111 -51 27023232211095552;2745799194817 -50 27023232211091968;438485\
    3033993 -52 27023232211091520;-502569667185 -52 27023232211091464"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "455553574465 -50 2702323\
    2209027072;2926452804811 -51 27023232208998400;-16070489952199 -51 27023232208994312;10076\
    61003907 -50 27023232206929920;46817199515459 -52 27023232206901248;43398589891613 -52 270\
    23232206897160;15152302611439 -52 27023232018186240;1078846904491 -51 27023232018153536;-2\
    131071905963 -52 27023232018153480;-2812875292955 -52 27023232013991936;12559504000949 -5\
    1 27023232013963264;-373552207025 -50 27023232013959232;-90616924362281 -52 27023232013959\
    176;1336006403599 -52 27023232009797632;21379737389717 -51 27023232009768960;611528822758\
    3 -51 27023232009765376;-21681411453623 -51 27023232009764928;39918377631853 -51 270232320\
    09764872;-4840095894945 -52 27023232007700480;7229593338675 -51 27023232007671808;-1607460\
    2863467 -51 27023232007667720;3936461366419 -50 27023232005603328;-379484619765 -47 270232\
    32005574656;-1649832750749 -51 27023232005570624;-5524074947979 -51 27023232005570568;-630\
    5455476313 -51 27023231999311872;63849084648109 -52 27023231999283200;-3633034863839 -52 2\
    7023231999279168;16413702231521 -50 27023231999279112;495796977607 -45 27023230340464640;1\
    00747156093401 -51 27023230340435968;1921422578307 -48 27023230340431936;61874805709383 -5\
    1 27023230340431880;21019303432343 -50 27023230340431873;38692556863463 -50 27023230340431\
    872;-53449619632325 -51 27023230336270336;-176145041166219 -50 27023230336241664;901895606\
    925 -47 27023230336237632;-59427892852681 -50 27023230336237576;80391282271993 -51 2702323\
    0336237569;-6532721731449 -46 27023230336237568;-35234168577729 -50 27023230206246912;-118\
    520754721 -47 27023230206218240;-74846270958985 -51 27023230206214656;25805846247027 -50 2\
    7023230206214152;-4724155796487 -51 27023230206214145;-130833138370371 -50 270232302062141\
    44;55604016320005 -51 27023230202052608;-742654307528347 -51 27023230202023936;-5574215993\
    799 -47 27023230202020352"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11444).take 180) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows).drop 180).take 180 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 180 180 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 2680).take 356) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows).drop 120).take 356 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 120 356 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 536
    (certificateNumeral% "136249365130903539142408377209981512776871339355894008227583453947510\
    8175435868040421043604472649489873290292821654372734896947783794521593309903830278632685\
    3052937356626953564527487813425334675702190969055430918226274557713339251779951387048200\
    733250673356946638011619510377927586694214335856640")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11444).take 180)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 2680).take 356) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "82083288786883 -51 27023230202019904;\
    -191800911357789 -51 27023230202019848;3595205719145 -46 27023230202019841;1919606654687 -\
    50 27023230202019840;-301107319398719 -51 27023230199955456;-739671877988465 -51 270232301\
    99926784;-317063578973069 -51 27023230199922752;30089763420061 -51 27023230199922696;-2306\
    88428751075 -51 27023230199922689;-646294039756091 -50 27023230199922688;-27098187904775 -\
    50 27023230197858304;-331455292769081 -51 27023230197829632;-151995470407027 -50 270232301\
    97826048;48855645057517 -51 27023230197825544;-669402684951 -45 27023230197825537;-3719814\
    0401921 -51 27023230197825536;-83810512119015 -51 27023230139138048;-2678493280761 -47 270\
    23230139109376;-4328615730193 -49 27023230139105344;8195123427487 -50 27023230139105288;12\
    593385769897 -51 27023230139105281;-170361556045155 -51 27023230139105280;-13136540508243\
    1 -51 27023230134943744;171125385189525 -51 27023230134915072;296067981819289 -51 27023230\
    134911040;33302516434955 -49 27023230134910984;3843980693531 -48 27023230134910977;-209215\
    65178875 -51 27023230134910976;-348530642796465 -51 27023230130749440;76228316385229 -50 2\
    7023230130720768;58420351798059 -50 27023230130717184;122402453927447 -50 2702323013071673\
    6;8520284433225 -51 27023230130716680;-23258830849681 -49 27023230130716673;-2701437177825\
    183 -51 27023230130716672;-65765939840997 -49 27023230128652288;-16769189955471 -49 270232\
    30128623616;-118447705128287 -51 27023230128619584;17480561452123 -50 27023230128619528;87\
    955579284679 -51 27023230128619521;-43169382103187 -48 27023230128619520;-73076942448983 -\
    51 27023230072029184;70870153191795 -51 27023230072000512;-1402054759257 -50 2702323007199\
    6480;62602526512737 -51 27023230071996424;12413278628739 -51 27023230071996417;-7073423118\
    911 -51 27023230071996416;-10560051840939 -48 27023230067834880;-51091619356491 -48 270232\
    30067806208;179600282868555 -51 27023230067802176;-113693285252937 -51 27023230067802120;5\
    582333606411 -50 27023230067802113;-179721614407535 -51 27023230067802112;438078834717097 \
    -51 27023230063640576;-136952683715195 -50 27023230063611904;-48640888303459 -51 270232300\
    63608320;-21126644588941 -51 27023230063607872;126097366921137 -50 27023230063607816;-5382\
    127911373 -50 27023230063607809;544963785232639 -51 27023230063607808;-482979787235625 -5\
    1 27023230061543424;70234837389155 -51 27023230061514752;282526365195259 -51 2702323006151\
    0720;39559620751539 -50 27023230061510664;-79415394818891 -51 27023230061510657;-158641460\
    132337 -49 27023230061510656;-48929119726751 -50 27023230059446272;-66188345675099 -51 270\
    23230059417600;77987072817243 -51 27023230059413568;-540569558223 -46 27023230059413512;-5\
    208140564699 -51 27023230059413505;227839991146275 -51 27023230059413504;-751605789227 -5\
    0 27023227991654400;4816838781205 -51 27023227991625728;-2112664559281 -48 270232279916216\
    96;-210506056925 -49 27023227987431424;-18529972307759 -51 27023227987427392;338449690218\
    1 -51 27023227981139968;3102585902119 -50 27023227981135936;280885522145 -47 2702322779032\
    7808;37143121941 -46 27023227790299136;13079001843113 -51 27023227790295552;-2286114901190\
    1 -51 27023227786133504;20138825790905 -51 27023227786104832;3187962186913 -48 27023227786\
    101248;-35993993837499 -51 27023227786100800;12363887732227 -51 27023227784007680;-3383505\
    395109 -51 27023227784003648;-2781505780109 -50 27023227781910528;-17529320692643 -51 2702\
    3227781906944;-5592035595931 -51 27023227779842048;11134364163173 -51 27023227779813376;28\
    42272412123 -51 27023227779809792;15878437098687 -50 27023227779809344;-2747524200231 -51 \
    27023227775647744;10434137079425 -51 27023227775619072;-2934421738653 -50 2702322777561504\
    0;-15472332207169 -51 27023227773550592;240040159655 -50 27023227773521920;2564053635777 -\
    49 27023227773518336;-3424183035529 -50 27023227723190272;-1735566599065 -50 2702322772318\
    6240;-1442455597815 -50 27023227712733184;-11892466949667 -51 27023227712704512;-142541634\
    76611 -51 27023227712700480;-16017440085911 -51 27023227706441728;24394242056745 -51 27023\
    227706413056;11033315448213 -51 27023227706409472;4483762270427 -50 27023227706409024;-163\
    9906837011 -50 27023227704315904;11125207807219 -51 27023227704311872;-3482275655433 -48 2\
    7023225844170752;-46406799554975 -51 27023225844142080;1055557013933 -49 27023225844138048\
    \x3b-4991661732707 -48 27023225844137992;-29912663591953 -50 27023225844137985;-8072823992\
    3181 -50 27023225844137984;10089004675481 -51 27023225839947776;-14135977253313 -51 270232\
    25839943744;29583465365743 -50 27023225839943681;108118347224553 -49 27023225839943680;104\
    84414060287 -47 27023225833684992;8694892296985 -50 27023225833656320;-5589175746893 -50 2\
    7023225833652288;98964518961305 -51 27023225833652232;10585968502441 -49 27023225833652225\
    \x3b253256584486103 -51 27023225833652224;31147295612359 -51 27023225642844160;31317840995\
    201 -51 27023225642815488;2546458209565 -47 27023225642811904;12416532159345 -51 270232256\
    42811400;-81552186791 -51 27023225642811393;21032388129721 -51 27023225642811392;-77715677\
    438749 -51 27023225638649856;-53300249807075 -51 27023225638621184;-86149138219063 -50 270\
    23225638617600;-14385139887057 -51 27023225638617152;126775756707991 -51 27023225638617096\
    \x3b156282146204561 -51 27023225638617089;161420032399365 -51 27023225638617088;-169881595\
    80801 -51 27023225636524032;-38509155483473 -51 27023225636520000;-12860336906691 -50 2702\
    3225636519937;78323772670271 -51 27023225636519936;-399674330452307 -51 27023225634426880;\
    -178405542886287 -51 27023225634423296;13005948917595 -48 27023225634422785;-2241855142705\
    29 -51 27023225634422784;19865920215719 -49 27023225632358400;2015746839407 -48 2702322563\
    2329728;-100228651473333 -51 27023225632326144;-408576416407 -44 27023225632325696;1529056\
    99991509 -51 27023225632325640;111807591179015 -51 27023225632325633;78818985015405 -49 27\
    023225632325632;-50582937844455 -51 27023225628164096;-888452108883 -50 27023225628135424;\
    -21615612550761 -51 27023225628131392;-13065241752977 -50 27023225628131336;-1385973424415\
    5 -51 27023225628131329;9850964581611 -50 27023225628131328;-47145806184373 -49 2702322562\
    6066944;-77539882200921 -50 27023225626038272;-94207877130753 -50 27023225626034688;504127\
    7885483 -51 27023225626034184;51391194597065 -51 27023225626034177;-91953241484587 -50 270\
    23225626034176;-959585224679 -50 27023107933864448;-951187172379 -51 27023107933863944;129\
    93513462657 -52 27023107929673728;-13246606220311 -52 27023107929669640;2523586264583 -48 \
    27023107795456000;113053513507 -46 27023107795452416;5261537774245 -51 27023107795451912;1\
    2464998544805 -51 27023107791258112;63435510088491 -52 27023107728347136;-25075142485609 -\
    51 27023107728343552;-25280824048153 -52 27023107728343104;-994661188129 -50 2702310772834\
    3048;-31690908732437 -51 27023107724149248;-8537374433799 -51 27023107724148744;1021714249\
    5797 -49 27023107722052096;-155885562353 -50 27023107722051592;-476475864445 -51 270231075\
    98323712;-10591343317849 -52 27023107598320128;-2875502441661 -52 27023107598319680;717835\
    8427765 -52 27023107598319624;3481440004875 -51 27023107594129408;5656476193943 -51 270231\
    07594125824;-1926551086485 -50 27023107594125376;45809260968651 -52 27023107594125320;1796\
    739281263 -51 27023107589935104;4271641917261 -51 27023107589931520;53517387805555 -52 270\
    23107589931072;36595440877627 -52 27023107589931016;-48500239580893 -52 27023107587837952;\
    -11870685128303 -51 27023107587834368;595115828729 -52 27023107587833920;-16109049356915 -\
    50 27023107587833864;305263552885 -50 27023107585737216;-496041318051 -51 2702310758573671\
    2;-4346709135297 -52 27023107583643648;9223295358571 -52 27023107583640064;18733811585131 \
    -51 27023107583639616;2941608207077 -51 27023107583639560;-5648336348027 -51 2702310746410\
    5984;28695554357303 -52 27023107464102400;145889222651 -47 27023107464101952;-145529303043\
    7 -52 27023107464101896;-14887466696943 -50 27023107459911680;22234688306551 -51 270231074\
    59908096;-11570515706873 -52 27023107459907592;-3086285152255 -49 27023107455717376;242752\
    08537119 -51 27023107455713792;75859945966537 -52 27023107455713288;32397586177535 -52 270\
    23107453620224;-42305031267237 -52 27023107453616640;-4419636151807 -51 27023107453616192;\
    383574579527 -48 27023107453616136;76775402374519 -52 27023107451523072;20579655358145 -5\
    2 27023107451519488;19207964328435 -52 27023107451519040;90712725384555 -52 27023107451518\
    984;-27397446333957 -51 27023107449425920;-4776585257269 -50 27023107449422336;-1148966833\
    4311 -51 27023107449421888;26948300795821 -52 27023107449421832;-9989313084521 -51 2702310\
    7447325184;137462194231 -51 27023107447324680;-4171741524811 -52 27023107445231616;6877219\
    820109 -50 27023107445228032;5477553527341 -52 27023107445227528;-3869872574569 -50 270231\
    03638929408;-7755212917033 -52 27023103638900736;-6920632229837 -51 27023103638896648;9835\
    905642525 -52 27023103634735104;18024477778005 -52 27023103634706432;-19244617798303 -51 2\
    7023103634702344;-920592762727 -52 27023103504711680;4400550520583 -52 27023103504678920;-\
    7470620659489 -51 27023103500517376;14491985776201 -51 27023103500488704;1348387694485 -5\
    1 27023103500484616;-5179986318257 -50 27023103496323072;20313208208505 -52 27023103496290\
    312;8822480472877 -52 27023103437602816;1646201307993 -51 27023103437574144;-2644008487960\
    3 -52 27023103437570056;-5189632149677 -51 27023103433408512;15117346092789 -52 2702310343\
    3379840;8294638312339 -51 27023103433375752;-10543627446629 -52 27023103429214208;72420719\
    40667 -51 27023103429185536;-26989316680525 -51 27023103429181448;-2026397644427 -51 27023\
    103427088384;4124490893973 -49 27023103427084296;204129333419 -47 27023103370493952;-17159\
    213667387 -52 27023103370465280;23774708220595 -52 27023103370461192;-5246617596505 -52 27\
    023103366299648;-33968369686629 -52 27023103366270976;-3345845205617 -48 27023103366266888\
    \x3b-13121931043 -50 27023103362105344;-1304203761037 -50 27023103362076672;6829341914280\
    5 -52 27023103362072584;8502426342499 -52 27023103360008192;-272757526635 -46 270231033599\
    79520;-32524170486369 -51 27023103359975432;969873223923 -51 27023103357911040;17950169312\
    757 -50 27023103357882368;12596821647887 -51 27023103357878280;-1795570721721 -51 27023103\
    303356416;-3385853434823 -52 27023103303352328;52336821093 -45 27023103299190784;740715644\
    7257 -51 27023103299162112;-22579646225893 -52 27023103299158024;-3692346029105 -51 270231\
    03294996480;8199781705029 -50 27023103294967808;38863290852867 -52 27023103294963720;-2633\
    901007099 -51 27023103292899328;-2617916888405 -51 27023103292870656;-50360608460997 -52 2\
    7023103292866568;-11531514573341 -52 27023103290802176;-20371651647515 -52 270231032907735\
    04;-1342913252359 -47 27023103290769416;-43270302889 -46 27023103288676352;-1341494883 -4\
    6 27023103288672264;-2032784062913 -52 27023103169167360;-4066882345675 -51 27023103169138\
    688;-1613389379013 -49 27023103169134600;-14667977216425 -52 27023103164973056;96073453796\
    31 -50 27023103164944384;-1206399255305 -50 27023103164940296;-4693501221621 -51 270231031\
    60778752;-3997260614485 -52 27023103160750080;89372073109435 -52 27023103160745992;-967357\
    436963 -50 27023103158681600;10111048540835 -50 27023103158652928;-51392273599035 -52 2702\
    3103158648840;-2468705665431 -51 27023103156584448;7573282922365 -50 27023103156555776;450\
    5763471643 -49 27023103156551688;-23450166206129 -52 27023103154487296;22015500355587 -52 \
    27023103154458624;-14804754625589 -52 27023103154454536;-8186668525647 -51 270231031502929\
    92;-13948712700431 -52 27023103150264320;-12759851313493 -51 27023103150260232;-2342640343\
    26781 -51 27023101491445760;-482662763120453 -50 27023101491413504;-201125852484649 -50 27\
    023101491413000;2488428471899 -47 27023101491412993;-4468371173171 -43 27023101491412992;-\
    37370093053945 -50 27023101487251456;-569001697734657 -50 27023101487222784;3297097283264\
    9 -48 27023101487219200;-65612108781931 -49 27023101487218696;117785240605689 -51 27023101\
    487218689;-1090319543427499 -51 27023101487218688;-196426028732293 -51 27023101353033728;-\
    157094479163687 -50 27023101353005056;59484283776133 -50 27023101353001472;-28713178111833\
    5 -51 27023101353001024;-57114316749909 -49 27023101353000968;51370149940809 -48 270231013\
    53000961;-1238445961687441 -51 27023101353000960;-426501171359791 -51 27023101348839424;30\
    8475228391317 -50 27023101348807168;23869830011173 -51 27023101348806664;53709924052317 -4\
    9 27023101348806657;779592336266735 -50 27023101348806656;-66396835357389 -49 270231012859\
    24864;-71508743874419 -48 27023101285896192;-22014441696873 -48 27023101285892608;43762179\
    696051 -50 27023101285892160;-296485463265503 -51 27023101285892104;26653172370317 -51 270\
    23101285892097;-270522158622649 -50 27023101285892096;38265051908117 -50 27023101281730560\
    \x3b-362501244852821 -51 27023101281698304;67536585530209 -50 27023101281697800;7291591364\
    42767 -51 27023101281697793;30537422679887 -47 27023101281697792;-30695516288869 -49 27023\
    101279633408;308627425395929 -51 27023101279601152;-18821272282643 -48 27023101279600648;1\
    35361818564987 -51 27023101279600641;-77712937133211 -51 27023101279600640;20792449403497 \
    -49 27023101155901440;602868538434411 -51 27023101155872768;-471056992861243 -50 270231011\
    55869184;75912998922661 -51 27023101155868736;19103889789829 -50 27023101155868673;-443566\
    522724223 -50 27023101155868672;-80291220374633 -49 27023101151707136;-187392810090799 -5\
    1 27023101151678464;-502600000944447 -51 27023101151674880;-222026949216695 -50 2702310115\
    1674432;36326520583735 -51 27023101151674376;48381980423145 -49 27023101151674369;-1586990\
    42769181 -49 27023101151674368;4061201574937 -49 27023101147512832;580846621883585 -51 270\
    23101147484160;-336422744447877 -51 27023101147480576;-170563702565695 -51 270231011474801\
    28;-100835505869599 -51 27023101147480072;126515409636927 -50 27023101147480065;-217068601\
    9558011 -51 27023101147480064;-265293650792869 -50 27023101145415680;146819864360227 -51 2\
    7023101145387008;-557144407529513 -51 27023101145383424;141119860327071 -51 27023101145382\
    976;6292213875867 -47 27023101145382920;-59773217062103 -48 27023101145382913;-14079606951\
    1445 -49 27023101145382912;105780865968963 -50 27023101143318528;36548220942805 -49 270231\
    01143286272;150057410727339 -51 27023101143285768;-60567147363873 -51 27023101143285761;64\
    3655063489177 -51 27023101143285760;-59742552607873 -50 27023101141221376;107388178344567 \
    -50 27023101141192704;-4602204614581 -46 27023101141189120;-1207801435737 -50 270231011411\
    88672;22291863944801 -49 27023101141188609;-351164751993551 -51 27023101141188608;-2890478\
    728953 -51 27023090754027520;-15275036230097 -51 27023090753998848;1613022417159 -49 27023\
    090753995264;-2237927957223 -50 27023090749833216;5507773812471 -49 27023090749800960;7498\
    691123623 -51 27023090619809792;-1246542803737 -51 27023090619781120;9895800162607 -51 270\
    23090619777536;-1048787634013 -49 27023090615615488;-8534587885123 -51 27023090615586816;7\
    987614762703 -50 27023090615583232;-2055571184309 -50 27023090611421184;4501827350883 -50 \
    27023090611392512;-5289902851931 -51 27023090611388928;-248299849385 -47 27023090552700928\
    \x3b-12424528925235 -51 27023090552672256;-15534054287325 -50 27023090552668672;2651699240\
    67 -49 27023090548506624;-2714498073059 -50 27023090548477952;-29396955994311 -51 27023090\
    548474368;-714757232971 -51 27023090544312320;-8917978074569 -50 27023090544283648;3564691\
    1578469 -51 27023090544280064;-2840535790447 -51 27023090542186496;15298735481493 -51 2702\
    3090542182912;3259209782857 -49 27023090414288896;-227814916105 -51 27023090414260224;-280\
    11003050017 -51 27023090414256640;89902206819 -48 27023090410094592;-4263764126847 -51 270\
    23090410065920;14984661888533 -51 27023090410062336;2160461615481 -49 27023090407997440;-7\
    3584066311 -47 27023090407968768;43377055511435 -51 27023090407965184;-1333147907863 -51 2\
    7023090351374336;5884219396959 -49 27023090351345664;4201906835649 -50 27023090351342080;-\
    10705883232267 -50 27023090347180032;-669092872759 -51 27023090347151360;33694390404831 -5\
    1 27023090347147776;-10886662127803 -51 27023090342985728;4998107846935 -50 27023090342957\
    056;-3335801509555 -48 27023090342953472;-1342379298673 -51 27023090340888576;89586395845\
    3 -48 27023090340859904;-3469687638029 -49 27023090340856320;-102121580991 -48 27023090336\
    694272;-49473225389 -45 27023090336665600;-41768212479737 -51 27023090336662016;-156101207\
    4605 -50 27023090334597120;117916075403 -44 27023090334568448;4983408712283 -51 2702309033\
    4564864;2465687173953 -51 27023090284265472;-5866399956147 -50 27023090284236800;131330770\
    2081 -51 27023090284233216;-1961197661639 -51 27023090280071168;-2127989450797 -50 2702309\
    0280042496;2595716867979 -51 27023090280038912;-4975690295703 -51 27023090275876864;-88277\
    25380755 -51 27023090275848192;-7381176628355 -51 27023090275844608;-5568178549543 -50 270\
    23090273779712;-33796306637081 -51 27023090273751040;-27844900936553 -51 27023090273747456\
    \x3b-6820359193201 -51 27023090269585408;-6448069286983 -51 27023090269556736;-83785215481\
    1 -50 27023090269553152;3923045212589 -50 27023090267488256;21147073069729 -51 27023090267\
    459584;17518107786253 -51 27023090267456000;8984971226041 -51 27023090265391104;-416415979\
    8635 -50 27023090265362432;1461061910761 -49 27023090265358848"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-5172806174485 -50 27023088\
    740761600;763756972059 -51 27023088740728896;-4405812517767 -48 27023088606543872;-3665501\
    5679447 -51 27023088606515200;-38086922184733 -51 27023088606511616;-23971489056589 -51 27\
    023088606511168;25658742347571 -51 27023088606511112;25496078828157 -50 27023088606511105;\
    -65422484410565 -50 27023088606511104;-30782080638685 -50 27023088602349568;-3467184453145\
    9 -48 27023088602320896;-43377961652833 -50 27023088602317312;-87665856478057 -51 27023088\
    602316808;113437685857 -42 27023088602316801;-346988773840205 -51 27023088602316800;-17046\
    157613499 -51 27023088472326144;-17984070416789 -49 27023088472297472;-12815968276847 -50 \
    27023088472293888;34732779912647 -51 27023088472293440;65612167314069 -51 2702308847229338\
    4;-2479027335419 -51 27023088472293377;-64855003228709 -51 27023088472293376;-423609204163\
    947 -52 27023088468131840;-329049961421393 -51 27023088468103168;-122934108991145 -51 2702\
    3088468099584;34668722134617 -52 27023088468099136;-345905876681 -44 27023088468099080;980\
    72260013637 -51 27023088468099073;-14725297205707 -49 27023088468099072;-101885058830759 -\
    51 27023088463937536;-16674632562095 -49 27023088463908864;-104084257700121 -51 2702308846\
    3905280;-7512039413917 -50 27023088463904832;6231278438525 -50 27023088463904776;-35059464\
    36127 -49 27023088463904769;3614222366629 -50 27023088463904768;-58111581054523 -51 270230\
    88405217280;-39088187000583 -50 27023088405188608;-18877219870167 -51 27023088405185024;24\
    45512117355 -50 27023088405184576;-17499206963847 -51 27023088405184520;11802932709739 -5\
    0 27023088405184513;-28189170273475 -51 27023088405184512;-373970169349001 -52 27023088401\
    022976;-232472008719 -46 27023088400994304;-32705791516727 -50 27023088400990720;-37723660\
    112825 -52 27023088400990272;107457151408241 -51 27023088400990216;24131631519421 -48 2702\
    3088400990209;-142160513068363 -49 27023088400990208;-7795266325779 -46 27023088396828672;\
    25111301715687 -51 27023088396800000;-74632556604949 -50 27023088396796416"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11624).take 251) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows).drop 360).take 251 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 360 251
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3036).take 268) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows).drop 476).take 268 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 476 268 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 519
    (certificateNumeral% "562910686799956089034445457468228398423492821639150088531318600727128\
    3439206740349904440680402180895539510861566273179644245767552182228627467286968650188055\
    6890228999400082929796537175844473301878111545986158432722201526619259826628193475462879\
    81405137773748442566541143419124755102915128486798182783647744")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11624).take 251)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3036).take 268) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028
end
end

/- ENReplay.Coefficients.Merge03Part0119Slice029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-2147722741213 -50 27023088396795968;\
    25592963584593 -50 27023088396795912;3907792170907 -46 27023088396795905;-56778422902347 -\
    51 27023088396795904;-12928339822461 -47 27023088394731520;12519058809415 -50 270230883947\
    02848;-95325861156817 -51 27023088394699264;8297696147645 -51 27023088394698760;7226449655\
    5849 -51 27023088394698753;-5934004040665 -51 27023088394698752;4132048937647 -49 27023088\
    270999552;-14372067258857 -51 27023088270966848;-68219204008741 -51 27023088266805248;-146\
    83741437691 -50 27023088266776576;-6333309500527 -49 27023088266772992;859577273035 -49 27\
    023088266772544;27776853855629 -50 27023088266772488;8730563269905 -49 27023088266772481;-\
    169351878546931 -50 27023088266772480;-51939435979049 -51 27023088262610944;-3136047052963\
    9 -51 27023088262582272;38877078737117 -51 27023088262578688;-2119582366669 -50 2702308826\
    2578240;24761500677729 -50 27023088262578184;14057291677179 -50 27023088262578177;68904730\
    345983 -51 27023088262578176;-149482601004627 -51 27023088260513792;-148020739927797 -51 2\
    7023088260485120;35633213730051 -51 27023088260481536;1432606139763 -47 27023088260481088;\
    -46284294395101 -51 27023088260481032;5247149098779 -51 27023088260481025;-41949132391621 \
    -49 27023088260481024;8252153700415 -51 27023088256319488;-4290611291919 -49 2702308825628\
    6784;-19550217123903 -48 27023088203890688;-37881523304473 -50 27023088203862016;-14198856\
    174697 -49 27023088203858432;29667703252469 -51 27023088203857984;72208888427345 -51 27023\
    088203857928;5658036950549 -51 27023088203857921;-65477484979237 -50 27023088203857920;-23\
    7533295021471 -51 27023088199696384;-28121362624547 -49 27023088199667712;-45624567680143 \
    -49 27023088199664128;38370886008475 -52 27023088199663680;-402357914097 -50 2702308819966\
    3624;244939573992487 -51 27023088199663617;45441389644869 -51 27023088199663616;-375479122\
    306505 -51 27023088195502080;-135195015890409 -51 27023088195473408;-108272964842857 -50 2\
    7023088195469824;-18803685038795 -50 27023088195469376;76411348311929 -51 2702308819546932\
    0;75407412445481 -51 27023088195469313;-889022769619 -44 27023088195469312;-51681439619773\
    5 -51 27023088193404928;-8181781396703 -48 27023088193376256;-99437555956861 -50 270230881\
    93372672;-254930681039 -47 27023088193372224;-17424105770699 -51 27023088193372168;8148334\
    3296909 -50 27023088193372161;12648594751605 -50 27023088193372160;-184602587159899 -51 27\
    023088189210624;-2101083493335 -47 27023088189181952;-4134525108777 -47 27023088189178368;\
    2340939902797 -50 27023088189177920;18126140908031 -51 27023088189177864;4709516122009 -4\
    8 27023088189177857;-62656669536871 -50 27023088189177856;-215692463557543 -50 27023088187\
    113472;-104228672065911 -51 27023088187084800;-199239974397019 -51 27023088187081216;73203\
    51596565 -51 27023088187080768;12473360154425 -49 27023088187080712;30584251512243 -50 270\
    23088187080705;-71329649558017 -49 27023088187080704;30161049280323 -51 27023084445765632;\
    230155758014675 -51 27023084445761600;139306787569 -46 27023084445761537;87367362865533 -5\
    1 27023084445761536;128489468894275 -51 27023084110249984;132909408329309 -51 270230841102\
    21312;252568437991835 -51 27023084110217728;203634366867723 -51 27023084110217280;97803391\
    63571 -49 27023084110217224;106700888327511 -51 27023084110217217;-68456686478983 -50 2702\
    3084110217216;-342034178738253 -51 27023084106027008;-385090068046567 -51 2702308410602297\
    6;91479361720075 -51 27023084106022913;428467727276257 -50 27023084106022912;-564637424172\
    3 -51 27023084099764224;99762745306693 -51 27023084099735552;-140125006192027 -51 27023084\
    099731968;42619320390571 -50 27023084099731520;36550824951639 -50 27023084099731457;171384\
    294361577 -50 27023084099731456;-11411661714331 -48 27023083976032256;-6550380415857 -48 2\
    7023083976003584;144118426418311 -51 27023083976000000;435836085634735 -51 270230839759995\
    52;12461356735155 -47 27023083975999496;45332846628287 -51 27023083975999489;4095192090627\
    01 -51 27023083975999488;-265213014642943 -51 27023083971837952;61374213863007 -50 2702308\
    3971809280;-49888784050947 -49 27023083971805696;141362292445461 -50 27023083971805248;391\
    94807253925 -50 27023083971805192;-6962129296031 -51 27023083971805185;-277495990500105 -4\
    9 27023083971805184;-36791229409299 -50 27023083967614976;176538540614903 -50 270230839676\
    10944;35052415035527 -50 27023083967610881;47305701998379 -49 27023083967610880;3172385600\
    36289 -51 27023083965546496;18528601220277 -48 27023083965517824;-6543385765339 -48 270230\
    83965514240;42533284654133 -48 27023083965513792;-1892206116349 -46 27023083965513736;-480\
    14456210211 -51 27023083965513729;-1128461035466207 -51 27023083965513728;-25620785490027\
    9 -51 27023083961352192;-100144896510889 -51 27023083961323520;259270650782387 -51 2702308\
    3961319936;-43213390645409 -51 27023083961319488;-56723830222963 -51 27023083961319432;743\
    26701303155 -51 27023083961319425;-116630383197203 -51 27023083961319424;-5042866217071 -5\
    1 27023081958543360;-13634773368847 -51 27023081958539776;2611344020947 -51 27023081952248\
    320;8487973949061 -51 27023081694302208;2482376157967 -49 27023081694298624;-1918799538347\
    9 -51 27023081683845120;-3284002014337 -50 27023081683816448;-363432255761 -48 27023081683\
    812864;-40793587000793 -51 27023081677553664;32997039751031 -51 27023081677521408;-1048144\
    3208881 -50 27023081675427840;-1546898269547 -51 27023081675424256;38838057751 -52 2702303\
    9214387208;9785287748471 -50 27023039210192904;-2164409290217 -51 27023039008866368;200027\
    957421 -45 27023039008866312;4160177782197 -49 27023039002574856;-4004628790365 -52 270230\
    38744629248;55862993113317 -52 27023038744625216;-3150985771637 -51 27023038744625160;-143\
    882871169 -48 27023038740434944;12026143892109 -52 27023038740430912;19352490959527 -52 27\
    023038740430856;4936435089683 -52 27023038734143488;2936626107743 -51 27023038734139456;18\
    906626057995 -52 27023038734139400;16786254462537 -50 27023038732042304;-14202585726089 -5\
    2 27023038732042248;-32720909085591 -52 27023038727848448;-8119423431341 -52 2702303872784\
    7944;1210979854799 -47 27023038725754880;-2057481331071 -52 27023038725750848;854614844269\
    1 -50 27023038725750792;9875958555267 -51 27023022168735808;15054628692603 -52 27023022034\
    518080;2340278537881 -49 27023021833191488;40532962080815 -52 27023021828997184;2460887579\
    307 -51 27023021631865344;3779738297317 -49 27023021631864896;-40888025853593 -52 27023021\
    627671040;-17405031622691 -51 27023021627670592;-25774570959097 -51 27023021621379584;6255\
    169780879 -50 27023021621379136;45349138505667 -51 27023021617184832;-5439707772951 -51 27\
    023021615088128;-20911406715765 -51 27023021615087680;1949202707055 -50 27023021564756032;\
    2559087972957 -51 27023021560561728;-8543268760363 -50 27023021554270272;26369741286331 -5\
    1 27023021547979264;1427042769859 -48 27023021547978816;-269873334901 -48 2702302154588166\
    4;-118184755045871 -51 27023013444616192;-389552930323633 -51 27023013444583936;-188926232\
    317859 -50 27023013444583432;-1215032471433191 -51 27023013444583424;12973335917579 -50 27\
    023013440421888;-180401009494267 -50 27023013440393216;-5940695776211 -47 2702301344038963\
    2;41712053682747 -51 27023013440389184;-345288964529333 -51 27023013440389128;-10035366930\
    18265 -51 27023013440389120;-45317121298853 -51 27023013239095296;-99876267744279 -50 2702\
    3013239066624;499577837599 -51 27023013239063040;31862207726147 -51 27023013239062592;-266\
    188732363471 -51 27023013239062536;-120830176981613 -49 27023013239062528;-14733057206477\
    3 -51 27023012974854144;-9141918068469 -50 27023012974825472;-103117084550073 -50 27023012\
    974821888;58457493032883 -51 27023012974821440;38475648207549 -51 27023012974821384;389802\
    12998729 -51 27023012974821376;8885462194845 -51 27023012970659840;-4033202982029 -47 2702\
    3012970631168;-135446124046701 -51 27023012970627584;1525906938927 -45 27023012970627136;-\
    122713265319237 -51 27023012970627080;181706968971033 -50 27023012970627072;-3121982765278\
    1 -50 27023012964368384;-14460850353317 -51 27023012964339712;-8100807154091 -50 270230129\
    64336128;20029277873121 -51 27023012964335680;-1380551135645 -50 27023012964335624;1049393\
    5156275 -47 27023012964335616;-125662360072351 -51 27023012958076928;-366382688178647 -51 \
    27023012958044672;54251851703889 -50 27023012958044168;-43080297923687 -49 270230129580441\
    60;-30269326902895 -51 27023012955979776;-65455293257059 -50 27023012955951104;-1131002611\
    86521 -51 27023012955947520;-105637658625 -43 27023012955947072;-21408564686077 -51 270230\
    12955947016;64972472090219 -51 27023012955947008;-1189518414729 -48 27022970354405376;3719\
    834500835 -51 27022970354401344;40905606545 -51 27022970352304640;-4770047681843 -51 27022\
    970218086912;351365161803 -51 27022970218086464;6504283884277 -51 27022970215989312;381127\
    0570743 -51 27022970213892160;-2333706165555 -50 27022970025152512;9971904443043 -51 27022\
    970025148480;-11689370953711 -50 27022970016763904;-1265253023037 -51 27022970016760320;-1\
    160989559897 -51 27022970016759872;2199433176347 -51 27022970012569600;23854929095191 -51 \
    27022970012565568;-37005530754537 -51 27022970008371712;1702377235735 -48 2702297000837126\
    4;-880122899815 -50 27022970006278144;-708726931713 -48 27022970006274112;3820702304451 -5\
    1 27022961764470784;2382081222999 -51 27022961764467200;7434241484233 -51 2702296176237004\
    8;-1227611653737 -48 27022961630253056;787048836561 -50 27022961630249472;5670698933529 -4\
    9 27022961628152320;-5937666956093 -51 27022961626055168;10682379701945 -51 27022961623958\
    016;1707351370579 -48 27022961435217920;-349160533007 -48 27022961435214336;6076798963543 \
    -51 27022961428926464;1363269471811 -47 27022961428922880;-1976250525877 -48 2702296142682\
    9312;-2415452721473 -49 27022961426825728;-919627472057 -46 27022961422635008;761537948425\
    3 -51 27022961422631424;8833374142221 -51 27022961418437120;-14021496327707 -51 2702296141\
    6343552;-1290760183147 -49 27022961416339968;25323800580631 -52 27022957744226368;39818509\
    2673 -46 27022957475791360;254416276407 -51 27022957475790912;-21184822369695 -51 27022957\
    469499456;70067101545179 -52 27022957467402752;48309295842637 -52 27022957467402304;255026\
    0467769 -50 27022957341573184;-2952416149669 -51 27022957333185024;-6033202817353 -52 2702\
    2957333184576;-13339733845671 -51 27022957140246592;574333406949 -49 27022957131858432;482\
    9506227885 -51 27022957131857984;-22388793272961 -51 27022957127663680;23598414542429 -51 \
    27022957121372224;46231543055599 -52 27022145720684544;35062085258661 -51 2702214572068051\
    2;22689677870181 -50 27022145720680456;33340300242629 -52 27022145718587392;3097613970910\
    5 -51 27022145718583808;-5362448095883 -50 27022145651478528;-326785652255 -45 27022145651\
    474944;-19266841993667 -51 27022145651474440;36606761645643 -52 27022145649381376;60200372\
    723311 -52 27022145649377288;-1296524566859 -51 27022145452249088;48125311355691 -51 27022\
    145452245504;500113260543 -46 27022145452245056;4620739801535 -50 27022145452245000;-11174\
    46430007 -51 27022145450151936;7133541505347 -50 27022145450148352;-801536306117 -51 27022\
    145448054784;-1610204712519 -48 27022145448051200;-16694789142455 -51 27022145448050696;29\
    410562973971 -51 27022145443860480;8734479614237 -50 27022145443856448;7014511675993 -50 2\
    7022145443856392;33033615822247 -52 27022145441763328;30310766184389 -51 27022145441759744\
    \x3b-857926203595 -47 27022145383043072;10690384402325 -50 27022145383039488;3034968547726\
    3 -51 27022145383038984;12126286450619 -51 27022145380945920;-9244612363047 -51 2702214538\
    0941832;24896727571055 -51 27022145374654464;15511924105135 -51 27022145374650880;48262954\
    14229 -51 27022145374650376;7593615712811 -49 27022145372557312;34812058630571 -52 2702214\
    5372553224;2782662943241 -50 27022128475803648;-8002801324875 -49 27022128475799616;235666\
    9828607 -50 27022128469512192;6731068530519 -51 27022128469508160;1911523110441 -49 270221\
    28274505728;7604627132307 -51 27022128274477056;67055165761821 -51 27022128274473472;-1854\
    6372544531 -51 27022128274473024;-837322666609 -48 27022128272379904;-7494635002075 -51 27\
    022128272375872;3382905094065 -51 27022128270282752;-6290763950011 -48 27022128270279168;7\
    348707090413 -50 27022128268214272;1437664451487 -50 27022128268185600;23637797759829 -51 \
    27022128268182016;68126226981603 -51 27022128268181568;3794317775387 -50 27022128264019968\
    \x3b-3319675027949 -50 27022128263991296;-20355581737563 -50 27022128263987264;44969807310\
    81 -51 27022128261922816;7129224472485 -51 27022128261894144;-14443396523491 -50 270221282\
    61890560;-2423230422459 -51 27022128201105408;-3205722552635 -50 27022128201076736;-269005\
    97522099 -51 27022128201072704;24152221499255 -51 27022128194813952;-1536628674655 -47 270\
    22128194785280;34491264764453 -51 27022128194781696;28971599082137 -51 27022128194781248;-\
    9370369523021 -50 27022128192688128;6361037139617 -51 27022128192684096;147304862033269 -5\
    1 27022126328320000;-150149699627427 -51 27022126328315968;-974133996701537 -51 2702212632\
    8315905;212198095366711 -50 27022126328315904;196061679460607 -49 27022126322057216;229953\
    547740355 -51 27022126322028544;41598736840983 -48 27022126322024512;84736812600095 -51 27\
    022126322024456;-304505570499379 -51 27022126322024449;9094903198085 -51 27022126322024448\
    \x3b391378748269807 -51 27022126127022080;525097436940561 -51 27022126126993408;1742369398\
    67565 -51 27022126126989824;85558121316151 -50 27022126126989376;-241446966383663 -49 2702\
    2126126989320;-315187300345677 -50 27022126126989313;-1534599607612269 -51 270221261269893\
    12;81211817251811 -48 27022126124896256;17197875320683 -47 27022126124892224;-388694836381\
    291 -51 27022126124892161;171329203714891 -49 27022126124892160;105322767823061 -48 270221\
    26122799104;227838803875151 -51 27022126122795520;-206934978830009 -50 27022126122795009;2\
    79265440154935 -50 27022126122795008;540855320243965 -50 27022126120730624;18665218852386\
    1 -50 27022126120701952;109614773392575 -49 27022126120698368;-13643048450905 -50 27022126\
    120697920;-615149650168263 -51 27022126120697864;-474022253218501 -50 27022126120697857;-7\
    31566424950935 -51 27022126120697856;484690296974517 -51 27022126116536320;26672797179600\
    5 -51 27022126116507648;140478204361751 -50 27022126116503616;-59937812698111 -50 27022126\
    116503560;-159207300406479 -51 27022126116503553;531415007862343 -51 27022126116503552;615\
    181927519421 -51 27022126114439168;118780938513537 -50 27022126114410496;395859702551445 -\
    51 27022126114406912;-46877342274483 -50 27022126114406408;-106948358257579 -51 2702212611\
    4406401;776092661402665 -51 27022126114406400;6729566658313 -51 27021870842777600;61103006\
    74803 -51 27021870842773568;9999850498085 -51 27021870840680448;-1663142689609 -48 2702187\
    0840676864;37824052204103 -51 27021870706462720;225364552621 -46 27021870706459136;3404530\
    646469 -50 27021870706458688;-306415064205 -46 27021870704365568;-6263764401827 -49 270218\
    70704361536;9836057648423 -51 27021870702268416;-155885562353 -50 27021870702264384;816412\
    6559 -50 27021870574342144;19150826875583 -51 27021870574338560;-7071166791795 -51 2702187\
    0574338112;16653244145 -44 27021870572244992;566218999021 -49 27021870572241408;-153715521\
    53017 -51 27021870568050688;3398783719311 -49 27021870568047104;-3244344222661 -51 2702187\
    0568046656;-1978334424459 -50 27021870565953536;-3945970727027 -50 27021870565949504;10727\
    510916843 -51 27021870563856384;4081035063567 -50 27021870563852800;-12188674939689 -51 27\
    021870505136128;-11423395893827 -51 27021870505132544;32073715476621 -51 27021870505132096\
    \x3b-16550920015449 -51 27021870500941824;3563304002925 -49 27021870500937792;165564564564\
    87 -51 27021870496747520;41175828872605 -51 27021870496743936;-1831357850373 -51 270218704\
    96743488;-309280365401 -49 27021870494650368;5809761679727 -50 27021870494646336;447167952\
    32429 -52 27021862319980544;25474748825795 -51 27021862319948288;2926452804811 -51 2702186\
    2252871680;8685886931751 -51 27021862252843008;-4642399262101 -49 27021862252839424;468171\
    99515459 -52 27021862250774528;11221480217653 -51 27021862250745856;38972442251103 -52 270\
    21862250742272;21076876376217 -51 27021862118653952;18104881254687 -51 27021862118625280;-\
    12284585842537 -51 27021862118621696;-11004877378111 -51 27021862116556800;20157582402817 \
    -51 27021862116528128;-23494375368579 -51 27021862116524544;15265809498223 -51 27021862114\
    459648;9026492089449 -51 27021862114430976;74736589550959 -52 27021862114427392;-202639764\
    4427 -51 27021862112333824;4124490893973 -49 27021862112330240;22867350529043 -51 27021861\
    984436224;-7957535066207 -51 27021861984407552;53583118455385 -51 27021861984403968;865219\
    3642453 -51 27021861982339072;-6098180874593 -50 27021861982310400;-24268164205885 -51 270\
    21861982306816;8361826294973 -51 27021861978144768;-10669595843049 -51 27021861978116096;-\
    112490826718413 -51 27021861978112512;42358889649931 -52 27021861973950464;17135814942291 \
    -50 27021861973921792;95689619401591 -52 27021861973918208;7229593338675 -51 2702186191732\
    7360;3879964352725 -51 27021861917298688;8537288264289 -49 27021861917295104;-37948461976\
    5 -47 27021861915230208;12072673641751 -51 27021861915201536;-23358169420795 -50 270218619\
    15197952;21379737389717 -51 27021861911035904;17954023914231 -50 27021861911007232;3715020\
    3216989 -51 27021861911003648;12559504000949 -51 27021861906841600"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "6586501117269 -51 27021\
    861906812928;-29919700254033 -51 27021861906809344;63849084648109 -52 27021861904744448;12\
    3267871163 -47 27021861904715776;65526963415949 -52 27021861904712192;175510584776473 -51 \
    27021860172496896;-104885524562413 -50 27021860172468224;-88766469565703 -51 2702186017246\
    4640;22654125412559 -51 27021860172464192;39041699828631 -51 27021860172464129;-7066536864\
    68553 -51 27021860172464128;-71031245533353 -51 27021860105388032;-13400437538711 -51 2702\
    1860105359360;47743282490889 -51 27021860105355776;30759823729339 -50 27021860105355328;17\
    9069486657193 -51 27021860105355265;364797757862097 -51 27021860105355264;-21994328574821\
    9 -51 27021860103290880;18206426275513 -49 27021860103262208;-38599354586045 -49 270218601\
    03258624;-1319670944125 -49 27021860103258176;-8822577836775 -49 27021860103258113;-983568\
    78157377 -51 27021860103258112;-395973979334591 -50 27021859971170304;-1870033586533 -49 2\
    7021859971141632;7907334502299 -46 27021859971138048;53766709073263 -50 27021859971137600;\
    -34333780581487 -49 27021859971137544;79150940133617 -51 27021859971137537;-13837464615342\
    1 -49 27021859971137536;-370112987592139 -51 27021859969073152;-82452419065439 -51 2702185\
    9969044480;-163570244334445 -51 27021859969040896;-50970046069663 -51 27021859969040448;51\
    3708770993661 -51 27021859969040392;-1257784110961 -47 27021859969040385;294359154632845 -\
    50 27021859969040384;-392367590719911 -51 27021859966976000;-358227520817239 -51 270218599\
    66947328;-42478433841819 -51 27021859966943744;-140390206442067 -50 27021859966943296;3492\
    9703209535 -50 27021859966943233;-759954618963223 -51 27021859966943232;26101934233599 -5\
    1 27021859964878848;122099576720461 -50 27021859964850176;-147503331514881 -51 27021859964\
    846592;2844381660151 -51 27021859964846144;272839584360709 -51 27021859964846088;487599465\
    1953 -51 27021859964846080;-272858575797673 -51 27021859836952576;-57521015573455 -51 2702\
    1859836923904;33580158748105 -51 27021859836920320"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11875).take 251) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows).drop 99).take 251 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 99 251
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3304).take 270) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows).drop 232).take 270 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 232 270 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 521
    (certificateNumeral% "302534364517778129638277689239481722031913289724797490646950498226925\
    3980272053162842990390998430241155384702310192487687382698708877339822230818762863087375\
    5548558328785151811770856599206622866932444770277956331695202631960565481609714905837468\
    40346316772183532843247782107021313")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 11875).take 251)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3304).take 270) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-61071968532711 -51 27021859836919872\
    \x3b270214920292773 -51 27021859836919809;146698079662201 -51 27021859836919808;-512833142\
    097377 -51 27021859834855424;-2120496094675 -45 27021859834826752;-217605969466717 -51 270\
    21859834823168;2778731377561 -51 27021859834822720;301811594504309 -51 27021859834822657;-\
    141385409043857 -50 27021859834822656;-720270937618231 -51 27021859830661120;4296319813016\
    9 -50 27021859830632448;-53784935375029 -49 27021859830628864;-57235238644657 -50 27021859\
    830628416;158072583058549 -50 27021859830628360;47339796681105 -50 27021859830628353;-3359\
    98812432879 -51 27021859830628352;-593439103264657 -51 27021859826466816;4917291861429 -5\
    0 27021859826438144;-207231873433413 -51 27021859826434560;955130429441 -49 27021859826434\
    112;90071322413969 -51 27021859826434049;-258926471638981 -50 27021859826434048;3708372071\
    2153 -52 27021733401723392;7338969054887 -49 27021733200396800;44326706529633 -52 27021733\
    196202496;4160177782197 -49 27021733194105344;-4639461178011 -50 27021733066182656;2287425\
    306211 -50 27021733066179072;-887422681563 -48 27021733059891200;5038059539277 -51 2702173\
    3059887616;-749675010165 -49 27021733057790464;5174882745471 -49 27021733055696896;3250711\
    6955385 -51 27021733055693312;7918916116737 -51 22520195027304968;-87103555960681 -51 2252\
    0195027304520;2815721596667 -51 22520195027304457;19989376791233 -50 22520195014725696;195\
    93848532785 -51 22520195014725633;-2481531444153 -50 22520195014722112;-5396315348691 -51 \
    22520195014721601;24294446019849 -50 22520195014721545;151928869807961 -52 225201950126289\
    92;9104753079255 -49 22520195012624897;22036430068373 -51 22519095647801856;7438100561221 \
    -50 22519095647797824;701913834045 -51 22519095647797768;-136821647148269 -51 225190956477\
    97761;-15210066308961 -51 22519095647797313;-830597027643 -47 22519095645704704;1553164427\
    0233 -50 22519095645700672;-3298864755651 -51 22519095645700616;920878667879 -50 225190956\
    45700168;55801316260159 -51 22519095641509952;4701424013799 -51 22519095641509889;24294446\
    019849 -50 22519095641506368;-3247674005125 -48 22519095641505857;8079019609635 -50 225190\
    95639412800;34826672056149 -49 22519095639412744;-7834274859917 -51 22519095639408712;-166\
    943980584347 -51 22519095515681280;23449183278419 -51 22519095515677248;337642628751 -51 2\
    2519095515677192;-12698221335705 -51 22519095515677185;-41025535686487 -50 225190955156767\
    44;-5926249152821 -50 22519095515676737;20110994869913 -51 22519095505195520;-264840794245\
    19 -51 22519095505195072;-11186132127269 -51 22519095505195016;-2830582066983 -51 22519095\
    505195009;-5396315348691 -51 22519095505191488;-20755826329059 -51 22519095505191432;-3045\
    849146835 -50 22519095505191425;6273628940999 -49 22519095505190984;8375650044959 -48 2251\
    9095505190977;3329913275407 -49 22519095503097920;6185011333711 -51 22519095503097857;-248\
    1531444153 -50 22519095503094336;-3072898894597 -51 22519095503093825;363961549199541 -52 \
    22519095501001216;9104753079255 -49 22519095500997184;-6799711385141 -50 22519095500997121\
    \x3b9306770437261 -51 22519061493583873;-1372192401053 -51 22519061493579848;426096140295\
    5 -50 22519061489390080;466242974717 -48 22519061489389569;-3279833743795 -51 225190614893\
    85985;8926214130029 -50 22519061487292424;17485470381651 -50 22519061487288840;-2476086619\
    0763 -49 22519061155942912;-10849557860519 -50 22519061155942464;-12625618051823 -50 22519\
    061155942408;-9891305934689 -51 22519061155942401;14206893500325 -51 22519061155938824;-69\
    024318204105 -51 22519061155938376;-2898940898541 -50 22519061155938369;-2412680721903 -4\
    7 22519061151748608;1198449795625 -47 22519061151748104;3828995606821 -51 2251906115174809\
    7;-9194279854531 -50 22519061151744520;12647169263347 -51 22519061151744513;-688092951271\
    9 -49 22519061145456648;1758563353097 -48 22519061145456641;14213852604535 -51 22519061145\
    453064;27851951185 -43 22519061145452616;34608863438479 -51 22519061145452609;729134652539\
    5 -50 22519061143359552;-7842801413055 -51 22519061143359489;9455537868529 -50 22519061143\
    355457;56249138482269 -50 22519061141262848;11710507730377 -50 22519061141262337;229647834\
    2245 -49 22519061141258753;-3418429950683 -52 22518546229625352;38996835994029 -51 2251854\
    6229624904;7447353091569 -51 22518546229624848;11159121581607 -51 22518546229624841;546553\
    52650017 -52 22518546229624840;12060479525775 -51 22518545961193984;196610691649 -46 22518\
    545961193480;-32146253353059 -52 22518545961189896;-171671027679163 -52 22518545961189448;\
    -58012875015683 -51 22518545961189392;-9499460961215 -51 22518545961189385;-1815853259982\
    3 -51 22518545961189384;328132946659 -47 22518545959096832;666459488685 -52 22518545959092\
    744;-3283820619829 -49 22518545959092737;-19422817651735 -52 22518545959092296;85349296881\
    19 -51 22518545959092240;-543385117729 -49 22518545959092233;57838307774279 -52 2251854595\
    9092232;54649142841233 -51 22518545952805376;15219155572253 -52 22518545952804872;13239314\
    7904759 -52 22518545952804865;57150059097047 -52 22518545952801281;2347375465371 -51 22518\
    545952800840;3307311343777 -50 22518545952800784;17321732367587 -52 22518545952800777;5456\
    8730738267 -52 22518545952800776;15531644270233 -50 22518545826976256;-68017476975589 -52 \
    22518545826975808;32651728215231 -52 22518545826975752;-632744919887 -47 22518545826972224\
    \x3b89627839205307 -52 22518545826972168;36705707122349 -52 22518545826971776;266152854231\
    955 -52 22518545826971720;242536583679 -49 22518545826971713;-15681078249893 -52 225185458\
    26971712;1712069051915 -50 22518545826971664;10552829536339 -50 22518545826971657;87083856\
    75151 -49 22518545826971656;6834207932723 -49 22518545824879104;-275527349871797 -52 22518\
    545824878656;-19367451639467 -51 22518545824878600;1086665090213 -50 22518545824878593;245\
    88831690299 -52 22518545824875072;11002903239183 -51 22518545824875016;-87877646305065 -5\
    1 22518545824875009;-49638776784647 -52 22518545824874624;3485321593977 -51 22518545824874\
    568;-4576019597335 -52 22518545824874561;-3203184299737 -51 22518545824874560;-15726611952\
    991 -50 22518545824874512;2042006893347 -52 22518545824874505;-62434880785719 -52 22518545\
    824874504;21134075447673 -51 22518545822781952;-1251035539401 -51 22518545822777920;-20566\
    0879539813 -51 22518545822777864;-3205910020321 -51 22518545822777857;58879142932587 -52 2\
    2518545822777416;88882734071 -47 22518545822777360;-3642848854653 -50 22518545822777353;-4\
    875175608901 -50 22518545822777352;-830597027643 -47 22518545820684800;-2187727987405 -49 \
    22518545820680768;130818389550991 -52 22518545820680712;-7429280259117 -52 225185458206803\
    20;49854000046689 -51 22518545820680264;-2427644843029 -52 22518545820680257;-113656771515\
    77 -52 22518545820680256;3140765719053 -52 22518545820680208;-2326112640567 -51 2251854582\
    0680201;3243804680977 -51 22518545820680200;14742887282955 -51 22518545818587648;-78104234\
    31083 -52 22518545818587200;-21331052869897 -51 22518545818587144;2601779283099 -51 225185\
    45818587137;-3247674005125 -48 22518545818583616;8375650044959 -48 22518545818583560;12634\
    049935851 -50 22518545818583553;-2560341272779 -48 22518545818583168;22682592630247 -52 22\
    518545818583112;1841880304177 -52 22518545818583105;-9532390386817 -50 22518545818583104;-\
    501561713391 -48 22518545818583056;-537515051699 -50 22518545818583049;-27454300114729 -5\
    2 22518545818583048;45115774838349 -52 22518545816490496;-65200220374767 -51 2251854581648\
    9992;6464996237511 -49 22518545816489985;6273628940999 -49 22518545816486408;3222474842385\
    7 -50 22518545816486401;-72238716055205 -52 22518545816485960;1495013704289 -52 2251854581\
    6485904;-9510088629545 -51 22518545816485897;-917100700939 -50 22518545816485896;807901960\
    9635 -50 22518545814393344;587717828087373 -52 22518545814392896;24307322354301 -52 225185\
    45814392840;-7834274859917 -51 22518545814389312;580226204399 -52 22518545814388864;331141\
    18688989 -52 22518545814388808;-11766133473709 -52 22518545814388801;4836643257383 -51 225\
    18545814388800;8802628451 -49 22518545814388752;1965163986697 -50 22518545814388745;335987\
    7004775 -50 22518545814388744;-39920212311833 -50 22518545759867392;1241103433551 -52 2251\
    8545759863304;-26331777981531 -51 22518545759862856;1001004391161 -51 22518545759862800;-3\
    739163013053 -52 22518545759862793;3823497291233 -52 22518545759862792;-31183697135601 -5\
    1 22518545751478784;1070940957497 -50 22518545751478280;-31921485691947 -51 22518545751478\
    273;-3045849146835 -50 22518545751474696;532785317669 -50 22518545751474689;9057533282957 \
    -50 22518545751474248;4329628423339 -51 22518545751474192;-4709410653499 -52 2251854575147\
    4185;10696232982365 -51 22518545751474184;-7174790651857 -50 22518545747284480;-1715647693\
    2097 -52 22518545747284032;-13512316328849 -51 22518545747283976;15442348749447 -51 225185\
    45747283969;-20755826329059 -51 22518545747280448;-3072898894597 -51 22518545747280392;928\
    5738142611 -51 22518545747280385;-2037191663743 -49 22518545747280000;-16079040528435 -50 \
    22518545747279944;7244742369893 -52 22518545747279937;3415564057329 -52 22518545747279936;\
    -1594459785099 -51 22518545747279888;5838616302711 -51 22518545747279881;-5824172246035 -5\
    1 22518545747279880;165025716927985 -51 22518545745187328;-6799711385141 -50 2251854574518\
    3240;10399521295311 -49 22518545745183233;-8807164204295 -51 22518544082141704;62163277126\
    281 -52 22518544082141256;-5370258109447 -52 22518544082141200;-11933756021575 -52 2251854\
    4082141193;29876185424705 -52 22518544082141192;19358806898849 -51 22518543813709832;-6291\
    34242683 -49 22518543813706248;-97128243872651 -52 22518543813705800;-63088729527953 -52 2\
    2518543813705744;8110952130661 -52 22518543813705737;-380677375117 -47 22518543813705736;4\
    645280246093 -52 22518543811609096;7248354108873 -52 22518543811608648;3165584213367 -52 2\
    2518543811608592;2110333581119 -50 22518543811608585;32231784918417 -52 22518543811608584;\
    -645890164003 -50 22518543805321224;3390156105411 -50 22518543805317192;-3804148066043 -5\
    2 22518543805317136;146303715813 -47 22518543805317129;-18615270453245 -52 225185438053171\
    28;-63462789845831 -52 22518543679492160;53161579473473 -52 22518543679492104;-65065536608\
    87 -50 22518543679488576;85990524641583 -52 22518543679488520;-39388205015261 -52 22518543\
    679488128;1798030445171 -47 22518543679488072;213826962411 -51 22518543679488065;943214998\
    9879 -52 22518543679488064;18853660487493 -51 22518543679488016;1612551864153 -51 22518543\
    679488009;-9658454966981 -52 22518543679488008;-5977264395837 -51 22518543677395008;183741\
    8512269 -50 22518543677394952;1659337182601 -50 22518543677391424;-14208493526025 -52 2251\
    8543677391368;-28792124295321 -52 22518543677390976;-32525966731775 -51 22518543677390920;\
    3027381157255 -51 22518543677390913;11313624554137 -50 22518543677390912;-37255432255543 -\
    52 22518543677390864;-1332468391349 -51 22518543677390857;-10165482862855 -50 225185436773\
    90856;-28693058435711 -51 22518543675294272;-70615400950487 -51 22518543675294216;-4383144\
    2454469 -52 22518543675293768;-42040437495 -50 22518543675293712;602742547277 -51 22518543\
    675293705;-48713782711763 -52 22518543675293704;3962040093965 -49 22518543673197120;474152\
    32206721 -52 22518543673197064;-4099810474905 -51 22518543673196672;-17030401545459 -52 22\
    518543673196616;12728992405919 -52 22518543673196609;-5383792967585 -50 22518543673196608;\
    1242131179957 -52 22518543673196560;1834436561605 -50 22518543673196553;15488395146953 -5\
    2 22518543673196552;-2767142443021 -50 22518543671103552;-1616279239883 -50 22518543671103\
    496;19617769104059 -51 22518543671099520;-2161800164081 -50 22518543671099464;-29329977837\
    3 -51 22518543671099457;72758118428679 -52 22518543671099456;165273965471 -48 225185436710\
    99408;4314135060811 -52 22518543671099401;-12591792710009 -52 22518543671099400;-231038838\
    92031 -50 22518543669006344;-1605732641917 -48 22518543669002312;-3335485116997 -52 225185\
    43669002256;1363418731301 -52 22518543669002249;-15199823571319 -52 22518543669002248;1779\
    26122339517 -52 22518543666909248;-36603659741243 -52 22518543666909192;-9907060922701 -5\
    1 22518543666905216;-4632102155409 -50 22518543666905160;1488241905579 -48 225185436669051\
    53;9238035612865 -52 22518543666905152;9882123067085 -52 22518543666905104;-3542849255651 \
    -52 22518543666905097;-2258618168745 -51 22518543666905096;30049747325481 -52 225184774430\
    43392;511689597051 -48 22518477443043329;-1372192401053 -51 22518477443039808;-32623898993\
    251 -52 22518477443039360;-86810898423391 -52 22518477443039304;4103731282305 -52 22518477\
    443039297;-524547818473 -50 22518477443039296;-1504073983731 -50 22518477443039241;-245495\
    54482501 -52 22518477443039234;-5209574234927 -50 22518477443039233;-2485201756991 -52 225\
    18477440946688;4654344908459 -51 22518477440946177;-1378004232051 -52 22518477440943104;34\
    51940894549 -51 22518477440942600;69570212018263 -52 22518477440942593;11660482748181 -50 \
    22518477440942592;6699563826075 -51 22518477440942089;9925069456869 -51 22518477440942082;\
    1433924109969 -47 22518477440942081;17315228166693 -52 22518477306728960;466242974717 -48 \
    22518477306728512;35639848001171 -51 22518477306728449;5646769153215 -50 22518477306725376\
    \x3b-3279833743795 -51 22518477306724928;293516393911 -52 22518477306724872;5564892133793\
    9 -51 22518477306724865;24608433601 -49 22518477306724864;22817386669881 -52 2251847730672\
    4361;55457019090811 -52 22518477306724354;17715254495717 -52 22518477306724353;89262141300\
    29 -50 22518477302534208;17485470381651 -50 22518477302530624;2666336028463 -51 2251847717\
    4608384;47951884760765 -51 22518477174607936;-33435865789913 -51 22518477174607880;2353235\
    665485 -50 22518477174607873;778516286215 -47 22518477174604800;38743229295 -49 2251847717\
    4604296;-13004804639177 -52 22518477174604289;3309705019689 -48 22518477174604288;38047042\
    48185 -52 22518477174603904;77631378741969 -52 22518477174603848;7603527066097 -51 2251847\
    7174603841;-16440540128597 -52 22518477174603840;6157014651907 -51 22518477174603792;-1136\
    068056205 -48 22518477174603785;-41554932693827 -52 22518477174603784;5580831874993 -51 22\
    518477174603778;44900476667727 -52 22518477174603777;5179111864695 -52 22518477172511232;-\
    20763071318481 -52 22518477172510784;-8265577991061 -52 22518477172510728;2111547836535 -5\
    0 22518477172510721;-86798023960011 -52 22518477172507648;-2898940898541 -50 2251847717250\
    7200;-1535862984803 -51 22518477172507144;-205482478614673 -52 22518477172507137;-85709700\
    72099 -52 22518477172507136;-15001418585673 -52 22518477172506752;6956608245417 -50 225184\
    77172506696;3119355082505 -52 22518477172506689;10951124926661 -52 22518477172506688;-7545\
    887145273 -52 22518477172506640;-19035996258269 -52 22518477172506633;17541072256131 -52 2\
    2518477172506632;-79996573600759 -52 22518477172506626;-11421303221845 -52 225184771725066\
    25;1196576315841 -51 22518477168316928;9630214386597 -51 22518477168316480;-16298854658717\
    3 -52 22518477168316424;809894070885 -49 22518477168316417;-928770873797 -51 2251847716831\
    3344;-69024318204105 -51 22518477168312896;-528386469465 -52 22518477168312840;29693421227\
    979 -51 22518477168312833;-30651472843639 -52 22518477168312832;186448305723 -46 225184771\
    68312448;-19170858769389 -51 22518477168312392;-18344734766061 -52 22518477168312385;-8058\
    23682451 -50 22518477168312384;28193705737839 -52 22518477168312336;-12088673185453 -49 22\
    518477168312329;-905097917099 -49 22518477168312328;-16229910888617 -51 22518477168312322;\
    -56002131666521 -51 22518477168312321;-438102421067 -49 22518477166219328;-1359754388547 -\
    51 22518477166219265;34608863438479 -51 22518477166215744;-4117912938749 -51 2251847716621\
    5296;9252510857469 -49 22518477166215240;461084521793 -49 22518477166215233;-2926782015865\
    9 -52 22518477166215232;5343168661163 -50 22518477166215177;-231545864917 -47 225184771662\
    15170;-22931282597903 -51 22518477166215169;7615447989995 -52 22518477164122624;7258855588\
    587 -50 22518477164122176;265341226971 -43 22518477164122120;13388019858863 -52 2251847716\
    4122113;18419674261945 -52 22518477164119040;10872413938679 -51 22518477164118536;-1800576\
    7087223 -51 22518477164118529;65652673945449 -52 22518477164118528;2568459240033 -51 22518\
    477164118144;2498157171237 -48 22518477164118088;15213277600885 -52 22518477164118081;1121\
    1781265113 -52 22518477164118080;17120124307743 -52 22518477164118032;-6275904931409 -52 2\
    2518477164118025;17584381645235 -52 22518477164118024;2822026065997 -50 22518477164118018;\
    25008189673185 -51 22518477164118017;-216534537925233 -52 22518477040390656;-687810711465\
    7 -51 22518477040390208;533890359695 -48 22518477040390152;-4189575072387 -51 225184770403\
    90145;-10789988703601 -52 22518477040387072;14206893500325 -51 22518477040386624;111027687\
    54321 -52 22518477040386568;-5286700685255 -50 22518477040386561;-7125147258801 -51 225184\
    77040386560;-13332500572279 -52 22518477040386176;-58824282766599 -52 22518477040386120;13\
    9791183893 -47 22518477040386113;2214470982829 -49 22518477040386112;2767139603937 -52 225\
    18477040386064;-7087817678285 -52 22518477040386057;7134903421819 -51 22518477040386056;29\
    87019000627 -52 22518477040386050;-9708899708575 -52 22518477040386049;-125992810120051 -5\
    2 22518477038293504;3828995606821 -51 22518477038293056;25857634525477 -51 225184770382929\
    93;-19008012192173 -51 22518477038289920;12647169263347 -51 22518477038289472"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "954891534839\
    9 -52 22518477038289416;12872274808635 -52 22518477038289409;-20278287417843 -52 225184770\
    38289408;2060005226415 -52 22518477038288905;-9185493987393 -52 22518477038288898;44869011\
    54745 -50 22518477038288897;-13144060253035 -50 22518477034099200;1198449795625 -47 225184\
    77034098752;43424582729453 -51 22518477034098689;919291445165 -49 22518477034095616;-91942\
    79854531 -50 22518477034095168;-2703029062181 -52 22518477034095112;43782256359495 -52 225\
    18477034095105;23631775166527 -52 22518477034095104;-70678132293 -47 22518477034094601;777\
    182648807 -49 22518477034094594;61324066570401 -52 22518477034094593;-64222510321415 -51 2\
    2518477032002048;-215092175697 -46 22518477032001600;-13652172466507 -51 22518477032001544\
    \x3b-2605930784897 -48 22518477032001537;709254307145 -48 22518477031998464;27851951185 -4\
    3 22518477031998016;-1332648559755 -51 22518477031997960;-48574428249013 -52 2251847703199\
    7953;-22159191464751 -51 22518477031997952;-1219251671533 -51 22518477031997568;-198800177\
    2685 -50 22518477031997512;7641968932305 -52 22518477031997505;28001302132011 -52 22518477\
    031997504;-13944494751851 -51 22518477031997456;697766119819 -52 22518477031997449;-113896\
    63840577 -51 22518477031997448;10030960312829 -51 22518477031997442;-191846484929 -49 2251\
    8477031997441;248824838435 -48 22518477029904896;-3074935383767 -51 22518477029904448;8934\
    039444283 -51 22518477029904392;-9534716966749 -51 22518477029904385;6606534317203 -52 225\
    18477029901312;9455537868529 -50 22518477029900864;39320492555227 -52 22518477029900808;-6\
    205050106045 -49 22518477029900801;14334549415631 -50 22518477029900800;-1101954925021 -5\
    2 22518477029900416;-10111325873283 -52 22518477029900360;-806470652171 -52 22518477029900\
    353;-257517721147 -48 22518477029900352"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12126).take 262) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows).drop 350).take 262 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 350 262 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3574).take 360) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows).drop 502).take 360 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 502 360
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 622
    (certificateNumeral% "659546318032198336893458415844258748448801760960983323996238866680090\
    8723722788062975535206387902267156522552638727813750110592762499669486172444969537298942\
    2076148665927503249644729584351307943211622700625936788426743587137004840909021170351176\
    00542226107048121024097921130210463083975058875751330213789696")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12126).take 262)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3574).take 360) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "4387138164433 -51 22518477029900304;-\
    2370733999919 -49 22518477029900297;557270652579 -48 22518477029900296;-33798205099205 -5\
    2 22518477029900290;-4257400684097 -51 22518477029900289;-3225144042283 -48 22518477027807\
    296;-22233047140073 -52 22518477027807233;14213852604535 -51 22518477027803712;-1117669321\
    529 -50 22518477027803264;-24488644500001 -51 22518477027803208;3640116328925 -52 22518477\
    027803201;-858375869989 -49 22518477027803200;317728906793 -52 22518477027803145;-27522676\
    58273 -52 22518477027803138;-17205874042715 -52 22518477027803137;483236693269851 -52 2251\
    8477025710592;11710507730377 -50 22518477025710144;-289896826865 -49 22518477025710081;-54\
    57894336513 -51 22518477025707008;2296478342245 -49 22518477025706560;7728648658981 -51 22\
    518477025706504;31524884592545 -52 22518477025706497;-3493671921099 -52 22518477025706496;\
    2696564686571 -51 22518477025705993;-2668036361253 -50 22518477025705986;-1622591096597 -5\
    1 22518477025705985;-6914045120865 -50 22518472946753536;-1096898316019 -49 22518472946749\
    952;1803946279297 -52 22518472946749504;-30153295952405 -51 22518472946749441;135183513545\
    23 -52 22518472946749440;-19878538694579 -52 22518472946746368;16809046262595 -52 22518472\
    946745864;-3437757382427 -52 22518472946745857;-19904713926457 -51 22518472946745856;20338\
    788505109 -52 22518472946745409;-10353969632871 -52 22518472946745353;8679607949 -50 22518\
    472946745346;-21349810108855 -52 22518472946745345;25759716820249 -52 22518472944652800;-1\
    965023981087 -50 22518472944649216;8317097869999 -52 22518472944648712;54750177082697 -51 \
    22518472944648705;4358017021335 -52 22518472944648704;442996374077 -52 22518472944648201;2\
    0618596382107 -51 22518472944648194;10755054191865 -50 22518472944648193;-5091714138665 -5\
    2 22518472938364928;-168353741189 -49 22518472938361344;124557871189 -50 22518472938360896\
    \x3b7310857901665 -50 22518472938360833;-9529815844873 -52 22518472938360832;-102430281855\
    87 -52 22518472938357760;3261834085749 -51 22518472938357256;-17147404226227 -50 225184729\
    38357249;249398493947 -51 22518472938357248;-5437400527981 -52 22518472938356801;-19952879\
    6021 -47 22518472938356745;5815053738179 -50 22518472938356738;-18725640035415 -52 2251847\
    2938356737;5707994675339 -52 22518472879641088;-2967539279201 -51 22518472879640577;-57017\
    76464635 -52 22518472879637504;4915755843225 -51 22518472879637000;-15260869311653 -51 225\
    18472879636993;34854957141721 -51 22518472879636992;-16288771142545 -52 22518472879636489;\
    21257727267657 -52 22518472879636482;10998667134107 -52 22518472879636481;-5965223407435 -\
    51 22518472877547520;6216925874255 -50 22518472877543936;-825040750273 -50 225184728775434\
    88;3873966839137 -48 22518472877543425;-25870666158905 -51 22518472877543424;-146761552455\
    29 -51 22518472877540352;-2260822350171 -49 22518472877539848;-251327922181247 -52 2251847\
    2877539841;-10106013856923 -51 22518472877539840;10680937604883 -51 22518472877539393;5861\
    657260153 -52 22518472877539337;-4522151334261 -50 22518472877539330;4653020467957 -48 225\
    18472877539329;-19949045265031 -51 22518472873349632;13773740064113 -51 22518472873346048;\
    16475599349021 -52 22518472873345544;2473982585987 -49 22518472873345537;29301520178025 -5\
    1 22518472873345536;27194529871517 -52 22518472873345033;64827087607027 -52 22518472873345\
    026;59443103740007 -52 22518472873345025;-37012963436583 -52 22518472871256064;-3742288857\
    199 -50 22518472871252480;-26236175073221 -52 22518472871252032;-87904514047979 -52 225184\
    72871251969;-31306978727025 -52 22518472871251968;-15146926879645 -52 22518472871248896;-4\
    198413440387 -51 22518472871248392;1621882479489 -50 22518472871248385;-3386749669759 -50 \
    22518472871248384;-27907175580835 -52 22518472871247937;4515589996977 -50 2251847287124788\
    1;-30350518148471 -50 22518472871247874;-169627750605953 -52 22518472871247873;30255809923\
    9 -48 22518472869155328;681428972985 -49 22518472869154817;51832994277987 -52 225184728691\
    51744;18698061413091 -52 22518472869151240;-25339983871873 -51 22518472869151233;100414953\
    116399 -52 22518472869151232;3540887514599 -52 22518472869150729;4520770884009 -50 2251847\
    2869150722;81581272971849 -52 22518472869150721;9065111153573 -51 22518472745423360;-15603\
    419549499 -52 22518472745419776;11341308772993 -51 22518472745419272;-2967156671415 -50 22\
    518472745419265;-12330136872207 -52 22518472745419264;1215100756135 -52 22518472745418761;\
    7321895587737 -52 22518472745418754;25672320450733 -52 22518472745418753;-16594856918081 -\
    52 22518472737038336;-178784391163073 -52 22518472737034752;-13466539473749 -52 2251847273\
    7034304;34821317809465 -52 22518472737034241;-17249138097187 -52 22518472737034240;-222552\
    6488887 -49 22518472737031168;-25951060771 -45 22518472737030664;-102355752686445 -52 2251\
    8472737030657;-28817103195943 -52 22518472737030656;10478804583467 -51 22518472737030209;-\
    5741542758413 -52 22518472737030153;-1904249132045 -51 22518472737030146;-20218675538677 -\
    51 22518472737030145;-8676393874447 -50 22518472734941184;-13190404413603 -51 225184727349\
    37600;15658897884005 -52 22518472734937152;-52749948473401 -52 22518472734937089;336884984\
    30079 -52 22518472734937088;-235322202837 -46 22518472734934016;40428020055641 -52 2251847\
    2734933512;25771866986021 -52 22518472734933505;1427888926709 -48 22518472734933504;-72068\
    1732895 -52 22518472734933057;13648127973733 -52 22518472734933001;4574827916467 -50 22518\
    472734932994;-6215441223365 -52 22518472734932993;11613771427341 -49 22518472730743296;-27\
    15853745133 -50 22518472730739712;106726105529 -47 22518472730739208;-4477273838735 -51 22\
    518472730739201;4553742985283 -49 22518472730739200;-111319742755 -50 22518472730738697;-1\
    275207836075 -51 22518472730738690;21145845682901 -52 22518472730738689;-33010138561 -45 2\
    2518443083304961;-2350346615889 -49 22518443083300936;962532042291 -50 22518443083300873;-\
    15227036838021 -52 22518443083300866;-11012014778191 -52 22518443083300865;79963010612081 \
    -52 22518443081207809;4746474790469 -48 22518443081204225;1344984490227 -51 22518443081203\
    721;36245067504321 -52 22518443081203714;16696278834255 -52 22518443081203713;278306988571\
    9 -50 22518442680652288;15584572267491 -52 22518442680651784;-4997454410797 -51 2251844268\
    0651777;-9783250287575 -52 22518442680648704;8090115361699 -51 22518442680648200;-37630021\
    52735 -50 22518442680648193;5440990541879 -52 22518442680648192;-2669484306981 -52 2251844\
    2680647752;-23077151847823 -52 22518442680647696;3287275630781 -51 22518442680647689;40752\
    35104593 -50 22518442680647688;-4255377741907 -52 22518442680647682;-7684639365825 -51 225\
    18442680647681;-20214769673949 -50 22518442678555136;213360372227 -49 22518442678554632;32\
    480395942151 -52 22518442678554625;6995217434483 -51 22518442678551552;7164918063585 -52 2\
    2518442678551048;-39547683994385 -52 22518442678551041;22029579033801 -51 2251844267855104\
    0;-4453510517419 -50 22518442678550600;14798022272055 -52 22518442678550544;2140977896269 \
    -51 22518442678550537;10972021524165 -50 22518442678550536;-845356140957 -48 2251844267855\
    0530;344452930241 -49 22518442678550529;85841448385755 -52 22518442672263176;-164633654051\
    11 -50 22518442672263169;1150537784939 -48 22518442672259585;402688543659 -52 225184426722\
    59144;-55422754781487 -52 22518442672259088;-4594582477649 -51 22518442672259081;-35245431\
    21621 -49 22518442672259080;-1898349351223 -49 22518442672259074;-49560168792201 -52 22518\
    442672259073;7441249848159 -51 22518442668068928;3998137711423 -49 22518442668068865;-1400\
    2896873409 -52 22518442668065344;-3545271520791 -52 22518442668064896;-50069870925523 -52 \
    22518442668064840;11974532933899 -52 22518442668064833;-3152683819315 -52 2251844266806483\
    2;796461160845 -52 22518442668064777;-9473761644711 -52 22518442668064770;5003885512875 -5\
    1 22518442668064769;156148698601347 -52 22518442665972224;4991705186189 -52 22518442665971\
    720;118745222343881 -52 22518442665971713;-3950663867961 -50 22518442665968640;-6471543992\
    549 -51 22518442665968136;119287383668457 -52 22518442665968129;-10070169409595 -51 225184\
    42665968128;-9804093968341 -50 22518442665967688;-19426777061029 -51 22518442665967632;153\
    426805149 -46 22518442665967625;5762828395067 -51 22518442665967624;-5142154305403 -51 225\
    18442665967618;83869573 -37 22518442665967617;-16031823957377 -51 22518408585155072;483579\
    80919579 -51 22518408585154568;-3869694009485 -49 22518408585151488;1087207625595 -48 2251\
    8408585150984;-3517320289661 -51 22518408585150977;-468461916723 -45 22518408585150976;129\
    97240781813 -51 22518408585150480;10255985263257 -51 22518408585150473;77532271006507 -52 \
    22518408585150472;10446756203095 -51 22518408583057472;12518184692843 -51 2251840858305388\
    8;-1623374984167 -49 22518408583053440;-392333385409 -48 22518408583053377;36912737224631 \
    -51 22518408583053376;18500146682065 -51 22518408515948608;22768153010513 -51 225184085159\
    48552;-58010450413421 -51 22518408515945024;-646416232269 -48 22518408515944576;4464033466\
    839 -51 22518408515944520;17938694887231 -51 22518408515944513;132625474941843 -52 2251840\
    8515944512;-33346764522441 -51 22518408515944464;-14308083322511 -51 22518408515944457;-29\
    539446640601 -50 22518408515944456;-2475462619053 -51 22518408513851400;448370323009 -49 2\
    2518408513847368;-1985956907157 -50 22518408513847312;4877709992483 -51 22518408513847305;\
    42040617930387 -52 22518408513847304;-62104681984677 -50 22518408320913920;-1497798130823\
    5 -51 22518408320913416;13438729997153 -51 22518408320910336;27611146998619 -51 2251840832\
    0909832;-14641790177067 -51 22518408320909825;-14105338587521 -52 22518408320909824;-22314\
    289439087 -51 22518408320909384;-30601397744179 -51 22518408320909328;-1971760944051 -50 2\
    2518408320909321;-70952348957257 -52 22518408320909320;-47572373159521 -51 225184083146224\
    64;10404120799983 -51 22518408314622016;59361281317383 -51 22518408314621960;-143414390545\
    21 -51 22518408314618880;119642913325247 -51 22518408314618432;37405883598629 -51 22518408\
    314618376;-2324706709159 -50 22518408314618369;45662004425387 -51 22518408314618368;-63277\
    71945513 -51 22518408314617984;6817046864285 -51 22518408314617921;7810737317267 -51 22518\
    408314617920;-1597819285847 -51 22518408314617872;7114113339681 -51 22518408314617865;2385\
    3938014063 -52 22518408314617864;-2296537363805 -51 22518408312525312;595352806321 -49 225\
    18408312524808;-10955303068923 -51 22518408312521728;-26622830665 -49 22518408312521224;71\
    32745688867 -51 22518408312521217;-35585840791693 -52 22518408312521216;-2428469595809 -5\
    1 22518408312520776;-4061584124265 -50 22518408312520720;9295101121871 -49 225184083125207\
    13;39899503263453 -51 22518408312520712;-72257491130549 -51 22518408308330560;-15355732991\
    391 -50 22518408308330504;-6449420846425 -49 22518408308326976;34945505853 -50 22518408308\
    326528;-22385639713375 -50 22518408308326472;1760616958587 -51 22518408308326465;483448597\
    78321 -52 22518408308326464;-8840486030685 -51 22518408308326416;-666595292631 -46 2251840\
    8308326409;-80686652482173 -52 22518408308326408;78021583089491 -50 22518408306233856;2370\
    9414930819 -51 22518408306233352;-714912605157 -49 22518408306230272;-7387777484105 -50 22\
    518408306229768;385519715297 -50 22518408306229761;-2318065241043 -48 22518408306229760;-2\
    182763871169 -49 22518408306229264;-1416286325159 -50 22518408306229257;-1383677845423 -4\
    9 22518408306229256;2432154550193 -51 22518399995220480;30487104623881 -51 225183999952200\
    32;-18284611230559 -51 22518399995216896;5931445708623 -49 22518399995216448;-125636035666\
    27 -51 22518399995216385;-24652681904699 -50 22518399995216384;30082494727065 -51 22518399\
    995216000;-8241812368211 -50 22518399995215937;-31394853753487 -51 22518399995215936;-8448\
    71627857 -47 22518399993122880;10289412038091 -49 22518399993119296;-6116653163979 -51 225\
    18399993118848;10228436159111 -51 22518399993118785;8229232886667 -49 22518399993118784;36\
    21099573733 -50 22518399928111616;-11104427585577 -51 22518399928111168;34876529572333 -5\
    1 22518399928108032;11185536534137 -49 22518399928107584;1252573806017 -47 225183999281075\
    21;106189137527795 -52 22518399928107520;-3986384046583 -51 22518399928107136;-33687036136\
    85 -51 22518399928107073;-194333411839521 -52 22518399928107072;101194976211 -47 225183999\
    26014016;-38473939724597 -50 22518399926010432;-13156295930529 -49 22518399926009984;48642\
    28926835 -51 22518399926009921;-5815946948037 -51 22518399926009920;-1750317322837 -51 225\
    18399923916864;-19325739377921 -51 22518399923913280;8547826734933 -50 22518399923912832;5\
    873639219237 -50 22518399923912769;36159419247239 -50 22518399923912768;-69355090025373 -5\
    1 22518399730979328;-19791392685787 -50 22518399730978880;1137997204581 -47 22518399730975\
    744;-8867023068067 -49 22518399730975296;861346725203 -50 22518399730975233;5923412666884\
    1 -52 22518399730975232;-8293257097231 -51 22518399730974848;-3495163841401 -51 2251839973\
    0974785;-1240523253201 -50 22518399730974784;13939516939009 -51 22518399726785024;13873954\
    842173 -50 22518399726784576;16889026725 -49 22518399726781440;-6236943172417 -50 22518399\
    726780992;331585907487 -51 22518399726780929;-5093219737167 -52 22518399726780928;20175342\
    653575 -51 22518399726780544;-6859977451341 -51 22518399726780481;92002712511573 -52 22518\
    399726780480;-37966900746929 -51 22518399724687872;7286772125937 -50 22518399724687424;191\
    0437958797 -49 22518399724684288;31388683691901 -51 22518399724683840;6385349681873 -51 22\
    518399724683777;92926218382189 -52 22518399724683776;-968526658983 -51 22518399724683392;1\
    38884932465 -48 22518399724683329;-93064329377721 -52 22518399724683328;-5655101217345 -5\
    1 22518399722590720;-23859364517073 -51 22518399722590272;-23446709327109 -51 225183997225\
    87136;13554610387127 -51 22518399722586688;-6153661057639 -49 22518399722586625;-146142140\
    45409 -51 22518399722586624;3220384303299 -50 22518399722586240;-1663744043073 -49 2251839\
    9722586177;-105175931678783 -52 22518399722586176;-21824534887761 -50 22518399718395968;35\
    27381234563 -50 22518399718392384;-13736721089867 -51 22518399718391936;-7360383987299 -5\
    1 22518399718391873;31582865628255 -51 22518399718391872;555603720563 -44 2251839971629926\
    4;-21033169694269 -51 22518399716298816;4384719111707 -50 22518399716295680;1107845768241\
    9 -51 22518399716295232;-233980833631 -46 22518399716295169;-60151706062861 -52 2251839971\
    6295168;24178192957329 -51 22518399716294784;-4171855004173 -51 22518399716294721;22956116\
    795003 -52 22518399716294720;3362652654655 -50 22518395905773576;-1050327673119 -49 225183\
    95905769992;36860486132089 -51 22518395905769544;24172226104561 -51 22518395905769488;6010\
    5771316189 -52 22518395905769480;-2699560654009 -48 22518395704447040;-6729023952847 -50 2\
    2518395704446984;17880120073563 -51 22518395704443456;-24516771579 -51 22518395704443400;1\
    977548998647 -48 22518395704443008;-7515778170621 -50 22518395704442952;-53317925500449 -5\
    1 22518395704442944;3627557753593 -51 22518395704442896;6833428850671 -52 2251839570444288\
    8;1648763379939 -51 22518395700252680;-17868731606979 -51 22518395700249096;-1094314688529\
    51 -51 22518395700248648;700957608431 -48 22518395700248592;-53043720900477 -51 2251839570\
    0248584;-7228465432143 -50 22518395698155584;16315619693151 -51 22518395698155528;10946412\
    385317 -51 22518395698152000;19022970125963 -51 22518395698151944;6535236809729 -51 225183\
    95698151552;63050871850289 -51 22518395698151496;68543023896775 -51 22518395698151488;-841\
    154776487 -49 22518395698151440;9698446807301 -50 22518395698151432;25595144898097 -52 225\
    18395637338120;-7840305781331 -52 22518395637334536;6589237498739 -52 22518395637334088;-3\
    72635971537 -52 22518395637334032;26262521743297 -50 22518395637334024;6417946701437 -51 2\
    2518395631046720;-281096947697 -50 22518395631046664;14502447315047 -52 22518395631043136;\
    7411794598351 -52 22518395631043080;-6638367053293 -50 22518395631042688;-15584264472891 -\
    51 22518395631042632;-23094711176713 -52 22518395631042624;-12160751120649 -51 22518395631\
    042576;-56018629175859 -52 22518395631042568;-44127146700575 -51 22518395436011528;1055419\
    689109 -49 22518395436007944;-196031990313 -51 22518395436007496;-22517330249769 -50 22518\
    395436007440;-333378429701055 -52 22518395436007432;3379506443703 -51 22518395429720128;-2\
    4311739107 -49 22518395429720072;-1997023185203 -50 22518395429716544;-2260924533663 -49 2\
    2518395429716488;16433881578699 -51 22518395429716096;207611348525 -45 22518395429716040;3\
    375213131189 -47 22518395429716032;24639314670867 -51 22518395429715984;-16756676456439 -5\
    1 22518395429715976;-935187860659 -51 22518395427622920;3087562373641 -52 2251839542761933\
    6;-65732180488601 -52 22518395427618888;-41226421025105 -51 22518395427618832;729784979322\
    7 -50 22518395427618824;24661450826517 -51 22518395421331464;1979907257827 -51 22518395421\
    327880;2156586261849 -51 22518395421327432;53651821498063 -51 22518395421327376;2196596847\
    4755 -51 22518395421327368;5452104974255 -50 22518270944875008;1086665090213 -50 225182709\
    44870976;-87877646305065 -51 22518270944870920;-3205910020321 -51 22518270944870913;328132\
    946659 -47 22518270942777856;-3283820619829 -49 22518270942773824;55154772798549 -52 22518\
    270938583552;2601779283099 -51 22518270938583048;6464996237511 -49 22518270938583041;12634\
    049935851 -50 22518270938579464;32224748423857 -50 22518270938579457"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "54649142841233 -51 22\
    518270936486400;132393147904759 -52 22518270936485952;57150059097047 -52 22518270936482368\
    \x3b-19492586414195 -50 22518270869377536;-31921485691947 -51 22518270869377088;1544234874\
    9447 -51 22518270869377025;532785317669 -50 22518270869373504;9285738142611 -51 2251827086\
    9373441;59009377232195 -51 22518270867280384;10399521295311 -49 22518270867276289;-1954728\
    612885 -50 22518133707248128;13194624167537 -50 22518133707247624;16483354047567 -51 22518\
    133707244544;47858183878673 -50 22518133707244040;679570879027 -47 22518133707244033;43583\
    766904907 -52 22518133707244032;63630368260503 -51 22518133707243536;-13867521395759 -51 2\
    2518133707243529;5298125217917 -49 22518133707243528;-10245228360629 -51 22518133705150976\
    \x3b-1889926742539 -49 22518133705150528;22694346839475 -51 22518133705147392;975324100162\
    69 -51 22518133705146944;11780024203619 -51 22518133705146881;34726086912525 -51 225181337\
    05146880;45060955118851 -51 22518133705146496;26131773218613 -51 22518133705146433;9750316\
    6603497 -51 22518133705146432;6520909505925 -49 22518133638042112;10886685123 -51 22518133\
    638041664;4177582210831 -51 22518133638041608;-62326394575889 -51 22518133638038528;-13015\
    0754977085 -51 22518133638038080;55163215801353 -51 22518133638038024;-35385854511585 -51 \
    22518133638038017;-12236413084625 -48 22518133638038016;-29135529660133 -49 22518133638037\
    632;-44307226927671 -51 22518133638037569;-97762410538395 -50 22518133638037568;-547742350\
    80075 -51 22518133638037520;-31104196760219 -51 22518133638037513;-382349018855603 -52 225\
    18133638037512;287563387529 -45 22518133635944960;2151801974047 -49 22518133635944456;1147\
    5453140299 -50 22518133635941376;8285657351801 -51 22518133635940872;6572872572737 -49 225\
    18133635940865;152170860044045 -52 22518133635940864"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12388).take 135) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows).drop 100).take 135 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 100 135 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3934).take 488) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows).drop 350).take 488 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 350 488 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 623
    (certificateNumeral% "435943511708309011773457208507750753565146258136465064750983043189526\
    6656484515931691917994196010479786142049881275069246662641457907239428376033589072916974\
    3374069557404122358132572447259719552064604949332238119703828631820868990462264660811119\
    9663768455123873802000571184925141653277561096496556373")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12388).take 135)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 3934).take 488) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "15106081334067 -49 22518133635940368;\
    24633112865887 -51 22518133635940361;118241679257685 -51 22518133635940360;17828325695195 \
    -50 22518133505921536;-68834684558313 -51 22518133505921088;126718403165 -49 2251813350592\
    1032;-6628321913469 -50 22518133505917952;9055381783029 -51 22518133505917504;-38666877834\
    365 -51 22518133505917448;-7925877944439 -51 22518133505917441;34982895317649 -51 22518133\
    505917440;29300383016591 -51 22518133505917056;-12309635298785 -50 22518133505916993;44419\
    678661431 -52 22518133505916992;1904658154915 -49 22518133505916944;-1072780313435 -48 225\
    18133505916937;54574041953611 -52 22518133505916936;29266622861825 -51 22518133503824384;-\
    8039416316725 -49 22518133503823936;26661283990585 -51 22518133503820800;43931372811081 -5\
    0 22518133503820352;-10745981533309 -50 22518133503820289;-12012519659529 -50 225181335038\
    20288;32761017263207 -51 22518133503819904;-15088406606069 -50 22518133503819841;-10336291\
    362603 -50 22518133503819840;-4334364166433 -49 22518133501727232;-15252962958839 -50 2251\
    8133501726784;-15400322602493 -51 22518133501726728;-44922928384249 -51 22518133501723648;\
    29587191605129 -51 22518133501723200;-8586620181113 -49 22518133501723144;1614054275045 -4\
    8 22518133501723137;-171982635946367 -52 22518133501723136;-53653002012501 -51 22518133501\
    722752;-316039277843 -50 22518133501722689;-200520410894127 -52 22518133501722688;-1887257\
    8068065 -51 22518133501722640;-2511126048651 -51 22518133501722633;-18349673373031 -52 225\
    18133501722632;9526947303977 -51 22518133499630080;20054878012547 -51 22518133499629576;-1\
    319022368913 -51 22518133499626496;40681354705 -45 22518133499625992;5327923381841 -50 225\
    18133499625985;-25718848506191 -51 22518133499625984;-648316733709 -50 22518133499625488;1\
    0185765939625 -51 22518133499625481;30570498281 -48 22518133499625480;755629104893 -47 225\
    18133497532928;4460951632959 -47 22518133497532480;1593537868307 -51 22518133497529344;740\
    8693781641 -49 22518133497528896;-1182833606289 -51 22518133497528833;53741226044647 -52 2\
    2518133497528832;21786159810077 -51 22518133497528448;-18887443450497 -51 2251813349752838\
    5;64824812343161 -52 22518133497528384;-1487609955355 -47 22518133436715520;2538958610864\
    3 -51 22518133436715072;55181382121045 -51 22518133436715016;-28051804793441 -51 225181334\
    36711936;108643424091949 -51 22518133436711488;14673536365071 -51 22518133436711432;-27079\
    610679377 -51 22518133436711425;-115777269472267 -52 22518133436711424;5641673420359 -48 2\
    2518133436711040;9195869348009 -51 22518133436710977;78217201627673 -52 22518133436710976;\
    5147176550025 -49 22518133436710928;-4125596249539 -51 22518133436710921;51375190168821 -5\
    1 22518133436710920;-6438465482649 -50 22518133434618368;-11469510515557 -50 2251813343461\
    7864;-392807352379 -51 22518133434614784;22800303464511 -50 22518133434614280;43987878198\
    9 -49 22518133434614273;38668817053461 -51 22518133434614272;-32814190486049 -51 225181334\
    34613776;-2636360909299 -49 22518133434613769;-110486589746153 -51 22518133434613768;-8384\
    8650486835 -51 22518133430424064;-26967538123705 -51 22518133430423616;-2841885172457 -48 \
    22518133430423560;-5532981433079 -51 22518133430420480;-2197528903799 -47 2251813343042003\
    2;-2125771240159 -51 22518133430419976;5512240640511 -50 22518133430419969;27125311854901 \
    -52 22518133430419968;23920593690201 -51 22518133430419584;-2543626382273 -51 225181334304\
    19521;-2119036194673 -52 22518133430419520;4774389686859 -51 22518133430419472;24191995966\
    15 -49 22518133430419465;-20096765495093 -51 22518133430419464;112591147089331 -51 2251813\
    3428326912;-3025859772071 -51 22518133428326408;1630065823519 -50 22518133428323328;630467\
    30615107 -51 22518133428322824;-4505786158525 -51 22518133428322817;82435592059855 -52 225\
    18133428322816;10753146622721 -51 22518133428322320;-6618852605533 -51 22518133428322313;7\
    7705433294163 -52 22518133428322312;-21352542601255 -51 22518125050204672;-672946499273 -5\
    0 22518125050201088;3619769787811 -48 22518125050200640;16163416223973 -51 225181250502005\
    77;-10712175358703 -51 22518125050200576;-20469246825809 -50 22518125050200192;-4254562524\
    689 -48 22518125050200129;-406243197605087 -52 22518125050200128;-2391697500819 -51 225181\
    25046010368;10363778506907 -51 22518125046009920;1526776126841 -51 22518125046006784;-2848\
    0896544023 -51 22518125046006336;1464577127579 -49 22518125046006273;-68863306777269 -52 2\
    2518125046006272;251249752655 -50 22518125046005888;16795879627311 -51 22518125046005825;1\
    90299668205259 -52 22518125046005824;33239852535 -48 22518124915990528;28822494526789 -51 \
    22518124915986944;-46880018602217 -50 22518124915986496;994151674047 -50 22518124915986440\
    \x3b-4864138934657 -51 22518124915986432;3547779967185 -51 22518124915983360;843816635631\
    9 -48 22518124915982912;6326429973317 -51 22518124915982849;-191294262519 -45 225181249159\
    82848;25250677972115 -51 22518124915982464;8029579744481 -49 22518124915982408;-3016596251\
    3455 -51 22518124915982401;215371716400635 -51 22518124915982400;27750914364515 -51 225181\
    24913889792;2543339254347 -49 22518124913886208;42786977193819 -51 22518124913885760;-3036\
    848979363 -51 22518124913885697;-17290922000069 -52 22518124913885696;-5278891479573 -49 2\
    2518124913885312;-7627465980009 -50 22518124913885249;-74776167960169 -50 2251812491388524\
    8;2245379264483 -50 22518124911796224;-2805590905265 -49 22518124911792640;75330196735863 \
    -51 22518124911792192;-1473542996759 -51 22518124911792136;10635007318151 -51 225181249117\
    92128;6556619436619 -51 22518124911789056;41318794382899 -50 22518124911788608;-7686302495\
    615 -50 22518124911788545;-57786960189481 -51 22518124911788544;106338486806919 -51 225181\
    24911788160;-4849664948577 -51 22518124911788104;274822412207 -51 22518124911788097;-29332\
    02042855 -49 22518124911788096;4307337011341 -50 22518124907601920;-8876619614105 -50 2251\
    8124907598336;-4386970921371 -50 22518124907597888;25238537904443 -51 22518124907597832;82\
    381548752647 -52 22518124907597824;-5729122626947 -51 22518124907594752;-22710572799879 -5\
    0 22518124907594304;-17292190545957 -51 22518124907594241;32862903958219 -52 2251812490759\
    4240;-20427707062991 -50 22518124907593856;15302302151153 -51 22518124907593800;9773817244\
    913 -51 22518124907593793;1031017287121 -49 22518124907593792;1660317369081 -48 2251812484\
    4687360;-7161487839389 -49 22518124844683776;-38289705058551 -51 22518124844683328;-340933\
    1047217 -51 22518124844683272;-1634757544663 -49 22518124844683264;14851858459 -50 2251812\
    4844680192;-4824090038059 -51 22518124844679744;-11028620007031 -51 22518124844679681;-210\
    553638240085 -52 22518124844679680;-17436731566573 -50 22518124844679296;-4183531369247 -5\
    1 22518124844679240;-16021305759599 -50 22518124844679233;-285589484286383 -52 22518124844\
    679232;30572943254699 -51 22518124840493056;-73817586988081 -51 22518124840489472;17521706\
    467211 -48 22518124840489024;655257602099 -49 22518124840488968;-4308327581321 -52 2251812\
    4840488960;10434450883251 -51 22518124840485888;-1629805662991 -48 22518124840485440;-1018\
    2631048467 -50 22518124840485377;10276820935659 -49 22518124840485376;68224340810547 -51 2\
    2518124840484992;12930582479995 -51 22518124840484936;-7094804484861 -49 22518124840484929\
    \x3b293742123462405 -52 22518124840484928;56545894211087 -51 22518124838392320;17433221678\
    19 -47 22518124838388736;-33664144141497 -51 22518124838388288;-15392816102625 -51 2251812\
    4838388225;12216508344055 -51 22518124838388224;2436048838513 -51 22518124838387840;866320\
    502463 -49 22518124838387777;4103852940263 -52 22518124838387776;24136488650909 -49 225181\
    22902721024;1658284979965 -50 22518122902717440;19264528111979 -50 22518122902716992;-9982\
    16341986897 -51 22518122902716936;203889610721709 -50 22518122902716929;1725466832426257 -\
    51 22518122902716928;-29671823476323 -51 22518122902716544;28911412015015 -51 225181229027\
    16481;-49210335210375 -49 22518122902716480;140161090664681 -51 22518122902716425;51505778\
    16167 -46 22518122902716418;1673909113432131 -51 22518122902716417;1196684778396209 -51 22\
    518122902716416;852646704713233 -52 22518122898530304;28811214050721 -51 22518122898526720\
    \x3b98249518077465 -51 22518122898526272;10016227156269 -51 22518122898526216;599586591010\
    15 -50 22518122898526209;629074598250119 -51 22518122898526208;344178310273561 -51 2251812\
    2898523136;-96712373019247 -50 22518122898522688;4573212329045 -48 22518122898522632;56273\
    810026273 -51 22518122898522625;-292554696549365 -51 22518122898522624;136135915166207 -5\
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
    0080;77426917707229 -52 22518064985673792;28982407688985 -51 22518064985670208;19400259096\
    27 -51 22518064985669760;-8050614156093 -51 22518064985669697;16559281674935 -51 225180649\
    85669696;8489916678659 -51 22518064851456064;33121304814485 -51 22518064851452480;10974769\
    528167 -50 22518064851452032;141464183517 -46 22518064851451976;845199603395 -49 225180648\
    51451969;131130403419415 -52 22518064851451968;7665880140145 -49 22518064849358912;6379307\
    722859 -51 22518064849355328;-15430792406757 -49 22518064849354880;-7320056063901 -50 2251\
    8064849354817;-165736922311847 -52 22518064849354816;5433012072027 -51 22518064847261760;-\
    2355835789033 -50 22518064847258176;-685910059229 -50 22518064847257728;6114573459603 -51 \
    22518064847257672;2865592519623 -51 22518064847257664;-23139245521761 -51 2251806471723878\
    4;17800887564557 -50 22518064717238336;24360151072967 -51 22518064717235200;3810263027046\
    1 -51 22518064717234752;-1507192106341 -48 22518064717234689;-48424851014215 -52 225180647\
    17234688;819222885385 -47 22518064717234304;-27283508296995 -51 22518064717234241;-9741512\
    2248251 -51 22518064717234240;2250637061933 -48 22518064713044480;1071526841463 -47 225180\
    64713044032;12120802006693 -51 22518064713040896;19770715213035 -50 22518064713040448;-161\
    53264984249 -51 22518064713040392;259977015385 -49 22518064713040385;-45153310120323 -51 2\
    2518064713040384;13082891003353 -51 22518064713040000;-14455634433823 -51 2251806471303994\
    4;-450953047263 -51 22518064713039937;-222480069169551 -52 22518064713039936;-328545284582\
    53 -51 22518064710946880;38402351199723 -50 22518064710943296;505615944855 -45 22518064710\
    942848;-1360759900519 -51 22518064710942785;144054790427179 -51 22518064710942784;37224922\
    216395 -50 22518064708850176;79823890630201 -52 22518064708849728;387992487875 -46 2251806\
    4708846592;19836119668567 -52 22518064708846144;-5560227504001 -51 22518064708846081;-3247\
    8598159429 -52 22518064708846080;6173793625069 -51 22518064708845696;-11881005870959 -50 2\
    2518064708845633;-1484575643559 -50 22518064708845632;-8827711594565 -50 18014533811437641\
    \x3b13492691862973 -51 18014533811437634;-70686980058431 -51 18014533811437633;-9090306198\
    417 -50 18014533811437578;-149152118167027 -50 18014533811437577;-82978142100181 -51 18014\
    533803049992;-614245647763 -48 18014533803049985;-118798554714821 -50 18014533803049544;-9\
    725077251903 -49 18014533803049488;20735134658167 -48 18014533803049481;-26076341396745 -4\
    8 18014533803049480;20987066597939 -51 18014533803049474;-22367921912607 -50 1801453380304\
    9473;-1260658871483 -50 18014533803049040;-10415212965457 -51 18014533803049032;2508450449\
    595 -46 18014533803048977;26602765818899 -51 18014533803048970;44152062636921 -49 18014533\
    803048969;3172935506003 -49 18014533800952448;36541963197189 -51 18014533800952385;1915061\
    23897753 -50 18014533800952384;-4984184925187 -50 18014533800951937;-8839213844719 -51 180\
    14533800951874;28923296535959 -50 18014533800951873;-2455506308709 -51 18014465156973184;-\
    28576964353877 -50 18014465156973121;5178392736511 -50 18014465156973120;-2154702317415 -5\
    0 18014465156972680;-5574465878247 -51 18014465156972673;-755737301529 -47 180144651569726\
    24;-57034960659389 -51 18014465156972616;-1413597747143 -49 18014465156972610;-24286168720\
    2847 -51 18014465156972609;19677319940301 -51 18014465154876032;-53365313474781 -50 180144\
    65154875976;-20198350692841 -51 18014465154875968;-31500946400159 -51 18014465154875528;-3\
    7894595909295 -51 18014465154875472;-152876387585645 -51 18014465154875464;613147383289 -5\
    1 18014465152779328;-1097183119613 -48 18014465152779265;661486445601 -47 1801446515277888\
    0;36841784058629 -50 18014465152778817;34194127114953 -51 18014465152778816;773119541369 -\
    51 18014465152778754;32609146096639 -51 18014465152778753;16864270127439 -51 1801446515277\
    8369;22872671216449 -51 18014465152778306;68171961418115 -51 18014465152778305;19866551412\
    981 -51 18014465150682176;10438548533727 -51 18014465150682120;3671068514591 -51 180144651\
    50681728;49761867868829 -51 18014465150681672;5686053388801 -49 18014465150681664;-1005970\
    471685 -50 18014465150681616;352235260605859 -51 18014465150681608;18197533352213 -51 1801\
    4465150681224;701803115171 -49 18014465150681168;5400329634703 -49 18014465150681160;-9031\
    6299709549 -51 18014465083573312;-16450688767039 -51 18014465083573256;752381362827 -50 18\
    014465083573249;-21976426808645 -50 18014465083572864;-180234961055709 -51 180144650835728\
    08;6333855242065 -48 18014465083572801;-64703697406573 -49 18014465083572800;-835541096245\
    1 -50 18014465083572752;-39359703068075 -49 18014465083572744;1364544127793 -50 1801446508\
    3572738;49139613001965 -51 18014465083572737;-1427156436051 -48 18014465083572360;15609405\
    987843 -51 18014465083572353;5798115007443 -50 18014465083572304;-15268676406653 -50 18014\
    465083572296;203736324939 -46 18014465083572290;94513143317263 -51 18014465083572289;-1293\
    6793343255 -51 18014465081475712;47234696629259 -51 18014465081475649;40155985023301 -48 1\
    8014465081475648;-1327628996869 -50 18014465081475201;1962531057495 -48 18014465081475138;\
    31058129505423 -51 18014465081475137;3698007611753 -52 18014430929355784;5235092384957 -5\
    1 18014430929355336;1693533607815 -47 18014430929355280;-3658234450815 -51 180144309293552\
    73;-8739119646351 -52 18014430929355272;402833907401039 -52 18014430929354832;157277488387\
    07 -51 18014430929354825;42310647636473 -49 18014430929354824;57858862227321 -51 180144309\
    29354776;14874124743695 -51 18014430929354769;86954549918465 -51 18014430929354768"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "3040189\
    2439845 -51 18014430929354762;179067717577077 -52 18014430929354761;89790736610343 -50 180\
    14430929354760;224642833321 -50 18014430862246920;20691718186643 -51 18014430862246472;-27\
    192443338493 -51 18014430862246416;-263821062641 -47 18014430862246409;162386515435109 -5\
    2 18014430862246408;2269795153593 -49 18014430862245968;-26072766277283 -50 18014430862245\
    961;-1151204941190733 -52 18014430862245960;-18271954753651 -49 18014430862245912;-8833987\
    9700221 -51 18014430862245905;-1000498882885839 -52 18014430862245904;-15453180230221 -50 \
    18014430862245898;-50749686919421 -50 18014430862245897;-159878885030645 -51 1801443086224\
    5896;6132507740947 -50 18014430860149768;-4055881771349 -49 18014430860149320;-11625686734\
    57 -51 18014430860149264;17097687634699 -51 18014430860149257;105258733512035 -52 18014430\
    860149256;74648155802873 -51 18014430860148816;-1211807128533 -47 18014430860148809;-13950\
    6421057939 -51 18014430860148808;21944846338851 -49 18014430860148760;52281189991257 -51 1\
    8014430860148753;358604354561935 -52 18014430860148752;73307049200775 -52 1801443086014874\
    6;108944122389115 -51 18014430860148745;336354320719065 -51 18014430860148744;-55777158215\
    631 -51 18014430728029248;10350414283503 -51 18014430728029192;-5153202903427 -48 18014430\
    728028800;5957110663421 -48 18014430728028744;-599282787237 -47 18014430728028737;-6363129\
    07910601 -52 18014430728028736;44628306586971 -51 18014430728028688;5984658447631 -50 1801\
    4430728028681;194243161423579 -51 18014430728028680;34733765125247 -51 18014430728028352;4\
    9596042933513 -51 18014430728028296;-43304890505417 -51 18014430728028289;-23521865281521 \
    -52 18014430728028288;5024373059727 -49 18014430728028240;-14361194830333 -49 180144307280\
    28233;203837922870517 -50 18014430728028232;-24631613116357 -51 18014430728028226;-1676558\
    57032387 -52 18014430728028225;-308258684239703 -52 18014430728028224;51093765827 -42 1801\
    4430728028184;-12767096794923 -50 18014430728028177"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12523).take 287) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows).drop 235).take 287 := by
  have h := PrefixCheckMain.two 235 287 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 4422).take 320) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows).drop 326).take 320 := by
  have h := PrefixCheckMain.two 326 320 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 607
    (certificateNumeral% "105196463187734768029432155600168377022747556020688551744365372746179\
    3215200759195610090092809843053432854740831998513335863153714301603036886224599487621531\
    5835045736235991961958172250903201488823078493559456586685407778460541903214151018857685\
    5319140557508857934918575745775745829693622770988899429161621")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12523).take 287)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 4422).take 320) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "44942878286157 -51 18014430728028176;-271\
    5575678365 -50 18014430728028170;63289904596969 -52 18014430728028169;-8144008191561 -51 18014\
    430728028168;2519104398801 -50 18014430725932096;9686369116195 -50 18014430725932040;-93512028\
    85973 -50 18014430725931648;17039946825381 -49 18014430725931592;6064089466711 -51 18014430725\
    931585;-60517973210285 -51 18014430725931584;-41722253615199 -51 18014430725931536;68285629498\
    7 -50 18014430725931529;-119405497784569 -51 18014430725931528;-9202379845359 -50 180144307259\
    31200;1737526005271 -47 18014430725931144;24008520530343 -51 18014430725931137;-6077732906642\
    3 -51 18014430725931136;38637226420877 -51 18014430725931088;-70972153602595 -51 1801443072593\
    1081;296337361491343 -52 18014430725931080;11946691584861 -50 18014430725931074;28542011239238\
    5 -52 18014430725931073;-17976728680639 -52 18014430725931072;4003076564237 -50 18014430725931\
    032;6576511195803 -51 18014430725931025;-66237076425181 -51 18014430725931024;2919917904149 -5\
    1 18014430725931018;-27603617734819 -52 18014430725931017;-366914986468849 -52 180144307259310\
    16;-36390323230201 -50 18014430723834888;-83278368347431 -49 18014430723834440;18409330998657 \
    -51 18014430723834384;-361314922367 -47 18014430723834377;-1031862873638709 -52 18014430723834\
    376;-60184732858849 -51 18014430723833936;-1407026939351 -49 18014430723833929;-74189248684517\
    7 -52 18014430723833928;16270738937911 -51 18014430723833880;801643370797 -49 1801443072383387\
    3;35033515656343 -50 18014430723833872;9528709625583 -51 18014430723833866;-14655495232661 -4\
    9 18014430723833865;-164365055191825 -52 18014430723833864;34426618995361 -51 1801443072173779\
    2;43554468561541 -51 18014430721737736;-4303932005355 -50 18014430721737344;54576569848631 -5\
    0 18014430721737288;4369992366005 -50 18014430721737281;531373867970431 -51 18014430721737280;\
    1201825115441 -51 18014430721737232;1880164047903 -49 18014430721737225;148433973950225 -51 18\
    014430721737224;7286588679587 -49 18014430721736896;2063777238469 -49 18014430721736840;-20677\
    975498489 -51 18014430721736833;-1524391392955 -49 18014430721736832;14112943144075 -49 180144\
    30721736784;839468724535 -49 18014430721736777;162265034487637 -52 18014430721736776;479262210\
    69437 -52 18014430721736770;3442782402319 -51 18014430721736769;100320244008679 -51 1801443072\
    1736768;40120801274085 -52 18014430721736728;-260224777631 -49 18014430721736721;3049242323339\
    5 -51 18014430721736720;32128757598377 -52 18014430721736714;-2040483117933 -51 18014430721736\
    713;89131062719669 -51 18014430721736712;-5685360906861 -51 13510813916594369;55568569685829 -\
    51 13510813916594313;-18377655233493 -51 13510813916594306;-355155240926323 -51 13510813916594\
    305;27176408206501 -51 13510813916594250;-672335576551241 -51 13510813916594249;1556902176255\
    7 -51 13510813916594243;-46582446729263 -50 13510813916594242;-225706370233135 -49 13510813916\
    594241;9134407563525 -51 13510813916594194;8452108411437 -50 13510813916594187;86731635436297 \
    -51 13510813916594186;-914210034219 -50 13510813916594185;3782015361257 -50 13510813914497168;\
    60183699266425 -52 13510813914497112;80916142452799 -50 13510813914497105;225771437543 -44 135\
    10813914497104;118066130532359 -52 13510813914497098;416154475311413 -51 13510813914497097;684\
    256019431247 -51 13510813914497096;6121844533553 -48 13510813914497049;-5542152978749 -51 1351\
    0813914497042;23942045057225 -51 13510813914497041;40180669566399 -51 13510813914497035;385287\
    64767983 -50 13510813914497034;754129072213377 -52 13510813914497033"
theorem prefixPageLength : rows.length = 94 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12810).take 52) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.rows).drop 10).take 52 := by
  have h := PrefixCheckMain.one 10 52 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0238Slice025.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 4742).take 68) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.rows).drop 134).take 68 := by
  have h := PrefixCheckMain.one 134 68 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0239Slice009.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 120 29037516999569635497257963627604456614485
    ((EN.Certificate.ReplayResidualRows.Merge02Part0238.rows.drop 12810).take 52)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0239.rows.drop 4742).take 68) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0962.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (139, 373,
    (certificateNumeral% "123383052531934494586704531388481661101729553311403323105100952627345\
    0019110343365932209021908955953876565083421970266664959255889348041527624358554713870000\
    20699101767607522451898677001921212261936108207203266521365868795221")
    ), (512, 0, 0), (512, 0, 0), (237, 440,
    (certificateNumeral% "297283348276558167588595919731390059662248913537546944707995230993636\
    1872068452706919604245325455789988031762558008678077614559929614741800504730586688329337\
    7328563037302969640470890401605603739286092685081112565583585559934477352840188065568635\
    989619677843232332216260117918314726899174872420111142378012672")
    ), (149, 433,
    (certificateNumeral% "263947007862117502966034515492908135966595438066654192946226297120109\
    7068799721534549052882491118573725484874103084442171161779178699594168305762175058620158\
    7634823438161916821418861715308226446067455759402115287450204105581557989196742443436478\
    142982095618220110085839325830910214450746220803002807843444133")
    ), (168, 401,
    (certificateNumeral% "569003898272414231388147352808213998689686043504290829687147333270531\
    1776271046034364955478608985635217090029028165722391851282173587131890541742717268582317\
    69682518055913515327621695033438046110099044714183239935683246967660081032707456734809")
    ), (76, 465,
    (certificateNumeral% "227601559308965692555258941123285599475874417401716331874858933308212\
    4710508418413745982191230823864573586742815891879405530046820283613206926262070667308673\
    327830226413841344598633364481934856102534025818807803136747402981104925895400706015232")
    ), (0, 512, 0), (222, 336,
    (certificateNumeral% "475546915149275908267411771422843295862470451009310411561804518629399\
    5324502633362931069486505346252918388760968503117627560758906028956524597662813449157615\
    80947625301")), (0, 115, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge00Part0962.rows
    EN.Certificate.ReplayResidualRows.Merge00Part0963.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 2015 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 16899 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0962.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0963.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge00Part0962.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0963.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0962.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0963.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge00Part0962.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0963.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0481
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0964.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (268, 457,
    (certificateNumeral% "292377882413045915415219424569071029246852789714535208418296554666939\
    0206077715945713211043073612718503670697132678693043416691621140494714951504512646966731\
    3758999611824423471892428554931298301446748432364910627744406642911272644861200245013853\
    842977546352181731231488064314613147954534544905975731934549")
    ), (332, 473,
    (certificateNumeral% "119846208990821060515286975253412613692888224191844735472577195281725\
    6599370347969731605344758497806648953875793562215322958961169803202722490632450625739991\
    3647271062642309637492425804495424816532256221221800119795665830254620108475170638061574\
    9906068295204365910934601450776999499192232365866765745971079840")
    ), (422, 434,
    (certificateNumeral% "114224705109493903912587766642187557043604228635564510521815422575341\
    1447779217949020376325734315735889664230006493879317460244514713094261293397111351402516\
    4670775988869540073768178054623208188045638391800595341453823120142599553721537677850128\
    6925489320070373117346913847626634000757991969934865186574477994")
    ), (321, 488,
    (certificateNumeral% "395766379354243332708344265466882206196529932759627418805562337136944\
    9794288566635768181866140978473472940572389562319444893198995225735443069901043215922138\
    3916279111069779086816216144623834074733030238715996800119320333128542844817355076683916\
    4461218538592140158722280208209524984490")
    ), (349, 444,
    (certificateNumeral% "182519213275918484114827010397201263223868006847540629612761498819769\
    6979485561368615031961351627877207662443227051475859681821642190698436805061361592725287\
    4374254773239653432653398317592836735299382410846481982274702684709021418331104846973456\
    67164048686233514024993662296160082323204417413713067595093")
    ), (364, 483,
    (certificateNumeral% "119846208990815941184891568565176959321324697850832033339401332290976\
    5167783139007986309055351657649816967689431905583955478308318768597236472003356798190219\
    1065483165639104732093391721738253438720237253326761943421480942489974757260914202427176\
    0549672119604384163586704985884104610502352976914999250873832789")
    ), (321, 391,
    (certificateNumeral% "761298883833007743628530532118916896704252400584902202521272248606876\
    0909316591942681748554163387186250913956189156144899211536816525693982446926641840431867\
    1490317797613253054022395198464984063336680215120897575270961748291255246693539781301453\
    8922666")
    ), (367, 457,
    (certificateNumeral% "181224563082398508441727566492048901319627859833766389575247834060000\
    4313664779360911839111590579749274362547270753984196530468712180632216215431446568038702\
    8772261625278602734930643236196565398259295322757052417093237950513190095543122399137497\
    59699887640390137130947508857345979520574017219121369721427285")
    ), (357, 463,
    (certificateNumeral% "299601803671126186058263541765695035235468222071265714026004160085848\
    4979327329609614533314659323111619942803826701413853196807920850093200854154182259202774\
    1418173528748974643128158492449829900098459218426536594226659250904027386813798860959512\
    239425753563172184578293916273179030616939380487956743957678757")
    ), (365, 480,
    (certificateNumeral% "299613272148645907224281748028438444328076934343748210625038084560555\
    0481257482542553476144571846791193938361678654034933381257588560061060515862539200092990\
    4548994592805279230391057845537738420246972217649993697777379124550882883612695856037770\
    742361265125654337741188874434294216290660371936320277285175717")
    ), (327, 459,
    (certificateNumeral% "118090648392503403336964810834704950055195397112437717394628245724483\
    7046096436587635561277034379227770309600197780999722134202920730978666726179650430769489\
    7076467910302521678814315126377401166532376455026874769264018668867117423945591011814188\
    1404481382558359389007636647489134192345155123733417651971189414")
    ), (329, 388,
    (certificateNumeral% "104032442962022654948796648939596022981851035378884286481940729674813\
    3623537265274173802681360281973547214885835766511992750131335924898451432079250956263740\
    2106142346793653281266713309318499025206183044310920826691429821345861299953902294017648\
    8372110750652023207546435276670135688329653496650552813223061504")
    ), (342, 389,
    (certificateNumeral% "105567656747774020102332895969511738914108747851988666832357770482826\
    5436039327016031969538995861153597852932600839822723814295010610497250873559057174807195\
    4139759886612393310159002865478691945558379539047925626663558299350076189665794259368447\
    9238673010417595811346568993445613047031482732612980036877331114")
    ), (388, 468,
    (certificateNumeral% "181498936347732664604876890335320001578471591459712197647053970112897\
    2197932873706635323244526079884923929464748087267926570084603836582105034258594366681512\
    6099117916231994279440289166327642279670884544255534535886825396850130767051541892306970\
    22171028690712018828766200795018633370840517821344550146697642")
    ), (242, 404,
    (certificateNumeral% "332497310140933556875379887037044830908326681567866463939059072518074\
    9985936100400903638121092294019047407236929997980692599150749567485721440509708781988097\
    8410735037338594579665210346159426515801556657641388663617930404283389662549")
    ), (308, 487,
    (certificateNumeral% "119846208979703112320605283925247789830151573250977983722743605390489\
    7903167917523526712580722295914485718631196337832216261549541323587256553536587755571929\
    1434422299005021286726172256153208586527156367957949277305406167126837420575168004407042\
    7044484066947389785903032438800836909142053863405374616443901269")
    ), (450, 424,
    (certificateNumeral% "114228417497914403642688217178236195965289133069586995487526085719243\
    6839900980685798180913378538654046072509276770500319922419134955206002495813603175185384\
    5036839075441398911850112140409756589694824021923072083143216895996905433731944370444720\
    4424987616884197450177382673338742792662212266657531029300617898")
    ), (333, 373,
    (certificateNumeral% "973640718314039048422690207364070050180573783398185667275777064330644\
    8117635786516421016284527392122539583415076266946369075640720523138511013088030893994151\
    3381831902368183845305330063155017843324895649303213878998780319455906877013723041441016\
    342170123635742288374505844358388850282149235711073148146330122")
    ), (349, 390,
    (certificateNumeral% "607356828876568860369038881205478450339389810841597125854018861659097\
    7502584426186331133663032656135951885770432401095301291101988526042943353594212308686031\
    6107713603876815935268636589489442272646197860552345503535139745366999028106426295794844\
    05954318632922454199003859513366912723665380192852987429431978")
    ), (307, 365,
    (certificateNumeral% "285426167989541482945582809523816892566497280928227880401214135014623\
    5548425064316762622164697249178960696455312091156693291086451178974104954500715134596675\
    5543723946724597995626464348857411803953870920585488369295689310741089721953712916989318\
    520763236829216977005704557634271835404211658282826892321139338")
    ), (326, 382,
    (certificateNumeral% "119845512300783855223440749251111654316990014193189243470325592553125\
    1428612690087751400658421720840611069792060921900798109891148103673731569094287014503197\
    9532037678725194300403132682086226530978143314954855161138167296068937611904772413010778\
    6810099893304508418548678590377557261724228411720030129536788650")
    ), (382, 394,
    (certificateNumeral% "154897594631749968052644826665626997472978184970222943314357162838345\
    4285174247172561013047510259295880343984869849225596422618413134373036740436872920934498\
    9033048781093051379881761341916264500434230811837776483195174886246299430916708796639195\
    131836323586801511943880284410258424490")
    ), (328, 392,
    (certificateNumeral% "299174916463519879545272120986167833693788429433749043109850583211892\
    0760131408223313970325077908732001983440087662440187799422076425291529704542176739174134\
    2181102301710187153814799025631070237847266302718000181001033417696650481756821656343353\
    177740826638370039681231435589607789781910084739466532642357248")
    ), (318, 461,
    (certificateNumeral% "299615495263830704321243327003262673677213210394496182976919096464172\
    8399654874681616299949249240017218819121896768962684177692658040748907324000682187791166\
    8338725513580978575183622694266049941675987915662537993873131923873736354153688555354661\
    755181561535559813750857582431084125945317815137307214714939818")
    ), (301, 407,
    (certificateNumeral% "977541253750612009110827622785307885495159432886720712786360164945490\
    0062613225061928241791749714044202256909037491870022137303157094322048731053511026652168\
    1091713482175064384950162262078424626805581461481397940153708475061112497612731833933612\
    76786005")
    ), (407, 403,
    (certificateNumeral% "590887219380166841702315057035575509710216217888274464286674571019614\
    3300711845788655937591999466728249119709009582640314022539369288686921404674033494204826\
    5037973848229623459626315409192797564979349075476873160146025465684975594706281137878811\
    60694563324660345398764591736405")
    ), (333, 370,
    (certificateNumeral% "297283771447329787104457989564190517048870145370606812735555151459428\
    2341118779994582037759302391190294182934402801375673645514240357082143663324107734149810\
    9718021353642738728302555292311953767084166622046637421384986589233804407953220771149941\
    680767538015703629431098109307502446969086656028775434097960960")
    ), (279, 403,
    (certificateNumeral% "763703556104739899526273165920367325111260965262905441410618343608280\
    1219540227726091308109035852854442917324323206629129185719156776005739791649506313310917\
    3785875607253793629423326060025068734366819395442953217067460758035788397826176865363942\
    860458")
    ), (349, 406,
    (certificateNumeral% "119846208980152735213184318669702566921388366919046599068609053934927\
    9842220225489924322156436916236907943423031698093861621159990356682491654977222479416111\
    7006159333613929171300584033062393968084695620825231763835556763285917326149373561340895\
    3566801352797234961804392713621812238119485883755710704174585173")
    ), (238, 308,
    (certificateNumeral% "171970876020724364046985598178492672344714922882355036935257725445540\
    4662784381172224787865448922704658031510201031629164471566292665023708799286141877550717\
    6977792173985237419260156773335799450801567824412072446271777324044283953738773864264886\
    7473750870309984692645")
    ), (297, 260,
    (certificateNumeral% "365741604586245831006112321745821616160719883301555416176622511823742\
    9159796159933694814332912938918387759028774881497568219518289783366674666794007886079049\
    0386205707869379823254664404925028404284900856840337540211023001730171940445134664219189\
    81977210414413634660039356829029084031758523307405489471489")
    ), (222, 298,
    (certificateNumeral% "299176061080291990184319209993169915205311339092075583716013294275178\
    6113893935897572284812561242181780372448242761431225625550631134519741685251899541497866\
    3741016617509211100628735293244834792005123418375985525233999073381908927351669193500143\
    570183169939576422933652048445453624313306753019609961388310528")
    ), (258, 301,
    (certificateNumeral% "117037312784476999498341211837546163181115062637700219671934446660980\
    1554360836002982310985663338299706768155368788287837754846389084208581696358604260133598\
    0433452764692067136824320441620604384671617202935337207394650238555435563008422060460014\
    0488083637856079639019300135739948318110482860124691287825885866")
    ), (273, 336,
    (certificateNumeral% "119758248626026180000437997976069094805066350807518530233307409981946\
    0239847317404454523108391134470961962419048503246087344410834142912815367598696750680779\
    4468374755978455525795114085174724605879363820289598448740617081176127704774970588875770\
    9152261765944587443203606723566591590512514703874105497266858662")
    ), (262, 354,
    (certificateNumeral% "119843451865236194351186748462663617185807579343573165678610078980582\
    0386831840808619095142006899011506430189014741879741315402227429801534319252069170994467\
    8173204424114673556707084435494935938026475955317957802848880411008506549709321812934320\
    4201375986808373444240956803830103667663109368906937877601100458")
    ), (343, 391,
    (certificateNumeral% "934340749792285112065635433015583895682105229608480318603109136453927\
    1169219782452634214279482859002585443344225845899253999230972439172242451153878650304388\
    6493816131241130319502094267319848144021004203243839870221881268197543359741652206190080\
    5216443641126573253073016520354410")
    ), (323, 383,
    (certificateNumeral% "108680157655197275005089806036078307031040005135194665884812443832986\
    9269037459312153690843523742674772625962508523056345533114869409664433451481145208782071\
    1380581494025900196694910198303048618170188997426195520872536759134218895789015199985783\
    33046144130538483230875241203119551270434126509200725")
    ), (260, 351,
    (certificateNumeral% "374519403096315814110271914747713486169311257006447900056430548957512\
    6429413381796881571253012267753832312736599308320512532053552301935540444320879341950247\
    6142313044836147049257971181750650289980220082679839714371565366578915388898282535879270\
    16114093665862735949797802613916786269724595253243624854388736")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (302, 330,
    (certificateNumeral% "590887430697966491291854894002143091154558363145129771195927616646002\
    7870675774267847344638183679614961857929047806802974858688893555682109838068556106154822\
    3750367724100214768120203778955644514950034986771783696407275699479027356204212844350926\
    86595980142584469029316296966144")
    ), (295, 299,
    (certificateNumeral% "279038298951139799225074809400402350803011303691130503687511641267760\
    7232910100007344948065897670172629494855831987437035978473104533155062859540861653988652\
    1646876759486787259470443651187362994323565171590148827503050053360269236188851174049361\
    751448141351421529061154911031672219932029464635331925")
    ), (272, 310,
    (certificateNumeral% "332640051584279418777112102712196417180816025018715122265604855799494\
    5231995420062025006079389489111163513178760418874429379935778228055626377755859377398932\
    1054249989184827575258045577529681997842880879912530723736717722224055039328713304195285\
    20948765888867115039788679906059041445583869269")
    ), (253, 286,
    (certificateNumeral% "207900032243199980380872157440063708723805853014081369695976114325512\
    8615790597685929589714531706499187571563871393267882533864115270945055776844179405159799\
    6829048932453675714653087945504177797381865816347967711750544853726838404709105172096306\
    0774383808049953315134843618914679089174413333")
    ), (222, 290,
    (certificateNumeral% "544997458493340411757992813349909314001120582006311092970481754546881\
    2684961650563886640567947372210232478595428157164896955867134199308961660941117852132542\
    9142900414066267661287286503320060123556890806646216535887970103942433004145047054169977\
    918975625186498725814215941015090904732412611133440")
    ), (264, 441,
    (certificateNumeral% "973692908038215211694648552380730745499357181206205951739669933752445\
    4117801657123218566169158266349841319822638429309178380160916000946107745012056883733008\
    6911593356466774251022693799919827716773459092349245152437479650265368966452599891496042\
    473101904014751081688073997251748655835820851115755850227340629")
    ), (327, 350,
    (certificateNumeral% "281055211740737366984714274226283812964109289854742068625483692963627\
    7512979897488761870538332996825436755297307248029721848764761355138896853206360733222232\
    7834957249618817971087694274037368897503187913892227495372852328685140151554558262256951\
    203733190482358262301019603894344504657217624604542154097338538")
    ), (267, 359,
    (certificateNumeral% "908504719715523926722319977774972627646199242813055813930099467902933\
    2439656696094000573133012637585755592088234252113430951372616069744299731365097071064635\
    9656095163376104854715746249782732173270122827147266431312694077261481180757107532524445\
    097552734882359975818646611352550129684869618165252362628858016")
    ), (202, 339,
    (certificateNumeral% "142250974568103557847036838202053499672421510876072707053216016422428\
    0729883571392135485809340321376854954158535356047731359189250379905998529310369798250373\
    12417512476164777644864815895320666372445404513101109493935203645295379747897114887681")
    ), (258, 442,
    (certificateNumeral% "119670642304661647890572391404396913228945983947092096117656669820382\
    9223095842717560318148984029977962561678467910041991661216744027435872345438033793801657\
    9698788754758121605891021977135163629015646417057217400356781507575049137879974199618360\
    6214087055451658402448941568985980274657477988595924350058976597")
    ), (343, 339,
    (certificateNumeral% "651411809464067896088262852796488827964834845716134501366629306449879\
    1097154633382619747227316865810507946617761512176057294390846822744921771906546576155093\
    540485900101028076918577692945333715349485330517070608272115663375281643386743450")
    ), (347, 368,
    (certificateNumeral% "274194440783135971015801679704627943030852328539941708204718340620297\
    1239053051429325716113554710133178648910125201312987078627371230826675499901341897552811\
    6554765142412898138968462559541426227752776332494777489731575396683302422370354390120059\
    54038304769135957")
    ), (267, 380,
    (certificateNumeral% "198317007530005092931747055456805320810449322627923688651748708857686\
    8772322775365752836144441157582603374870255261575768272110460591411303984712490132029016\
    5616998619723193839412013385209770300553889085579765399221375252574364755092428958960643\
    5465445380524395116132933149718222995456")
    ), (277, 320,
    (certificateNumeral% "123502749344541716009911283775114832711169825136451936933649024279247\
    3036835749853959393008302386268901630008036710713401042723775991496653726465710384160743\
    16023189945011851537222230509991116050957664613793964327699740622848")
    ), (162, 434,
    (certificateNumeral% "892923839321889434123687540883334842134504009754611339536458656975292\
    5426041134354109986490130798817729955563945191723691523185083909338508570895981457094505\
    8931791746640122615266492064874836579874557331953410160453988291027639377339608056179429\
    6551636443435987955515817271764426282458233153839781205")
    ), (346, 204,
    (certificateNumeral% "288519253270891313207891167869073602706826486325860500618150272417695\
    0264905134660591004731460438905907580347589006099707779688950681936971500077220496055969\
    5382149886052199658837855532602026314928935642797034827283257536104456466177277322337055\
    07861278244487561502689067008")
    ), (223, 314,
    (certificateNumeral% "224780222594383202525286980901472283964285134024328650259603213854115\
    3215260399042520613973108568487813027726780543143223877112257610028293055786255156717005\
    7363455537282281597466472348030333302989422777938844657225175403014229691322288285345478\
    711304853121990547669392220922152865954260490835182760163803136")
    ), (160, 353,
    (certificateNumeral% "374519403096315814110271914747713486170411870612980535986312669078609\
    7412614603398598093159882908720930939999617785603091730480543887352486204126329908591645\
    6272327297472015318429792043947140237204513499640831792905803200549154884363105545047756\
    04101645274393237190153789716668948367916689120879841509639680")
    ), (244, 268,
    (certificateNumeral% "365741604586245912217062416745813951338292842331424661306990889921950\
    6229454533250683471608402856507009893372657776301640485014809308748389035739242578018435\
    2658204603062589283308262196743159292365727382352184647697224032275280650362630808656218\
    37204549560299122843330798162712560062989854104242240880640")
    ), (201, 347,
    (certificateNumeral% "331694650444263395365335560865420260378787804990388228932733329008329\
    1184179857628494306003934036994690073879353263778284408094662147438579692906701063290707\
    3955480123836274896873492274033861178275928987841638605756829526898468136298403215831319\
    6702349500539207680")
    ), (243, 308,
    (certificateNumeral% "145664997957738043235365722318902783664559627137098452399909717317255\
    9814725387784797428602387727273327095366899498765480606487526014671737915352018682065256\
    6567221448844836453778987552347166245708952940031474899172379282965278187621546974336341\
    3")
    ), (130, 382,
    (certificateNumeral% "738609288373481761812201389744828422929475804994202881582464704571138\
    1520630937683309953980128746979384614645392661159487836486327374506532106948798373968593\
    9749815639951161338081349826226448866628645456959610135287014329376922599007563016128323\
    4384756274616913747579125104640")
    ), (172, 105,
    (certificateNumeral% "387647319624323674959639364206935751655275392366569632150128105994094\
    6783566943151628622269482847661887421586065927671483376273629118464"))
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge00Part0964.rows
    EN.Certificate.ReplayResidualRows.Merge00Part0965.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 18117 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 22885 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0964.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0965.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge00Part0964.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0965.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0964.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0965.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge00Part0964.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0965.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0482
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0970.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (124, 501,
    (certificateNumeral% "412427247679374634996317709894034076080736499462739919252359197266716\
    8057286933954343691286716928206064483249757845723988685514013052055487772635070623129962\
    4869025166403019239653221435142632442807491994039341787364477304469623410338895592000791\
    6000603219722576835615463104618751346883247903540899722122581")
    ), (289, 441,
    (certificateNumeral% "107861030898761257149002750586612046228072081539674973283420993319456\
    0369505986701466095930356067227409193260484232436275500346710297792454183274768501407710\
    8542438277708029239838041272883177066747231625356889860012094656533706381378975709588472\
    2800467300676145957629872021284255616915437521668194447044989526")
    ), (230, 433,
    (certificateNumeral% "156252558595664885829828682811542564556418408820047049493973517527891\
    4774056204684648601134670832361530384115014957790841189262865475789192795064749372851401\
    5501650238676809676616110432680443106624376547163415406790608757677812756687058768561929\
    050574745713338760759872866856618977576584936484106904926438757")
    ), (242, 484,
    (certificateNumeral% "107730049693565639609839238855927089571692662219804507032414521407092\
    5440869605432728391101594091299136027757097485579883692198504373046435107349514562325892\
    2917840003497992594288225362892824111935095495099206154768313760313537473121058822656388\
    5364738385782722203199252681861153922080691157966106768227526745")
    ), (219, 460,
    (certificateNumeral% "290727458478347715713167800578740492927131700302418768344478458363055\
    5753805739376603114926492708018254893926221846712015161060549536881161199823182874523661\
    9667366975748808417323425100331307971643729926299839383595660398334417926428579438151127\
    365843404409883008039516431484637754965466438850607162988014233")
    ), (125, 463,
    (certificateNumeral% "578322188754180675622155479465300086528868958845078434546060441362612\
    5601892152103453510771955008235878998826589219331406356114886675666053234492366327991366\
    9130217459892020397438205976374514991385086298902518362701585460327574280075529480753427\
    471874171879312306303021329787078041463704185031389009503573")
    ), (219, 408,
    (certificateNumeral% "167215766352139384393971952548807159825070081977938376097719667921121\
    9133188308070099641271704501012210936960454974634116256273288459290866849875759142817891\
    4139692688879894602498946219989730774909470724569773943141048248732853797597166815430809\
    00717599232413805717316835751872002323347114144984214661058900")
    ), (260, 405,
    (certificateNumeral% "104920248613015065880861076748212159272637456957091619062730834613137\
    1744033401526115886752047159077836846092751800580832498561796578964787857473293116164133\
    0782558142221396136560530814902470266872051794390908169441259018921103684825656965416908\
    1361583061065632522975389427762552498251768497701866083944007234")
    ), (190, 378,
    (certificateNumeral% "396568394356791709488186038860063393005426645178504937987808687331485\
    8661176329929009957399362898456853541019102097327648535963797626442536402367595179344945\
    1818308125797888587518613460968649749692686554944625077522701343164973707218806483388966\
    6772721612087483683262406545303059400503686697566331007821145")
    ), (227, 402,
    (certificateNumeral% "165242057736874208849349232961128388875118303207895655804272992592298\
    4909313066107120509595237235513299726766041872470478335067714420431842349958569725732985\
    8167992129359100782190825557845506551845909268779947731892401940470517086474836045563464\
    01856145619793061670688773193322540486514373344363905362837650")
    ), (229, 367,
    (certificateNumeral% "409641314839293919731812591742556749945924075632806222926534364480597\
    8540360569793263703577481214466532130021015279730739906176873523044167265426049005600994\
    8248767092168895991866265901006618219360582316497771197954585200979150745435147761271179\
    7186332311372875184997357131665786294906730864454023067796500")
    ), (178, 410,
    (certificateNumeral% "409673467947389413877948536782182388724712369319818184137806109236444\
    8660344172364874958249099541380370025977621364646016279417247089368540071245318743976256\
    7812981487662865080722101573729246142628879804262738164253125369748961509867485291018299\
    1815020218693198173946949235607502873446879159924013793695077")
    ), (248, 345,
    (certificateNumeral% "250042783133088674369087827000195380856641110829549280840872161458736\
    4160149255720111061794360794126170469516871877402232425264260041122713641712175857426606\
    2608243140010071558652417020213653305607665186691979098121457678392164256426885818465692\
    765871114259873534293653218573590347895719387168758928729")
    ), (200, 354,
    (certificateNumeral% "933407548059336368641291955207424850842257684951653081289187180084517\
    6727238519700454714872242148354160658976663515936124362153780442933068767657029628891992\
    2824548387032501739182465339833094596953548343018860484567892298334084215040904270976943\
    07324891052670775674375857494")
    ), (165, 438,
    (certificateNumeral% "108212014894427277248379502661892221569653277978331464110187891613073\
    7509415012569136769175242416764287130912135332739186901046169813972712697410881024711820\
    0533642375532314496589274793099587857278227640930400881191434678495052612885627533778384\
    8425675801307880393588353657628713277796575600555938960838579541")
    ), (304, 264,
    (certificateNumeral% "424031672817351775328485065857894003363123075543079417341959856032011\
    1643887011166790356717588405943116201981903716008741045990145479192880019341441273359484\
    0264724270724409000030103173683117243184410768181267280594865476197669649199664516913559\
    0553820123746259769015442432073310537148791127088025674745236")
    ), (225, 320,
    (certificateNumeral% "262136151573211432653007975591896723388482417880417836503031338808602\
    0588159111808378470174065290291641527718238706096468719565061529207271474766470740075995\
    2097718261457619354559907626334195323713534349254362878729661134236527940339821614686323\
    116855210424864243326898129419172850077569272990762381221729621")
    ), (128, 76, 54539897492881064513472225731912989603559831311701)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge00Part0970.rows
    EN.Certificate.ReplayResidualRows.Merge00Part0971.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 3802 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 20773 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0970.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0971.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge00Part0970.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0971.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0970.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0971.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge00Part0970.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0971.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0485
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0486



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0972.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0973.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (288, 467,
    (certificateNumeral% "292557287539410250525542295408227067125103993911876181322575427116738\
    7628319228056576909228742081799245526007106520572363000427634164095044236202808145839908\
    8576058960201649205501333665990098649508497187581514227864601057096226770510703581925891\
    003838523081237282281093015933274169855086957467299929740629")
    ), (468, 323,
    (certificateNumeral% "118419729338008818398552349474446623516258176763816029371748749846897\
    6628500587043141567980968644907135610799005426855161765609303495814691267868928625675604\
    4142846718345298885134365476941071194996203673265583759109788358264380007480689444154392\
    0440208780997550968559035361866528186206701253561789700230523541")
    ), (282, 454,
    (certificateNumeral% "119846208977698966820582512751699133262517969445602019470510248207436\
    0865814768259463395985028452720477067963236885284925287172429728045296681395617128078527\
    6606258395829757724950710877814633423970952129471338476037600268861595933590414755594406\
    8357215284871974036402578305084383222032918327586737500094311082")
    ), (446, 416,
    (certificateNumeral% "748764366050104528263634744898007380393486635244982096096471495628299\
    6093841040141557410485397498311797444784652854398472838184260655712023958437914946999639\
    7860834403772439109232977580682825222245424221975547870584939842935465632575876022130599\
    73374205531301394637423487365378518546848013015199607512787306")
    ), (343, 459,
    (certificateNumeral% "186895388539948990364995086772688232877471781083419996015305502655919\
    0701528387919407384171679780385613702843334791904135758745466074399230581110733913714625\
    6938570098849007050020827846706261708213941896813255440045787658484319454612122093126336\
    30179808922772929511791992060275262564739068616569191255398058")
    ), (481, 429,
    (certificateNumeral% "262213915666735975255361141011347081337701873470698464040230606269112\
    5997603607518606184666360384628070229386738453359469597174525685490495016310251046458473\
    0299898033734213245606881045104248923584962250924514786194392261748076478122731086729115\
    591871558208167386959113206586012316096585706154")
    ), (371, 458,
    (certificateNumeral% "119844832095633997665223736523902625650527328099462577989071290252639\
    7002888595085250153992677318432396043835398785088082510277586895548486532387492291198863\
    9284850754449748652506161224760032734022724459980444686075699428686656103333454605364818\
    5165136793772161495321010732964140041293328782972152395654496256")
    ), (433, 312,
    (certificateNumeral% "457177000304034039222039545887798491512853444866181872636078456311870\
    9401089941252295494059566841648381317065559163320560486698444780438677176589921288931231\
    1571576607731849526728577597507629269175707412960067408466743429375079133966601946531809\
    2629941062294813182311299388549754678456448278536269245097")
    ), (309, 410,
    (certificateNumeral% "291329995915476086420387352433269825030274771454585593531596745028811\
    7264330110726564218279927228631354018821735649482560809903661491059291124003607966779062\
    5083151351590339431796038612590433530675550380339580597784128590246235943276195280669900\
    8")
    ), (296, 398,
    (certificateNumeral% "119787690334087261169332282732588985342317671741360243043895264733230\
    9304776216036050012453517151674748949136805233764683268381035899281471993436563229766701\
    8762648027666391065599081000579630380037158234115714104986823922416196722905670821506810\
    6610402591559658535614388146217790340419620770944805693721761109")
    ), (399, 254,
    (certificateNumeral% "119846208820781842229017751443618107725779284123670588746255333527320\
    3829527298888688997281260583589148552101809243435602984046817644256011409164857989311585\
    7993661945627970862997732553265141525935090539198822372298231526887158492262206271704572\
    1572422293789646948229202770865149592465182810594192932429507242")
    ), (435, 456,
    (certificateNumeral% "119659509331104755027158551948860137989229154577321538868392223644041\
    5698811296853796909149752770433575951536211494732490110490962244906903779543832571137362\
    4557021147225974206562606871655649737821323014727863321446967717696270344436451250594356\
    9504600355171510299442742706229465090428559114410013661376916134")
    ), (479, 248,
    (certificateNumeral% "245699553970803160703315270064048142222475280173513393612134858757421\
    1943746198960752557788045237594659626849574933771186449989445865430386956867823545528385\
    8839874218")
    ), (496, 278,
    (certificateNumeral% "187259701548157907055135957366766093913518165726429212300339438546245\
    7220198430818177450403212881610610769419916040133677808513698398935907702033095355895533\
    9546461256155720938215342203136665717111368507779046656260834740864422330983843276610146\
    49717723915170889017218908816968365039420460197355884715704320")
    ), (483, 343,
    (certificateNumeral% "119844380282798129285725927407184586865423141894315782235671940077329\
    7037866446044838914968998238679104369579794491042827054935368159856037098587081970793099\
    0173672453926149062731025241157539668700753916868704726404107868121167388090991193675110\
    5422019768629989024570868366330317464812498821686770324415184896")
    ), (391, 361,
    (certificateNumeral% "302534364517778129638277939490042679274329145873067533719089816695388\
    1005393788206357696371694274280010537055919446386328418605283585420786098503930831524096\
    3701770974103516496255529367773450487519984199713475163271211428146912025026198754895991\
    75652512626056978947256513689430682")
    ), (379, 353,
    (certificateNumeral% "162414465103684500678003222740423189954823985589910760310618871051713\
    8745150764096097142015140989482805142844581008047487476819082802245342045360426453518038\
    2369970976487373200400671711585796031369225428065193709454475765263273578792199302486711\
    24789597489486415284755941741722217311720789")
    ), (375, 266,
    (certificateNumeral% "283787911670768567934714695923489148858590132215078090028962683692805\
    1583463112821408197670382258115343387979406301236664256282642626790323324294281983566846\
    6848898205203572635761968856915876672116035660098963813401677576879142266960360514424916\
    563882335980901532429298127618287465595126023757677837437674496")
    ), (311, 260,
    (certificateNumeral% "197412884051095191338727250221570657762767285298236874757124575568989\
    4045716041346177481489413502331617306131754365054781227866625946812088147879732373265752\
    332378925174548851439027224205814712743472033445159796615022626904480")
    ), (320, 357,
    (certificateNumeral% "112472401511818526448921855135037010467662527824764665712074245682208\
    4071451083858901846121194365506835907627350690925458276075135853343521130377827229356648\
    9306035037298912190980372448610364815422268000964097999736605123121837985997596334046725\
    0272183575683748401982116155791678288833754951857071120980727125")
    ), (400, 209,
    (certificateNumeral% "299169613960867112129075053433713975491935822726297146533614105688534\
    5114641000090989531107378238135148711084411983445742952279924288819071521245495703484796\
    1435477227118862266793283980433621236547214960402494240243516943168110811336802557146417\
    369865818063804032864022030856740098391907943191171886081548298")
    ), (485, 151,
    (certificateNumeral% "731483209164007401785208626546316532656167151530530836488822495498748\
    9546763555590304801924779843994613580839017515565697136086546480359434208965143036168568\
    4028743227534940811917347096610902627346193227638577071735015090446834166799994932926975\
    27744588736503591811534964073595127315091604580276378314906")
    ), (288, 465,
    (certificateNumeral% "285735628556469194753965097679794517795579643238670386150666023705891\
    7207242475474833165030644570192490543401347946629013790537224283104183055227040701652809\
    2484653070908277463054299449533361093911911669093534123110813650161921229184861730047740\
    578500849328727202308446272453324311162941765990137288021")
    ), (366, 336,
    (certificateNumeral% "119056203608168741097205856709419415616308371018155271250238421695368\
    2706918400064622971712401154428368857369922220983697243079265010286706541822884354383101\
    4859452008365710227236198716117040367941427248193572208700727027897952095174744794665911\
    3788393091112362133071108560053848055534423137039593912879371605")
    ), (341, 416,
    (certificateNumeral% "101513664640615007922205128936707330402500440969439792871365967837386\
    5261246707696069289577007158693574263528309262076071511214211066542277880965676095702013\
    5264000271660263519731097971623725428086627772789777831237887531374813645649364797565363\
    9855383890921041146909870772023176416897690")
    ), (433, 295,
    (certificateNumeral% "117036453539880238014666286159882998653116903401454585003191703038439\
    6898045922707918999840520900340803329407095212696914346434668225599610065314901639109185\
    5175235189570726238412859790313316429579576867510685328723166948745831399358968224266201\
    1983908365320731841251448620554704684607050551418054028833062912")
    ), (383, 304,
    (certificateNumeral% "107722154306620305665500039983874340412005525734765814113308576249507\
    5733564661226142877231438431223566097466500284415212022748536694025860090629980859735308\
    9800931007336314237488749615444616437987316879867619573020567261071825592020301461063146\
    34364955138550518944165195968473149186479753997756714")
    ), (426, 227,
    (certificateNumeral% "176270137465971773275385643962791191288687936807905670932115699302937\
    5365357698932395982832904054571350421973567649786230071371416095866271304015404556218319\
    9892998857254973704538076039831073768915059789718859466276838232487664773824514022594888\
    3112729142511729646409728")
    ), (418, 231,
    (certificateNumeral% "133056020635647987443758180869122571071163417356537236181860294433068\
    6315595587983956125822844452409793055074768291230994064692896455538506630928150173019130\
    5277769890332496145974177378746707372486950867163512149816186145560562796685146856258232\
    203403443961221596867177862664819632734679859200")
    ), (463, 248,
    (certificateNumeral% "596643831634895027162082121674538901761023915639783011538297045359358\
    0011031718681234103704501521954200020510932068574081580639168109430349185697209837253054\
    1730524959843449137369358326954481978990780676816944474946754591453481573382749110917713\
    1008")
    ), (356, 232,
    (certificateNumeral% "112800309748806785804527786258091906078951656244641968537185872034185\
    9026533590509937448490093790511267130092807304901419637838115020818643883179854142476724\
    2035824156080163443176932829032839431703150944887896046456058572335878189740162626156813\
    0779597865545142057717505729575825207772578144153927591041606656")
    ), (492, 199,
    (certificateNumeral% "107860156556239753610617524351475939854659708699709955771158503844120\
    7426942962759757194018219312834669464879612659881371246825392962332356545106731657757324\
    2606885594252755831421800679479122027999396188895095719490045568356602011782336319140469\
    2640024228708336277139169311098114903763264576768474216602970282")
    ), (423, 203,
    (certificateNumeral% "168533731393342116349622361636471068776685341775842842797430846088090\
    0890421893795476023122281194743264602063003226301787749312254452346253580808869767444827\
    4674194755906849877198712965654549304596090991168982464239081056980550774924546014353035\
    264600535765103471358289089774891575467418718482177432986462282")
    ), (308, 311,
    (certificateNumeral% "108435065475827649311693881019444859987701725585922073253741232828720\
    7119873682832729038220140873161514528657053978042537347581768690588841116564278249403233\
    1465240812178356226775641319808348817265305023666747467334639055117439382794878963499438\
    7902864711920605365489141631592217548664699237367171699410905769")
    ), (300, 280,
    (certificateNumeral% "605063508151593154920943729717513414694187242550136958066975914846979\
    4042853192666289191346958586321636100756618539422589926256279774825551398339995100221500\
    3097678108881047860111722942732542949036892081592572587182690189551821835971547859076533\
    92614192900111146862685465302706858")
    ), (353, 257,
    (certificateNumeral% "506507135383330545073986964381361742664397033701243503707834204390322\
    7617868766649391001829153067584919344869590721253515841483894875857430215635871375592414\
    5754883526172158962375560129420735272003814774260466717850727812822700450546515953321441\
    989073562850645")
    ), (305, 382,
    (certificateNumeral% "117037303000444125759554603303167237839127234403884910069741020745621\
    0685630041120091792680058736205188751078152363865874801079207847850064883347818870840259\
    5504154197356541995336711651906834948403996334738070245779625544441332567076141820939733\
    1315681552922512233389017996931204159935173739558360764645376")
    ), (407, 203,
    (certificateNumeral% "112702833308839416592063207275050336517618076500847043645310921729548\
    0133706469687458563576635127168709556292369665105848425999880370871466845888271658754400\
    5120589987138700988019940108887624520972656868274647743743641060370841038797136932671556\
    012574176866754922861821952")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (373, 236,
    (certificateNumeral% "111615479814534600373172978947963916595716726587314431217219947976181\
    9251613731944584359980320189125472087764567039615750111849401610897892576699165740904441\
    8116922458692196386009282695574325819822771236993598184035075020930086043059315322745232\
    5535342548276553155133881103546587692143779993395483989")
    ), (319, 241,
    (certificateNumeral% "364162494894345108088414324624016627761138310878991562793144907064544\
    1017254773172583782857313541605094209610411418683120968509094486810612245965840480661948\
    6816962415952200287619826894648341574150092352375498246413853721140259261836275301569536")
    ), (379, 229,
    (certificateNumeral% "223230959830472358530921885220833538562749981714288787898507595065240\
    2844637477631975053088173879813200704390625738760765655296683137697954503165807162600355\
    4816691414898126115532954312208459676360467305350447482552362398564218321031840352493495\
    8088590303157119939937795586905257393593678930714296341")
    ), (372, 185,
    (certificateNumeral% "133056020635647987443758180869122564664749056782352973191448582661248\
    2711385627512234208464010349000768423128242936401576789921191192451658458210412454201697\
    9736691307429983948372500593867143875802703661220882838323606635400090780893617115665362\
    849122511110419525979418471127246127619253469184")
    ), (368, 166,
    (certificateNumeral% "704392708180886995136453045986351577086048869993348010029066947107283\
    4487676617748758281064543511886202752873052188278359625010060671577129501506370703687209\
    3319850268934138892077216792600779890262093479031406583258674102081307812763024122744826\
    5511314839416036812390400")
    ), (365, 147,
    (certificateNumeral% "243330166272962437497188832679561542241575325125202532498659063247811\
    3033301964815427149406611713543251040738924337512898591218112956807371677636305832167874\
    5765387303319188317047617062317326336")
    ), (418, 164,
    (certificateNumeral% "964915631364882319239869787852386839291491712524718972062190943479369\
    9476667390479968716938515756512866185516351385664463858312864502137096555804594971149871\
    0925954469500067280233501224153369563524858634296078720170587238824766261197668281089743\
    044890382064606582535753900604528400030939689626599803383185408")
    ), (435, 394,
    (certificateNumeral% "114008758679576050194218542151439517640693142107061926312270783987573\
    9753606431302319913957712490884617303837908718294400638677970794885907517951153633956392\
    2752958926904563093495002857210048255250255717987067297905223373467575944817698165472956\
    5127073655508075266625502526298495237946555524278271467069790870")
    ), (483, 90,
    (certificateNumeral% "713029799138289865918611053762725318333862477263707409786772569236778\
    0362675797947708831909782415860190196820488712401279071178841985799193847036019616618153\
    7484853802583676648283278263111749800788474219861931240985031817579598603873284029615271\
    94652508634453776359972362701122141246989812509516146858")
    ), (286, 449,
    (certificateNumeral% "213096162276820373400317398633835752354057222451145576722699158603547\
    8250824494964264600064058095727343091060405224626758115681927296736272842013284485404682\
    7270235954520612499663237613985370904800157413924808552663841560003558330906169789764901\
    6042608110543153857972745047520509151081841186133")
    ), (440, 255,
    (certificateNumeral% "114227046078492227767707004429806828282391755185214830960292666440044\
    2271762552480552648459253416163474257523379247027438771128572304881177914989356103186474\
    0916944867688193524220221421676592137621394365921081422434529185558028737589450058441373\
    5908504596856966712505884845835895139604957955900293313852342272")
    ), (453, 80,
    (certificateNumeral% "210144033047437222465488213867432606328046079421086200289128558695196\
    288691993313673591086285228531289801184248506538")
    ), (259, 303,
    (certificateNumeral% "743551342411000641579398601960749206854087086958492890095158929134714\
    8293581693205885714430826172952372607992301670296802281030608497452188026775701508656338\
    9920925990298412856695735564355878812573528147910516429973986780650226707231972188996273\
    31482450264597099136233501217824653843575726740275085499695104")
    ), (487, 191,
    (certificateNumeral% "662024184826922327610833584653174916056064909576691285758943995739066\
    6103208070602557395916024145838360308240352078652070836541776232970477935620703233649683\
    7409357687473317971436284844358103108789178568660534402241672429590688279805208938")
    ), (368, 201,
    (certificateNumeral% "747666940247223863364163145037510790516196367885867799378057970452967\
    7000701338848390117272429578623169307835760264090395355953970132510124517393801403849349\
    9796757585350660684183365650278746720619063047460599078895008646323623189782439072016606\
    96278739831131461698174946226261059247843254832582179558522880")
    ), (364, 197,
    (certificateNumeral% "186893980892953378660915161844083551724730461639550418276991865520807\
    9770868077665335498685010354550323901238913131443445747220619309134425507441152588191530\
    2822397626426396090143554660558328389483939846062909217012733443960547475605633530258186\
    43268731048516637489126347208800652732144180507931058395325866")
    ), (423, 147,
    (certificateNumeral% "818633855632475430146198014510499007261580761331961154808675206984229\
    5076862687088764298031677749590700500468989358835305128336912364810286506216527161910583\
    379019190349594169720283423976436977226829054187423961670789535146")
    ), (359, 237,
    (certificateNumeral% "265735052879308792814505602826037666377127864439854299327833083246157\
    4035396931653719400691920917906212604339938092251655619205190834326447242772421584501937\
    3499791295863617802481639422391434731912242660125366650212918396406210533298074912773625\
    45923096850726912")), (217, 0, 0)
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice056.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge00Part0972.rows
    EN.Certificate.ReplayResidualRows.Merge00Part0973.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge00Part0972.rows.drop 21900 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice042.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge00Part0973.rows.drop 16163 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0973Slice031.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge01Part0486Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0486Slice056.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0972.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0973.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge00Part0972.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0973.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0972.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0973.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge00Part0972.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0973.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0486
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0487



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0974.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0975.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (244, 510,
    (certificateNumeral% "292592726136592543237140340161765690293367733897701850513995641663611\
    3123082626621262586674593777206254265354524439137811194035154610468412882320621223394248\
    0635867978931223635411583699728387865555375714049953934080613713641056511748829874310927\
    788785843054407322356777808418416262677736921088129584420181")
    ), (259, 509,
    (certificateNumeral% "119846208990821060505538527179617465113245443246617432763944280664629\
    5853469438321664551018302035478094486656178671316024871883014851260856713305270104039429\
    6171492707618788881478952993988313204169762587486547139135291680447772153041833500212093\
    9547883609827016014556501631317438409723083083707358054089839957")
    ), (453, 510,
    (certificateNumeral% "119802319998270711005820955898389951255254626974624171096630326279440\
    4864062891324210838860507140808250140715319393203895571843506867145995551893102540823786\
    6096489921287932440046774110971074912170480944192823161296014112130174665872132008367192\
    0009221857980795695677115042068424446530581921123509711776934570")
    ), (371, 504,
    (certificateNumeral% "119846208321128181023869931245230181219233186112200949929750085654769\
    6193905068861546286560596605826240659535831562194225618256532330058813390864109881285055\
    7189689032449530711069609976034913565693355039620494907015142349897826332204905950823870\
    9203227274983706803171046756212579738558002681044752692285188778")
    ), (414, 511,
    (certificateNumeral% "119846208990821060515286715315886619972849111638698660880459692985579\
    7292966100445510453782834951642072021385269172233726552010380391597243970185236085536412\
    4489764270948283688244241094731365423475730219860097751125665248013436604941972211790655\
    1128496207245656965796541188054722103392255380339419788190833322")
    ), (332, 452,
    (certificateNumeral% "119845512468155991567270366616447043208647638995181868364807695329644\
    3124742987032497353679567382189911037293255326549559068415252966020308726196544170102647\
    7655068432022075757213043602577133120886374706490968163104677833964037333276185044178626\
    9728427648299563596699451904071045550588640945705772346518448810")
    ), (329, 452,
    (certificateNumeral% "119846117912262439563848757990187548018056730528879240198830528424048\
    4852819359748886716566680668535312956454971561480126209447062266760023049503506323573254\
    5586731196412328042416342900874931522941676971774040672429430582999933121935970412433294\
    5342196817209769883748647512407892591117885942039240173805021610")
    ), (119, 461,
    (certificateNumeral% "119846208990603061531077567056640462170995828175710777372613557196088\
    5989768667002242297774999128856720358669644032769941118915135957627855018860161693990789\
    8022460442997350369783812552919572977659762797333983242649525241503523828118518820145243\
    0826200913300716346671111852524535836143867094418035975556958890")
    ), (304, 510,
    (certificateNumeral% "299615522475410873049594270895348322072961839918177790934315796928106\
    1380508389610447212220666891739734489421818464246287062207286557666570236251687532269891\
    0110654844493862592883142016585768741129678688155065707092632148405442606206629438705980\
    816996042387467119096801564750794481612874612525003097380661930")
    ), (446, 512,
    (certificateNumeral% "119846208990821060515287012719268304078798819531920657316401492686405\
    4298367806086389512527056132707754281821806936540905189757434460140918969466989824742751\
    0070219464697554914526731450126532918166153069509433019525401060896925651257327408787478\
    5536971054189884613145811210739367213365915831405571506582235818")
    ), (376, 507,
    (certificateNumeral% "119846208988204221354138459658981135440554804023133253353399422531331\
    9626636435409220365201731008279294831161933321584717753165758041770735313418266092232288\
    0564885728774790571917506180838679128694194218393911959975736121608343592807871305548453\
    3656227824445261102829042775870116548297527952216807876686686890")
    ), (465, 493,
    (certificateNumeral% "119846208990821060515287012714724760537102320248246293325962683975521\
    4168291621105372882235272420694309970410031289590314681344659203762404593897464377392269\
    3868313479683146207376901585245061615595026768326222321392066099250613301649224397977189\
    4832261901993013710130315079901900162517574551753480716744829610")
    ), (369, 446,
    (certificateNumeral% "119845780387378186008319968440929539546907650380368810762106483267043\
    5112851987013779215980361807136383405402681567042206096859008064626037720088109986215041\
    7880523645008858528434322527747074968002433688954204880457060031460074820405240520513002\
    4985173266087014505916304791699768423916429003000903335613737642")
    ), (218, 506,
    (certificateNumeral% "119835193714056955511095155414457077834755323224767611646474300855453\
    9740033690666601799371790825685283245831166350718079999040676468408378456657361390287251\
    8430283322838252913482359102083119930135706317152603098570560216997429071166884366763025\
    7199578766046730859816675456785756159740664241723336620086307498")
    ), (351, 492,
    (certificateNumeral% "119846208820618353591173554592747050999032818330451149147406292068361\
    2618053524710596610172841094066348166168906341291962420064732226084127717226713291525296\
    8566643036772353216118159679764022425761681055406426324990843555407037378837834186993942\
    8727331041511079646523702686452279014857286596231687654915869354")
    ), (448, 504,
    (certificateNumeral% "105099507493903625334685343996893598693181804702012935980780233144727\
    1509761270414377198191078719122816240782140727937913924637342211244871974339521911885898\
    9318805814832669210598763252380590059638442264609023672900175875282940575865231841634549\
    4062194834374214168438348415096188460352545976977934603694811818")
    ), (367, 455,
    (certificateNumeral% "119846198272301504651315024173907467350190275406275418237499577203048\
    3346107165937291588808150980666426985438664391911855397568622698986576382242457052272780\
    2086876881549106934500486461513085434828670769164930991646036856255728685185356507582362\
    6266206729742046932858366355442853792828341280030677870374987430")
    ), (268, 389,
    (certificateNumeral% "142597366534871090896458343996112155355425210649600844411105354507508\
    752401924750170322477578262418383936097395499623375501028417475707935907666782391894018")
    ), (314, 508,
    (certificateNumeral% "119846208823397840642432743821076901658906515695934269686630427942069\
    1190207420286539935280015968286127502987062832157038744771266136373163865864328100685644\
    0390378685513738346999611070320948635434387774065963305743500877565568256731728204837743\
    1090527334255374932172458864904056243624343102122348210925426005")
    ), (361, 403,
    (certificateNumeral% "991344605536896834303000266610666767460659344910190834527291422271639\
    7944615442566677775517600056797876511057794585183790499245319458570736945649201815417482\
    4997403272432663155430924995689991588221810552278262581389830864402204213168950563447408\
    498044559056949377348391740960279669418")
    ), (351, 492,
    (certificateNumeral% "119846203633060238284719411078077913580198084187462423127447048317722\
    1206082705950251675821448237670087064403507234998711250066447930320057735378728159169424\
    4600996830668750915177002507022092334069229151922263408962964599705591704998131316967337\
    6369496707660760888226721847202919975212833297705581960704120149")
    ), (403, 422,
    (certificateNumeral% "174389207678740801610238792926352707852060408460881600468954228091051\
    1894215899100108872508603489229650580860982992206153145889921809875353328465692333530102\
    4706742284729011455024128793754415040490086249015144000990315589504036467402999997634987\
    00704652205078630892154405006449959079819664396298922")
    ), (224, 431,
    (certificateNumeral% "119839329486923123813744556141173716721510498790216268855254090991848\
    1289599960853794918997213226928356079682576428449511012700713907114989269946249780163991\
    5494286716200927991498787916297814029911665332205034862657880631796001429877413836506995\
    0719629547722017659375533500521003163884211035379468394485339477")
    ), (148, 459,
    (certificateNumeral% "602456311191086399349143219670320610621669957593182576491568110454988\
    0694830959497497194825805529003882860257656702957012903023648895615167926606090824917953\
    5533775948643560242685377044037813664261712089321778326267057493")
    ), (353, 509,
    (certificateNumeral% "117037312813601738469013484525100330457560582581308295903213077087926\
    9031700633114092199451421957725221412366074012028208095308874662286065610521255746817187\
    4434032853810500512962888454165974498193156406887991167394602784130928734864393398946518\
    6035980869870692820789064379353059954879638697802095616415061")
    ), (484, 404,
    (certificateNumeral% "119670653020183664509003931433974618070817477190917949854387169574328\
    7231409617367948394994136310864630918192876127624639238048994110860251587160911316464260\
    8099616591134829909049549936227846738968705301703054362738479155486505299062404187421215\
    6465682589050687960148245363996109395073900930182694370054679189")
    ), (332, 461,
    (certificateNumeral% "119843248055369869129923458571382746436195280580857425263505481851472\
    7282169292883501057344090929701811001351179196364236362222516842150580409453972150769594\
    1040351828435860032848094842370166368242005843058293904610506853183677555891284502306591\
    1605403003964737695631667061907950798350780190296285037486058154")
    ), (319, 367,
    (certificateNumeral% "103873694651463557451624622852473743628864846750564914127531879125004\
    4385555816005875815497784334791062753369040461739264277036402575610094648542745962293555\
    3216621393240101835930517010396386096762906181251189875734076180550048141693704555675938\
    7249630706980581610761135720368954852644645482")
    ), (313, 348,
    (certificateNumeral% "152740820898533126415286751153995357629721604152106031044547141362281\
    7460429987618140881414388204560489158352122509125288708935374643782011884467772260420494\
    6527203988933640907176332674858695651123095089042262475379543084584944144599615697347730\
    3156736")
    ), (321, 425,
    (certificateNumeral% "117037313110510604440889754105179331762595189969542927738510883979097\
    5981172897279647984474467596309618118468280616798590204152892946103885081409355643174810\
    8181320409881305680182935771998611540794646168726470971264603112895978345152464668391830\
    6507584902320168677253555594594986068463324772478067440152652373")
    ), (192, 402,
    (certificateNumeral% "400400897536250677542625403577190725503398263952552840713959099377904\
    9491000769497513091192457642395521019613487438043538569842785654661664081901831398463462\
    2086875424563429454568727990941271108053558678710017605519922395403705291447775019081423\
    578500606634")
    ), (441, 442,
    (certificateNumeral% "446461919660944717061841519991491875602568852521614576566214634231961\
    3329190681171191456325876418376611299400188700573655179220665183118882926655908613673233\
    7556149379536904756517799281008827593145619880751101087965286758457014661692227242849418\
    9674193327553731248417383811410722846561295865811916117")
    ), (388, 422,
    (certificateNumeral% "114228053547738270036311918337628156450404476282869641285412931277791\
    3536758190547055216874820223556875966618892025343789270089465897520633702839916940183667\
    8566384858162418383202918863925518337237194433323920796870337261787092806148295042512538\
    2070489022770866942838633304082606926818429427596492679891910656")
    ), (337, 380,
    (certificateNumeral% "299613593754151044115333378311751787531053621642293005601170540725809\
    8093689358310623135640858737523106430489685198378604655812048816487375851838387382149718\
    8418266112269489046644409111508182272694979908613463018111799089971839921342958866750975\
    599435933270763362914400097187412318470958611501772165557693098")
    ), (365, 291,
    (certificateNumeral% "285735628582608679663583881941060381633089852274136556092564983220349\
    2845489090092754220300259973804556508550220160980842063875422464345417159028771156769311\
    0616833761647214678928423539988085395549130407616823789359966232789709961585223628751141\
    580083498291841721717532720532612648818116890383662885546")
    ), (410, 264,
    (certificateNumeral% "500125379186261726980446565747034895496415874267422289301093604725628\
    9067536864891125755231407305495188426437666719257170007448802106389172557210295492926742\
    5414439673329254516226067420202174427263174943464931292169855031692471598952014866625201\
    409130583381")
    ), (360, 333,
    (certificateNumeral% "912442138469026484118550812272276701668407727017561563083053236437563\
    5841606222319532692712216851252411459224743579948798808548810137647174529235415500190951\
    1388196170275831425298008491752499895697346988719967748872973087882640977331083581260816\
    9040149447988110334544639426560")
    ), (153, 504,
    (certificateNumeral% "119846208990821060515237037324747822104638130861551809067870351313007\
    5291209956054041429673539568958248848677382070870720043366845626955034052987877216483038\
    8457939710131830621615809857620635481438184027012202363970998209098763190947181857883531\
    1333763938679191967896867818733253912455863900240031756909368661")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (384, 325,
    (certificateNumeral% "915231791177102420837931767582898682417848266816086254081510350165552\
    2538788478142446332131721315900155703971361796445172129008796150302988565758810314620466\
    5239768936174644384400426563762586671530815091661052152312993398332560844469264524640719\
    183435900995197549659579668925384205385604670621044916906732118")
    ), (282, 330,
    (certificateNumeral% "115632522403342469216181427694625634466657077315472995669738126929847\
    7579150433238746764498532980166855671812217875609501127688087716351442212644643385540499\
    4527519729297032992198708688729737203192064895427708502331479196107254971887166241966556\
    6024166433531541971765575808392549290846689277507960929872685738")
    ), (287, 284,
    (certificateNumeral% "102502629769280173895446398841084443991686736277400187196762336149277\
    9030832140386871806325388423920539189497272569882545538119342613781913859416932156547430\
    9970745799624494142910458718152307651726419838512932817171021623386505100406554549579354\
    230001693796890")
    ), (297, 364,
    (certificateNumeral% "170311706413629423815484035747481170375013733029152459045779911589099\
    6053567865885752538615888808280541606052901231257494849335489097152625035788073155690039\
    2283099464390597343665758591333498286622008971449756332903382850160624317966905256266538\
    23169580408099233497177053018327286027947887732229")
    ), (293, 394,
    (certificateNumeral% "977541253750612009110827824936101153816635363743424286487160062193230\
    5907135277628710606912423503385259562253664529545039616289503889306903752453845941724376\
    1353782298635231940558326308040710328736508978594409284605800666532681242469318017832644\
    92213589")
    ), (267, 303,
    (certificateNumeral% "162421899707834105598714521314692055068873074075663703357855623921703\
    6545283901929315881797030383766453310915468221257398586232657610731242864245365473182707\
    6013387270491742286571569544546966831363192531335931120418726918672299088175471556974450\
    52678393465770622024181145296726422063502677")
    ), (233, 471,
    (certificateNumeral% "101513687330692300288965316473817699275623493433617079633921435861902\
    4704268727066974031665677703557646615297940017877329410006738727449341824221038992094547\
    7448037389629181572749373197611298575630410534550079074350090107678525553592320020974486\
    0191775516223899208291162012626733084530005")
    ), (330, 266,
    (certificateNumeral% "129937520151999987738043378796242303568042554911862741905743574223366\
    5420438058377441085046743169182842687972644139404328056158653382861134136916592996735732\
    2650596640590309634669748230671729799034883125444548785360311037791548116209724734735576\
    566528259550918486897241652290413531063735637")
    ), (214, 396,
    (certificateNumeral% "119823921611463736120165048837186447379034505183905728007572987164185\
    8897323635064611464104728124848424421596080157211947887612846371290891616043359373815535\
    9911958945947902518236130562807894404555296355012765867656650532853467182676283439690141\
    9835314813434581547925062765904778551581027315871239457413092693")
    ), (332, 286,
    (certificateNumeral% "954630130615832039319283148562116885321288145513017852345080683682027\
    3431851396108114452597596330934225711654023251974403647101498577451428312343294095567695\
    0999375138949775975395522015344866721857088674587133784116492398066721035167738311578103\
    75338")
    ), (247, 265,
    (certificateNumeral% "558077399576180896327304711248838943417234971768248012523050765864313\
    3479996322325169816667619559317576004113979698325031598522056199884374039760672175860164\
    4832733314391551477642770644059075119126616840927607239001999349741322267219275507380816\
    287499501325999248910988194003071198121655418632885589")
    ), (269, 243,
    (certificateNumeral% "212889633016988374411690244890525750518039105251315569161529584618678\
    9533908588677641153491948064101816769017798045828159221992966107997462814674186171759027\
    0407517335752941844808040768176572827705040028459959380235111169754296567815446238676157\
    4742142326907446441597960056590207166555610939392")
    ), (19, 495,
    (certificateNumeral% "116101014959857902374184293571791180712827679890023966155756927414369\
    0197910527053565408916040548670136400735474169415434879683923593107353599639656213270386\
    6064176450355895924094518349247143578548011607322156622570797231567950727761856888389095\
    0924001330538150461984279965929668601483446872834296209918132224")
    ), (404, 465,
    (certificateNumeral% "292566469792340734934093431783458787254095907307681870840947209993273\
    2906590907527613988535325576820560658036533265955331683331384906158889247078002859336896\
    7573603404356579823061203136639751080970103425133298331787343812717473361103123443777548\
    314907081463386910905864159251564129768526049818437159922330")
    ), (114, 478,
    (certificateNumeral% "697186562070477737733898613948121672648897598742656992731527505167175\
    9001211084318308188522242978077000933281932608981689854660002541789255274626511125422519\
    2669920257851099721978337307388210593447787262358250518931760885069437932143913277057706\
    00306182948424248336699246605705116133756277543884360602965")
    ), (399, 449,
    (certificateNumeral% "196644566982659805415266009798050742799633270913083032895527564692447\
    3386843380854613884515133377941846544644978015906851031902315591945510103397873936235197\
    4978397548850610587177038988972410989853015757955916388079803350070154585860862991730843\
    962954047776791949524690887873047082")
    ), (309, 347,
    (certificateNumeral% "141691355887516850855789834371997165027133450461881271493836536131776\
    7739763854112361568847989058664941398980645949580791017344738443333497345424287552483336\
    2166404023600859985669430337324672642454489268414025572199862619350398686857412168246168\
    77104342615716290611556949851023993848315254853162325")
    ), (127, 385,
    (certificateNumeral% "369689292549441981277121891219077827124858276716775543356063944081949\
    5077074167497386632541472075335130206204959129445183608848384")
    ), (174, 470,
    (certificateNumeral% "455852758975501850092309208719495990082858687455567724173333721127901\
    8991712431025314223375314636717281844356795168549411136714822939498746835568481103004925\
    6101838599473361727938570038027740366860617728101012821")
    ), (360, 380,
    (certificateNumeral% "164631546810240836162828485974249919989069454116043153642456446432766\
    9831383395147361606337116070090154371385592430447297971644598222894460864239431427213673\
    4566368220515528693996443210425280916339164765413584854998919744703425762645")
    ), (290, 222,
    (certificateNumeral% "396950855295307443158670708947902209695002001783367303321731180779186\
    4698816637191925438058298100752715844384665688353087676971027740753920")
    ), (124, 388, 0), (239, 273,
    (certificateNumeral% "735420301746931639830497094324121839414415081211348313719635919495493\
    1849898954426838213335925078117111713191401781241088862752254891643092777482001268088818\
    828105787657777670403284092308679547975250671827976911344981")
    ), (175, 337,
    (certificateNumeral% "519750080607999950952180394020010043246732099071733734766288344384690\
    5968408760587981661368470405471586829288656751289697844890594774983491508259891366748490\
    4166814399767856159310878162613619457881597831226067038779940999394929668848219485815226\
    282205284317029270844393557089796579041214464")
    ), (358, 154,
    (certificateNumeral% "166493256016852919007018518922302202973258567608798461379155037846587\
    68348757165658632154492284549144715597927289367327311022156454195601237606400")
    ), (67, 445,
    (certificateNumeral% "275153401633158982475176971310685732561899648977146626108312869284725\
    9909149608643095923207748214520284762473923214211869178893539076487173179890512827810296\
    3978473124948181467121433212313877138178345463969332729382709806914143840564499838477449\
    81648383013442175718741")), (205, 0, 0)
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice064.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge00Part0974.rows
    EN.Certificate.ReplayResidualRows.Merge00Part0975.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge00Part0974.rows.drop 19501 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0974Slice038.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge00Part0975.rows.drop 26205 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0975Slice051.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge01Part0487Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice056.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice057.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice058.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice059.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice060.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice061.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice062.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice063.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0487Slice064.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0974.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0975.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge00Part0974.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0975.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0974.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0975.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge00Part0974.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0975.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0487
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0005



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0010.source ++
    EN.Certificate.ReplayResidualRows.Merge06Part0011.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (345, 500,
    (certificateNumeral% "119846151896066246196280546162370604079114386471861832335501745455487\
    3468843019655548496951608479334642351955233705177387119065962628815712949713441870213979\
    1144147840373454364539841863346731344474253279881407621633276268277315757964953027617723\
    2449344868080155952792543533774743312544015946779910077918915242")
    ), (420, 405,
    (certificateNumeral% "731483209172491823799664287794689362314671324517025498903489770380517\
    0414149594081003503083677712172173450293648128792346196366748929382751992654955174813667\
    9892530442500218973383643369577216999343913324866965649648948973983720734205219053728332\
    37635841646539607201573741657383766593221681108207580916394")
    ), (407, 414,
    (certificateNumeral% "112736083644425629574972710596816183689887517464536685044192244291972\
    0499300414038922072219022949711705617006008366249814858544211803191083336207159744845540\
    2660446516206102567817174275768486995871339692941741734239381190505843343410724669963685\
    8611231504272624962464345007941895763689005870811992106463789056")
    ), (357, 431,
    (certificateNumeral% "142867745368471412281046717599983842354440570156192255377877598451830\
    6135429895759299949808368358700527389278473051277009568288458838020367405762724845395654\
    7523596192514022959998384072834349324158649617942870291054144373752426118203689840858048\
    629675062154101483768372640683715584173428297191272393378")
    ), (425, 416,
    (certificateNumeral% "748965875509910206998490624411140277483629819355307663600919928341289\
    8504293767748380333287320132180515149506622998896238317522522798137278140504944069295749\
    8066580531844005615102373268915470456677588771709705678139066938364975488853169886625398\
    16143810580657514248624184425071817092606455105265982863934528")
    ), (428, 378,
    (certificateNumeral% "119846208990820980641472757382376365348617658385279164030371046380562\
    6346246623557851557041197574262419267463852172982017664889846070214839386032720221868142\
    9517362995983187396649789060183014905706952744274782389905789748028261927460749597706329\
    4172296824562252012020003202609134539493056599254185428598266522")
    ), (432, 416,
    (certificateNumeral% "108609254944652038394024486799911488998604708835696693293583922932982\
    8589877621992883231695013819249065259564398223984631073842058385473951409080846839812684\
    5359598871880741110574880779291585625284843256831026922108944667181776729014346436733826\
    2114864983050654706890272867037027290147817578161071976220037140")
    ), (472, 273,
    (certificateNumeral% "740260294041087010116659488049494068863444572653561096017182402414596\
    4916722067922098790763376784709083403772748454313698492717173903057757403890979676245953\
    0529389834651361888940628096250459540479349550961612758607645357638317477684973224367248\
    22289524929032155219600605510640515959035618672718413789047432")
    ), (415, 407,
    (certificateNumeral% "119823807317540152953265231333861384460344628143812443303398212380221\
    0464356712518077094452855267972471614103237624335427239203479172776013524474846604156005\
    8558454203231534253566258121397560491407152845603354607266247686400050205479042978438543\
    1968879881651559528886033308204540739885869658088779590873907200")
    ), (407, 366,
    (certificateNumeral% "119846208279262157333577898299730295042826106651621956175067666573653\
    9274863854679858825563466373794359599182154017427731343626152641092535934083872284729965\
    8738918730781667623507708843051400407479759555644068027433131804564624194150254308666779\
    2123347626510765983023324341813124301730772393253451070836320266")
    ), (462, 373,
    (certificateNumeral% "119843465918322712428280530866086268171792152419351659092331154847580\
    7842974162978700040236725049150722827152733528528519482375515671627995175287792782466328\
    9906919889345843092637064052358608966099075227956933063280328692024900288913195977986606\
    6748516021332157430479075015080337114498920581535953103052499626")
    ), (466, 377,
    (certificateNumeral% "103949918530088037898347120962613515098279139703101614297042428375597\
    2823507275654404974645448605916156581002527069645323951238946508325459856412795425858263\
    5407809618974832360547102838998336827850502592868932499102984270843043481530302593123332\
    8901775290746822187357412242618806161968726018")
    ), (434, 418,
    (certificateNumeral% "731483209172491824434124832309853041347694579810496498109136868035949\
    0470640056765812436578405952570718822593287026086311735876539179114356109109741382951151\
    9429605315229435247328452519772927853842778065352606522051941395863038305907889574831192\
    79612619602267730922471087230967353026440174359561105309696")
    ), (441, 422,
    (certificateNumeral% "697436951170989889494210642479911108629791900340929638668315021500564\
    0674322197453047516142758699921123183644206412829890689641653512592437792365216207936878\
    8984874315932731101999615890834795281444738339284604055255194279196209090367018055096172\
    26353149491748282357986708815946952468050700293806421")
    ), (457, 324,
    (certificateNumeral% "296103277988987144950246736751109461099958129256800091679233433263974\
    9870259939143987704466422684831201870095222144565278959036248226416383707830748482052861\
    5698384468071520803022240751211632243827173425773966644599938180396903313205932330278684\
    463593802558766386792457587291050577521494949586475099118108672")
    ), (438, 451,
    (certificateNumeral% "299615522477052651288211534308710258889232597891058151563069808371738\
    1367702162316571053672982078741433089354106944396998218093051503583876314709004830703177\
    2255618878408364447980263692764946906056266378542070586093650295209532595985569899771830\
    399352119648955319849599393623960087500236669739253402090252960")
    ), (444, 427,
    (certificateNumeral% "119801955260184936246945801097700079922464316503732032039586470928717\
    0015539780433456009315013269820468298556224676058563840982499856338751546000708332676837\
    1052305728430718906494876943241951414339036754865154282946820627561032565161589151053368\
    0230199118428682169425427608648863345243477611924850697183079018")
    ), (421, 453,
    (certificateNumeral% "105755099320124310838780123341447327979789334655341008127975881515869\
    7700184422660149867921455930012385287716900696593011802214894900489938916814238793425199\
    6617958336606068503869607642092928463303721072270632503405923412407973824215524724417171\
    8390187594329874302646932147834848042014422603538275368039918118")
    ), (453, 435,
    (certificateNumeral% "295007173863384560893376210226080855013682668070084128098233213272226\
    4255478894824918745328270961475568455742352950161131630006823062248695533851484939712156\
    8874250585515216635104466998814916099296295228115352854769389255021631724565997677078342\
    814259189318479204692054494792248402011708474584946636111587946")
    ), (462, 449,
    (certificateNumeral% "118439961094747248295827154668568539199349519301541015042139811653710\
    3432974178272207600289474286485160246480982938152780037187649161818421901614007761424313\
    4457690617695327072326165170062889271940722953726735862546061569352698848919816160292638\
    4255637269730093693487606207673368153255806231230344950874548904")
    ), (452, 317,
    (certificateNumeral% "285709465245442948913220776046258183872528763522987110432417013634003\
    5484902458828714454359126049609228420247659976173385638202358758015928389644074941754395\
    4582555297150018838959133581419700001907850915189658906423948335707503301367745398918379\
    671271264108212013354830926494146069981426989259867990026")
    ), (314, 451,
    (certificateNumeral% "116145593278930937365588451316550690552220271461140592178672403024825\
    8370166411702123900145937467325197964475595774751797425452241448774048358784727824945565\
    8601650424332867738659483686594619032416037937746422421243424340751725341723318787251995\
    3802992300495507636350004016632247910385307065999526642885591040")
    ), (386, 347,
    (certificateNumeral% "119846208990814593992682930613462856314706261264416612315139152263653\
    4426259725033355104577758165955328394381956073307368303759876769573810174951286557430989\
    8452894198438075860041135635150544962596212578121473051083253118052402588638394806955737\
    4103173249772855650899252726446722766586611401871985375904622182")
    ), (483, 391,
    (certificateNumeral% "119840722865442995583471354527468260505132880779133158069448566939189\
    9789117844332934061476058749036798543432999928095541209468623925634989448297747963083136\
    7421029452288720715454789048329137182881964927190842479767709063209765383669866833855055\
    8230876091380836442790069723546190668298714301038951460453878442")
    ), (465, 433,
    (certificateNumeral% "119846208990821060515287006620104614857348273872871578958114437326447\
    6636472126114848486770287090998331686908688194385292731972601744864766907358529560693305\
    2241482066485779028047298382320784549962845370435000535325375259027038038855201560991075\
    3666534938233696960938645207009571488356331440959279052419148458")
    ), (428, 455,
    (certificateNumeral% "746295744158224139403371688444336685907194493049617550265410682955293\
    9376220147139268574757267495111994705347494279537313205242227163386625579236966296233991\
    9831894664748056816109345905739921850176374127416114352301099096915406135410701187350729\
    39986515586988979309926988217498344964650357681401605780056746")
    ), (469, 449,
    (certificateNumeral% "119835234052752493499122630601386084561618522199877566149211315974649\
    7256009675622955926597139519749747332081847168373129240789942293545532703958296012609724\
    8991954939917774242860688604221710247084633943648852994615285752530026469524053079164872\
    9428067511934442986537362123315682295887951976796478497756981930")
    ), (409, 369,
    (certificateNumeral% "116155876200545839456532215288015534310037024670543744573436363338763\
    0597291391064899679696187977989292321148530191495745002618399615538177475067111129062376\
    0087345444565833184499471764020934205237720314826686136183103446281332702505123006114481\
    6423093704463539676403504933479909759395603057961717053109439146")
    ), (367, 511,
    (certificateNumeral% "457002843520595120199796087548772433068027058275812591782598130273808\
    9584288390431851108647481329356429428425082005184572904485540636101891912430911733366000\
    9859358347150880345802129628877735819498006318003739197955136155191807704362916941686149\
    3734495931095906457719705348556786050433743554768475399017813")
    ), (405, 508,
    (certificateNumeral% "119846208980193610035076536666018614546475139594332277436094440490467\
    5147186280220122744801394200226779446813651685972906622246234489391681130978909273780731\
    6857335249539143233603818265808163681558804305506264932694903308429388838059876544735990\
    0371270470917161738958068290697041382270236284849614154669401493")
    ), (432, 480,
    (certificateNumeral% "119143982252334899065570779545792212233965863477556728454979680056679\
    2805647019106643192894220774708915940565903897196069598636872218682375483574433198725073\
    9090159236931849904773123728801997181824248373734215973505138119460369817558873447456954\
    4817894609667507375513619480111787662642330384983905350957312682")
    ), (334, 474,
    (certificateNumeral% "105746698682138465858541756621706336485189206706161942467371198653332\
    5466380982061409555603006639994167679240464162792584766308992841466723094694340843824077\
    0207399438099551092341127160126248689527025915997453188887060121878656043362698185757549\
    3500949124382302742510149947174302389585929981134689933273246378")
    ), (453, 507,
    (certificateNumeral% "119670653020619652498221272544342604646686468391944205065630621558997\
    7203486709886331393124793551817186609202702587633791798851151747799641383869165382840463\
    3335781355953998265970692325055119872013116163905263343300957427100823637716927591571475\
    6255502600676254132081127736148511295129109494907951356043766442")
    ), (452, 480,
    (certificateNumeral% "107908403017125992683317107285207940046982158195384863282086064533102\
    4695057437572502410169418878053052341993700677805819205469292354468229148168890162287965\
    7539790535816886826600927951297810350401266300647632931428034495922621358094363331909044\
    1441873516447666747026127593366931074812558431003501562761489050")
    ), (428, 474,
    (certificateNumeral% "119846208990821060515277495808782695035193925141324622414482695082923\
    3362332958387368159324218619677752805620874967111691060839006483930254200476785322480221\
    0927718306572872432493649036512059294828133174821520107689858213762104146886521809790258\
    2625065544360136772397619511785365870771825796776718808686176936")
    ), (435, 486,
    (certificateNumeral% "119846208977741121462720272952521080426839584589640714541678374289811\
    4842208489419338270358203108827262034991654349197061526534987138914875016996324317703786\
    5020560131334594488765974790849726338398794700954128414317560906501693393800651096432659\
    6539449990249736273123364038399944183277680772430844332415298218")
    ), (459, 448,
    (certificateNumeral% "119845523225309105797681162722697072050244965788823424139111315936476\
    1225155115316614733329001868517972276946621137941776521550600942216571470175703239736463\
    6108227695324883920071979665211206592071020991208442432506003492955442122591003392580586\
    2184546219175413963234164818375375292314022256681053068462826922")
    ), (445, 458,
    (certificateNumeral% "119843455046267150698490092970590628358712575484941570791305565060003\
    1659773201235945029428668907153121651494485538036271990660317751119624013412451238107870\
    3399132012544186053998669170836274406247444356941809264393273495779023956479126358863176\
    0804928620252190878311205698176568069728211730691011577987634858")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (460, 392,
    (certificateNumeral% "117037300059789175051686423257823973583840287589842863838863715441834\
    2452448980975427981053313723963431119466634575133422983737930347968531630743487995014952\
    5486043453286319523448711659624197349574667914826914740925716629337823925462509762286500\
    4721850750981960854574245070579807855503951733390381562337012390")
    ), (373, 428,
    (certificateNumeral% "119802277127462472313074735486119892130572190111415451631627414813360\
    6401932228127418859568396471210315144189268116959525912896639607814628417187306021317345\
    2632930391319292259588868301916750840353868260399256830113762921424031256487696557215457\
    0069694604660141290359916678496352710674607818677611482484189834")
    ), (463, 482,
    (certificateNumeral% "108515561304370560591577983869857740124263073325482879646173868957958\
    8329922275646275152048541722064573850942321009194064779816521551411503374511792898949260\
    6758484602711809344264380822813656211475934481352049669725904894036174665668268244372278\
    5841324723810091628674568071162607358663675036157955710149634474")
    ), (426, 458,
    (certificateNumeral% "468149253870394767637802718011929913136444884082267166090908060159721\
    7123220581636664517669514735299331992604849408555468227177470171786127434902601756349171\
    5541167547177623623132704520346982458986251030940191538402766423573708808134928035945474\
    3518165656331487020860310561421799364333321831690956282964650")
    ), (388, 405,
    (certificateNumeral% "112735756674061814056616340819465330569863993323869156886330475415746\
    3444790168338167382278348779859172590690374747806551997803867153610800512484772677336215\
    1462720257484308147474053989975125120519387511498639937153057457781453394885814412287368\
    3263195899915560684558030013795191322053800281264702675577643685")
    ), (155, 215,
    (certificateNumeral% "822672066481022503175860299571041908818799744468818036239733523982584\
    9766278751491340990878168617793471634806538502666526099551438883218667348134"))
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge06Part0010.rows
    EN.Certificate.ReplayResidualRows.Merge06Part0011.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge06Part0010.rows.drop 18467 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0010Slice036.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge06Part0011.rows.drop 18553 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge06Part0011Slice036.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge06Part0010.checked.append
    EN.Certificate.ReplayResidualRows.Merge06Part0011.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge06Part0010.rows
      EN.Certificate.ReplayResidualRows.Merge06Part0011.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge06Part0010.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge06Part0011.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge06Part0010.rows
      EN.Certificate.ReplayResidualRows.Merge06Part0011.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge07Part0005
end
end
