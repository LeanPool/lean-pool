/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0961
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0119Slice013
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge02Part0242Slice008 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 4096).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 4608).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 5120).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 5632).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 6144).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 6656).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 7168).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 10240).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 10752).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 11264).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice022
end
end

/- ENReplay.Coefficients.Merge02Part0242Slice023 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 11776).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 12288).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 12800).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 13312).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 13824).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 13824).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 14336).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 14336).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 14848).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 14848).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 15360).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 15360).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 15872).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 15872).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice032



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 16384).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 16384).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice033



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 16896).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 16896).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice034



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 17408).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 17408).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice035



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 17920).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 17920).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice036



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 18432).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 18432).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice037



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 18944).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 18944).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice037
end
end
