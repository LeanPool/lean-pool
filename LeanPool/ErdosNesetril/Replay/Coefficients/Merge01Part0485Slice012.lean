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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0970
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0238Slice002
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge01Part0485Slice012 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 6144).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 6656).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 7168).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 10240).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 10752).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 11264).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 11776).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 12288).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 12800).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 13312).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026
end
end

/- ENReplay.Coefficients.Merge01Part0485Slice027 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4390201148545 -51 2614275;7129465512\
    731 -50 2614272;42592360849179 -52 2613611;11566802846155 -51 2613515;17642389475125 -49 2\
    613512;4313071747241 -50 2613451;136941652191867 -51 2613448;-24904157154865 -51 2613447;7\
    4765103445537 -50 2613446;981077898693 -49 2613387;29622040000973 -51 2613384;-19330487863\
    8933 -51 2613382;758373744757293 -52 2613381;-7968257593273 -50 2613355;-3021121298307 -4\
    9 2613352;4872795460023 -51 2613350;-28296945671947 -49 2613348;226390356389989 -52 261334\
    7;-3939504481189 -50 2607467;45101893692349 -51 2607371;-14721745773947 -51 2607339;633000\
    25689357 -51 2607336;99800458873 -50 2607335;-29754075177629 -51 2607307;9358557529765 -5\
    1 2607304;-32292902230363 -51 2607303;17876070435853 -51 2607302;25851551678513 -51 260724\
    3;-91117516466583 -51 2607240;-47119855283465 -51 2607239;-62608915171175 -51 2607238;-257\
    44066817819 -50 2607237;-6640970440653 -50 2607236;4245416362415 -51 2607147;-520128830143\
    13 -51 2607144;1955119044983 -48 2607143;-42281092367023 -51 2607142;-3424742342367 -46 26\
    07140;14064265603995 -50 2607137;-1172298249457 -48 2606443;-590454907829 -49 2606347;3958\
    998751237 -51 2606283;-1429995374439 -47 2606280;-16646457061965 -51 2606279;2425975370912\
    9 -51 2606278;11229314190071 -51 2606219;3602358001135 -51 2606216;50607640261065 -51 2606\
    214;47535824729393 -50 2606213;15506419337963 -51 2606212;28730146140685 -51 2606091;13531\
    043291517 -51 2606088;-30896205659827 -51 2606086;-48701476447383 -50 2606084;148309440789\
    17 -51 2606080;22244476955111 -51 2480491;542124412091 -48 2480395;247891710223897 -52 248\
    0392;13538101625825 -51 2480331;-15407706327203 -50 2480328;48333233686911 -51 2480326;-18\
    712644280811 -51 2480267;-10193868322909 -49 2480264;3808858751715 -51 2480262;94891850251\
    303 -51 2480261;3674380340685 -50 2480203;-21836921769217 -51 2480200;26527140653523 -51 2\
    480198;3022450004869 -50 2480196;63381460844881 -52 2480194;-4020175112995 -51 2480171;-14\
    919211403169 -51 2480168;-25769799334065 -51 2480166;-30018074216561 -51 2480164;-77053771\
    70273 -50 2480162;9590698689359 -49 2480161;38759573668831 -52 2415979;-6173556316865 -51 \
    2415883;113094330504737 -52 2415880;-5432156317285 -50 2415755;-28100239903943 -51 2415752\
    \x3b15565948703137 -50 2415749;-12851191803613 -51 2415659;-1779948696909 -49 2415656;-181\
    6667718867 -48 2415652;-6992975247763 -50 2415650;98973022749543 -52 2415649;-486337113312\
    1 -50 2415627;-10263750668107 -51 2415624;6972736981675 -51 2415620;-24350772804297 -51 24\
    15617;42631593264479 -51 2415616;43118734663243 -52 2352491;9583770527067 -50 2352331;-743\
    5204987189 -50 2352327;159548607893337 -52 2352326;-3129928820017 -47 2352235;124247322802\
    59 -50 2352230;240109147413961 -52 2352228;1806890381447 -47 2352227;-8089272464137 -50 23\
    52139;-24457575772631 -51 2352134;-6930258646237 -51 2352131;42141016930613 -52 2352128;29\
    04167096901 -51 27056780206931969;16551422469663 -50 27056780204834824;5237907888691 -49 2\
    7056780204834817;3588957527253 -49 27056780198543361;201249889079 -43 27056780196446216;20\
    243984319441 -50 27056780196446209;-9435087226015 -50 27056780009799688;-10959456405657 -5\
    1 27056780009799681;2884976441297 -50 27056780007702529;14779660607325 -51 270567799951196\
    24;8742592578557 -51 27056779995119617;110642199655193 -52 27056779990925313;969410874393 \
    -47 27056779988828161;23792595279629 -51 27055681175552001;6254400479723 -51 2705568117135\
    8208;20702762558559 -50 27055681171357760;7263840606023 -50 27055681171357697;880994760129\
    9 -50 27055681169260552;11476219961195 -51 27055681169260545;14644634711387 -49 2705568056\
    9475584;-57700134863987 -51 27055680569475136;28102408307607 -51 27055680569475080;-152007\
    41682321 -49 27055680569475073;691980352985 -50 27055680565281280;22510370552003 -51 27055\
    680565280832;1768891757383 -49 27055680565280776;744451752779 -50 27055680565280769;-40261\
    40952279 -51 27055680558989320;-69936066073669 -51 27055680558989313;29017388173457 -51 27\
    055680556892224;-1540451057577 -49 27055680556892161;-2749156777189 -51 27055680554795520;\
    3710027489745 -51 27055680554795072;-1525148298313 -50 27055680554795009;11842149144637 -5\
    1 27055680550600712;24888217021415 -51 27055680550600705;15559257067427 -51 27055680548503\
    616;137548298112825 -52 27055680548503553;72859006881633 -51 27055680546406912;87106351534\
    97 -48 27055680546406464;246023481815 -49 27055680546406401;-1848551090227 -51 27055680498\
    171912;-17008407357401 -51 27055680498171905;2247163106173 -49 27055680479298048;-29435359\
    88113 -50 27055680479297600;34090644927779 -51 27055680479297537;969410874393 -47 27055680\
    477200385;-16997818675497 -51 27055678411509760;5744961814049 -49 27055678411505672;-39837\
    792216143 -51 27055678411505665;14060509472025 -50 27055678409408576;-7994167276923 -50 27\
    055678409408513;5727895454925 -49 27055678403149824;21832785051727 -51 27055678403121152;1\
    544641765493 -47 27055678403117064;-15229262911149 -51 27055678403117057;-14421541074021 -\
    51 27055678401052672;799115103775 -46 27055678401024000;5805795959877 -51 2705567840101996\
    8;-12247132682681 -51 27055678401019905;7746477802449 -50 27055678398923264;170137358153 -\
    49 27055678398922816;153375275411 -46 27055678398922753;34778535077017 -52 270391886332559\
    37;2439730267205 -50 27039188096385032;9927250307831 -50 27039188096385025;15800390743095 \
    -51 27039188087996424;-2055040727809 -51 27039188087996417;812602379101 -47 27039188079607\
    816;39503392175539 -51 27039188079607809;-3716115522515 -50 27039187962167360;290129154475\
    23 -51 27039187962167297;12510121103989 -50 27039187953778752;176683902939 -46 27039187953\
    778696;-22149940661213 -50 27039187953778689;2646965539071 -49 27039187951681544;-40341852\
    71951 -50 27039187951681537;-3380269880033 -50 27039187949584448;30168538423667 -50 270391\
    87949584385;-93942480383 -44 27039187945390144;979650640325 -47 27039187945390088;51193981\
    477995 -51 27039187945390081;2957019635199 -50 27039187943292936;27190028146925 -51 270391\
    87943292929;27074132349781 -51 27039187941195840;27599622126603 -50 27039187941195777;8300\
    52239303 -48 27039187827949576;7826108334069 -51 27039187827949569;-13576592818477 -50 270\
    39187825852424;-22558434758831 -51 27039187825852417;736894439609 -47 27039187821658176;-1\
    8436830427647 -51 27039187821658120;-30556314203849 -51 27039187821658113;7987980115205 -5\
    1 27039187811172360;-9617140387241 -51 27039187811172353;50701374743497 -51 27039187806978\
    112;8908122308937 -50 27039187806978056;50345014691073 -51 27039187806978049;1398028956625\
    9 -51 27039187804880904;17326371715949 -52 27039187804880897;13288278059109 -51 2703918780\
    2783752;-2903978945761 -50 27039187802783745;9329325226325 -51 27039119913779712;464815940\
    18469 -52 27039119913779201;12119822090173 -50 27039119645347840;-33435325137843 -51 27039\
    119645344256;-9281664499113 -49 27039119645343752;45253549390575 -51 27039119645343745;-56\
    72002130575 -51 27039119643247104;13837837531563 -51 27039119643246600;1380238370563 -49 2\
    7039119643246593;74826112931193 -52 27039119636959232;74099389896877 -52 27039119636955648\
    \x3b5453658429897 -50 27039119636955144;7313133770985 -49 27039119636955137;107066454139 -\
    43 27039119511130112;-13010987362713 -51 27039119511126528;-5897538094609 -50 270391195111\
    26080;-25401308919539 -51 27039119511126017;44137997064989 -51 27039119509032960;-51825077\
    24057 -50 27039119509029376;-9467819859927 -50 27039119509028928;19825921395291 -51 270391\
    19509028872;-10602127126661 -50 27039119509028865;-5664994031541 -50 27039119506932224;741\
    2145240369 -50 27039119506931720;-18433777474835 -51 27039119506931713;23475838490117 -51 \
    27039119504835072;3821846618779 -49 27039119504834624;40517709764509 -50 27039119504834561\
    \x3b926199583343 -50 27039119502741504;64737097695755 -51 27039119502737920;7362149492749 \
    -50 27039119502737472;13538634323967 -50 27039119502737416;36022059439919 -51 270391195027\
    37409;96643737982211 -52 27039119500644352;48691397737073 -51 27039119500640768;-151801900\
    47171 -51 27039119500640264;1583213401279 -49 27039119500640257;8142426317063 -50 27039119\
    498547200;42986132919897 -51 27039119498543616;22487338697797 -51 27039119498543168;-11991\
    1732375 -50 27039119498543105;-5965878556451 -50 27039119376908800;-1065240726173 -48 2703\
    9119376908296;20180329556435 -51 27039119376908289;6537445102099 -50 27039119368523776;147\
    60543167689 -51 27039119368520192;2444379234955 -48 27039119368519688;26529118919945 -51 2\
    7039119368519681;4590578004173 -50 27039119364329472;-6084488226133 -48 27039119364325888;\
    -690693718269 -46 27039119364325440;10578264451251 -51 27039119364325384;12546228293915 -5\
    0 27039119364325377;61853427895995 -51 27039119360131584;5577053287537 -50 270391193601310\
    80;1132070802869 -47 27039119360131073;-11288950963907 -51 27039119242691072;1336874706990\
    7 -51 27039119242690624;28489459912591 -50 27039119242690561;5878790533663 -50 27039119234\
    306048;-17202619392275 -50 27039119234302464;23635756989463 -51 27039119234302016;95684939\
    2321 -47 27039119234301960;-31769799605363 -51 27039119234301953;-8935770749565 -51 270391\
    19232208896;-4499227974651 -47 27039119232205312;-16158917028889 -51 27039119232204864;127\
    73639329073 -51 27039119232204808;-15590411773511 -50 27039119232204801;-391535487755 -47 \
    27039119230111744;2228880436217 -51 27039119230108160;4313892028275 -51 27039119230107712;\
    5884919964467 -51 27039119230107649;34959610809539 -51 27039119225913856;559845198279 -51 \
    27039119225913408;1389305036297 -48 27039119225913352;15775947717885 -50 27039119225913345\
    \x3b97348626393983 -52 27039119223816704;-6660312902357 -51 27039119223816200;680706472071\
    3 -51 27039119223816193;246023481815 -49 27039119221719552;3787903649279 -50 2703911922171\
    9104;64784894243345 -51 27039119221719041;2567952644649 -49 27039119108476928;-27294195684\
    19 -50 27039119108473344;6703622685747 -51 27039119108472840;-13997969407707 -50 270391191\
    08472833;7819187113385 -50 27039119106379776;4267875799295 -50 27039119106376192;-34496336\
    1357 -45 27039119106375688;-1410488334029 -50 27039119106375681;14677780014865 -50 2703911\
    9102185472;-2817528280255 -49 27039119102181888;44965014814669 -51 27039119102181440;-1580\
    4240162243 -51 27039119102181384;-4325871366437 -50 27039119102181377;2150177901261 -48 27\
    039119100088320;17543763644515 -51 27039119100084736;-25261076714583 -50 27039119100084232\
    \x3b15451208003727 -50 27039119100084225;-26648373051299 -51 27039119095894016;2941077190\
    9 -44 27039119095890432;1029835494503 -49 27039119095889984;-6596861086061 -51 27039119095\
    889928;-2273135339171 -50 27039119095889921;9672156958497 -50 27039119091699712;1585605462\
    1307 -51 27039119091696128;-22480579876937 -51 27039119091695624;2862517010617 -50 2703911\
    9091695617;-1817536585457 -47 27039119087505408;-24719134831013 -51 27039119087501824;-358\
    8338870575 -51 27039119087501376;-424515749027 -48 27039119087501320;25703723954361 -51 27\
    039119087501313;-8753244053515 -51 27039119085404672;17836709747081 -51 27039119085404168;\
    17802891120433 -52 27039119085404161;52965377403965 -51 27039119083311104;159797156327537 \
    -52 27039119083307520;8806833494929 -51 27039119083307016;814992015917 -49 270391190833070\
    09;24142529695919 -51 27039115549605889;-5157555347133 -49 27039115079844352;1001439778962\
    5 -50 27039115079843848;5250537414901 -51 27039115079843841;-560257990441 -51 270391150756\
    49600;4339565963887 -49 27039115075649537;-462753008179 -50 27039115073552896;-20960772895\
    17 -51 27039115073552392;5019677727877 -52 27039115073552385;7916275785465 -49 27039115065\
    164288;19444974349957 -51 27039115065163784;16816255102577 -51 27039115065163777;453468574\
    3069 -51 27039114945626176;-10641263713701 -51 27039114945626120;30192098929951 -51 270391\
    14945626113;7561528883885 -50 27039114939338752;-35420246095495 -51 27039114939335168;5507\
    064909129 -51 27039114939334720;-6219686832341 -50 27039114939334664;30136144081509 -51 27\
    039114939334657;3734801066741 -51 27039114937237512;-3909190547411 -50 27039114937237505;-\
    9406479461099 -51 27039114930978816;36925406747585 -51 27039114930946560;14881844780271 -5\
    1 27039114930946112;23350882024315 -51 27039114930946056;10657991677815 -50 27039114930946\
    049;9707839772029 -50 27039114928881664;123899908573219 -52 27039114928849408;-18720168435\
    99 -50 27039114928848904;1349013220741 -48 27039114928848897;-8991939348621 -51 2703911492\
    6751808;30782922086341 -51 27039114926751745;1188939980903 -49 27039114813505544;-38483259\
    48671 -50 27039114813505537;-563216737653 -47 27039114811412480;7342602947055 -51 27039114\
    811408896;-1530087154941 -48 27039114811408392;894193660429 -49 27039114811408385;56001128\
    5923 -47 27039114807218176;30390456808321 -50 27039114807214592;-3016128030871 -51 2703911\
    4807214144;17524457732533 -51 27039114807214081;-3136316029077 -50 27039114796761088;13837\
    537489525 -50 27039114796728832;-12428196747335 -51 27039114796728328;9153183079309 -50 27\
    039114796728321;-8684369776995 -51 27039114792566784;-3143502835451 -49 27039114792534528;\
    3101911553907 -49 27039114792534080;541747105409 -50 27039114792534024;308074422109 -51 27\
    039114792534017;39870868996579 -52 27039114788340224;-7299991247083 -51 27039114788339720;\
    -27870991909 -48 27039114788339713;1796516570765 -50 27036989542891584;-3836401701903 -49 \
    27036989542891521;3428239357947 -51 27036989540794432;-9908616083975 -51 27036989540794376\
    \x3b-249478510667 -48 27036989540794369;-4959505527679 -51 27036989406577152;715880371459\
    1 -51 27036989406576704;408936115043 -46 27036989406576648;1581829813027 -47 2703698940657\
    6641;58842713304605 -51 27036989402382400;5191048075349 -51 27036989402382337;218983898835\
    1 -51 27036989006021120;1977422872367 -49 27036989006020616;1076550404221 -47 270369890060\
    20609;-4736823164731 -51 27036989003923968;192569236771 -48 27036989003923520;454985948201\
    9 -49 27036989003923464;304814387377 -47 27036989003923457;-49628642685315 -51 27036988999\
    729664;197650606395 -45 27036988999729216;-68814264866075 -51 27036988999729160;-657017757\
    2521 -51 27036988999729153;-11418740930593 -51 27036988997632064;-35623786684599 -51 27036\
    988997632001;1630129423017 -51 27036988995535360;-10355607125387 -50 27036988995534856;141\
    20546235027 -51 27036988995534849;7035694824905 -50 27036988989243456;27474032894903 -50 2\
    7036988989243393;32605355437879 -51 27036988987146752;24456316423119 -50 27036988987146248\
    \x3b18623197421055 -51 27036988987146241;-7442696951911 -51 27036988871803392;-10411617335\
    489 -51 27036988871802944;2479529862147 -51 27036988871802888;3702137183701 -48 2703698887\
    1802881;2325638578825 -49 27036988869706240;-3898097801479 -51 27036988869705792;163844187\
    06151 -49 27036988869705736;55734971085479 -51 27036988869705729;9352918265129 -49 2703698\
    8865511936;63488096588733 -51 27036988865511488;31191628554069 -50 27036988865511432;-1219\
    4928534493 -51 27036988865511425;8457192310687 -50 27036988863414784;-30294084584207 -51 2\
    7036988863414336;-7730150986157 -49 27036988863414280;2110397864607 -48 27036988863414273;\
    5716017666335 -51 27036988861317632;-25383148015005 -50 27036988861317184;-26874204650649 \
    -51 27036988861317128;-319406285161 -44 27036988861317121;22973093284945 -51 2703698885922\
    0032;-83195552847233 -51 27036988859219969;-12440698433957 -50 27036988857123328;840440248\
    1959 -50 27036988857122880;315418420827 -50 27036988857122824;3461735623571 -51 2703698885\
    7122817;10433398416721 -51 27036988855026176;-22102054821259 -51 27036988855025728;1240956\
    4749013 -49 27036988855025672;-39952665646327 -51 27036988855025665;-5351235816843 -50 270\
    36988852929024;9817781276015 -51 27036988852928576;57442448858673 -51 27036988852928520;10\
    98476661249 -45 27036988852928513;7209749096469 -51 27036988850831424;23070277224463 -51 2\
    7036988850831361;26232485784051 -51 27036988848734720;1388549567809 -51 27036988848734272;\
    402766967561 -44 27036988848734216;-12995495993949 -51 27036988848734209;-201725658007 -5\
    1 27036988802597376;-5057056377329 -49 27036988802596928;22883713827835 -51 27036988802596\
    872;-23187858989153 -50 27036988802596865;-28266244820721 -51 27036988798402624;8305873912\
    9 -50 27036988798402561;-4877929492587 -49 27036988785820160;24281118999427 -51 2703698878\
    5819712;36516467360547 -51 27036988785819656;580273888289 -49 27036988785819649;2747596350\
    3399 -50 27036988781625856;24904844673681 -51 27036988781625408;6298642005423 -51 27036988\
    781625352;-558425969605 -48 27036988781625345;13288278059109 -51 27036988779528256;-406097\
    649931 -45 27036988779528193;-7994167276923 -50 27036987395411968;398374207363 -45 2703698\
    7395407936;36146748905777 -51 27036987395407873;8336570645711 -50 27036987393314816;526621\
    787207 -46 27036987393310784;6551985667703 -51 27036987393310728;-130573629437 -45 2703698\
    7393310721;-2094274085697 -48 27036987259097088;-8430937023619 -50 27036987259093504;-1471\
    5774410903 -50 27036987259093056;-3048522044963 -50 27036987259093000;38955663771 -46 2703\
    6987259092993;153375275411 -46 27036987254902784;-1779363307167 -48 27036987254898752;3878\
    463127041 -50 27036987254898689;-14980853553119 -51 27036986858569728;-15590297669935 -50 \
    27036986858541056;9917028581321 -51 27036986858537472;-1859348544057 -51 27036986858536968\
    \x3b17554940737703 -50 27036986858536961;505373226723 -47 27036986856472576;-984174870915\
    3 -51 27036986856443904;59990689229 -48 27036986856440320;-1009961055285 -48 2703698685643\
    9872;-515628046885 -50 27036986856439816;-8041571907721 -50 27036986856439809;181753322152\
    05 -51 27036986852278272;-23465555530347 -50 27036986852249600;-25123055074373 -51 2703698\
    6852246016;7132398075273 -50 27036986852245568;-21351174305495 -51 27036986852245512;-1856\
    5647680375 -51 27036986852245505;32048907884045 -51 27036986850152448;2823747636055 -50 27\
    036986850148416;2046726102761 -50 27036986850148353;-4217620105901 -50 27036986848055296;1\
    2129348635883 -51 27036986848051712;7249800985177 -51 27036986848051208;-147639392819 -50 \
    27036986848051201;-4414150668225 -51 27036986841792512;3014765739713 -49 27036986841763840\
    \x3b368511105989 -47 27036986841759808"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 13824).take 501) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows).drop 0).take 501 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 501 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 625
    (certificateNumeral% "412427247679374634996317709894034076080736499462739919252359197266716\
    8057286933954343691286716928206064483249757845723988685514013052055487772635070623129962\
    4869025166403019239653221435142632442807491994039341787364477304469623410338895592000791\
    6000603219722576835615463104618751346883247903540899722122581")
    (EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.take 124)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 13824).take 501) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2044139597763 -49 27036986841759745;3\
    848569966217 -50 27036986839695360;2153174842971 -51 27036986839666688;102488101227 -50 27\
    036986839663104;65030665091827 -51 27036986839662600;17197073063795 -51 27036986839662593;\
    1463158436219 -50 27036986724352000;-5933152894577 -49 27036986724323328;3952644795699 -4\
    9 27036986724319744;-2274203198049 -51 27036986724319296;17830425806427 -51 27036986724319\
    240;-4988299867901 -50 27036986724319233;2884976852883 -49 27036986722254848;-169109481572\
    9 -51 27036986722226176;3014845928657 -50 27036986722222592;-1588568810751 -51 27036986722\
    222144;41266968481913 -51 27036986722222088;30835500994109 -51 27036986722222081;581847225\
    2275 -50 27036986718060544;-8371961584983 -51 27036986718031872;15444225692797 -51 2703698\
    6718028288;79242091275 -43 27036986718027840;3105350537631 -51 27036986718027784;-15405058\
    703883 -51 27036986718027777;926526547745 -47 27036986715963392;658496833729 -51 270369867\
    15934720;10204820611233 -51 27036986715931136;-50361175806115 -51 27036986715930688;-10175\
    492387085 -51 27036986715930632;-8946671261575 -50 27036986715930625;2201198881989 -50 270\
    36986713866240;7131550594153 -49 27036986713837568;-5368879828641 -51 27036986713833984;-7\
    028956279905 -51 27036986713833536;-10648781475907 -49 27036986713833480;-11998162515705 -\
    51 27036986713833473;718395274739 -47 27036986711740416;-6322959460451 -51 270369867117363\
    84;-41176937015955 -51 27036986711736321;-1435281779925 -51 27036986709643264;-62339026320\
    1 -48 27036986709639680;149687791455 -45 27036986709639232;3541812321335 -49 2703698670963\
    9176;2696719758785 -50 27036986709639169;6947009794211 -50 27036986707574784;1100842430967\
    9 -51 27036986707546112;2057503788353 -50 27036986707542528;3830868298503 -50 270369867075\
    42080;35031718186755 -51 27036986707542024;34156043882759 -51 27036986707542017;4444616038\
    223 -51 27036986705477632;36960431554355 -50 27036986705448960;-13914187768589 -51 2703698\
    6705445376;-649795861587 -46 27036986705444928;-1900542504035 -49 27036986705444872;-57657\
    8093441 -46 27036986705444865;39340459731989 -51 27036986703380480;-5459041511289 -50 2703\
    6986703351808;-2599881202085 -51 27036986703347776;-2439948550817 -49 27036986703347713;75\
    5815714567 -48 27036986701283328;1458328312181 -51 27036986701254656;383529397087 -45 2703\
    6986701251072;8695152232727 -50 27036986701250624;18187721604091 -51 27036986701250568;563\
    6449580763 -50 27036986701250561;201450032485 -50 27036852171047424;-305495055349 -51 2703\
    6852171046920;3741282956867 -50 27036852171046913;-4277612756505 -49 27036851902615552;198\
    25921395291 -51 27036851902611968;11665702738771 -51 27036851902611520;2013491428843 -50 2\
    7036851902611464;21197817700567 -51 27036851902611457;-8106242348335 -50 27036851900514312\
    \x3b5536494574765 -51 27036851900514305;367868562023 -49 27036851894222912;34030997650387 \
    -51 27036851894222856;-4438542320259 -50 27036851894222849;38998339748717 -51 270368518355\
    06688;4329454738241 -51 27036851835503104;1006565077849 -48 27036851835502656;-13122564522\
    539 -50 27036851835502600;4672060128147 -50 27036851835502593;7412145240369 -50 2703685183\
    3409536;-11014266019237 -51 27036851833405952;5100338196897 -51 27036851833405504;-8250294\
    766033 -51 27036851833405448;4180388062239 -49 27036851833405441;-9049908790105 -51 270368\
    51829211648;-15148246183255 -51 27036851829211144;12849979022361 -51 27036851829211137;-17\
    202172755011 -51 27036851827118080;13538634323967 -50 27036851827114496;-8284222735771 -5\
    1 27036851827114048;264471618479 -49 27036851827113992;-14010375465761 -50 270368518271139\
    85;15367593477705 -51 27036851825020928;5453658429897 -50 27036851825017344;372534671425 -\
    47 27036851825016896;19460226118957 -50 27036851825016840;3459025464399 -51 27036851825016\
    833;-3531147698785 -49 27036851701285376;3487927580687 -49 27036851701284872;-142602760690\
    55 -51 27036851701284865;13038642655581 -51 27036851692900352;-15180190047171 -51 27036851\
    692896768;7845216979137 -49 27036851692896320;-1101042107907 -48 27036851692896264;-290852\
    248451 -47 27036851692896257;30699295658607 -51 27036851690803200;7362149492749 -50 270368\
    51690799616;3759872179851 -47 27036851690799168;-681325269897 -47 27036851690799112;305347\
    6399831 -48 27036851690799105;22487338697797 -51 27036851686605312;185317202715 -46 270368\
    51686604808;1478856389915 -49 27036851634176512;626973578353 -47 27036851634176008;-418202\
    8430085 -51 27036851634176001;782988094363 -51 27036851625787456;-2051683651939 -49 270368\
    51625787400;28910515764175 -51 27036851625787393;30456353411071 -51 27036851623694336;1952\
    9825625267 -51 27036851623690752;-2699765640601 -48 27036851623690304;24533730185991 -51 2\
    7036851623690248;13714953942823 -51 27036851623690241;-1943832305961 -50 27036851619496448\
    \x3b-112509076923571 -51 27036851619495944;2476723204439 -50 27036851619495937;1683603108\
    1 -43 27036851617398792;3108836407235 -50 27036851617398785;19154850279461 -51 27036851499\
    962368;-5171528842343 -50 27036851499958784;1327215590711 -46 27036851499958336;6579483852\
    437 -49 27036851499958280;6674892564921 -49 27036851499958273;10578264451251 -51 270368514\
    97865216;-1690530151663 -50 27036851497861632;-3209856673425 -51 27036851497861184;6595789\
    620263 -48 27036851497861128;-2297244764915 -49 27036851497861121;1904863708153 -51 270368\
    51493670912;12564594377857 -51 27036851493667328;47343840356817 -51 27036851493666880;1790\
    543169877 -51 27036851493666824;-2177122611231 -47 27036851493666817;4025601671927 -49 270\
    36851491573760;-15804240162243 -51 27036851491570176;38367034916069 -51 27036851491569728;\
    -26629977919709 -50 27036851491569672;1037940543153 -46 27036851491569665;-76651241598287 \
    -51 27036851489476608;-21113333533325 -51 27036851489473024;-13279286351453 -50 2703685148\
    9472576;27397978708571 -51 27036851489472520;-5659743878847 -50 27036851489472513;48560332\
    643 -49 27036851485282304;1910696626901 -51 27036851485278720;11761940712837 -51 270368514\
    85278272;-10270197821417 -51 27036851485278216;-8721651491895 -50 27036851485278209;213214\
    8135337 -50 27036851483185152;42934847159759 -51 27036851483181568;11982567834819 -51 2703\
    6851483181120;6330470287819 -49 27036851483181064;114594509567 -43 27036851483181057;13554\
    44717335 -51 27036851481084416;-9887886677959 -51 27036851481083912;2782335155227 -49 2703\
    6851481083905;13421036368723 -50 27036851478990848;-371083284015 -50 27036851478987264;209\
    77807865515 -51 27036851478986816;2994037148183 -50 27036851478986760;24354858452503 -51 2\
    7036851478986753;-8499337353649 -51 27036851365744640;-18870028432873 -50 2703685136574105\
    6;-70327045578191 -51 27036851365740608;-7326804656007 -50 27036851365740552;133584447722\
    3 -48 27036851365740545;-16158917028889 -51 27036851363647488;-2190091275853 -49 270368513\
    63643904;-739949604435 -50 27036851363643456;-28409035511171 -51 27036851363643400;-626740\
    4120117 -50 27036851363643393;3188563858783 -49 27036851359453184;11272976738605 -49 27036\
    851359449600;-5109869745261 -48 27036851359449152;-1861611238877 -50 27036851359449096;-23\
    052400628377 -51 27036851359449089;9885309283699 -51 27036851357356032;-6596861086061 -51 \
    27036851357352448;37159894248587 -51 27036851357352000;15979388448209 -51 2703685135735194\
    4;12975520205847 -51 27036851357351937;292783026853 -45 27036851355258880;-25261076714583 \
    -50 27036851355255296;843544819547 -45 27036851355254848;-16955209886955 -51 2703685135525\
    4792;4908409501329 -50 27036851355254785;7482406901663 -51 27036851351064576;102983549450\
    3 -49 27036851351060992;-5522087257711 -50 27036851351060544;-16107061737417 -51 270368513\
    51060488;5986942166985 -51 27036851351060481;-11224641561501 -50 27036851348967424;-364750\
    5155473 -50 27036851348963840;7703941273191 -51 27036851348963392;4244595272363 -49 270368\
    51348963336;-62920380249 -50 27036851348963329;669505570619 -47 27036851346870272;-1473494\
    6817171 -51 27036851346866688;-2890149641171 -49 27036851346866240;7757181618639 -51 27036\
    851346866184;32738589024999 -51 27036851346866177;9450828939229 -51 27036851344773120;1591\
    5006403629 -51 27036851344769536;35740814907287 -51 27036851344769088;-38479798511853 -51 \
    27036851344769032;44041717484117 -51 27036851344769025;-6771946289293 -51 2703685134267238\
    4;11954967868529 -51 27036851342671880;-18034788228743 -51 27036851342671873;183386947594\
    5 -48 27036851340578816;8806833494929 -51 27036851340575232;15944463474039 -49 27036851340\
    574784;-3940846707499 -51 27036851340574728;-552505858821 -48 27036851340574721;-145223647\
    12453 -51 27036847808970816;3158183532327 -51 27036847808970753;5823625741841 -50 27036847\
    806906368;15218716560905 -51 27036847806874112;2901495487307 -49 27036847806873664;-566313\
    274557 -50 27036847806873608;-10440082880283 -51 27036847672688640;-8096553234211 -50 2703\
    6847672656384;490772323969 -47 27036847672655936;1955491151295 -50 27036847672655880;-2923\
    15363287 -50 27036847668461632;-19536166349877 -51 27036847339212800;-3566973798971 -51 27\
    036847339209216;-2275138726951 -48 27036847339208768;9004997259629 -49 27036847339208712;-\
    11449402979221 -51 27036847339208705;2092658692541 -48 27036847337144320;12624147116683 -5\
    0 27036847337112064;4401417480189 -50 27036847337111616;-530503963117 -45 2703684733711156\
    0;-6455395167523 -51 27036847337111553;-9855842782255 -51 27036847332950016;4651246769237 \
    -50 27036847332921344;-13747010555867 -50 27036847332917760;2373874314567 -48 270368473329\
    17312;-486921285881 -50 27036847332917256;-1483461022039 -48 27036847332917249;-3310812064\
    05 -49 27036847328727040;-21044420262983 -50 27036847328723008;-18930597920791 -51 2703684\
    7328722945;14965616936447 -51 27036847322464256;-3143265287443 -51 27036847322432000;17197\
    073063795 -51 27036847322431552;29529701260049 -51 27036847322431496;7743013804033 -51 270\
    36847322431489;-9256638864309 -51 27036847272103936;2987510560351 -49 27036847272100352;-5\
    686451383191 -51 27036847272099904;-7764071814713 -50 27036847272099848;5522330222587 -51 \
    27036847272099841;-11100566789683 -51 27036847270035456;39248022364407 -51 270368472700032\
    00;5345898341889 -50 27036847270002752;16602089625229 -51 27036847270002696;224412005187 -\
    51 27036847270002689;984956449021 -51 27036847265841152;-2174656500977 -50 270368472658124\
    80;-31224916012999 -51 27036847265808896;-2451351182437 -49 27036847265808448;123417576583\
    21 -51 27036847265808392;-322663232591 -50 27036847265808385;-1310866366879 -47 2703684726\
    3715328;272137433443 -48 27036847263711296;-17594949654289 -50 27036847263711233;-12901137\
    837529 -51 27036847261618176;-3963685929709 -50 27036847261614592;-545868213813 -47 270368\
    47261614144;21717442198185 -51 27036847261614088;849804833483 -49 27036847261614081;-22648\
    42339483 -51 27036847255355392;9017937134427 -51 27036847255326720;-8548759918695 -50 2703\
    6847255323136;-3371548052597 -49 27036847255322688;-15936547373155 -51 27036847255322632;8\
    46499411661 -46 27036847255322625;854082636235 -47 27036847253229568;11855455873395 -50 27\
    036847253225984;-4725529389093 -50 27036847253225536;3494717335705 -50 27036847253225480;-\
    1754344294613 -49 27036847253225473;-11609966069007 -50 27036847204995072;-2877198678253 -\
    49 27036847204991488;9226837004709 -51 27036847204991040;-1125124527585 -48 27036847204990\
    977;2939243159923 -50 27036847202926592;17180181399701 -51 27036847202894336;214024274258\
    9 -50 27036847202893888;-14831986863703 -51 27036847202893832;-3168627873623 -49 270368472\
    02893825;3406961318185 -51 27036847198703616;-4636466784155 -48 27036847198700032;17854194\
    620779 -50 27036847198699584;13113819969959 -51 27036847198699521;-10919953427529 -51 2703\
    6847196635136;-5166696743025 -50 27036847196606464;-11540327490319 -50 27036847196602880;1\
    4993471298031 -50 27036847196602432;-5207156448357 -49 27036847196602376;-7726026751373 -4\
    9 27036847196602369;-5950205929153 -51 27036847194537984;190498338097 -51 2703684719450931\
    2;-19821737354085 -50 27036847194505728;-9138912731883 -50 27036847194505280;1301825486238\
    1 -51 27036847194505224;-51228342491873 -51 27036847194505217;-1920632401439 -48 270368471\
    90315008;-4014600249205 -50 27036847190310976;-8072418354639 -50 27036847190310913;1303242\
    0101003 -51 27036847188246528;12584559148069 -50 27036847188217856;4215352627547 -48 27036\
    847188214272;3215061256747 -49 27036847188213824;2368094316093 -51 27036847188213768;34627\
    317090755 -51 27036847188213761;-1250819216789 -49 27036847186149376;-1844860332163 -49 27\
    036847186120704;35049963228353 -51 27036847186117120;18191757800309 -51 27036847186116672;\
    14567237378669 -51 27036847186116616;2726502699995 -50 27036847186116609;20131134363657 -5\
    1 27036847184023552;5293769467319 -51 27036847184019968;47020460508713 -51 270368471840195\
    20;7674759926471 -51 27036847184019457;-6484756958209 -49 27036847068708864;9244807858077 \
    -50 27036847068676608;-24762499707 -40 27036847068676160;1120109157461 -49 270368470686761\
    04;2399018308159 -48 27036847068676097;295005304733 -48 27036847064485888;-1181253640533 -\
    48 27036847064481856;1185008572439 -48 27036847064481793;-1341640644707 -50 27036847054028\
    800;3025662615147 -50 27036847054000128;5406381254173 -51 27036847053996544;8354154997139 \
    -49 27036847053996096;-364522783663 -51 27036847053996040;16055554612811 -50 2703684705399\
    6033;-6319638198135 -50 27036847051931648;-4605322163257 -51 27036847051902976;12300542631\
    321 -50 27036847051899392;-15498874319919 -51 27036847051898944;-22403917329753 -51 270368\
    47051898888;-1657701459399 -48 27036847051898881;13494078532791 -51 27036847049834496;-654\
    81676449 -49 27036847049805824;8853451918813 -50 27036847049802240;1128687883683 -50 27036\
    847049801792;4967912501941 -51 27036847049801736;13381576598061 -51 27036847049801729;4251\
    766107243 -50 27036847045611520;12337538200093 -50 27036847045607488;-15361197858081 -51 2\
    7036847045607425;8701266245279 -51 27036845181239360;746364853879 -46 27036845181239297;55\
    84998800523 -51 27036845174947841;-768573353253 -49 27036845055410177;-11137216121671 -51 \
    27036845047025664;9030027876789 -51 27036845047021632;2366530264387 -49 27036845047021569;\
    783432648087 -48 27036845042831360;-23720233782797 -51 27036845042827328;1759039654131 -4\
    9 27036845040762880;-925104913331 -49 27036845040734208;9761850502529 -51 2703684504073062\
    4;-3695315451715 -48 27036845040730113;555642635965 -51 27036845038665728;3515723044323 -4\
    9 27036845038633472;-327042762075 -45 27036845038632961;8437250357809 -51 2703684503653990\
    4;15552337834447 -51 27036845036535809;-7139213763773 -49 27036783109734912;1457069384798\
    3 -51 27036783109734408;12849979022361 -51 27036783109734401;-99095580369 -47 270367831076\
    41344;-1250652583511 -51 27036783107637312;-52336362139 -44 27036783107637249;374128295686\
    7 -50 27036783105540608;853343148581 -46 27036783105540104;6917689712077 -50 2703678310554\
    0097;16125302990147 -51 27036782644170752;-7925925332079 -51 27036782644167168;-2427040506\
    8189 -51 27036782644166720;5503298777525 -51 27036782644166664;2747007200845 -49 270367826\
    44166657;9379845288617 -50 27036782639976448;13851669111025 -51 27036782639972416;-2149218\
    531905 -51 27036782639972353;-5198874486123 -51 27036782635782144;16969213891767 -51 27036\
    782635778560;-899993701439 -46 27036782635778112;-13040587190905 -51 27036782635778056;813\
    36609529 -48 27036782635778049;1877821004191 -48 27036782627389952;20326757588361 -50 2703\
    6782627389448;1519417858627 -49 27036782627389441;61206144426901 -51 27036782623195648;223\
    13000655187 -51 27036782623195144;16669820119495 -51 27036782623195137;3046710789133 -50 2\
    7036782621102080;25618365577787 -51 27036782621098048;10540840458885 -51 27036782621097985\
    \x3b-2064285886777 -49 27035890031263745;-7603142302155 -51 27035890029166600;-55610696637\
    9 -50 27035889360175616;-2213891242107 -51 27035889360175112;8260165005191 -50 27035889360\
    175105;-5436945696109 -50 27035889358078464;22856744500237 -51 27035889358077960;-61608495\
    41301 -51 27035889351786504;-134090947787 -51 27035889351786497;19145285278791 -51 2703588\
    9347592256;-18306740600211 -51 27035889347592193;2300694577515 -51 27035889345495552;36950\
    982057607 -51 27035889345495048;6942499812597 -51 27035889343397896;-21311749270083 -51 27\
    035889343397889;-143892961883 -49 27035889339203648;36501103813725 -51 27035889339203585;1\
    190451322703 -49 27035889337106944;13374757504463 -51 27035889337106440;799964840893 -51 2\
    7035889290969096;-8011865613681 -51 27035889290969089;10528426703885 -51 27035889269998080\
    \x3b-31312849034593 -51 27035889269997576;-9574767664477 -51 27035889269997569;-1009114585\
    2031 -50 27035889267900417;717543754809 -50 27035887883780097;4828683497007 -50 2703588788\
    1687040;-1082134347003 -48 27035887881682952;-4254896215289 -51 27035887212724224;13127416\
    75533 -51 27035887212695552;493428248119 -48 27035887212691968;9616132289969 -50 270358872\
    12691464;13472334472413 -51 27035887212691457;-3174135793471 -51 27035887210627072;2790138\
    7559 -46 27035887210598400;-8158433154439 -51 27035887210594816;4646971439001 -50 27035887\
    210594312;947561006839 -49 27035887204306944;1714276593651 -49 27035887204302856;-19158825\
    42927 -50 27035887204302849;6107795368455 -49 27035887200112640;4659147319435 -50 27035887\
    200108608;-14838272957741 -50 27035887200108545;-6999695274203 -51 27035887198015488;21202\
    98919077 -51 27035887198011904;-4411029726909 -50 27035887198011400"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "28338648378127 -51 270\
    35887195947008;12955137934917 -52 27035887195918336;22150269505259 -51 27035887195914248;-\
    1328711842101 -48 27035887195914241;20316601153 -51 27035887191752704;-10699498507861 -51 \
    27035887191724032;-2738098681917 -49 27035887191720000;12399872044239 -51 2703588719171993\
    7;51366212735137 -52 27035887189655552;75970472493393 -52 27035887189626880;-292403241746\
    7 -49 27035887189623296;12988992904057 -51 27035887189622792;39531373594331 -52 2703479038\
    1224448;1225185796167 -47 27034790381223937;1706378421103 -51 27034790379126785;-678699143\
    969 -48 27034790043582528;29110345410497 -51 27034790043582465;4911250870257 -51 270347900\
    41485320;-1645803209091 -50 27034790041485313;63382316208199 -52 27034790033096712;4376767\
    8686519 -51 27034790033096705;-1451215601071 -50 27034789848547336;-4375156213017 -49 2703\
    4789848547329;5946618574035 -50 27034789842256384;17871038128791 -50 27034789842255873;385\
    7696822147 -50 27034789840159232;-9122184152617 -51 27034789840158728;7046925741447 -49 27\
    034789840158721;3054876583403 -50 27034789835964480;870349557355 -51 27034789835964424;-49\
    88790167231 -49 27034789835964417;859128913113 -49 27034789833867776;-3140534723023 -51 27\
    034789833867265;-1159749377689 -48 27034789831770624;7974070901619 -51 27034789831770120;2\
    9365279984037 -51 27034789831770113;-14872699362233 -51 27034789827575872;23697168719945 -\
    50 27034789827575816;29120322400219 -51 27034789827575809;4515152135101 -48 27034789825479\
    168;110540862672675 -52 27034789825478657;1371891783863 -50 27034789775147072;-88237624255\
    1 -49 27034789775147009;-26863642150133 -51 27034789764661256;10952165805453 -51 270347897\
    64661249"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 14325).take 441) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows).drop 501).take 441 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 501 441 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 730
    (certificateNumeral% "107861030898761257149002750586612046228072081539674973283420993319456\
    0369505986701466095930356067227409193260484232436275500346710297792454183274768501407710\
    8542438277708029239838041272883177066747231625356889860012094656533706381378975709588472\
    2800467300676145957629872021284255616915437521668194447044989526")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 124).take 289)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 14325).take 441) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2632737623369 -51 27034789758370304;2\
    221801589399 -48 27034789758369800;27342525855487 -51 27034789758369793;4379470639869 -48 \
    27034789756272648;26547394082605 -52 27034789756272641;-8238654367281 -51 2703478823374438\
    4;-7969340102595 -51 27034788233740289;9329325226325 -51 27034788231647232;-989750241627 -\
    51 27034788231643137;10950999816869 -51 27034787896131584;-10749662552497 -51 270347878961\
    02912;-1335054448787 -51 27034787896098817;481785064197 -49 27034787894001665;327817936033\
    1 -51 27034787885613057;-582842927781 -47 27034787701096448;-13755919382033 -51 2703478770\
    1067776;2270142019329 -50 27034787701063681;3517219356493 -49 27034787694804992;-613550521\
    6027 -50 27034787694776320;-39195676540969 -51 27034787694772225;965733711377 -50 27034787\
    692707840;39389792761215 -51 27034787692679168;-4699119960235 -51 27034787692675073;294865\
    7146625 -51 27034787688484864;-4086244683 -40 27034787688480769;8948157278071 -51 27034787\
    686387712;-8611906096539 -51 27034787686383617;26652073627631 -51 27034787684319232;129462\
    35888697 -51 27034787684290560;1230044061327 -48 27034787684286465;14006794151077 -51 2703\
    4787680124928;-4959595456087 -50 27034787680096256;4637535087835 -48 27034787680092161;-16\
    6880321059 -48 27034787678027776;15754956479351 -50 27034787677999104;-6211059793131 -51 2\
    7034787677995009;1997198137095 -50 27034515574624256;6674537459507 -52 27034515574620168;-\
    20543825142553 -51 27034515574620161;28035973945919 -51 27034515570429952;2619734091763 -4\
    8 27034515570425864;-1186447008491 -51 27034515570425857;19968220258271 -51 27034515503321\
    088;-2693031307881 -51 27034515503317504;-2273336262551 -48 27034515503317000;279343992076\
    59 -51 27034515503316993;3873958373767 -51 27034515501223936;-156368459913 -47 27034515501\
    219848;7665838714359 -50 27034515501219841;-18222670864703 -51 27034515436212224;-82878119\
    7219 -51 27034515436208640;1587869649019 -51 27034515436208136;19775829134157 -50 27034515\
    436208129;15619318777639 -51 27034515434115072;-2280065884043 -50 27034515434111040;-33789\
    47683961 -50 27034515434110984;7907452531075 -50 27034515434110977;5382054969811 -50 27034\
    515432013888;52905785889839 -52 27034515432013832;4681195933181 -51 27034515432013825;-991\
    7429262069 -49 27034515239079936;-291274069175 -48 27034515239075904;-81729183874781 -51 2\
    7034515239075848;-15071189380157 -51 27034515239075841;-13474068171687 -50 270345152348856\
    32;-3232773652125 -49 27034515234882048;41434153136595 -51 27034515234881544;298098733204\
    5 -50 27034515234881537;26948840655851 -51 27034515232788480;-993094959865 -50 27034515232\
    784896;-8286621893291 -51 27034515232784392;-7965207955135 -51 27034515232784385;158324310\
    26755 -51 27034515230691328;-1885084511457 -49 27034515230687744;14991773648921 -51 270345\
    15230687296;46357378104597 -51 27034515230687240;32092498208627 -51 27034515230687233;6917\
    147996527 -49 27034515226497024;-4318630596357 -51 27034515226492992;33697020325313 -52 27\
    034515226492936;1870084117565 -51 27034515226492929;32387075741879 -50 27034515224399872;5\
    984352475823 -50 27034515224396288;31593282154575 -51 27034515224395784;7568751144365 -51 \
    27034515224395777;-15532071930473 -51 27034515167776768;-4826774711865 -50 270345151677731\
    84;2738617153303 -49 27034515167772680;32255001465337 -51 27034515167772673;-3232946560236\
    3 -51 27034515165679616;5241842533641 -51 27034515165675584;-16992879166487 -51 2703451516\
    5675528;24713103756223 -51 27034515165675521;-16651722750399 -51 27034515163578432;2929983\
    23711 -49 27034515163578376;-1831096439145 -50 27034515163578369;9488080637185 -50 2703451\
    5157291008;-11205514214183 -51 27034515157287424;-18714128226613 -50 27034515157286976;-83\
    91042361779 -49 27034515157286920;8561681154509 -49 27034515157286913;4051508400799 -49 27\
    034515155189824;31599274224419 -51 27034515155189768;46080967932277 -51 27034515155189761;\
    -23683383002893 -51 27034515100667904;2335694437309 -48 27034515100663816;4991032248361 -5\
    0 27034515100663809;-20693192535197 -51 27034515098570752;1795685130663 -51 27034515098566\
    720;-1999398441047 -50 27034515098566664;-261096103247 -47 27034515098566657;-72997522645\
    9 -51 27034515096473600;-8963352625437 -51 27034515096469568;-294582850055 -47 27034515096\
    469512;4511852772209 -51 27034515096469505;-64356694274191 -51 27034515090182144;718510287\
    2617 -51 27034515090178560;-4530541118313 -51 27034515090178112;-73752759707609 -51 270345\
    15090178056;-76533353447797 -51 27034515090178049;-801510297695 -50 27034515088084992;6498\
    210919405 -51 27034515088080960;21656579459779 -50 27034515088080904;20325070599177 -51 27\
    034515088080897;19603717372263 -51 27034515085987840;117919867098845 -52 27034515085983752\
    \x3b14011201419211 -51 27034515085983745;-14090674278845 -51 27034514970644480;57783202825\
    57 -50 27034514970640448;-33102351291647 -51 27034514970640392;25012208104715 -50 27034514\
    970640385;-7565318090461 -51 27034514966450176;-20708627638675 -51 27034514966446592;48086\
    390683719 -51 27034514966446088;12233388493357 -50 27034514966446081;10864149279441 -50 27\
    034514964353024;1611073446691 -51 27034514964349440;9089303173565 -51 27034514964348936;11\
    167218538789 -51 27034514964348929;-19222626693831 -51 27034514962255872;-351749615317 -5\
    1 27034514962252288;168266528949 -47 27034514962251840;34013825242859 -51 2703451496225178\
    4;-1755977678201 -50 27034514962251777;-11061809909863 -51 27034514958061568;2133745751067\
    9 -51 27034514958057984;20996414190465 -51 27034514958057536;-87164625733833 -51 270345149\
    58057480;-185211420935 -43 27034514958057473;36880142107215 -51 27034514955964416;18296890\
    175861 -51 27034514955960832;13563361441959 -50 27034514955960328;-51174233671661 -51 2703\
    4514955960321;508832989299 -46 27034514953867264;-2633630046883 -49 27034514953863680;1944\
    1898297445 -51 27034514953863232;48160457815431 -51 27034514953863176;24906237562353 -51 2\
    7034514953863169;-12400438226703 -49 27034514951770112;6175917551199 -51 27034514951766528\
    \x3b23618674212859 -51 27034514951766080;2329053717907 -51 27034514951766024;3068482328143\
    5 -50 27034514951766017;5462277553711 -50 27034514949672960;-18741700328019 -51 2703451494\
    9668928;16455725656403 -49 27034514949668872;27696235591845 -51 27034514949668865;13885495\
    67809 -51 27034514947575808;2015546798749 -50 27034514947572224;-12995495993949 -51 270345\
    14947571720;8422285850767 -49 27034514947571713;-2987311395629 -51 27034514899341312;37810\
    250139821 -51 27034514899337728;-13829125022155 -50 27034514899337224;-14010587965941 -51 \
    27034514899337217;5196811289097 -50 27034514897244160;12598514495905 -51 27034514897240128\
    \x3b-4889978724771 -48 27034514897240072;-24042282073973 -51 27034514897240065;53403184605\
    27 -51 27034514895147008;373226331003 -49 27034514895142976;3694407335715 -48 270345148951\
    42920;-19857723840859 -51 27034514895142913;21068478750555 -51 27034514888855552;657135899\
    90405 -51 27034514888851968;811341557289 -50 27034514888851520;-12985502208913 -50 2703451\
    4888851464;-6127264788311 -49 27034514888851457;4519359146323 -51 27034514886758400;944977\
    040371 -49 27034514886754368;17447161355047 -51 27034514886754312;-8432283358207 -51 27034\
    514886754305;661082927669 -50 27034514884661248;12454340443733 -51 27034514884657216;50549\
    3529619 -51 27034514884657160;-7080665733637 -50 27034514884657153;5730150679885 -50 27034\
    514880466944;-8414438260813 -51 27034514880463360;6930964750571 -51 27034514880462912;6465\
    823661781 -50 27034514880462856;-32275345302261 -51 27034514880462849;-420823282865 -50 27\
    034514878369792;-8619720481239 -50 27034514878365760;103865344225427 -52 27034514878365704\
    \x3b2243067715961 -49 27034514878365697;102417394757 -51 27034513427140608;-1321306966205\
    3 -50 27034513427136520;-116226478699 -50 27034513427136513;10314520889745 -50 27034513422\
    946304;5068258436511 -51 27034513422942216;-6634209158755 -51 27034513422942209;5417471054\
    09 -50 27034513355866112;-97004049 -40 27034513355837440;-26860449389799 -51 2703451335583\
    3352;-16719067495237 -51 27034513355833345;-7299991247083 -51 27034513353768960;5558275338\
    5 -49 27034513353740288;45505334725 -50 27034513353736200;461010393225 -47 270345133537361\
    93;-10641263713701 -51 27034513288757248;312320927173 -44 27034513288728576;5529558132125 \
    -51 27034513288724488;7899357138439 -51 27034513288724481;-1530087154941 -48 2703451328666\
    0096;1238337374301 -51 27034513286631424;-1190208986297 -50 27034513286627336;-30318760080\
    727 -51 27034513286627329;38098392435 -47 27034513284530177;-6219686832341 -50 27034513091\
    624960;20761732207249 -51 27034513091596288;-2003022784203 -48 27034513091592200;391601185\
    34357 -51 27034513091592193;23350882024315 -51 27034513087430656;-3188258212793 -51 270345\
    13087401984;-17337872906787 -51 27034513087397896;-49212282511033 -51 27034513087397889;-1\
    2428196747335 -51 27034513085333504;2421015343185 -49 27034513085304832;-1160014437291 -4\
    9 27034513085300744;-11770632233755 -51 27034513085300737;10014397789625 -50 2703451308323\
    6352;1716073843673 -51 27034513083207680;-222110469011 -50 27034513083203592;181642693438\
    3 -50 27034513083203585;-2096077289517 -51 27034513079042048;14138109765445 -51 2703451307\
    9013376;-29576784512539 -51 27034513079009288;-2753970287021 -50 27034513079009281;1944497\
    4349957 -51 27034513076944896;4665367370197 -50 27034513076916224;-21124433762047 -51 2703\
    4513076912136;2618999360053 -50 27034513076912129;7561528883885 -50 27034513020321792;-842\
    3130527931 -51 27034513020293120;-8193267166907 -50 27034513020289025;-3016128030871 -51 2\
    7034513018224640;-5411835223667 -51 27034513018195968;-1946163446959 -49 27034513018191873\
    \x3b-6720597829569 -50 27034513016094721;-560257990441 -51 27034513009836032;1938798751758\
    7 -51 27034513009807360;-10876154133123 -50 27034513009803265;-2235990776185 -50 270345130\
    07706113;-2660259105067 -49 27034512953184256;-23736891556679 -51 27034512953180168;186249\
    0528317 -48 27034512953180161;1188939980903 -49 27034512951115776;-7210127819069 -51 27034\
    512951087104;6166337695209 -50 27034512951083016;3802846439849 -51 27034512951083009;-5632\
    16737653 -47 27034512949018624;15648273272301 -50 27034512948989952;-4234854216597 -50 270\
    34512948985864;5022688559877 -51 27034512948985857;560011285923 -47 27034512942727168;2588\
    4096801769 -51 27034512942698496;-27445020096563 -51 27034512942694408;-102632952757 -50 2\
    7034512942694401;-3136316029077 -50 27034512940630016;-8161040584171 -51 27034512940601344\
    \x3b-5077189101503 -51 27034512940597249;11380090332067 -51 27034512938504192;72208716893\
    7 -51 27034512938500097;3734801066741 -51 27034512823189504;-3207044018817 -47 27034512823\
    160832;23974143342033 -51 27034512823156744;-8940341224259 -51 27034512823156737;-18720168\
    43599 -50 27034512818995200;1900004580057 -48 27034512818966528;-1211120055475 -51 2703451\
    2818962440;-65291743420419 -51 27034512818962433;3101911553907 -49 27034512816898048;22422\
    51379553 -50 27034512816869376;9592236739525 -51 27034512816865288;20987072724913 -51 2703\
    4512816865281;4534685743069 -51 27034512814800896;5245739623623 -50 27034512814772224;1672\
    6871263927 -51 27034512814768136;-17749411874297 -50 27034512814768129;5507064909129 -51 2\
    7034512810606592;11881623841861 -49 27034512810577920;-1203759737015 -49 27034512810573832\
    \x3b8747435573523 -50 27034512810573825;14881844780271 -51 27034512808509440;-405456768803\
    7 -49 27034512808480768;31459393995519 -51 27034512808476680;-8874907856607 -50 2703451280\
    8476673;-9406479461099 -51 27034512806412288;12156694267635 -50 27034512806383616;-1073213\
    264461 -47 27034512806379521;-8684369776995 -51 27034512804315136;2804111580903 -50 270345\
    12804286464;4732100022283 -50 27034512804282369;9707839772029 -50 27034512802217984;-36479\
    23238953 -51 27034512802189312;23233572976391 -51 27034512802185217;-8991939348621 -51 270\
    34512800120832;36952896037971 -51 27034512800092160;-2777443387185 -49 27034512800088065;-\
    14864464876021 -51 27034507118907392;1946312890593 -50 27034507118903304;-224781643537 -4\
    5 27034506917609472;-6040030745227 -51 27034506917580800;-4270221507579 -51 27034506917576\
    768;-15152532640529 -50 27034506917576712;-916368910271 -51 27034506917576705;-87930096924\
    03 -50 27034506913386496;10323414697025 -51 27034506913382912;1632867944601 -49 2703450691\
    3382408;6628364223201 -51 27034506913382401;35420815699925 -51 27034506911318016;-64905183\
    91929 -50 27034506911289344;-12170220911479 -50 27034506911285312;17607103355669 -50 27034\
    506911285256;10199015200011 -51 27034506911285249;-645883692715 -49 27034506582065152;2823\
    747636055 -50 27034506582036480;12361437046017 -50 27034506582032448;7520559177747 -50 270\
    34506582032392;1834642312957 -51 27034506582032385;-4437266845141 -51 27034506577870848;-1\
    009961055285 -48 27034506577842176;-6844492881691 -51 27034506577838592;-1148081074053 -4\
    8 27034506577838144;1166699249461 -48 27034506577838088;-6679982972417 -49 270345065778380\
    81;14477510658377 -51 27034506575773696;-7028956279905 -51 27034506575745024;1698654544275\
    9 -51 27034506575741440;11537784835539 -50 27034506575740992;-22689959199483 -51 270345065\
    75740936;-7731454212481 -50 27034506575740929;-6062116189275 -49 27034506573644288;-104794\
    4346859 -49 27034506573643784;3936743364677 -48 27034506573643777;12001312793711 -50 27034\
    506565255680;-9072930489589 -50 27034506565255232;9184814844977 -50 27034506565255176;3118\
    986346145 -49 27034506565255169;6427116859363 -50 27034506514956288;6894152146069 -51 2703\
    4506514927616;-41357374009903 -51 27034506514923584;5748523623525 -51 27034506514923528;22\
    337774368567 -51 27034506514923521;-6837985837339 -51 27034506510761984;-1498254822921 -5\
    0 27034506510733312;6044892253907 -49 27034506510729280;-616250804825 -51 2703450651072922\
    4;2078013623731 -49 27034506510729217;2146342281255 -50 27034506508664832;-47270998893135 \
    -51 27034506508636160;-1650834063155 -49 27034506508632576;-6066081104025 -50 270345065086\
    32128;-2777448330133 -50 27034506508632072;-10353628436147 -49 27034506508632065;102048206\
    11233 -51 27034506506567680;-5153871867255 -50 27034506506539008;-4486089146963 -50 270345\
    06506535424;16624413784289 -50 27034506506534976;302443629351 -50 27034506506534920;585910\
    684593 -47 27034506506534913;-13670099620877 -51 27034506502344704;-3565067206811 -51 2703\
    4506502341120;-11631558419141 -50 27034506502340616;-20484407647793 -51 27034506502340609;\
    2969176981381 -49 27034506498179072;368511105989 -47 27034506498150400;2399939168127 -48 2\
    7034506498146816;8438327204861 -50 27034506498146368;2580616264545 -49 27034506498146312;5\
    9259681229 -45 27034506498146305;11075045407099 -51 27034506496081920;102488101227 -50 270\
    34506496053248;9659596448263 -51 27034506496049216;22817363520611 -50 27034506496049160;10\
    02832153389 -51 27034506496049153;-7790882702535 -50 27034506380738560;-9307144892485 -50 \
    27034506380709888;-14257177566387 -50 27034506380705856;-11491655756785 -50 27034506380705\
    800;882737065007 -49 27034506380705793;42629712839109 -51 27034506376544256;-236453570026\
    1 -50 27034506376515584;-7745399044179 -50 27034506376512000;20652620337849 -51 2703450637\
    6511552;27259291901025 -51 27034506376511496;-17496366531837 -51 27034506376511489;-309130\
    36029663 -50 27034506374447104;1691550075137 -47 27034506374418432;-1148161119031 -51 2703\
    4506374414848;-36543269233011 -51 27034506374414400;-3154097931013 -49 27034506374414344;3\
    597983470509 -50 27034506374414337;7132398075273 -50 27034506372349952;319737053211 -49 27\
    034506372321280;-23156889022637 -51 27034506372317696;-17944625524469 -51 2703450637231724\
    8;5014210459715 -51 27034506372317192;-21376981988275 -51 27034506372317185;-1075378331890\
    9 -50 27034506368155648;19208347100097 -51 27034506368126976;-605985629615 -48 27034506368\
    123392;-9634078262689 -50 27034506368122944;-36341751636355 -50 27034506368122888;-1227496\
    8107053 -50 27034506368122881;-34423934368319 -51 27034506366029824;17336939155 -48 270345\
    06366026240;-21593036205199 -51 27034506366025736;-31504766822729 -51 27034506366025729;-3\
    455529320665 -48 27034506363961344;-649795861587 -46 27034506363932672;-25424228693887 -5\
    1 27034506363929088;-11112084691 -42 27034506363928640;4914157601185 -50 27034506363928584\
    \x3b-30409393857 -47 27034506363928577;6748032098483 -49 27034506361864192;3830868298503 -\
    50 27034506361835520;7476313377753 -50 27034506361831936;-118466369757 -48 270345063618314\
    88;3865473539697 -48 27034506361831432;38387836915237 -51 27034506361831425;-167560731985 \
    -49 27034506357669888;8695152232727 -50 27034506357641216;5073324528661 -50 27034506357637\
    632;5328493523863 -49 27034506357637184;5636449580763 -50 27034506357637128;1947349095889\
    1 -51 27034506357637121;-252278501449 -46 27034506313601024;-7133537946371 -51 27034506313\
    596936;-14129554170387 -51 27034506313596929;7131410345997 -50 27034506307338240;-11942593\
    89395 -50 27034506307309568;-9706630356165 -51 27034506307305984;8588881486479 -50 2703450\
    6307305536;-17997943634983 -50 27034506307305480;22330327473421 -50 27034506307305473;1038\
    196506213 -51 27034506296852480;2057503788353 -50 27034506296823808;-1278970549711 -49 270\
    34506296820224;-18227519714769 -51 27034506296819776;23871228568889 -51 27034506296819720;\
    2384310258931 -47 27034506296819713;-4640983454801 -50 27034506294755328;-13914187768589 -\
    51 27034506294726656;-3993417867429 -49 27034506294723072"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "4048594260289 -50 27034506294722\
    624;-21603212234157 -50 27034506294722568;-128276146503 -45 27034506294722561;392968898251\
    7 -51 27034506290561024;-2599881202085 -51 27034506290532352;-3169210556799 -49 2703450629\
    0528768;-49068723843739 -51 27034506290528320;-193281377063 -48 27034506290528264;-6466724\
    86987 -48 27034506290528257;383529397087 -45 27034506288435200;-4594374912687 -51 27034506\
    288431616;525928110609 -50 27034506288431112;-4701646013735 -50 27034506288431105;24559211\
    317621 -51 27034504971423744;10534371425549 -51 27034504971419656;-12132164039243 -51 2703\
    4504770125824;-15159283177905 -51 27034504770097152;-25303203983283 -51 27034504770093120;\
    -18258390331861 -51 27034504770093064;11073318151889 -50 27034504770093057;1535688083029 -\
    49 27034504765902848;-1473725609431 -48 27034504765898760;-47097333345 -44 270345047658987\
    53;-385149500007 -50 27034504763834368;305482464959 -47 27034504763805696;16979471161387 -\
    51 27034504763801664;13868912203283 -51 27034504763801608;29100195599595 -51 2703450476380\
    1601;5437316229217 -51 27034504434581504;-486921285881 -50 27034504434552832;1313444450216\
    3 -51 27034504434548800;2390540611735 -48 27034504434548737;1045970015519 -48 270345044303\
    87200;-322663232591 -50 27034504430358528;1156925418819 -51 27034504430354496;-10906247859\
    301 -50 27034504430354433;6797336595213 -51 27034504428290048;1185008572439 -48 2703450442\
    8261376;625635654829 -46 27034504428257344;18284730495561 -50 27034504428257281;1351588565\
    693 -48 27034504426160129;12555744495469 -51 27034504417771521;-6963698143991 -50 27034504\
    367472640;-17978324406391 -51 27034504367443968;-297861262441 -49 27034504367439936;-80404\
    5347355 -49 27034504367439880;5671910270597 -50 27034504367439873"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 14766).take 433) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows).drop 430).take 433 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 430 433 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 663
    (certificateNumeral% "156252558595664885829828682811542564556418408820047049493973517527891\
    4774056204684648601134670832361530384115014957790841189262865475789192795064749372851401\
    5501650238676809676616110432680443106624376547163415406790608757677812756687058768561929\
    050574745713338760759872866856618977576584936484106904926438757")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 413).take 230)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 14766).take 433) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "12850065373617 -51 27034504363278336;\
    8462813346217 -50 27034504363249664;2013359470677 -49 27034504363245632;-14495216907805 -5\
    1 27034504363245576;-247332862757 -50 27034504363245569;-4720390323663 -49 270345043611811\
    84;1839648760035 -49 27034504361152512;-2249438486693 -47 27034504361148480;-927781773436\
    7 -51 27034504361148424;-11497838611871 -51 27034504361148417;12341757658321 -51 270345043\
    59084032;-166077626875 -49 27034504359055360;-12480947275189 -51 27034504359051272;1404637\
    780977 -51 27034504359051265;-4833564075327 -51 27034504354861056;1612429934631 -50 270345\
    04354856968;5649509910765 -51 27034504350695424;1955491151295 -50 27034504350666752;186979\
    8150777 -50 27034504350662720;13693291973629 -51 27034504350662657;-982539110345 -49 27034\
    504348598272;-566313274557 -50 27034504348569600;-5288078100937 -51 27034504348565568;2333\
    65934461 -47 27034504348565505;-2101372604851 -49 27034504233254912;-5116148970963 -48 270\
    34504233226240;-6445057278873 -48 27034504233222208;-1329542929807 -48 27034504233222152;7\
    066164584643 -50 27034504233222145;22166702353077 -51 27034504229060608;-715611019777 -50 \
    27034504229031936;527437189161 -46 27034504229027904;5557323159663 -50 27034504229027848;3\
    491000658575 -48 27034504229027841;-1293420761487 -51 27034504226963456;15839389308901 -5\
    0 27034504226934784;-19078850725941 -51 27034504226930752;1073420177583 -50 27034504226930\
    696;152290907077 -49 27034504226930689;-1483461022039 -48 27034504224866304;-26031580279 -\
    43 27034504224837632;3095123431603 -49 27034504224833544;4802068827407 -51 270345042248335\
    37;-4537296693687 -49 27034504220672000;-5309368874471 -51 27034504220643328;-193124733173\
    1 -50 27034504220639296;-5834528331643 -48 27034504220639240;-1146069894903 -50 2703450422\
    0639233;-36302152103163 -51 27034504218546176;3444961352439 -50 27034504218542088;63980332\
    84267 -51 27034504218542081;-908338940491 -49 27034504216477696;13113819969959 -51 2703450\
    4216449024;-2128205225465 -48 27034504216444992;183795919585 -51 27034504216444929;7092700\
    2011815 -51 27034504214380544;-1125124527585 -48 27034504214351872;-10915144089511 -51 270\
    34504214347840;2576819224123 -48 27034504214347777;-1089526170609 -51 27034504210186240;76\
    74759926471 -51 27034504210157568;12840819412519 -51 27034504210153536;-4969025764877 -51 \
    27034504210153473;-882601061223 -49 27034497987904000;3772789183983 -48 27034497987903489;\
    -4854175361107 -51 27034497983709248;-1179354108167 -50 27034497983709185;11278330346771 -\
    51 27034497975320640;10809803881683 -51 27034497975320577;11404916801023 -51 2703449778238\
    6688;-1125064487821 -50 27034497782383104;-10046053626029 -51 27034497782382656;2242375249\
    2707 -51 27034497782382600;-20505294423295 -49 27034497782382593;-80421277281 -50 27034497\
    778188352;-7935096186673 -49 27034497778188289;19188448105 -47 27034497774026752;-13953619\
    571001 -50 27034497773994496;123927318877 -50 27034497773994048;-6458648332545 -51 2703449\
    7773993992;27680371199561 -50 27034497773993985;262149555769 -51 27034497769832448;-727166\
    1602329 -51 27034497769799744;-90775377364827 -51 27034497769799688;39706140445775 -51 270\
    34497769799681;13835668176437 -51 27034497767703040;-1488053531371 -50 27034497767702529;-\
    3036734801997 -51 27034497719472128;1612671884641 -48 27034497719468544;5508097629501 -49 \
    27034497719468040;10293962294887 -51 27034497719468033;-229827484995 -47 27034497717370944\
    \x3b-12939414146727 -51 27034497717370881;-2245903650351 -51 27034497706917888;63364598796\
    77 -49 27034497706885184;31407566089009 -51 27034497706885128;-3259992408733 -51 270344977\
    06885121;145051062227 -46 27034497700626432;-23545882371913 -51 27034497700594176;-2331137\
    22431 -45 27034497700593728;-44718780740957 -51 27034497700593672;-29441364195017 -51 2703\
    4497700593665;5714268301687 -50 27034497698496576;13625299007615 -51 27034497698496520;-16\
    83316391523 -48 27034497698496513;-17623148221817 -51 27034378269888512;4659093352099 -51 \
    27034378269884928;8369803288407 -51 27034378269884424;2071891166907 -50 27034378269884417;\
    659144310667 -51 27034378269884416;2388167156677 -49 27034378068561920;2691479307521 -50 2\
    7034378068558336;-4650561306529 -48 27034378068557888;-29092356474199 -51 2703437806855783\
    2;-9300389876095 -50 27034378068557825;5034775706771 -50 27034378068557824;7837951388233 -\
    51 27034378064367616;75860520938235 -52 27034378064364032;3542263437555 -48 27034378064363\
    528;48167398787923 -52 27034378064363521;7806822044397 -51 27034378064363520;678761377313 \
    -46 27034378062270464;-12310721864457 -51 27034378062266880;-212339171639 -49 270343780622\
    66432;-10728658201691 -51 27034378062266376;-11759266800703 -51 27034378062266369;27140492\
    230091 -51 27034378062266368;-10567338973657 -49 27034378001453056;5138189839719 -51 27034\
    378001449472;28333327399437 -51 27034378001448968;-1813988301565 -51 27034378001448961;-12\
    4976613313 -44 27034378001448960;-51018485826721 -51 27034377995161600;35885916188329 -51 \
    27034377995158016;22987912106589 -51 27034377995157568;-49664254407259 -51 270343779951575\
    12;-29398274698227 -51 27034377995157505;-10597844253295 -50 27034377995157504;21010709047\
    3 -45 27034377993064448;86194000067829 -52 27034377993060864;-8111682092455 -50 2703437799\
    3060360;26825870950033 -50 27034377993060353;18497143946763 -51 27034377993060352;-1415519\
    7617 -43 27034377800126464;3286651544291 -49 27034377800122880;-1355657435615 -51 27034377\
    800122376;5965614854739 -51 27034377800122369;2326879432023 -51 27034377800122368;-4955189\
    702269 -50 27034377793835008;-25218163847 -42 27034377793831424;-18909946760883 -50 270343\
    77793830976;2529233932489 -48 27034377793830920;254831017037 -47 27034377793830913;-434559\
    00554403 -51 27034377793830912;-10096363495489 -50 27034377791737856;-4814081024065 -49 27\
    034377791734272;3124832884613 -48 27034377791733768;8750149514349 -51 27034377791733761;-9\
    970814735 -46 27034377791733760;2529698796479 -51 27034377785446400;56878289684977 -51 270\
    34377785442816;12396969425565 -51 27034377785442312;93316589856329 -52 27034377785442305;7\
    502402669129 -50 27034377785442304;53612917147 -47 27034377733017600;-6665041496601 -51 27\
    034377733014016;2580176060555 -51 27034377733013512;29241096041019 -51 27034377733013505;2\
    8808158502999 -51 27034377733013504;-271493190375 -45 27034377726726144;8288927167979 -50 \
    27034377726722560;342111272623 -44 27034377726722112;-4256576943621 -49 27034377726722056;\
    43469923377091 -51 27034377726722049;-12638290296033 -49 27034377726722048;-5056978166933 \
    -51 27034377724628992;-12120290147851 -51 27034377724625408;-3162231576783 -48 27034377724\
    624904;2947207738219 -51 27034377724624897;16236913761793 -51 27034377724624896;2499611340\
    0813 -51 27034377718337536;-6442237818337 -51 27034377718333952;5582155263969 -50 27034377\
    718333448;-25310568498139 -51 27034377718333441;-19248542621393 -51 27034377718333440;7413\
    5706715379 -52 27034377716236800;154470050375 -46 27034377716236296;20282391912853 -50 270\
    34377716236289;4279543673279 -49 27034377598799872;-3902832215883 -50 27034377598796288;-8\
    494597274481 -50 27034377598795840;344508483061 -49 27034377598795784;19525134664047 -51 2\
    7034377598795777;-11128134061795 -51 27034377598795776;-5317550405677 -50 2703437759460556\
    8;-28183564433575 -51 27034377594601984;19948669795199 -51 27034377594601536;-504137010303\
    5 -50 27034377594601480;280312998075 -48 27034377594601473;-16400996544979 -50 27034377594\
    601472;31164936508727 -50 27034377592508416;14419181305593 -50 27034377592504832;611042221\
    04615 -51 27034377592504384;-14864623024143 -50 27034377592504328;19512523499559 -51 27034\
    377592504321;8574780863691 -51 27034377592504320;-7926274006051 -51 27034377590411264;-319\
    9459167215 -48 27034377590407680;-9966392487363 -51 27034377590407232;-25602162270647 -51 \
    27034377590407176;-1311099334087 -48 27034377590407169;-2798821441851 -50 2703437759040716\
    8;24740814057241 -51 27034377584119808;30760097495025 -51 27034377584116224;-329624949359\
    5 -50 27034377584115776;-2092846680159 -48 27034377584115720;-194086776963 -44 27034377584\
    115713;2557478269991 -50 27034377584115712;2994889383111 -48 27034377582022656;-5838557424\
    447 -51 27034377582019072;-720735693079 -47 27034377582018624;43405129043443 -51 270343775\
    82018568;6791420788223 -49 27034377582018561;1338845844625 -49 27034377579925504;815012531\
    60925 -52 27034377579921920;-13180599258213 -50 27034377579921416;26074391923493 -50 27034\
    377579921409;-58650997491 -47 27034377577828352;2777758055589 -51 27034377577824320;250311\
    605553 -44 27034377577824257;505805190021 -51 27034377531691008;188744356919 -51 270343775\
    31687424;-8258732918915 -49 27034377531686920;4085816199055 -49 27034377531686913;95342175\
    4143 -49 27034377531686912;-15084578602433 -51 27034377525399552;-2534109945137 -51 270343\
    77525395968;598636958821 -50 27034377525395520;-14342404000701 -51 27034377525395464;20686\
    11917821 -49 27034377525395457;-51876185964503 -51 27034377525395456;1030460953969 -51 270\
    34377523302400;12670210629403 -51 27034377523298816;7047120696025 -51 27034377523298312;-1\
    3202119474329 -51 27034377523298305;20936820785911 -51 27034377523298304;-1566676601215 -4\
    9 27034377517010944;-4221883259603 -50 27034377517007360;404346664267 -50 2703437751700685\
    6;-32182101722971 -51 27034377517006849;137749410199 -44 27034377517006848;-7113771512313 \
    -51 27034377514913792;-9979905999551 -50 27034377514910208;1845119974473 -48 2703437751490\
    9704;-12434229124285 -50 27034377514909697;-6830082315359 -49 27034377510719488;-114957751\
    92359 -51 27034377510715904;-2955912429597 -51 27034377510715456;-10626820036411 -51 27034\
    377510715400;38198091997239 -50 27034377510715393;-7200814771167 -51 27034377508622336;198\
    87494757451 -50 27034377508618752;-552505858821 -48 27034377508618248;37975776187385 -51 2\
    7034377508618241;-5816591609205 -51 27034377464582144;397733768545 -51 27034377464578560;4\
    2402355635 -47 27034377464578056;-9809957562725 -50 27034377464578049;1352397032549 -50 27\
    034377464578048;5434885380915 -48 27034377458290688;1419732714787 -50 27034377458287104;-9\
    756910042609 -50 27034377458286656;-8171152932203 -51 27034377458286600;-15603066973477 -5\
    1 27034377458286593;-171821965237 -46 27034377458286592;-5971398208037 -51 270343774561935\
    36;-12636915379269 -51 27034377456189952;41318759271403 -51 27034377456189448;-15154443138\
    099 -51 27034377456189441;-14613626672529 -51 27034377456189440;6003100141873 -51 27034377\
    449902080;-3958107716685 -51 27034377449898496;-12020072610539 -51 27034377449897992;-3102\
    937499165 -50 27034377449897985;8401844538385 -50 27034377449897984;-762230100691 -48 2703\
    4377447804928;-11706215479213 -51 27034377447801344;36250798651483 -51 27034377447800840;-\
    24946144975053 -51 27034377447800833;1006337553041 -50 27034377443610624;6415610739397 -5\
    1 27034377443607040;8010421503809 -50 27034377443606592;3553824677169 -49 2703437744360653\
    6;-23663166068069 -51 27034377443606529;-303820629323 -46 27034377441513472;1542268106913 \
    -48 27034377441509888;-20981290213247 -51 27034377441509384;-5660435082895 -50 27034377441\
    509377;5293817413797 -51 27034377439416320;38887792322255 -51 27034377439412736;1111991838\
    7857 -51 27034377439412232;74355264505453 -52 27034377439412225;3893073872871 -51 27034376\
    122401280;-1929198504685 -51 27034376122400776;254651873357 -51 27034376122400769;18473761\
    025957 -51 27034376122400768;6027067709 -45 27034375853965824;4783091018511 -50 2703437585\
    3965320;4102579250681 -48 27034375853965313;-8069720072145 -50 27034375853965312;-67066280\
    25429 -51 27034375845577216;-2799993582101 -50 27034375845576712;-1944866638363 -50 270343\
    75845576705;3533101902927 -49 27034375845576704;818770190295 -48 27034375585562624;1710252\
    8049025 -50 27034375585533952;1205829787905 -51 27034375585530368;2555610374341 -50 270343\
    75585529864;7538008750309 -49 27034375585529857;-1287832585605 -49 27034375585529856;23643\
    049525033 -51 27034375577174016;3782452982379 -49 27034375577145344;-11133041225855 -51 27\
    034375577141760;-679255786857 -48 27034375577141256;873168073133 -49 27034375577141249;-41\
    25175052281 -51 27034375577141248;4468614428363 -49 27034375570850304;2360768284565 -49 27\
    034375570849800;-21104195714927 -51 27034375570849793;-15532127603253 -50 2703437557084979\
    2;-20584434858183 -51 27034375568785408;5030279090253 -50 27034375568756736;1021430165873 \
    -50 27034375568752648;2017629928431 -51 27034375568752641;10026821788305 -49 2703437556875\
    2640;6728887330409 -50 27034375451344896;12871058750819 -51 27034375451316224;55747841261\
    9 -49 27034375451312640;-4662049060223 -51 27034375451312192;107021805101 -45 270343754513\
    12136;4991668245253 -50 27034375451312129;8586178864475 -50 27034375451312128;-47031789786\
    49 -50 27034375447118336;19496451215279 -51 27034375447117832;-2086317105051 -48 270343754\
    47117825;929685289601 -46 27034375447117824;414936474443 -50 27034375445021184;-4437278923\
    275 -49 27034375445020736;844051033991 -49 27034375445020680;-1098007318713 -47 2703437544\
    5020673;-9268538292723 -50 27034375445020672;-14563010088209 -51 27034375442956288;-116273\
    08024281 -50 27034375442927616;3313736461561 -51 27034375442924032;-13370218992675 -49 270\
    34375442923584;42099260997235 -51 27034375442923528;400187817635 -50 27034375442923521;401\
    93631776011 -51 27034375442923520;2683696596687 -50 27034375436664832;-1191595654697 -50 2\
    7034375436636160;-5581123589087 -51 27034375436632576;-183275255069 -51 27034375436632128;\
    -5327783871927 -51 27034375436632072;1058172917853 -46 27034375436632065;-164211683867723 \
    -51 27034375436632064;-18151384954917 -50 27034375434567680;14840387640477 -51 27034375434\
    539008;3435936810985 -49 27034375434534976;31871353149 -45 27034375434534920;-184187595618\
    63 -51 27034375434534913;9216981169117 -51 27034375434534912;-2300010484125 -50 2703437543\
    2470528;-36646723881189 -51 27034375432441856;-11600850921571 -50 27034375432437768;-17987\
    918683279 -51 27034375432437761;1266638834957 -50 27034375432437760;-20225801753563 -51 27\
    034375430373376;23612106588681 -51 27034375430344704;11787110525345 -50 27034375430340672;\
    20974185757581 -51 27034375430340616;-22779915344217 -51 27034375430340609;-2328204453183 \
    -51 27034375430340608;-1396097973261 -51 27034375384203776;21269391535283 -51 270343753842\
    03272;-2214439509119 -49 27034375384203265;-14604184046657 -51 27034375384203264;-15093026\
    367549 -51 27034375375815168;6253916933741 -50 27034375375814664;-4890061667813 -50 270343\
    75375814657;-3707813062363 -49 27034375375814656;4448428415767 -50 27034375367458816;35268\
    69001665 -51 27034375367430144;-5998140043155 -50 27034375367426056;2560508424939 -50 2703\
    4375367426049;2469601598021 -49 27034375367426048;6804802877807 -51 27034375363264512;-107\
    98050289815 -50 27034375363235840;-1454051395657 -51 27034375363231808;-8366586827087 -51 \
    27034375363231752;-8941000418215 -50 27034375363231745;1543248371281 -51 27034375363231744\
    \x3b-4898713755609 -51 27034375361134593;-3264443559009 -51 27034373974949888;-10030735548\
    347 -50 27034373974921216;-3691640337587 -49 27034373974917632;411535838303 -47 2703437397\
    4917128;-627379139309 -49 27034373974917121;16762897267637 -51 27034373974917120;-14341112\
    364277 -51 27034373773623296;1750715715897 -51 27034373773594624;8858283277057 -51 2703437\
    3773591040;17844537101771 -51 27034373773590592;836057354175 -50 27034373773590536;-170626\
    7881973 -50 27034373773590529;-11537745299043 -50 27034373773590528;-365743981725 -47 2703\
    4373769428992;1578578338273 -48 27034373769400320;12437556799759 -49 27034373769396736;-18\
    481116273077 -51 27034373769396232;1085130943363 -50 27034373769396225;-28259819538893 -5\
    1 27034373769396224;1302033647719 -51 27034373767331840;-1146858456791 -48 270343737673031\
    68;-21366061014893 -51 27034373767299584;20792336054473 -51 27034373767299136;-49737492293\
    95 -50 27034373767299080;1451763635313 -48 27034373767299073;6245131203487 -51 27034373767\
    299072;3515075118431 -51 27034373706485760;-3984661334983 -50 27034373706482176;2176432561\
    811 -51 27034373706481672;6152350588547 -50 27034373706481665;34209638178577 -51 270343737\
    06481664;2509294099139 -50 27034373700194304;5223661424809 -49 27034373700190720;110438317\
    6355 -49 27034373700190272;-10828801077689 -50 27034373700190216;1340770704775 -48 2703437\
    3700190209;-22428674485867 -49 27034373700190208;10920655847929 -51 27034373698097152;8174\
    5694116447 -52 27034373698093568;-5568972479793 -50 27034373698093064;-622707246659 -51 27\
    034373698093057;12017373056239 -51 27034373698093056;1129955689409 -50 27034373505187840;8\
    914427648559 -51 27034373505159168;-18324985421477 -51 27034373505155584;13167143113127 -5\
    0 27034373505155080;7685282244037 -51 27034373505155073;-13872193305591 -50 27034373505155\
    072;-1702010333143 -51 27034373498896384;-6813223717857 -51 27034373498867712;304071864080\
    3 -50 27034373498864128;-1528314593965 -51 27034373498863680;-8588365645207 -51 2703437349\
    8863624;-36264341035 -45 27034373498863617;48713924707175 -51 27034373498863616;-258915426\
    8359 -49 27034373496770560;21948751504971 -51 27034373496766976;-5852559471985 -51 2703437\
    3496766472;-2999930158509 -50 27034373496766465;-573438607955 -51 27034373496766464;-19464\
    931947937 -51 27034373490479104;114303370942253 -52 27034373490475520;3473559408007 -51 27\
    034373490475016;3705034519407 -50 27034373490475009;-20035959194487 -51 27034373490475008"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "\
    -269248841581 -51 27034373438078976;2605334259383 -49 27034373438050304;-445370975717 -51 \
    27034373438046720;-12977169341951 -51 27034373438046216;12755531286489 -51 270343734380462\
    09;1729962825031 -51 27034373438046208;964818347573 -51 27034373431787520;-12300678217637 \
    -51 27034373431758848;10649933483941 -50 27034373431755264;1597772134275 -50 2703437343175\
    4816;-16956378021767 -51 27034373431754760;5603270818673 -51 27034373431754753;-5164035658\
    7231 -50 27034373431754752;-4733657090631 -51 27034373429661696;7066976759553 -50 27034373\
    429658112;2920757089475 -50 27034373429657608;-8719547363741 -50 27034373429657601;1977992\
    0703741 -51 27034373429657600;-10306342563667 -51 27034373423398912;-2310455070241 -49 270\
    34373423370240;16288340974449 -51 27034373423366656;5812887292225 -51 27034373423366152;-1\
    622739762623 -51 27034373423366145;4006301379153 -49 27034373423366144;84273736618841 -52 \
    27034373421269504;-1115223299999 -49 27034373421269000;2400063156971 -51 27034373421268993\
    \x3b5941218775969 -51 27034373303861248;12048891429 -44 27034373303832576;11428465461773 -\
    50 27034373303828992;-8354707146739 -51 27034373303828544;-18900926826561 -51 270343733038\
    28488;-13489756565669 -51 27034373303828481;-3314657225257 -49 27034373303828480;263288159\
    5177 -50 27034373299666944;4938387158741 -50 27034373299638272;-21335766184565 -50 2703437\
    3299634688;3180803731093 -50 27034373299634240;281187803037 -51 27034373299634184;39003341\
    52841 -51 27034373299634177;6512503712557 -50 27034373299634176;-2701455777897 -50 2703437\
    3297569792;-20054204040079 -51 27034373297541120;13697253238205 -50 27034373297537536;5341\
    620161773 -48 27034373297537088"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 643).take 242) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rows).drop 131).take 242 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 131
    242 EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 15199).take 484) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows).drop 351).take 484 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 351
    484 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 726
    (certificateNumeral% "107730049693565639609839238855927089571692662219804507032414521407092\
    5440869605432728391101594091299136027757097485579883692198504373046435107349514562325892\
    2917840003497992594288225362892824111935095495099206154768313760313537473121058822656388\
    5364738385782722203199252681861153922080691157966106768227526745")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 643).take 242)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 15199).take 484) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2453370712453 -50 27034373297537032;-\
    14257814055327 -51 27034373297537025;37053840633475 -51 27034373297537024;2206447726539 -5\
    0 27034373295443968;-25420806968559 -51 27034373295440384;24898380946885 -50 2703437329543\
    9936;9759126960443 -50 27034373295439880;3958077611733 -51 27034373295439873;-151158333901\
    27 -51 27034373295439872;-1248092809873 -51 27034373289181184;11332502451397 -49 270343732\
    89152512;-8167739474277 -50 27034373289148928;5843852562945 -51 27034373289148480;14652880\
    897671 -51 27034373289148424;-15642845676483 -51 27034373289148417;17190162367237 -50 2703\
    4373289148416;-3749269341343 -51 27034373287084032;12399872044239 -51 27034373287055360;20\
    173442047847 -51 27034373287051776;-13727508748547 -50 27034373287051328;7944871481271 -5\
    0 27034373287051272;-17264999831289 -51 27034373287051265;8254960915245 -51 27034373284986\
    880;22150269505259 -51 27034373284958208;9567495003815 -49 27034373284954624;-310794311038\
    21 -51 27034373284954120;2854681123635 -50 27034373284954113;-1283954810787 -51 2703437328\
    2889728;12988992904057 -51 27034373282861056;12561356802209 -51 27034373282857472;12668404\
    338901 -51 27034373282857024;644460068643 -51 27034373282856961;3162672496067 -50 27034373\
    169643520;2032834783989 -51 27034373169614848;-4297693213241 -49 27034373169611264;3601031\
    022955 -49 27034373169610760;23598404827877 -51 27034373169610753;13279750872051 -51 27034\
    373169610752;-2976405876311 -50 27034373163352064;25335309096647 -51 27034373163323392;194\
    94812373647 -51 27034373163319808;7611874122903 -51 27034373163319360;-2996355352303 -50 2\
    7034373163319304;2656408936207 -48 27034373163319297;-48291358560343 -50 27034373163319296\
    \x3b1141804840053 -49 27034373161226240;-1774060178045 -49 27034373161222656;-117707849155\
    89 -49 27034373161222152;4638099751633 -51 27034373161222145;31230743560103 -51 2703437316\
    1222144;-2998707281943 -51 27034373154934784;-902954162649 -47 27034373154931200;877487272\
    2023 -51 27034373154930696;3023946260173 -50 27034373154930689;-521675844495 -48 270343731\
    54930688;3426097163595 -51 27034373152866304;-1328711842101 -48 27034373152837632;18905072\
    879079 -51 27034373152834048;-9247287288707 -50 27034373152833544;3376676060095 -51 270343\
    73152833537;3001466825735 -51 27034373148672000;-2738098681917 -49 27034373148643328;-1590\
    8056822431 -50 27034373148639744;-10299613409597 -51 27034373148639296;17687566284865 -51 \
    27034373148639240;21746590956359 -51 27034373148639233;-2924032417467 -49 2703437314444902\
    4;45636704460245 -51 27034373144445440;-368047432377 -48 27034373144444936;-199234310725 -\
    45 27034371827433984;468731878775 -49 27034371827433480;25980823172355 -51 270343718274334\
    73;1724755716091 -48 27034371827433472;-1389249405971 -49 27034371558998528;-414162169523 \
    -49 27034371558998024;22966883091129 -50 27034371558998017;37772835652747 -50 270343715589\
    98016;-12404468615771 -51 27034371550609920;24624853476331 -51 27034371550609416;113250189\
    94761 -51 27034371550609409;-31449313781907 -51 27034371550609408;-14902830853005 -51 2703\
    4371290595328;17193020467289 -51 27034371290566656;3165372723587 -50 27034371290563072;427\
    676613747 -47 27034371290562568;7752308750085 -51 27034371290562561;-3220366243795 -47 270\
    34371290562560;14337324092513 -50 27034371282206720;-9110401361511 -51 27034371282178048;1\
    612988972041 -48 27034371282174464;-19182278134373 -51 27034371282173960;-17168196607923 -\
    50 27034371282173953;-135879424104861 -51 27034371282173952;281513931131 -45 2703437127588\
    3008;5404556686129 -51 27034371275882504;-9638991780893 -50 27034371275882497;123982201044\
    7 -47 27034371275882496;780751463773 -48 27034371273818112;-7129199002841 -51 270343712737\
    89440;3681686896613 -50 27034371273785352;-697636419143 -47 27034371273785345;175318071654\
    55 -51 27034371273785344;4978710329483 -50 27034371156377600;-12971320390327 -50 270343711\
    56348928;36195797904665 -51 27034371156345344;-13952515850279 -50 27034371156344896;-37011\
    499588705 -51 27034371156344840;-53265570687465 -51 27034371156344833;-109922836200527 -5\
    1 27034371156344832;-77656346047283 -51 27034371152151040;393764913467 -48 270343711521505\
    36;-8555795790227 -49 27034371152150529;-18204879017305 -50 27034371152150528;281956628076\
    97 -51 27034371150053888;20179961391565 -50 27034371150053440;-12464853550533 -51 27034371\
    150053384;23302771789209 -51 27034371150053377;59862346924705 -51 27034371150053376;163697\
    95422099 -51 27034371147988992;12935992348607 -49 27034371147960320;-2314558806051 -50 270\
    34371147956736;23615519267349 -51 27034371147956288;-45444054365861 -50 27034371147956232;\
    -53387852994565 -51 27034371147956225;-2664135879967 -47 27034371147956224;3312931095939 -\
    49 27034371141697536;36333761862121 -51 27034371141668864;-5121859410989 -49 2703437114166\
    5280;2486183006511 -50 27034371141664832;-4939619886097 -49 27034371141664776;-72111738001\
    5 -50 27034371141664769;-12714679016681 -50 27034371141664768;-33927990429325 -51 27034371\
    139600384;687997072099 -49 27034371139571712;10364678963365 -51 27034371139568128;21982235\
    09393 -47 27034371139567680;-7728699481723 -49 27034371139567624;30674848771141 -51 270343\
    71139567617;18644307397537 -48 27034371139567616;-9088999004559 -50 27034371137503232;-994\
    1235859579 -51 27034371137474560;-353516691457 -47 27034371137470976;-2251159048309 -51 27\
    034371137470472;19901365654241 -51 27034371137470465;4136912864963 -48 27034371137470464;2\
    9934408257087 -51 27034371135406080;-2864871775099 -48 27034371135377408;9722927398879 -4\
    9 27034371135373824;10284310413501 -50 27034371135373376;234203306489 -48 2703437113537332\
    0;13319730822889 -51 27034371135373313;13794793894759 -48 27034371135373312;1177002342836\
    5 -51 27034360821580288;18419533860709 -50 27034360821579840;20319188923599 -50 2703436082\
    1579777;136193216768435 -51 27034360821579776;-13976955964637 -50 27034360813223936;106664\
    72321385 -49 27034360813195264;9090963454883 -51 27034360813191680;-443080674167 -47 27034\
    360813191232;-2004001179143 -48 27034360813191176;5975866000497 -48 27034360813191169;1385\
    35161996879 -51 27034360813191168;1003511027211 -47 27034360553177088;-157106449525 -49 27\
    034360553148416;25731865436341 -51 27034360553144832;-23906882199393 -51 27034360553144384\
    \x3b-29380336202113 -51 27034360553144328;-1319785908197 -46 27034360553144321;-2190482790\
    8897 -49 27034360553144320;-13177895421267 -50 27034360548950528;-18183795987287 -51 27034\
    360548950080;474972070975 -45 27034360548950017;41789792113037 -51 27034360548950016;-3251\
    077199885 -51 27034360544788480;26984731953615 -51 27034360544759808;-21568197821623 -51 2\
    7034360544756224;7024938617443 -49 27034360544755776;796453626711 -50 27034360544755720;15\
    525922378603 -51 27034360544755713;-103403607002509 -51 27034360544755712;700006705963 -4\
    8 27034360536399872;-5933923772519 -51 27034360536371200;19463505583793 -51 27034360536367\
    616;18503800614867 -51 27034360536367168;-1432552686503 -49 27034360536367112;141447701599\
    79 -51 27034360536367105;15904792769087 -50 27034360536367104;364372634397 -46 27034360418\
    959360;39551768819741 -51 27034360418930688;-1121402348899 -50 27034360418927104;-10138550\
    955989 -51 27034360418926656;-4222792517771 -51 27034360418926600;-14300866102001 -51 2703\
    4360418926593;-30892401268303 -50 27034360418926592;-10858987871325 -49 27034360414765056;\
    -35623595749803 -51 27034360414736384;2720499345841 -49 27034360414732800;20966286186963 -\
    50 27034360414732352;-124266430077839 -51 27034360414732296;-49037518781715 -50 2703436041\
    4732289;7167051014441 -48 27034360414732288;11216803710493 -49 27034360410570752;180072942\
    4481 -47 27034360410542080;-14974027013977 -51 27034360410538496;42071072186507 -51 270343\
    60410538048;-18773852923349 -51 27034360410537992;20416454990359 -51 27034360410537985;-14\
    792702956825 -49 27034360410537984;5127866837917 -50 27034360404247040;-7411897175617 -49 \
    27034360404246592;-102145378889471 -51 27034360404246529;23573685994779 -51 27034360404246\
    528;4752100889683 -50 27034360402182144;8335775846889 -51 27034360402153472;-1054126761519\
    1 -51 27034360402149888;5849614685051 -49 27034360402149440;-3347839910383 -48 27034360402\
    149384;10373189331191 -51 27034360402149377;-47955990008491 -51 27034360402149376;-1625277\
    1819459 -51 27034360397987840;7936815014961 -50 27034360397959168;-1725142215565 -49 27034\
    360397955136;6298873713049 -49 27034360397955080;15599822081385 -51 27034360397955073;2737\
    5790364523 -51 27034360397955072;5431327207703 -49 27034360343461888;5196034249709 -50 270\
    34360343433216;-3305141804855 -49 27034360343429632;-1500763900433 -49 27034360343429184;-\
    1207172864597 -50 27034360343429128;-9570779553619 -49 27034360343429121;-4190812113401 -5\
    0 27034360343429120;-4152833907539 -50 27034360335073280;3423429041769 -51 270343603350446\
    08;-5530716418045 -50 27034360335041024;-2871648950593 -51 27034360335040576;776188570907\
    1 -51 27034360335040520;-707057270243 -50 27034360335040513;1187735093897 -48 270343603350\
    40512;7112312915737 -50 27034360330878976;4545533565945 -51 27034360330850304;611166284659\
    5 -50 27034360330846720;34149004986951 -51 27034360330846272;-79333462243085 -51 270343603\
    30846216;21330925829567 -50 27034360330846209;29635317097197 -51 27034360330846208;-774021\
    4775015 -50 27034360328749568;-15361197858081 -51 27034360328749120;49553011653227 -51 270\
    34360328749057;38358020185069 -51 27034360284741632;-16500639280253 -50 27034360284712960;\
    -929170188797 -46 27034360284709376;6384277004341 -50 27034360284708928;10399426036491 -5\
    1 27034360284708872;811270754145 -50 27034360284708865;-107368814914837 -51 27034360284708\
    864;3042106284959 -49 27034360280547328;-14250939271541 -50 27034360280518656;954403301415\
    1 -50 27034360280515072;-1807377440307 -50 27034360280514624;-74901675069069 -51 270343602\
    80514568;47393981583953 -51 27034360280514561;76668901272999 -51 27034360280514560;2146701\
    609647 -50 27034360278417920;8058736692199 -49 27034360278417472;-6283315630523 -50 270343\
    60278417409;7333236967851 -50 27034360278417408;1129176168769 -48 27034360276353024;-97688\
    59914127 -50 27034360276324352;-11216567510215 -51 27034360276320768;3370053618807 -49 270\
    34360276320320;-33147037589387 -51 27034360276320264;-5773289573665 -48 27034360276320257;\
    -38548113478413 -50 27034360276320256;-1948367559765 -49 27034360270061568;816229153483 -4\
    7 27034360270032896;62330749598917 -51 27034360270029312;48102089079 -51 27034360270028864\
    \x3b2559143368839 -50 27034360270028808;-18201251298979 -51 27034360270028801;210100641701\
    67 -49 27034360270028800;11762406374605 -51 27034360267964416;-5000893176723 -49 270343602\
    67935744;-26597590445223 -51 27034360267932160;17366307654697 -51 27034360267931712;-16904\
    197683907 -51 27034360267931656;4957488595051 -48 27034360267931649;-8830994275359 -49 270\
    34360267931648;-15468445904699 -51 27034360263770112;-10485137349977 -49 27034360263741440\
    \x3b-7180795055857 -51 27034360263737856;27383064925291 -51 27034360263737408;-82251228576\
    33 -48 27034360263737352;-3092224050017 -49 27034360263737345;-1771164876009 -48 270343602\
    63737344;2578562425559 -50 27034360261672960;-19399427763685 -51 27034360261644288;5788167\
    839247 -51 27034360261640704;-4884913719781 -49 27034360261640256;-12204819089671 -49 2703\
    4360261640200;25580092391791 -50 27034360261640193;5605686753483 -50 27034360261640192;543\
    034815607 -51 27034360259575808;-22545071460409 -51 27034360259547136;-1054424330761 -49 2\
    7034360259543552;-2604469317811 -50 27034360259543104;-15838213437683 -51 2703436025954304\
    8;44174626425771 -51 27034360259543041;-68731129210629 -51 27034360259543040;-423594333996\
    47 -51 27034356258177536;-3485793776909 -49 27034356258177088;227710055707 -46 27034356258\
    177025;-22567957987543 -48 27034356258177024;49202606156323 -51 27034356253983232;16162601\
    180921 -50 27034356253982784;-25472297624981 -51 27034356253982721;120188721284443 -51 270\
    34356253982720;-20919955214825 -51 27034356249792512;85432604222991 -51 27034356249788480;\
    -53266849915173 -51 27034356249788424;-81055849554747 -51 27034356249788417;-4186758264364\
    7 -51 27034356249788416;12091899859251 -50 27034356241432576;12343222527029 -51 2703435624\
    1403904;7059645162467 -50 27034356241400320;2782767205325 -49 27034356241399872;-415976121\
    94589 -50 27034356241399816;41241722465821 -51 27034356241399809;176531841102797 -51 27034\
    356241399808;40879856926765 -51 27034356115603456;19578191104119 -50 27034356115574784;-14\
    440585660965 -51 27034356115571200;50646141268907 -51 27034356115570752;-1711643925557 -4\
    9 27034356115570696;-52912125314275 -51 27034356115570689;-52389458501289 -51 270343561155\
    70688;6633015205771 -50 27034356109279296;-2278664843147 -48 27034356109279233;35768861954\
    37 -48 27034356109279232;-14114562586859 -51 27034356107214848;-35866716184831 -51 2703435\
    6107186176;339202519865 -48 27034356107182592;-3568317733263 -49 27034356107182144;3939159\
    2143925 -51 27034356107182088;8499179283905 -51 27034356107182081;-17656555543987 -51 2703\
    4356107182080;7052674120971 -51 27034356102988288;-22696058544457 -51 27034356102987840;92\
    68964506213 -51 27034356102987777;-6595402505067 -50 27034356102987776;17033012380913 -49 \
    27034355985580032;9244520466975 -50 27034355985551360;39541572689799 -51 27034355985547776\
    \x3b4926980107611 -51 27034355985547328;10781943730309 -51 27034355985547272;-160402106860\
    87 -49 27034355985547265;-54210893043 -51 27034355985547264;7533788573299 -51 270343559834\
    50176;-16991411320011 -51 27034355983450113;-4598896007495 -49 27034355983450112;508690299\
    80317 -51 27034355972997120;6495983669989 -51 27034355972968448;47678104320011 -51 2703435\
    5972964864;7079112731017 -51 27034355972964416;71561952326445 -51 27034355972964360;795770\
    440879 -48 27034355972964353;33865714757541 -51 27034355972964352;742533258689 -47 2703435\
    5968802816;30869517193729 -51 27034355968774144;5890971993999 -50 27034355968770560;317148\
    18303 -51 27034355968770112;2321791559521 -51 27034355968770056;17591609509 -42 2703435596\
    8770049;-64839677512831 -51 27034355968770048;-4268589973659 -50 27034355964579840;-158906\
    00292067 -51 27034355964575808;-5415708368039 -51 27034355964575752;-5404080431223 -51 270\
    34355964575745;-18801628330079 -51 27034355964575744;18882217970345 -51 27034309344887296;\
    3683297173011 -50 27034309344886785;5477891728611 -50 27034309342789633;-1070225019261 -5\
    0 27034309275680832;-15526616099143 -51 27034309275680769;13712812173571 -51 2703430927358\
    3624;2235221721093 -50 27034308812210184;-10450134356495 -51 27034308812210177;12555800251\
    051 -51 27034308805919232;1354647227409 -51 27034308805918721;-3502529208119 -50 270343088\
    03822080;-2179601415371 -50 27034308803821576;1079678976305 -49 27034308803821569;16728548\
    30967 -51 27034308791238720;41490308394059 -52 27034308791238664;6668991303887 -51 2703430\
    8791238657;33079809133695 -52 27034308789142016;18028684091573 -51 27034308789141505;60811\
    8089131 -46 27034308738813952;733126602373 -48 27034308738809920;4927913180415 -51 2703430\
    8738809857;9113451590721 -50 27034308736716800;401655966099 -50 27034308736712712;78338605\
    55109 -51 27034308728324104;-5057356184751 -50 27034308728324097;-3763086783767 -50 270343\
    08722036736;3181551158031 -49 27034308722033152;9273796998255 -51 27034308722032648;484393\
    151835 -47 27034308722032641;625311561959 -49 27034308719939584;29844542205247 -51 2703430\
    8719935496;8990191066301 -50 27034292236353536;-743074339339 -48 27034292236320832;-635267\
    864263 -50 27034292236320776;-6008796981869 -50 27034292236320769;-10197381109783 -49 2703\
    4292236320768;56498872632839 -52 27034292232159232;-680256360277 -48 27034292232126976;106\
    087726906453 -52 27034292232126472;-1666216574789 -50 27034292232126465;-3932369983835 -4\
    9 27034292232126464;7189710135409 -50 27034292165050368;31074287467015 -51 270342921650181\
    12;4650703349219 -50 27034292165017608;-1713370531083 -50 27034292165017601;1199174257549\
    7 -51 27034292165017600;25324916822703 -52 27034292162953216;19526413846289 -51 2703429216\
    2920456;-8827178634827 -51 27034292162920449;2929473681423 -48 27034292097941504;-16644152\
    399085 -50 27034292097909248;14605213591917 -51 27034292097908800;-3335430623673 -48 27034\
    292097908744;1205448715683 -51 27034292097908737;-25114524011569 -49 27034292097908736;-15\
    6012112597 -46 27034292095844352;6807306404527 -50 27034292095811648;1734415038451 -50 270\
    34292095811592;31601564395223 -51 27034292095811585;9768662108293 -50 27034292095811584;-6\
    09572060673 -50 27034292093747200;-1621106352195 -51 27034292093714496;-11999368347361 -5\
    1 27034292093714440;-24755243650197 -51 27034292093714433;-42706296203633 -51 270342920937\
    14432;-3306468250227 -48 27034291632373760;594708221509 -51 27034291632341504;212708279008\
    61 -51 27034291632341056;22743440121829 -51 27034291632341000;-6421512462953 -51 270342916\
    32340993;4601389127861 -50 27034291632340992;-21845973551511 -51 27034291628179456;5869189\
    15289 -48 27034291628147200;62876386347933 -51 27034291628146696;-17449518794355 -51 27034\
    291628146689;1352390348779 -50 27034291628146688;7567445643949 -51 27034291626082304;27734\
    552263967 -51 27034291626050048;744703650509 -45 27034291626049544;-2355559436453 -49 2703\
    4291626049537;-26584854836153 -51 27034291626049536;-21117236865185 -51 27034291623985152;\
    16279885508093 -51 27034291623952896;2345065249133 -49 27034291623952448"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-2369632706419 -4\
    9 27034291623952392;-3568298823953 -49 27034291623952385;13294307930851 -49 27034291623952\
    384;1090418348901 -47 27034291611402240;2857339595723 -50 27034291611369536;3061808097956\
    9 -51 27034291611369480;16768309265985 -51 27034291611369473;-2656804369779 -48 2703429161\
    1369472;104102664238803 -52 27034291609305088;9258265606467 -50 27034291609272832;25697508\
    5171295 -52 27034291609272328;-6762673716599 -51 27034291609272321;-31244239165 -41 270342\
    91609272320;1298340850385 -50 27034291561070592;18834747995517 -51 27034291561041920;41064\
    33830705 -49 27034291561038336;-8308132081493 -51 27034291561037888;57439830254171 -51 270\
    34291561037832;1039607586481 -50 27034291561037825;127244928592649 -51 27034291561037824;6\
    524885311069 -50 27034291558973440;4543951610059 -50 27034291558944768;-22358173419635 -5\
    1 27034291558940736;1314517174667 -51 27034291558940680;5619492761489 -50 2703429155894067\
    3;2489355712857 -50 27034291558940672;14733503596313 -51 27034291556876288;-1638852972513\
    3 -50 27034291556847616;-4501806147729 -51 27034291556843584;-46699012859215 -51 270342915\
    56843528;1726367840257 -50 27034291556843521;10410538317453 -47 27034291556843520;-3406899\
    4885191 -52 27034291548487680;-4186549726199 -51 27034291548454976;61474951738111 -52 2703\
    4291548454920;1047317690359 -50 27034291548454913;11064162900549 -51 27034291548454912;-15\
    43415539907 -49 27034291542196224;9932904503869 -51 27034291542167552;34155337465949 -51 2\
    7034291542163968;-471515388203 -46 27034291542163520;-15299431351627 -51 27034291542163464\
    \x3b1081306859441 -51 27034291542163457;-7336801779745 -51 27034291542163456;523115560707\
    9 -49 27034291540099072;20968378806493 -51 27034291540070400;3456419555299 -51 27034291540\
    066368;-14742170207199 -50 27034291540066312"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 885).take 219) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rows).drop 373).take 219 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 373 219
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 15683).take 460) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows).drop 323).take 460 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 323 460
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 679
    (certificateNumeral% "290727458478347715713167800578740492927131700302418768344478458363055\
    5753805739376603114926492708018254893926221846712015161060549536881161199823182874523661\
    9667366975748808417323425100331307971643729926299839383595660398334417926428579438151127\
    365843404409883008039516431484637754965466438850607162988014233")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 885).take 219)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 15683).take 460) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "7703005052197 -51 27034291540066305;7\
    1227975921021 -51 27034291540066304;-7891972703257 -51 27034283512168960;-372859007077 -4\
    9 27034283512168449;-965708255169 -49 27034283512168448;-978188809387 -50 2703428350381260\
    8;17101521394389 -51 27034283503780352;1759183318617 -49 27034283503779848;19204510806907 \
    -51 27034283503779841;12508289871859 -51 27034283503779840;10849493837239 -50 270342830340\
    50560;41359355043651 -51 27034283034018304;-2180545639341 -50 27034283034017800;-239171807\
    40529 -51 27034283034017793;-41639415189083 -51 27034283034017792;36798444368291 -52 27034\
    283019338240;3514318233927 -50 27034283019337729;-3454383767839 -51 27034283019337728;1577\
    6282214855 -50 27034282975330304;-1167361608459 -48 27034282975301632;-8633406197515 -51 2\
    7034282975298048;-11197102788827 -51 27034282975297544;-2711272076365 -49 2703428297529753\
    7;1582066727997 -49 27034282975297536;598391603285 -48 27034282969006592;-37423886180565 -\
    51 27034282969006144;9108991984875 -50 27034282969006081;201529822241449 -51 2703428296900\
    6080;7238373835903 -50 27034282966941696;7870962474907 -51 27034282966913024;-452117601866\
    5 -51 27034282966909440;4047935607913 -51 27034282966908936;-16244604795925 -51 2703428296\
    6908929;-52531671794359 -51 27034282966908928;22521893627927 -51 27034282958553088;2183926\
    8117335 -51 27034282958520832;-3543344139477 -49 27034282958520328;-19171686184091 -51 270\
    34282958520321;-893314350011 -50 27034282958520320;5607666530087 -49 27034282952261632;278\
    48383891257 -51 27034282952232960;-24797240019743 -51 27034282952229376;-24141994047045 -4\
    9 27034282952228872;9313560091903 -51 27034282952228865;-5263029667223 -49 270342829522288\
    64;8153354632857 -51 27034282950164480;23919293224577 -51 27034282950135808;-1021659549208\
    7 -52 27034282950132224;-214530272053 -51 27034282950131720;24288040472331 -51 27034282950\
    131713;124100419558013 -51 27034282950131712;-2075576527995 -49 27034240361168897;11733774\
    208939 -49 27034240348585985;36233780514775 -52 27034240346488833;3716276070551 -51 270342\
    40279379969;45290920552889 -52 27034240277282817;19308581210879 -51 27034240019333121;8516\
    016601631 -50 27034240010944513;2507619551323 -51 27034240008847361;224995390073 -46 27034\
    240002555905;74914966893049 -52 27034240000458753;-481785274811 -47 27034223311355904;-163\
    69238544331 -51 27034223311323144;6151933646993 -49 27034223305064448;1434606301215 -47 27\
    034223305031688;-11414742357473 -51 27034223181332480;-22133175466859 -50 2703422318129972\
    0;-53640410111125 -51 27034223181299713;16300999969289 -51 27034223170846720;-322940881277\
    1 -48 27034223170813960;2678851618397 -47 27034223170813953;1229873398741 -49 270342231687\
    49568;2813783774997 -50 27034223168716808;-27379532526219 -51 27034223168716801;3873958373\
    767 -51 27034223166652416;-156368459913 -47 27034223166619656;1713046126657 -51 2703422316\
    6619649;-12929395533551 -51 27034223103737856;5665355624159 -51 27034223103705096;-5177779\
    920657 -51 27034223103705089;853153311983 -47 27034223099543552;-2285344728717 -50 2703422\
    3099510792;12617566077315 -51 27034223099510785;-12160594257699 -50 27034223097413633;-306\
    38158539227 -51 27034222841593856;-53881349251901 -50 27034222841561096;25602199316079 -5\
    1 27034222841561089;16415275237851 -51 27034222839496704;-16356556532229 -49 2703422283946\
    3944;-445467659001 -47 27034222839463937;-34106940057965 -51 27034222835302400;16124876128\
    163 -51 27034222835269640;-2846363307529 -50 27034222835269633;340886174333 -51 2703422283\
    1108096;242461168165 -44 27034222831075336;-3419281422961 -50 27034222831075329;9397469654\
    631 -51 27034222829010944;1287883823113 -48 27034222828978184;-4064220110607 -50 270342228\
    28978177;29446254783995 -51 27034222822719488;-33194884507239 -51 27034222822686728;236604\
    15163685 -51 27034222822686721;5931438179153 -51 27034222820622336;13201117039613 -50 2703\
    4222820589576;-1995358210391 -49 27034222820589569;-543007702015 -47 27034215061159936;195\
    0725790147 -51 27034215061127680;-4469382253671 -51 27034215061127176;-10277388972641 -51 \
    27034215061127169;-9912695352029 -51 27034215061127168;-6505805612369 -50 2703421465850675\
    2;-27199391230897 -51 27034214658478080;8737772535531 -51 27034214658474496;-1446956883108\
    3 -50 27034214658474048;13654572300861 -51 27034214658473992;6755821455305 -49 27034214658\
    473985;858953332983 -45 27034214658473984;-22778199292949 -51 27034214654312448;3034242647\
    857 -51 27034214654280192;4463712143935 -48 27034214654279688;-101948874811969 -51 2703421\
    4654279681;-284328820266541 -51 27034214654279680;6589978013625 -49 27034214652215296;4146\
    230637191 -50 27034214652183040;51650357155377 -51 27034214652182592;-53975900544213 -51 2\
    7034214652182536;47313056412969 -51 27034214652182529;-125357901057053 -51 270342146521825\
    28;3444031594833 -50 27034214648020992;343519708241 -50 27034214647992320;11328136464391 -\
    51 27034214647988232;88203988086803 -51 27034214647988225;34095242104177 -50 2703421464798\
    8224;13969725371861 -51 27034214645923840;29178868913097 -51 27034214645895168;19862384657\
    133 -51 27034214645891136;-11858391265261 -51 27034214645891080;-8043508663845 -50 2703421\
    4645891073;41579837202943 -50 27034214645891072;2288163888907 -51 27034214591397888;-20054\
    69969059 -48 27034214591365632;-999175477479 -50 27034214591365128;-8147224880835 -51 2703\
    4214591365121;-4987425758493 -51 27034214591365120;-22324463245505 -51 27034214578814976;8\
    05952132713 -51 27034214578786304;-8446073039535 -49 27034214578782272;20212018651947 -51 \
    27034214578782216;-13462350812679 -51 27034214578782209;40820730277875 -50 270342145787822\
    08;111324737203 -49 27034214576717824;45505334725 -50 27034214576685064;53655267872559 -5\
    2 27034214576685057;7880421153011 -51 27034214524289024;2838005568327 -50 2703421452425676\
    8;8496859167019 -51 27034214524256264;9612612250409 -51 27034214524256257;-17833928113295 \
    -51 27034214524256256;-10235513754077 -51 27034214511706112;3027787487901 -51 270342145116\
    77440;9119257238759 -51 27034214511673856;31432708865953 -51 27034214511673408;-5601119144\
    0225 -51 27034214511673352;-4918260062485 -51 27034214511673345;53688757962955 -49 2703421\
    4511673344;-3569383292927 -49 27034214509608960;10389407064849 -51 27034214509576704;92282\
    1381863 -49 27034214509576200;-8342453263215 -50 27034214509576193;-1694421020231 -51 2703\
    4214509576192;1219645507707 -48 27034214507511808;-1544399581005 -48 27034214507479552;-74\
    95547614843 -51 27034214507479048;12281027762047 -50 27034214507479041;10345952347997 -50 \
    27034214507479040;-25754524424065 -51 27034214255853568;-1559378668691 -50 270342142558248\
    96;-2004629350699 -50 27034214255821312;-46673294324675 -51 27034214255820808;106089197684\
    9 -51 27034214255820801;1802087876769 -49 27034214255820800;7348545748173 -48 270342142495\
    62112;8263087998603 -51 27034214249533440;4223296893669 -51 27034214249529856;159695936808\
    59 -50 27034214249529408;14826353746001 -51 27034214249529352;-13111827898245 -51 27034214\
    249529345;21739225482913 -51 27034214249529344;-7175079909331 -51 27034214243270656;164243\
    41694609 -51 27034214243241984;2704663289479 -51 27034214243237952;3019534099441 -48 27034\
    214243237896;8092804479779 -51 27034214243237889;4872060413515 -49 27034214243237888;20353\
    38104871 -49 27034214241173504;1739638966083 -51 27034214241144832;-5971121508957 -50 2703\
    4214241140744;460536338521 -47 27034214241140737;-15658880797733 -50 27034214241140736;-14\
    044387090659 -51 27034214239076352;13200684513701 -51 27034214239047680;-2819250177289 -5\
    0 27034214239044096;-414021291647 -46 27034214239043592;13009572460581 -51 270342142390435\
    85;-17014422997547 -51 27034214239043584;950266060937 -49 27034214232784896;-80131939877 -\
    47 27034214232752640;-33786200257903 -51 27034214232752136;-437102714229 -46 2703421423275\
    2129;-8328732782825 -50 27034214232752128;1217718770967 -51 27034214230687744;-33414535320\
    57 -51 27034214230659072;-1969135473619 -49 27034214230654984;56090479025737 -52 270342142\
    30654977;-4987216150899 -50 27034214230654976;9354231353021 -51 27034210560671744;18931827\
    862605 -51 27034210560643072;-2966096919565 -48 27034210560639488;-2550340314363 -50 27034\
    210560638984;-16251405301245 -51 27034210560638977;-4218711196071 -48 27034210560638976;-5\
    605310184055 -51 27034210558574592;-5870859970933 -50 27034210558545920;6251009428107 -51 \
    27034210558541888;3327279876447 -49 27034210558541825;32573351921009 -51 27034210558541824\
    \x3b8897580877667 -51 27034210296430592;93438578851 -48 27034210296401920;-26731322259153 \
    -51 27034210296398336;-307857989117 -48 27034210296397832;-22818684685111 -51 270342102963\
    97825;155957886097 -51 27034210296397824;3305609669671 -51 27034210290139136;396709325608\
    5 -49 27034210290110464;1211963951923 -48 27034210290106880;-8504828240665 -49 27034210290\
    106432;-1528572438847 -50 27034210290106376;18158901024641 -50 27034210290106369;-19851739\
    826853 -51 27034210290106368;-21795140469611 -50 27034210283847680;-3821024337197 -51 2703\
    4210283819008;6723890751985 -51 27034210283814976;10343019883611 -50 27034210283814920;-37\
    131998922083 -50 27034210283814913;116224715982327 -51 27034210283814912;-13220874953 -46 \
    27034210281750528;203790796837 -48 27034210281721856;39382161706251 -51 27034210281718272;\
    -7083362835185 -49 27034210281717768;32370398821699 -51 27034210281717761;17899992360431 -\
    49 27034210281717760;-37669967451997 -51 27034210223030272;22540691186687 -51 270342102230\
    01600;-28160867947341 -51 27034210222997568;-3313950191317 -49 27034210222997512;-13823623\
    741497 -51 27034210222997505;-72558260759039 -50 27034210222997504;3414592347563 -51 27034\
    210214641664;809201696089 -48 27034210214612992;13766193741451 -51 27034210214609408;-3298\
    173188429 -51 27034210214608904;-13153351384999 -50 27034210214608897;176140777285699 -51 \
    27034210214608896;-4194264604433 -51 27034210212544512;776478572767 -51 27034210212515840;\
    5677942533269 -51 27034210212511752;-1409396295095 -50 27034210212511745;-29297406923691 -\
    51 27034210212511744;1988078316807 -49 27034209954594816;-1022402793437 -48 27034209954566\
    144;2477866155281 -50 27034209954562112;-11053576466399 -50 27034209954562056;-27096154728\
    813 -51 27034209954562049;48604320477187 -51 27034209954562048;10020390261087 -51 27034209\
    946206208;-52970439489419 -51 27034209946177536;-8803411639861 -50 27034209946173952;-1985\
    403637623 -49 27034209946173448;-6968355105355 -49 27034209946173441;60126483482229 -49 27\
    034209946173440;-17816617462935 -51 27034209944109056;-3384163471933 -48 27034209944080384\
    \x3b9365144269731 -51 27034209944076296;-8708659380899 -51 27034209944076289;-841965741914\
    55 -51 27034209944076288;-1856982033679 -51 27034209935720448;-631074622077 -50 2703420993\
    5691776;-19202494937685 -50 27034209935687688;4371881048415 -49 27034209935687681;-8084480\
    80725 -45 27034209935687680;-38720120797519 -51 27030391858659336;-8972682099491 -51 27030\
    391858659329;9980953025743 -50 27030391856562240;-7553867240479 -51 27030391856562177;2618\
    501657741 -50 27030391850270728;1046270855403 -48 27030391850270721;-21953335898259 -51 27\
    030391848173632;1211350263125 -50 27030391848173569;13259729132063 -51 27030391728635968;-\
    2771346544901 -49 27030391728635905;17326443125925 -51 27030391713955904;-10315849776083 -\
    51 27030391713955841;20054294166741 -51 27030391711858689;6443829139669 -50 27030391709761\
    537;-501669259111 -46 27030323413910016;-1023759935591 -51 27030323413909512;-354347831266\
    1 -51 27030323413909505;-5672002130575 -51 27030323411812864;12227816778381 -51 2703032341\
    1812416;280407760985 -47 27030323411812353;60140416314721 -52 27030323407622144;6401865188\
    0165 -51 27030323407618560;-1121697080151 -48 27030323407618056;10499250427633 -51 2703032\
    3407618049;74826112931193 -52 27030323405524992;74099389896877 -52 27030323405521408;-9790\
    545900005 -51 27030323405520960;7544235641453 -50 27030323405520897;3791017395545 -51 2703\
    0323139186688;-8167347693371 -49 27030323139183104;-12589480311829 -50 27030323139182656;-\
    10245693091685 -49 27030323139182600;-3078731778371 -49 27030323139182593;6537445102099 -5\
    0 27030323137089536;14760543167689 -51 27030323137085952;-3038971256775 -51 27030323137085\
    504;-4893751251197 -48 27030323137085441;72180459699871 -52 27030323130794496;845977904452\
    1 -51 27030323130793992;-9179151279895 -51 27030323130793985;61853427895995 -51 2703032312\
    8697344;-8699714144651 -50 27030323128696896;-162358272695 -51 27030323128696833;-61394321\
    23483 -51 27030323009163264;-4079361482721 -50 27030323009159680;34738333598965 -51 270303\
    23009159232;-13262753192717 -49 27030323009159169;-894058544333 -50 27030323002871808;2101\
    6849420905 -51 27030323002868224;13147316674813 -51 27030323002867776;49926775675781 -51 2\
    7030323002867713;-7893706206161 -50 27030322994483200;-9560816338169 -50 27030322994479616\
    \x3b344294222019 -49 27030322994479168;13854026587795 -50 27030322994479105;-497833550596\
    5 -50 27030322992382464;7989018730761 -50 27030322992381953;7906585531639 -49 270303229902\
    88896;101402931149349 -52 27030322990285312;5619231394821 -51 27030322990284801;4239433031\
    759 -52 27030319320269312;24142529695919 -51 27030319318172160;4081833400929 -51 270303188\
    50507264;-2157451066469 -50 27030318850506816;-5648535347869 -51 27030318850506760;-994574\
    0675769 -51 27030318850506753;-5157555347133 -49 27030318848410112;5041464606979 -50 27030\
    318848409664;-5045856652515 -49 27030318848409601;-31760477779215 -51 27030318844215808;-2\
    3938191243495 -51 27030318844215304;-4707322274893 -50 27030318844215297;-462753008179 -5\
    0 27030318842118656;-397528171143 -49 27030318842118208;-1295942495807 -48 270303188421181\
    45;141324611774853 -52 27030318835827200;-39077109237817 -51 27030318835826696;53183226577\
    91 -50 27030318835826689;7916275785465 -49 27030318833730048;1392887493461 -48 27030318833\
    729600;946495995539 -51 27030318833729537;1215348007885 -50 27030318714192384;-28248181476\
    5 -48 27030318714191936;-909539213267 -50 27030318714191873;6983085923129 -51 270303186995\
    12320;-7023938887781 -51 27030318699511872;-5691824712393 -49 27030318699511809;2816781005\
    5127 -52 27030318695318016;-3723014457079 -51 27030318695317505;39531373594331 -52 2702599\
    4288202240;20895497571527 -51 27025994288201736;2798578078185 -49 27025994288201729;-68791\
    42905087 -49 27025994286104640;34632231405 -48 27025994286104584;4456556456791 -51 2702599\
    4286104577;-678699143969 -48 27025993950560768;-43133724898215 -51 27025993950560320;-3568\
    8545818589 -50 27025993950560264;21979594372529 -51 27025993950560257;4911250870257 -51 27\
    025993948463616;-2164564358693 -50 27025993948463112;19101112738775 -51 27025993948463105;\
    63382316208199 -52 27025993940075008;-10860112330319 -51 27025993940074504;34797236341813 \
    -51 27025993940074497;-1451215601071 -50 27025993818440192;-25753355868925 -51 27025993818\
    439744;-9462614453275 -50 27025993818439688;-23981590731999 -51 27025993818439681;-3444655\
    4340737 -51 27025993816342592;-6071542564543 -51 27025993816342536;1398302111761 -50 27025\
    993816342529;-9122184152617 -51 27025993814245888;-47107853306149 -51 27025993814245440;-1\
    9737782019431 -50 27025993814245384;5510676072299 -49 27025993814245377;870349557355 -51 2\
    7025993812148736;-5618497849541 -49 27025993812148232;-11730318115393 -50 2702599381214822\
    5;304045637085 -45 27025993810051136;-7193397137979 -51 27025993810051080;-8185357685163 -\
    50 27025993810051073;7974070901619 -51 27025993805857280;9217024692117 -51 270259938058568\
    32;39631757897159 -51 27025993805856776;-28028893042151 -51 27025993805856769;236971687199\
    45 -50 27025993803760128;-13029141746281 -50 27025993803759624;6280579619453 -50 270259938\
    03759617;-51471970928117 -51 27025993801662528;-5208583950675 -51 27025993801662472;521193\
    2896795 -49 27025993801662465;5946618574035 -50 27025993749234176;-21473950274881 -51 2702\
    5993749233728;-24312381217401 -50 27025993749233672;68545421275333 -51 27025993749233665;3\
    857696822147 -50 27025993747137024;-9360346917259 -48 27025993747136520;50166171608747 -5\
    1 27025993747136513;3054876583403 -50 27025993742942720;-4750668957 -43 27025993742942272;\
    -35799591922439 -51 27025993742942216;-10786147466759 -48 27025993742942209;859128913113 -\
    49 27025993740845568;-852407871689 -51 27025993740845064;-6133101144993 -51 27025993740845\
    057;-1159749377689 -48 27025993738748416;-5481960949339 -50 27025993738747912;279752367042\
    7 -50 27025993738747905;-14872699362233 -51 27025993734554112;-21983166923209 -51 27025993\
    734553664;27194528395267 -51 27025993734553608;43149401294207 -51 27025993734553601;451515\
    2135101 -48 27025993732456960;487187529631 -48 27025993732456456;115159025697269 -52 27025\
    993732456449;1371891783863 -50 27025993682125312;36063020094207 -51 27025993682124864;-735\
    3257335631 -50 27025993682124808;-11967321428985 -50 27025993682124801;-26863642150133 -5\
    1 27025993671639552;58991151264161 -51 27025993671639048;11470591373063 -51 27025993671639\
    041;2221801589399 -48 27025993667445248;13391209919989 -51 27025993667444800;-119153965257\
    1 -50 27025993667444744;1732339360957 -47 27025993667444737;2632737623369 -51 270259936653\
    48096;17433241362923 -50 27025993665347592;11820782993 -51 27025993665347585;437947063986\
    9 -48 27025993663250944;11262996780233 -50 27025993663250440;17969026386453 -52 2702599366\
    3250433;-4507060002895 -51 27025992140722176;9248402928105 -50 27025992140718088"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-45517449\
    28857 -50 27025992140718081;8336570645711 -50 27025992138625024;586524907545 -47 270259921\
    38620992;3587294664791 -48 27025992138620936;-836956265723 -50 27025992138620929;-40829310\
    87527 -51 27025991803109376;-1143794887933 -51 27025991803080704;-13362418898561 -51 27025\
    991803076672;-35506452994361 -51 27025991803076616;9000557541339 -51 27025991803076609;204\
    7037959987 -49 27025991800979457;-8433521752653 -51 27025991792590849;5145352273271 -50 27\
    025991670988800;-39523884244079 -51 27025991670960128;-36301995384695 -51 2702599167095609\
    6;-36037359307763 -51 27025991670956040;2232617617125 -51 27025991670956033;-1498085355311\
    9 -51 27025991668891648;-15590297669935 -50 27025991668862976;-1545161181713 -47 270259916\
    68858944;13042149051313 -51 27025991668858888;-15370492050631 -50 27025991668858881;200923\
    14495585 -51 27025991666794496;13543359224321 -51 27025991666765824;10916666260377 -51 270\
    25991666761792;-11566741630217 -51 27025991666761736;-4755604410945 -51 27025991666761729;\
    -81076454529 -49 27025991664668672;21759216855403 -51 27025991664664584;5011943917473 -50 \
    27025991664664577;-4217620105901 -50 27025991662571520;-3984379900769 -50 2702599166256748\
    8;-4577949565245 -51 27025991662567432;3263110089537 -50 27025991662567425;999041418813 -5\
    1 27025991658405888;4378420279005 -48 27025991658377216;11415700417099 -51 270259916583731\
    84;17436439146669 -51 27025991658373128;-896189651871 -49 27025991658373121;-383084527938\
    5 -50 27025991656308736;3105650942663 -48 27025991656280064;-21273169558023 -51 2702599165\
    6275976;7413817081881 -51 27025991656275969;3848569966217 -50 27025991654211584;2153174842\
    971 -51 27025991654182912;-10758040154981 -51 27025991654178880;-4539333289429 -51 2702599\
    1654178824"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1104).take 125) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rows).drop 80).take 125 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 80 125 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 16143).take 463) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows).drop 271).take 463 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 271 463 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 588
    (certificateNumeral% "578322188754180675622155479465300086528868958845078434546060441362612\
    5601892152103453510771955008235878998826589219331406356114886675666053234492366327991366\
    9130217459892020397438205976374514991385086298902518362701585460327574280075529480753427\
    471874171879312306303021329787078041463704185031389009503573")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1104).take 125)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 16143).take 463) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15606787219749 -51 27025991654178817\
    \x3b-768708165903 -50 27025991601782784;5166206510437 -51 27025991601754112;-3672606153039\
    7 -51 27025991601750080;-11854290453051 -51 27025991601750024;1922631494135 -47 2702599160\
    1750017;5154753755341 -50 27025991599685632;-2588810248013 -50 27025991599656960;-47403596\
    795355 -51 27025991599652872;9624342709345 -49 27025991599652865;8671262268681 -49 2702599\
    1595491328;7703249758385 -51 27025991595462656;2843559188905 -50 27025991595458624;-160725\
    40753271 -51 27025991595458568;-42099056543261 -51 27025991595458561;-3620538869901 -50 27\
    025991593365504;-2003187494599 -49 27025991593361416;2146134684239 -51 27025991593361409;1\
    3263923835507 -50 27025991591297024;11751986123303 -50 27025991591268352;48966604677593 -5\
    1 27025991591264264;5324431134965 -51 27025991591264257;24909705413673 -51 270259915871027\
    20;-22355371518907 -50 27025991587074048;-19064198025295 -51 27025991587070016;-1362340545\
    73 -46 27025991587069960;-1445953163927 -48 27025991587069953;-4723214944181 -50 270259915\
    85005568;777778879569 -51 27025991584976896;-193464689835 -46 27025991584972808;3701535523\
    893 -51 27025991584972801;-4754191396661 -50 27025925568729088;78310196820819 -52 27025925\
    568725504;-22002416021831 -50 27025925568725000;1865611724339 -51 27025925568724993;201450\
    032485 -50 27025925566631936;-305495055349 -51 27025925566628352;5193176259459 -50 2702592\
    5566627904;3001478324831 -51 27025925566627848;16789610369023 -51 27025925566627841;900194\
    0951195 -51 27025925499523072;315207979199 -45 27025925499519488;21289877774707 -51 270259\
    25499519040;-3543478312661 -51 27025925499518984;19767874099235 -51 27025925499518977;5290\
    5785889839 -52 27025925497422336;13027883642033 -51 27025925497421832;57372972391 -44 2702\
    5925497421825;-4238859865391 -51 27025925367402496;2149032325791 -51 27025925367398912;590\
    9708055135 -51 27025925367398464;-11351388977715 -51 27025925367398408;-6606734574411 -50 \
    27025925367398401;38998339748717 -51 27025925365305344;1006565077849 -48 27025925365301760\
    \x3b-1512862033501 -51 27025925365301312;3063413818089 -48 27025925365301256;163883246462\
    7 -49 27025925365301249;1907886522447 -49 27025925363208192;25412966943207 -51 27025925363\
    204608;2104371450823 -49 27025925363204160;6738771987929 -51 27025925363204104;-2198935171\
    837 -47 27025925363204097;15411909183491 -51 27025925361111040;85994787531843 -52 27025925\
    361107456;-1130604551329 -46 27025925361106952;39029937602907 -51 27025925361106945;153675\
    93477705 -51 27025925359013888;372534671425 -47 27025925359010304;-22677170836671 -51 2702\
    5925359009856;7544235641453 -50 27025925359009800;3734712574133 -48 27025925359009793;1013\
    5660907791 -51 27025925231087616;4628904596317 -50 27025925231084032;-8247405488753 -51 27\
    025925231083584;-38987077768047 -51 27025925231083528;6464854794561 -49 27025925231083521;\
    292998323711 -49 27025925228986880;-18333532597521 -51 27025925228986376;6549270083807 -5\
    0 27025925228986369;3448762367519 -49 27025925224796160;-619273960777 -45 2702592522479257\
    6;-12110051676567 -50 27025925224792128;-29602535825519 -50 27025925224792072;59229923342\
    1 -48 27025925224792065;31599274224419 -51 27025925220598272;34963331697911 -51 2702592522\
    0597768;-21069541852489 -51 27025925220597761;-36775735272223 -51 27025925098967040;116050\
    99354459 -51 27025925098963456;-728292115699 -51 27025925098963008;-10014126225007 -51 270\
    25925098962952;4293102030829 -50 27025925098962945;-5171528842343 -50 27025925096869888;65\
    79483852437 -49 27025925096866304;19355031317151 -51 27025925096865856;5707278727787 -50 2\
    7025925096865800;-29326440549873 -51 27025925096865793;-18845048092485 -51 270259250947727\
    36;19724644042533 -50 27025925094769152;-31264342662141 -51 27025925094768704;329852767511\
    17 -51 27025925094768648;-5746288956905 -51 27025925094768641;509397191663 -49 27025925092\
    675584;-18845890359471 -51 27025925092672000;3562572139235 -49 27025925092671552;-44021131\
    178541 -51 27025925092671496;-21767093320379 -50 27025925092671489;12564594377857 -51 2702\
    5925090578432;1790543169877 -51 27025925090574848;271183210811 -50 27025925090574400;-2252\
    7061187361 -51 27025925090574344;-13707956810249 -50 27025925090574337;39035962841029 -51 \
    27025925086384128;14770923648351 -50 27025925086380544;-50255136794953 -51 270259250863800\
    96;14272614756469 -50 27025925086380040;-53134885393831 -51 27025925086380033;-48042583586\
    3 -49 27025925084286976;29111256016193 -51 27025925084283392;-19084319771723 -51 270259250\
    84282888;11824148237699 -50 27025925084282881;-371083284015 -50 27025925082189824;29940371\
    48183 -50 27025925082186240;-16901375620781 -50 27025925082185792;5327573701107 -51 270259\
    25082185736;-3608425330791 -49 27025925082185729;752340053987 -50 27025925029761024;532695\
    24538453 -51 27025925029757440;153135647317 -46 27025925029756992;1535609052077 -50 270259\
    25029756936;8300431419545 -51 27025925029756929;6156083124273 -49 27025925027663872;-54983\
    87595471 -51 27025925027660288;-23513574602681 -50 27025925027659784;20099521223719 -51 27\
    025925027659777;-54354801283107 -51 27025925023469568;-25676402606417 -50 2702592502346598\
    4;12634932293491 -51 27025925023465536;-4413953187137 -48 27025925023465480;-2869023168792\
    9 -50 27025925023465473;-3425072009851 -50 27025925019275264;4846332690241 -51 27025925019\
    271680;6091891160627 -51 27025925019271176;-7221831815199 -50 27025925019271169;9101077777\
    101 -51 27025925015080960;-3335424543221 -50 27025925015077376;-35965867755089 -51 2702592\
    5015076928;5526110851373 -50 27025925015076872;30674283423695 -50 27025925015076865;392199\
    1540593 -49 27025925012983808;103766711550699 -52 27025925012980224;-9063136628901 -51 270\
    25925012979720;1485739924813 -48 27025925012979713;-4845209726995 -49 27025924962652160;-3\
    2898930877039 -51 27025924962648576;4881445620313 -50 27025924962648128;-31546973296961 -5\
    1 27025924962648072;3878642350291 -50 27025924962648065;-108857430819 -46 2702592496055500\
    8;1870975491497 -47 27025924960551424;-6716195555661 -51 27025924960550920;-706244667613 -\
    50 27025924960550913;5476657147995 -49 27025924956360704;1062939276929 -50 270259249563571\
    20;15213974467067 -51 27025924956356672;39337028832995 -51 27025924956356616;975276046473\
    9 -51 27025924956356609;-15788970220645 -51 27025924952166400;-2517076507505 -51 270259249\
    52162816;20622117670913 -50 27025924952162312;-11748313860633 -51 27025924952162305;376424\
    0855593 -50 27025924947972096;2721563998139 -50 27025924947968512;32868171877203 -51 27025\
    924947968064;-11001874446813 -51 27025924947968008;-14841813696303 -50 27025924947968001;4\
    445491870475 -50 27025924945874944;-4320486529413 -50 27025924945871360;5431554594799 -50 \
    27025924945870856;7205297521807 -49 27025924945870849;3547574254501 -50 27025924943777792;\
    109141408341845 -52 27025924943774208;3634211700949 -50 27025924943773704;-3950825101107 -\
    51 27025924943773697;284316054563 -46 27025923421245440;-5334506356241 -51 270259234212413\
    52;-13777792486597 -50 27025923421241345;2901495487307 -49 27025923419148288;-158293997144\
    89 -51 27025923419144256;-46551837401 -50 27025923419144200;22674378909427 -51 27025923419\
    144193;-16775308513967 -51 27025923352039424;21708172325375 -51 27025923352035329;59861402\
    73701 -49 27025923219918848;-7996931054979 -51 27025923219914816;-565039324397 -51 2702592\
    3219914760;-5857480333729 -49 27025923219914753;490772323969 -47 27025923217821696;-892116\
    3678887 -50 27025923217817664;10033783802101 -51 27025923217817608;11291149271757 -51 2702\
    5923217817601;-1461156394413 -49 27025923215724544;2351906431271 -50 27025923213627392;-29\
    2315363287 -50 27025923211530240;-21507839172329 -51 27025923083603968;-25892408497383 -5\
    1 27025923083599936;-7001979776129 -49 27025923083599880;9895824047919 -49 270259230835998\
    73;4043775172297 -50 27025923081502721;-22992297984533 -51 27025923077312512;-696485224982\
    1 -49 27025923077308480;-1469994199493 -48 27025923077308424;-707199403113 -46 27025923077\
    308417;13770261490543 -50 27025923073114113;-24683201677443 -50 27025922951483392;-1431953\
    332727 -50 27025922951479360;-3611027402567 -51 27025922951479304;881677314157 -51 2702592\
    2951479297;-2877198678253 -49 27025922949386240;10264132712541 -51 27025922949382208;70665\
    40387811 -51 27025922949382152;4520314879681 -50 27025922949382145;2927747685199 -48 27025\
    922947289088;1318253186337 -48 27025922947284993;11082291063131 -51 27025922945191936;4646\
    89968809 -50 27025922945187904;-43712085705 -46 27025922945187848;3527276132887 -50 270259\
    22945187841;-4636466784155 -48 27025922943094784;-34723591325519 -51 27025922943090752;-91\
    290929605 -50 27025922943090696;7256805949 -48 27025922943090689;27924187602367 -51 270259\
    22938900480;2339089107335 -51 27025922938896448;4275587346021 -50 27025922938896392;-42556\
    465422213 -51 27025922938896385;7468003503571 -51 27025922936803328;-1286685474081 -50 270\
    25922936799240;-20047131436257 -51 27025922936799233;5293769467319 -51 27025922934706176;-\
    558117189335 -51 27025922934702144;-500372780295 -46 27025922934702088;6466465756237 -49 2\
    7025922934702081;-7771802773355 -49 27025922882277376;-7811599617175 -50 27025922882273344\
    \x3b185403005445 -49 27025922882273288;14067125223993 -51 27025922882273281;1685498211348\
    5 -51 27025922880180224;3146788608641 -51 27025922880176129;-21264166960731 -51 2702592287\
    5985920;-10182915504201 -50 27025922875981888;-12598882901475 -51 27025922875981832;-12251\
    6514083 -46 27025922875981825;4004589463561 -50 27025922871791616;6288045653145 -50 270259\
    22871787528;2524152725247 -51 27025922871787521;1387710939733 -50 27025922867597312;318491\
    6913683 -51 27025922867593280;-184127296629 -46 27025922867593224;1406703010521 -49 270259\
    22867593217;17158926079087 -51 27025922865500160;1794857236241 -50 27025922865496072;17353\
    577972859 -51 27025922865496065;1986208037459 -51 27025921273758208;38098392435 -47 270259\
    21271661056;411957861063 -50 27025920936116736;1879085901201 -50 27025920936116288;-994574\
    0675769 -51 27025920936116232;-2790297502609 -50 27025920936116225;-2036907413565 -49 2702\
    5920934019080;11920121611175 -51 27025920934019073;12552160977279 -50 27025920925630472;-9\
    032512629375 -51 27025920925630465;-11145118675123 -51 27025920803996160;-2157451066469 -5\
    0 27025920803995712;-1200239829655 -50 27025920803995656;9694357238717 -50 270259208039956\
    49;1816426934383 -50 27025920801899008;4001262702319 -50 27025920801898560;-5045856652515 \
    -49 27025920801898504;-32849922346057 -51 27025920801898497;8645188070411 -49 270259207998\
    01856;-5862787462005 -50 27025920799801408;-7504905313409 -51 27025920799801352;2916513204\
    7571 -50 27025920799801345;-1703030033115 -49 27025920797704704;-21634569627239 -51 270259\
    20797704200;7845361783587 -51 27025920797704193;-2753970287021 -50 27025920795607552;-2650\
    865315853 -49 27025920795607104;-1295942495807 -48 27025920795607048;-2906299363229 -50 27\
    025920795607041;-20717430873361 -50 27025920791413248;-24551723203629 -50 2702592079141280\
    0;5265307888957 -49 27025920791412744;-8202671144367 -50 27025920791412737;-5624720576247 \
    -50 27025920789316096;-16971888145555 -50 27025920789315592;59303679307431 -51 27025920789\
    315585;2618999360053 -50 27025920787218944;433901160977 -46 27025920787218496;94649599553\
    9 -51 27025920787218440;31470162939711 -50 27025920787218433;-13379429770283 -51 270259206\
    67681280;589797075209 -51 27025920667680832;-909539213267 -50 27025920667680776;1660250383\
    691 -50 27025920667680769;5832986180151 -51 27025920657195520;4444265777235 -51 2702592065\
    7195016;-10378469353767 -51 27025920657195009;7618155253585 -51 27025920653001216;-2109046\
    0849917 -51 27025920653000768;-24284155901429 -51 27025920653000712;34607171626513 -51 270\
    25920653000705;8365916533227 -51 27025920648806912;-7814289883385 -51 27025920648806408;28\
    48800342181 -51 27025920648806401;-828781197219 -51 27025719343186432;32774601862215 -51 2\
    7025719343185921;5382054969811 -50 27025719338992128;-2900256123661 -51 27025719338991680;\
    8371851887537 -50 27025719338991624;1573208201631 -50 27025719338991617;-2280065884043 -5\
    0 27025719208972288;-291274069175 -48 27025719208968704;-1120426405835 -49 270257192089682\
    56;14658830071289 -50 27025719208968200;-1767384974151 -48 27025719208968193;480947334675\
    3 -51 27025719206871104;16250386831247 -51 27025719206871041;-2693031307881 -51 2702571920\
    4777984;14991773648921 -51 27025719204774400;-15716289042849 -51 27025719204773952;9100639\
    97919 -51 27025719204773896;-1847808875461 -51 27025719204773889;-5200813115033 -51 270257\
    19200579648;6474467565421 -50 27025719200579592;-2284988774761 -49 27025719200579585;-3232\
    773652125 -49 27025719137669120;-1885084511457 -49 27025719137665536;-349383422257 -51 270\
    25719137665088;23071145328851 -51 27025719137665032;-26523669401523 -51 27025719137665025;\
    -993094959865 -50 27025719133474816;-4318630596357 -51 27025719133471232;-11102698305891 -\
    51 27025719133470784;2710992580293 -48 27025719133470728;-2969901229211 -51 27025719133470\
    721;5984352475823 -50 27025719131374080;-8417390995341 -50 27025719131373569;-166517227503\
    99 -51 27025719007645696;403561056901 -47 27025719007641664;31290515548671 -51 27025719007\
    641608;-10622738643129 -50 27025719007641601;-18714128226613 -50 27025719005548544;1795685\
    130663 -51 27025719005544960;1342989299065 -50 27025719005544512;27645955061427 -51 270257\
    19005544456;-28876416876519 -50 27025719005544449;-4826774711865 -50 27025719003451392;-89\
    63352625437 -51 27025719003447808;-39591135584281 -51 27025719003447360;3033759404447 -51 \
    27025719003447304;-55695875544787 -51 27025719003447297;5241842533641 -51 2702571899925708\
    8;-4530541118313 -51 27025718999253504;-5951142030303 -51 27025718999253056;1417574852789 \
    -48 27025718999253000;-96896735267407 -51 27025718999252993;-11205514214183 -51 2702571899\
    7159936;7185102872617 -51 27025718997156352;-5060664224421 -48 27025718997155904;140088597\
    88761 -51 27025718997155848;-104041758220659 -51 27025718997155841;6498210919405 -51 27025\
    718995059200;-47950677977 -51 27025718995058752;-20582837508383 -50 27025718995058689;4051\
    508400799 -49 27025718992965632;2740155481445 -50 27025718992961600;1088368814835 -46 2702\
    5718992961544;-2382262667009 -51 27025718992961537;5778320282557 -50 27025718936342528;168\
    266528949 -47 27025718936338944;-11631904321239 -50 27025718936338496;6751133041 -41 27025\
    718936338440;-628326051201 -48 27025718936338433;-15564839071729 -51 27025718932144192;230\
    38073620671 -51 27025718932144136;311042994985 -48 27025718932144129;20996414190465 -51 27\
    025718930047488;-10083708799803 -51 27025718930047040;-51867527249919 -51 2702571893004697\
    7;19441898297445 -51 27025718925856768;23618674212859 -51 27025718925853184;-416872244288\
    1 -48 27025718925852736;1312672045253 -51 27025718925852680;-1770861143907 -51 27025718925\
    852673;-15713334651407 -51 27025718923755584;10351205424643 -51 27025718923755521;-3517496\
    15317 -51 27025718806319104;37810250139821 -51 27025718806315520;-9196764944637 -51 270257\
    18806315072;4500016120545 -49 27025718806315016;22318212178431 -51 27025718806315009;21337\
    457510679 -51 27025718804221952;12598514495905 -51 27025718804218368;-1791669338057 -49 27\
    025718804217920;-9729973316099 -49 27025718804217864;-3480446753055 -48 27025718804217857;\
    -20708627638675 -51 27025718802124800;373226331003 -49 27025718802121216;-14208930468979 -\
    50 27025718802120768;13327164528913 -50 27025718802120712;-8969040892819 -49 2702571880212\
    0705;1611073446691 -51 27025718797930496;811341557289 -50 27025718797926912;-363521306436\
    7 -50 27025718797926464;3959694492311 -49 27025718797926408;11490928288727 -50 27025718797\
    926401;18296890175861 -51 27025718795833344;65713589990405 -51 27025718795829760;570173688\
    9479 -49 27025718795829312;-2413843382737 -48 27025718795829256;-16259737262547 -51 270257\
    18795829249;6175917551199 -51 27025718793736192;944977040371 -49 27025718793732608;1906063\
    0607803 -51 27025718793732160;63761740671417 -51 27025718793732104;3987781799845 -50 27025\
    718793732097;-2633630046883 -49 27025718791639040;12454340443733 -51 27025718791635456;161\
    2240209259 -48 27025718791635008;-13752163300127 -51 27025718791634952;2423596470601 -51 2\
    7025718791634945;-18741700328019 -51 27025718789541888;6930964750571 -51 27025718789538304\
    \x3b-5526830453165 -51 27025718789537856;316438694391 -44 27025718789537800;317226410197 -\
    46 27025718789537793;-8414438260813 -51 27025718787441152;821210171993 -51 270257187874407\
    04;-9030485215553 -50 27025718787440641;2015546798749 -50 27025718785347584;-861972048123\
    9 -50 27025718785344000;3335188332919 -51 27025718785343552;36408103987727 -51 27025718785\
    343496;1024367791237 -51 27025718785343489;-11892551640487 -51 27025715182436360;-10440082\
    880283 -51 27025715115360256;37573138172423 -51 27025715115328000;-2458236543221 -49 27025\
    715115327496;14330153035627 -51 27025715115327489;5823625741841 -50 27025715113263104;1521\
    8716560905 -51 27025715113230848;-391605673615 -50 27025715113230344;-3372238240837 -51 27\
    025715113230337;4651246769237 -50 27025715048251392;5137292528441 -50 27025715048219136;27\
    497970794385 -50 27025715048218632;8037968159745 -50 27025715048218625;-19536166349877 -5\
    1 27025715046154240;2367142949259 -49 27025715046121984;11442010688811 -51 270257150461215\
    36;1641181232259 -51 27025715046121480;-12638958647157 -50 27025715046121473"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "918481484497\
    7 -50 27025715044024832;23422304351919 -51 27025715044024384;5926889863465 -49 27025715044\
    024328;-12586963437597 -51 27025715044024321;-2174656500977 -50 27025714914033664;85011885\
    7495 -50 27025714914001408;-6103089618965 -48 27025714914000904;-24067021706765 -51 270257\
    14914000897;-9256638864309 -51 27025714911936512;-5686451383191 -51 27025714911904256;9792\
    129369131 -51 27025714911903808;8051229038427 -49 27025714911903752;20228190903871 -51 270\
    25714911903745;9017937134427 -51 27025714909839360;7396310991047 -50 27025714909807104;-10\
    572863077391 -51 27025714909806656;-27050652999847 -50 27025714909806600;-105566742323 -4\
    7 27025714909806593;854082636235 -47 27025714905645056;-4725529389093 -50 2702571490561280\
    0;-271106773237 -51 27025714905612352;16780808524987 -51 27025714905612296;-7795394035371 \
    -51 27025714905612289;3406961318185 -51 27025714846924800;13012526029145 -50 2702571484689\
    2544;-9532724942465 -51 27025714846892040;22183060786313 -51 27025714846892033;-1160996606\
    9007 -50 27025714844827648;-1197211425901 -50 27025714844795392;9427922319613 -51 27025714\
    844794888;2845667797605 -51 27025714844794881;12584559148069 -50 27025714842730496;3751537\
    923529 -49 27025714842698240;-6026840568093 -51 27025714842697792;22498692661279 -51 27025\
    714842697736;-3242309377131 -47 27025714842697729;-1844860332163 -49 27025714838536192;747\
    9751117563 -50 27025714838503936;-13465789884485 -50 27025714838503488;25434855884083 -51 \
    27025714838503432;5517641938797 -50 27025714838503425;20131134363657 -51 27025714836439040\
    \x3b6906130614527 -49 27025714836406784;-13575644055151 -51 27025714836406280;-63207251604\
    31 -51 27025714836406273;984956449021 -51 27025714779815936"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1229).take 219) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rows).drop 205).take 219 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 205 219
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 16606).take 408) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows).drop 222).take 408 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 222 408 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 627
    (certificateNumeral% "167215766352139384393971952548807159825070081977938376097719667921121\
    9133188308070099641271704501012210936960454974634116256273288459290866849875759142817891\
    4139692688879894602498946219989730774909470724569773943141048248732853797597166815430809\
    00717599232413805717316835751872002323347114144984214661058900")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1229).take 219)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 16606).take 408) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-246384185691 -50 27025714779783680;-\
    10166449711443 -50 27025714779783176;-479871145803 -50 27025714779783169;-11100566789683 -\
    51 27025714777718784;1298010283195 -48 27025714777686528;13517362864835 -51 27025714777686\
    080;5011943917473 -50 27025714777686024;21787196118435 -51 27025714777686017;-104794434685\
    9 -49 27025714775589376;-4896106282965 -51 27025714775588928;-380729671997 -51 27025714775\
    588872;-26637680088575 -51 27025714775588865;-1310866366879 -47 27025714771427328;10578458\
    32241 -50 27025714771395072;1559012194645 -47 27025714771394624;-64982044765 -44 270257147\
    71394568;2388729866867 -49 27025714771394561;-5166696743025 -50 27025714769330176;56878975\
    37491 -51 27025714769297920;-3222923642699 -50 27025714769297472;-377221540931 -45 2702571\
    4769297416;-3966349319939 -50 27025714769297409;-9072930489589 -50 27025714767200768;-2566\
    353189063 -51 27025714767200320;10544630392925 -51 27025714767200264;-6849977975129 -51 27\
    025714767200257;5671250788071 -50 27025714712674312;2939243159923 -50 27025714710609920;36\
    95394534975 -49 27025714710577664;14666444006485 -50 27025714710577216;4772554808085 -49 2\
    7025714710577160;-24397384386035 -50 27025714710577153;-5950205929153 -51 2702571470851276\
    8;2433649202443 -51 27025714708480512;-44745514229225 -51 27025714708480064;1232289264946\
    5 -50 27025714708480008;-12316965478225 -50 27025714708480001;-10919953427529 -51 27025714\
    704318464;-2615068239355 -48 27025714704286208;-21251957078869 -51 27025714704285760;25183\
    755516557 -51 27025714704285704;-25522722679837 -51 27025714704285697;-1920632401439 -48 2\
    7025714702221312;-7880879068507 -51 27025714702189056;-15458690496615 -51 2702571470218860\
    8;42918675213877 -51 27025714702188552;-29347112055643 -50 27025714702188545;-125081921678\
    9 -49 27025714700124160;9719988462901 -49 27025714700091904;16350121165943 -51 27025714700\
    091456;-8370960044691 -49 27025714700091400;26227121583239 -51 27025714700091393;126560089\
    06891 -51 27025714697994248;-9855842782255 -51 27025714645598208;2689838200239 -51 2702571\
    4645565952;-1833513975761 -50 27025714645565448;2643588034303 -51 27025714645565441;209265\
    8692541 -48 27025714643501056;12624147116683 -50 27025714643468800;-4108478800783 -49 2702\
    5714643468352;417391677735 -47 27025714643468296;-10694373636915 -51 27025714643468289;-33\
    1081206405 -49 27025714641403904;-11763476498351 -50 27025714641371648;-5484473114249 -49 \
    27025714641371200;5771773567745 -50 27025714641371144;-9039156394767 -50 27025714641371137\
    \x3b-12901137837529 -51 27025714637209600;-545868213813 -47 27025714637177344;-37150934809\
    67 -49 27025714637176896;-17347359132539 -50 27025714637176840;1185964417723 -49 270257146\
    37176833;190498338097 -51 27025714635112448;17466553509427 -51 27025714635080192;-94654538\
    6519 -51 27025714635079744;4686058246907 -51 27025714635079688;-1109176734953 -47 27025714\
    635079681;-2264842339483 -51 27025714633015296;-17424906815185 -50 27025714632983040;-8648\
    300338981 -50 27025714632982592;1072456330843 -50 27025714632982536;-13380653881045 -51 27\
    025714632982529;13032420101003 -51 27025714630918144;32905486894241 -51 27025714630885888;\
    7301168891865 -48 27025714630885440;14365181571259 -51 27025714630885384;26944655240277 -5\
    1 27025714630885377;14965616936447 -51 27025714628820992;-3143265287443 -51 27025714628788\
    736;-21975779170181 -51 27025714628788288;-15606787219749 -51 27025714628788232;1607640075\
    201 -50 27025714628788225;295005304733 -48 27025714511380480;-4339038496237 -50 2702571451\
    1348224;368532603241 -48 27025714511347720;-44066250098359 -51 27025714511347713;-64847569\
    58209 -49 27025714509283328;-2412287144237 -51 27025714509251072;8829845787073 -51 2702571\
    4509250624;-26022948055909 -51 27025714509250568;11597571595617 -51 27025714509250561;3025\
    662615147 -50 27025714507186176;11128065185345 -50 27025714507153920;527425164203 -51 2702\
    5714507153472;-29474242989797 -51 27025714507153416;-15849747632883 -50 27025714507153409;\
    -4605322163257 -51 27025714502991872;-7285331133155 -51 27025714502959616;-1740555325567 -\
    51 27025714502959168;152147509521 -49 27025714502959112;5198010948273 -51 2702571450295910\
    5;-65481676449 -49 27025714500894720;-4168359835601 -48 27025714500862464;-9142443741787 -\
    51 27025714500862016;-21788441620835 -51 27025714500861960;-19952663242113 -51 27025714500\
    861953;-6319638198135 -50 27025714498797568;-1832235530539 -50 27025714498765312;-90937542\
    001 -47 27025714498764864;18528804142053 -51 27025714498764808;2283612104189 -49 270257144\
    98764801;13494078532791 -51 27025714496700416;23207986756159 -51 27025714496668160;2242805\
    3874345 -51 27025714496667712;-1077948905127 -49 27025714496667656;2006920833361 -51 27025\
    714496667649;-1341640644707 -50 27025714494603264;-22192846894623 -51 27025714494571008;-3\
    515080881055 -49 27025714494570560;-3411414060941 -51 27025714494570504;35595698069 -46 27\
    025714494570497;4251766107243 -50 27025714490408960;7539211017313 -51 27025714490376704;36\
    3482983457 -47 27025714490376256;-3344092460331 -51 27025714490376200;-848928329317 -46 27\
    025714490376193;8701266245279 -51 27025712900767744;-34305371612269 -51 27025712900734977;\
    -1691781534793 -51 27025712896540673;2366530264387 -49 27025712766550016;6894850316095 -4\
    9 27025712766517256;3553640502667 -51 27025712766517249;-327042762075 -45 2702571276445286\
    4;851827885953 -50 27025712764420097;9761850502529 -51 27025712762355712;-2061471053947 -4\
    9 27025712762322952;29231174248009 -51 27025712762322945;15552337834447 -51 27025712758161\
    408;21406058996465 -51 27025712758128648;-1059042614055 -51 27025712758128641;-92510491333\
    1 -49 27025712695246848;1065918231829 -49 27025712695214088;-1018337743443 -46 27025712695\
    214081;3515723044323 -49 27025712691052544;9540448770945 -51 27025712691019784;13130245814\
    541 -49 27025712691019777;8437250357809 -51 27025712688955392;-25646952409411 -51 27025712\
    688922625;18801522030593 -51 27025712565190664;-768573353253 -49 27025712563126272;-194562\
    3281915 -49 27025712563093512;9030027876789 -51 27025712561029120;14456683062177 -51 27025\
    712560996360;-23720233782797 -51 27025712556834816;12933533689349 -51 27025712556802056;78\
    3432648087 -48 27025712554737664;6531709072787 -50 27025712554704904;555642635965 -51 2702\
    5712552640512;746364853879 -46 27025712493920256;-2949982513549 -48 27025712493887496;6937\
    903663945 -51 27025712493887489;-3695315451715 -48 27025712489725952;36625719515123 -51 27\
    025712489693192;13487206175729 -51 27025712489693185;-11137216121671 -51 27025712487628800\
    \x3b3128627241819 -51 27025712487596033;1759039654131 -49 27025712483434496;5584998800523 \
    -51 27025712481337344;-6062116189275 -49 27025710417711104;4616890156751 -50 2702571041770\
    7016;21925437574507 -51 27025710417707009;-1650834063155 -49 27025710413545472;-6844492881\
    691 -51 27025710413516800;-4486089146963 -50 27025710413513216;-42038269925715 -51 2702571\
    0413512768;-5379942057131 -48 27025710413512712;6285282048861 -51 27025710413512705;169865\
    45442759 -51 27025710409322496;-3565067206811 -51 27025710409318912;-660967987025 -49 2702\
    5710409318408;-20484407647793 -51 27025710409318401;10323414697025 -51 27025710405156864;2\
    399939168127 -48 27025710405124608;-11126583447413 -51 27025710405124160;51679628297 -48 2\
    7025710405124097;12001312793711 -50 27025710403031040;-3231034175149 -51 27025710403027008\
    \x3b1678251910037 -51 27025710403026952;-2344566714871 -51 27025710403026945;-231568890226\
    37 -51 27025710214316032;-605985629615 -48 27025710214287360;-9706630356165 -51 2702571021\
    4283776;-2237983822451 -48 27025710214283328;-3723076690981 -49 27025710214283272;-1643261\
    117981 -50 27025710214283265;-7745399044179 -50 27025710203830272;7476313377753 -50 270257\
    10203801600;-1278970549711 -49 27025710203798016;1173529232371 -50 27025710203797568;14826\
    243804567 -50 27025710203797512;8771385410455 -50 27025710203797505;-1148161119031 -51 270\
    25710201733120;-25424228693887 -51 27025710201704448;-3993417867429 -49 27025710201700864;\
    -1827564369803 -49 27025710201700416;5935234546365 -51 27025710201700360;306667339433 -49 \
    27025710201700353;17336939155 -48 27025710197538816;-3169210556799 -49 27025710197506560;-\
    634084489153 -45 27025710197506112;-550169129017 -49 27025710197506049;5073324528661 -50 2\
    7025710195412992;-4594374912687 -51 27025710195409408;-1704546852629 -49 27025710195408904\
    \x3b-4701646013735 -50 27025710195408897;-11432082221885 -51 27025650623709696;28850645261\
    63 -47 27025650623709185;-4572080747239 -51 27025650619515392;23160285830413 -51 270256506\
    19514944;-15513237479547 -51 27025650619514888;-6779236207313 -51 27025650619514881;-18385\
    706100399 -51 27025650489495552;11096551467289 -51 27025650489491968;35411591248515 -51 27\
    025650489491520;-2039173267221 -48 27025650489491464;-5760044013457 -51 27025650489491457;\
    -52336362139 -44 27025650487394816;-15803245587579 -51 27025650487394368;4003845126453 -5\
    0 27025650487394305;-18804130477757 -51 27025650485301248;12487908398563 -51 2702565048529\
    7664;-6020559340545 -50 27025650485297216;10362160134761 -50 27025650485297160;-1877717556\
    929 -48 27025650485297153;853343148581 -46 27025650481106944;6917689712077 -50 27025650481\
    103360;-14902902245257 -50 27025650481102912;16789610369023 -51 27025650481102856;91781419\
    21565 -50 27025650481102849;-12127044273197 -51 27025650288168960;4292112257569 -49 270256\
    50288164928;29771884819689 -51 27025650288164872;-2165848915389 -49 27025650288164865;-116\
    26231866673 -51 27025650286071808;10738962229981 -51 27025650286068224;-10012931407657 -4\
    9 27025650286067776;13327255574153 -50 27025650286067720;21897159068145 -51 27025650286067\
    713;-1840094794587 -48 27025650283974656;6632550098039 -51 27025650283971072;-129651194950\
    79 -50 27025650283970624;67869116972631 -51 27025650283970568;-35829422641533 -51 27025650\
    283970561;12233034967995 -51 27025650279780352;-836054299325 -49 27025650279776768;-356948\
    65833077 -51 27025650279776320;-3437674625105 -49 27025650279776264;-48996660765241 -51 27\
    025650279776257;17409504936929 -50 27025650275582464;42589775480459 -51 27025650275582016;\
    -37026539907929 -51 27025650275581953;154470050375 -46 27025650273488896;930084476027 -51 \
    27025650273484864;-4409541901665 -48 27025650273484808;-4384358691263 -51 2702565027348480\
    1;-29990147226251 -51 27025650216865792;-24752361501687 -51 27025650216862208;916207967215\
    9 -51 27025650216861760;-9553822637543 -51 27025650216861704;-2765308076051 -49 2702565021\
    6861697;-13040587190905 -51 27025650212671488;81336609529 -48 27025650212667904;4516471745\
    3365 -51 27025650212667456;-6757328526293 -49 27025650212667400;-2032007737603 -51 2702565\
    0212667393;6266395732103 -50 27025650206380032;24077788311827 -51 27025650206376448;-11843\
    159904549 -51 27025650206376000;4739045815507 -50 27025650206375944;19769515482031 -50 270\
    25650206375937;10540840458885 -51 27025650204279296;5280795259859 -51 27025650204278848;-1\
    0728655924883 -50 27025650204278785;2669650769059 -49 27025650086842368;-10641078071655 -5\
    1 27025650086838784;-9910292267869 -51 27025650086838336;-6689517666999 -50 27025650086838\
    280;6413257468181 -51 27025650086838273;2168717591635 -49 27025650084745216;-391144279209 \
    -47 27025650084741632;1773986581397 -49 27025650084741184;-5547077595351 -49 2702565008474\
    1128;-51166003318557 -51 27025650084741121;-39273660989225 -51 27025650082648064;155688295\
    10625 -51 27025650082644480;1768054954239 -49 27025650082644032;-8704581567485 -50 2702565\
    0082643976;-3531172872989 -51 27025650082643969;3541253122921 -49 27025650078453760;-10633\
    6710161 -51 27025650078450176;-10466694322919 -50 27025650078449728;-1777052477757 -51 270\
    25650078449672;7588998548077 -50 27025650078449665;-2680566109847 -50 27025650074259456;40\
    144026064103 -51 27025650074255872;13051659423933 -51 27025650074255424;54461544905783 -5\
    1 27025650074255368;-49786247402043 -51 27025650074255361;10944657005375 -51 2702565007216\
    2304;-1321312447169 -49 27025650072158720;-291083820629 -49 27025650072158272;-18670580181\
    249 -51 27025650072158216;14935380106443 -51 27025650072158209;16823377210891 -51 27025650\
    070065152;-39056088634153 -51 27025650070061568;-3326473172631 -51 27025650070061120;-8462\
    722389697 -51 27025650070061064;23358826744965 -50 27025650070061057;3176795611341 -48 270\
    25650067964416;-9903490481119 -50 27025650067963968;10761676415139 -50 27025650067963905;2\
    653506819385 -51 27025650065870848;12383425513141 -51 27025650065867264;2265515276319 -50 \
    27025650065866816;1215537406935 -48 27025650065866760;-2390141530421 -51 27025650065866753\
    \x3b-131046239453 -45 27025646462992384;-5126134384035 -48 27025646462963712;3028740139279\
    5 -51 27025646462960128;21039336061981 -51 27025646462959624;-33107880599383 -51 270256464\
    62959617;237806174586145 -51 27025646462959616;-765299487123 -48 27025646395883520;1141574\
    4460305 -50 27025646395854848;3666302579985 -50 27025646395851264;-1404563389781 -48 27025\
    646395850760;-2031963864739 -49 27025646395850753;-12521567353071 -49 27025646395850752;12\
    555744495469 -51 27025646393754112;-712353340293 -47 27025646328774656;3911274151125 -50 2\
    7025646328745984;2146707167213 -46 27025646328742400;80846576082809 -51 27025646328741896;\
    23778029582293 -50 27025646328741889;10227326952447 -47 27025646328741888;1243785778865 -4\
    9 27025646326677504;-1362096439997 -51 27025646326648832;-22914555798907 -51 2702564632664\
    5248;-3908340503597 -50 27025646326644800;-11994700678629 -50 27025646326644744;7247524613\
    063 -51 27025646326644737;11571474075117 -51 27025646326644736;-85130711195 -51 2702564632\
    4580352;3546872425029 -49 27025646324551680;11202222601949 -51 27025646324548096;169061685\
    3697 -51 27025646324547648;43305042508693 -51 27025646324547592;-16902662087201 -51 270256\
    46324547585;-1593472519007 -51 27025646324547584;-1310029662241 -50 27025646194556928;2001\
    0746729209 -51 27025646194528256;12402310995505 -51 27025646194524672;-5991116274853 -50 2\
    7025646194524168;-19067919846455 -50 27025646194524161;8769474369791 -49 27025646194524160\
    \x3b13693291973629 -51 27025646192427520;-6500328029799 -51 27025646192427072;112911492717\
    57 -51 27025646192427016;-7925011996269 -51 27025646192427009;-795203495959 -51 2702564619\
    0362624;225864588255 -45 27025646190333952;14851881502149 -51 27025646190330368;8530909235\
    181 -50 27025646190329920;-48782395727349 -51 27025646190329864;7854452700697 -51 27025646\
    190329857;3533209259731 -51 27025646190329856;233365934461 -47 27025646186136064;-24359639\
    4181 -45 27025646186135616;22674378909427 -51 27025646186135560;15734320715419 -51 2702564\
    6186135553;1587457085073 -50 27025646060339200;-7236728550141 -50 27025646060310528;-58380\
    832081733 -51 27025646060306944;-25630907145415 -51 27025646060306440;40034038257593 -51 2\
    7025646060306433;-50637023606963 -49 27025646060306432;-5362124734523 -51 2702564605824204\
    8;-782947943547 -49 27025646058213376;-13947476105323 -51 27025646058209792;83224216787 -4\
    9 27025646058209344;444794611797 -48 27025646058209288;-38940604790573 -51 270256460582092\
    81;8694269009977 -51 27025646058209280;-812186686709 -48 27025646056144896;-1973011608315\
    1 -50 27025646056116224;-250291042583 -49 27025646056112640;16996464237 -41 27025646056112\
    192;12640779468753 -51 27025646056112136;24326305574403 -50 27025646056112129;-37313853967\
    189 -50 27025646056112128;-3141653888267 -50 27025646051950592;25960475475041 -51 27025646\
    051921920;-1669637469313 -47 27025646051918336;10122801980405 -51 27025646051917888;142766\
    46182199 -51 27025646051917832;25993113298717 -50 27025646051917825;-1241931267335 -46 270\
    25646051917824;9433454297975 -51 27025646047756288;3806262247655 -50 27025646047727616;113\
    7995293557 -50 27025646047724032;1496084545467 -48 27025646047723584;-11917291428339 -50 2\
    7025646047723528;-2384394304087 -50 27025646047723521;191110776307099 -51 2702564604772352\
    0;28487546816037 -50 27025645993230336;32224771970745 -51 27025645993201664;-483747202977\
    7 -50 27025645993198080;4713217705507 -50 27025645993197576;50553559546681 -51 27025645993\
    197569;-212424120888603 -51 27025645993197568;3228320381149 -50 27025645991133184;-4615453\
    047055 -51 27025645991104512;3695433344931 -49 27025645991100928;779940388379 -48 27025645\
    991100480;-6119128375971 -49 27025645991100424;-8885498258585 -49 27025645991100417;-74916\
    57563841 -50 27025645991100416;3071311284773 -51 27025645989036032;8010838598039 -51 27025\
    645989007360;-3789392950747 -49 27025645989003776;-55368409387021 -51 27025645989003328;36\
    983128951851 -51 27025645989003272;-37582647089463 -50 27025645989003265;-23799806615869 -\
    51 27025645989003264;10864681487959 -51 27025645984841728;584335620869 -47 270256459848130\
    56;-16668199218351 -51 27025645984809472;39236274930697 -51 27025645984809024;-54652613572\
    659 -51 27025645984808968;-40987251572543 -50 27025645984808961;-3116811915697 -51 2702564\
    5984808960;-5182861063733 -48 27025645980647424;-11389556672263 -50 27025645980618752;-112\
    4454996649 -49 27025645980615168;7041266308207 -49 27025645980614720;-3047905466123 -49 27\
    025645980614664;-4125433959263 -51 27025645980614657;5001205738919 -49 27025645980614656;-\
    443289888623 -48 27025645978550272;-7451922406045 -51 27025645978521600;-20798437567989 -5\
    1 27025645978518016;14543656878597 -51 27025645978517512;4660154975629 -51 270256459785175\
    05;40151573775579 -50 27025645978517504;2647868759843 -49 27025645926121472"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-323970871955\
    7 -50 27025645926092800;-16421349369431 -51 27025645926089216;-145308116817 -44 2702564592\
    6088712;9287452902297 -51 27025645926088705;-107253100584361 -51 27025645926088704;1837959\
    19585 -51 27025645923992064;586249714199 -48 27025645923991616;7256805949 -48 270256459239\
    91560;179670560155 -47 27025645923991553;2091573895353 -50 27025645921927168;-280489053237\
    9 -49 27025645921898496;-14167567068043 -51 27025645921894912;18564008227955 -51 270256459\
    21894464;-14257401106331 -50 27025645921894408;25266811558975 -50 27025645921894401;-10173\
    190202361 -49 27025645921894400;2576819224123 -48 27025645917700608;-1193392128627 -51 270\
    25645917700160;4520314879681 -50 27025645917700104;-193896590183 -51 27025645917700097;137\
    59170179503 -51 27025645913538560;6042148091439 -51 27025645913509888;6288838851615 -49 27\
    025645913506304;-5116347347729 -50 27025645913505856;-4218027922405 -51 27025645913505800;\
    32239194284547 -51 27025645913505793;15461524724109 -49 27025645913505792;-4910494596529 -\
    50 27025645911441408;-5715305291263 -51 27025645911412736;2579175815337 -50 27025645911409\
    152;-4978848993351 -49 27025645911408704;-27639503478929 -51 27025645911408648;10563582453\
    9549 -51 27025645911408641;26589890344611 -50 27025645911408640;-4969025764877 -51 2702564\
    5909312000;-788675798655 -47 27025645909311552;6466465756237 -49 27025645909311496;5775742\
    4579359 -51 27025645909311489;-2226060818375 -50 27025645791903744;70772007014549 -51 2702\
    5645791875072;20111067053037 -49 27025645791871488;-29045239364557 -51 27025645791870984;4\
    27418763121 -50 27025645791870977;-285229712279429 -51 27025645791870976;-4180261183491 -5\
    1 27025645789806592;4646005757453 -50 27025645789777920;29247415844977 -51 270256457897743\
    36"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1448).take 260) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows).drop 424).take 260 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 424 260 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 17014).take 405) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows).drop 118).take 405 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 118
    405 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 665
    (certificateNumeral% "104920248613015065880861076748212159272637456957091619062730834613137\
    1744033401526115886752047159077836846092751800580832498561796578964787857473293116164133\
    0782558142221396136560530814902470266872051794390908169441259018921103684825656965416908\
    1361583061065632522975389427762552498251768497701866083944007234")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1448).take 260)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 17014).take 405) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "12141196748875 -51 27025645789773888;\
    -13769518620111 -51 27025645789773832;-15900518673183 -51 27025645789773825;5622967128953\
    5 -51 27025645789773824;5374045096655 -49 27025645787709440;-45697221505243 -51 2702564578\
    7680768;-16554426047311 -51 27025645787677184;-84312583417 -46 27025645787676736;-22382694\
    957 -49 27025645787676680;58746183639415 -51 27025645787676673;-135493299791079 -51 270256\
    45787676672;8845538072741 -51 27025645783515136;-2908369194927 -50 27025645783486464;-1586\
    4920691019 -51 27025645783482880;2571645822779 -50 27025645783482432;8397326460617 -50 270\
    25645783482376;-512748340853 -49 27025645783482369;-209748645275 -46 27025645783482368;-61\
    97901566115 -49 27025645779320832;-13488306564699 -51 27025645779292160;-28942949275911 -5\
    0 27025645779288576;94535516907 -44 27025645779288128;-19648778827435 -51 2702564577928807\
    2;4979831309887 -48 27025645779288065;220977745608807 -51 27025645779288064;-1423678907099\
    3 -51 27025645777223680;-5075075435611 -51 27025645777195008;5048918059199 -51 27025645777\
    191424;424581893031 -51 27025645777190976;-6208298619657 -51 27025645777190920;-3362046299\
    183 -51 27025645777190913;49009024010185 -50 27025645777190912;-7129741486265 -50 27025645\
    775126528;-6867750855901 -49 27025645775097856;809022629617 -46 27025645775094272;-1458315\
    3673961 -51 27025645775093824;530695728667 -46 27025645775093768;39440885185053 -51 270256\
    45775093761;38313309352719 -51 27025645775093760;-10210599259775 -51 27025645770932224;-10\
    968987111127 -50 27025645770903552;1398878749799 -48 27025645770899968;-2188174867339 -49 \
    27025645770899520;27895604196577 -51 27025645770899464;37105404281449 -51 2702564577089945\
    7;18912691594691 -50 27025645770899456;249536458473 -45 27025642033775104;1970255287933 -4\
    8 27025642033774593;-9172223012943 -50 27025642029580800;-2164983174369 -50 27025642029580\
    352;-13105068288061 -51 27025642029580296;-5107576079929 -51 27025641899560960;55623740191\
    95 -51 27025641899557376;15169082044441 -50 27025641899556928;1754729095387 -50 2702564189\
    9556872;2650394860229 -51 27025641897459776;11116219023137 -51 27025641895366656;-53850699\
    8679 -49 27025641895363072;-97410141811 -50 27025641895362624;4670351520969 -51 2702564189\
    5362568;-2609015693913 -49 27025641891168320;3388317284773 -50 27025641698234368;143824004\
    6219 -49 27025641698230336;-2656915333365 -51 27025641698230280;-2209206488395 -48 2702564\
    1698230273;-549356709657 -51 27025641696137216;18161714817879 -51 27025641696133632;550642\
    751657 -46 27025641696133184;4422343981537 -49 27025641696133121;-24403768285067 -51 27025\
    641694040064;16517541711593 -50 27025641694036480;-10443464220957 -51 27025641694036032;71\
    09594922683 -50 27025641694035976;-1139147917789 -50 27025641694035969;3884691679647 -50 2\
    7025641689845760;743910301751 -47 27025641689842176;17890890993815 -50 27025641689841728;-\
    8070210223053 -51 27025641689841672;7944871481271 -50 27025641685647872;-8046464695577 -5\
    0 27025641685647424;-1939385733033 -50 27025641685647361;-1115223299999 -49 27025641683554\
    304;21119048637501 -51 27025641683550272;4162825380601 -51 27025641683550216;-214726405203\
    7 -51 27025641683550209;12371538025311 -50 27025641496907776;1549717261075 -50 27025641496\
    904192;9794571999743 -51 27025641496903744;37734631053613 -51 27025641496903688;7582914576\
    295 -50 27025641496903681;2874513135229 -50 27025641494810624;-4894781189985 -51 270256414\
    94807040;2914280508551 -48 27025641494806592;-10566995861175 -51 27025641494806529;-338975\
    6308869 -51 27025641492713472;-7188695202621 -50 27025641492709888;16266731573389 -51 2702\
    5641492709440;-2377372478565 -48 27025641492709384;11754377015625 -50 27025641488519168;96\
    7368603899 -51 27025641488515584;-2122730557855 -49 27025641488515136;-9326397480547 -51 2\
    7025641488515080;-31079431103821 -51 27025641484324864;-9247287288707 -50 2702564148432128\
    0;9353504976111 -51 27025641484320832;763603204047 -49 27025641484320776;21318172223649 -5\
    1 27025641484320769;-13727508748547 -50 27025641482227712;17687566284865 -51 2702564148222\
    4128;21861192476413 -51 27025641482223680;4142404825465 -50 27025641482223624;739579660089\
    7 -51 27025641482223617;-10299613409597 -51 27025641478029824;-26602777228067 -51 27025641\
    478029376;29721765887485 -51 27025641478029313;12668404338901 -51 27025641475936256;-36804\
    7432377 -48 27025641475932672;-4421004629903 -51 27025641475932224;293228411101 -49 270256\
    41475932168;48010241329013 -51 27025637805920256;-13199116389843 -50 27025637805916672;-29\
    200704903549 -51 27025637805916168;8997939979767 -51 27025637805916161;-101040073084247 -5\
    1 27025637805916160;-18896682922111 -49 27025637803851776;-21319674477 -45 270256378038231\
    04;30865508141 -43 27025637803819520;13012401743765 -51 27025637803819072;29156276823239 -\
    51 27025637803819009;-13423588955645 -50 27025637803819008;6012763097619 -50 2702563747040\
    4608;-9872811935523 -48 27025637470375936;52064170591011 -51 27025637470372352;20903858651\
    3 -46 27025637470371904;-1234533781983 -51 27025637470371848;25650027489655 -50 2702563747\
    0371841;-43726158850151 -51 27025637470371840;6686730432991 -50 27025637468307456;-1624629\
    7949815 -50 27025637468278784;-1660867924099 -47 27025637468275200;32520497202935 -50 2702\
    5637468274752;2600231028995 -51 27025637468274696;338119680487 -46 27025637468274689;13420\
    0684319173 -50 27025637468274688;7640114312705 -51 27025637466181632;-71301856203289 -51 2\
    7025637466178048;2400500668175 -50 27025637466177544;-45240627210753 -50 27025637466177537\
    \x3b-100847627175725 -51 27025637466177536;-9482046998319 -51 27025637457821696;7313014443\
    013 -49 27025637457793024;-16346612585497 -50 27025637457789440;39775347079 -42 2702563745\
    7788992;-2271487090337 -51 27025637457788936;-33463050091495 -51 27025637457788929;9779308\
    9241733 -51 27025637457788928;24957716293641 -51 27025637403295744;14962503843245 -50 2702\
    5637403267072;16563618946281 -51 27025637403263488;3430120066837 -48 27025637403262984;-96\
    23278940179 -50 27025637403262977;-90514109145371 -50 27025637403262976;102372565392191 -5\
    1 27025637401198592;-3514045825917 -48 27025637401169920;-50565006311593 -51 2702563740116\
    6336;-26055482224603 -50 27025637401165888;-12252542352141 -50 27025637401165832;-21921715\
    393661 -50 27025637401165825;-98428780685251 -51 27025637401165824;-7418475420955 -51 2702\
    5637399101440;-20075439701441 -51 27025637399072768;-31051400353305 -50 27025637399069184;\
    10274180587553 -51 27025637399068736;30609588516141 -51 27025637399068680;-60050691726285 \
    -51 27025637399068673;176334493972221 -51 27025637399068672;-1964493172185 -49 27025637394\
    878464;940046719635 -49 27025637394874880;-7311484355319 -49 27025637394874376;-2507674465\
    1013 -50 27025637394874369;-1768915584475 -51 27025637394874368;-24784122341859 -51 270256\
    37390712832;-54469134314125 -51 27025637390684160;1155575763041 -49 27025637390680576;-870\
    546231029 -48 27025637390680128;35446586153221 -51 27025637390680072;-4209312770399 -48 27\
    025637390680065;-13789171759657 -50 27025637390680064;-4634711998201 -50 27025637388615680\
    \x3b13317140689131 -51 27025637388587008;27754038170179 -51 27025637388583424;-26936751784\
    49 -48 27025637388582920;-132082890839 -44 27025637388582913;-13891897317595 -51 270256373\
    88582912;18199458571201 -50 27025637199872000;-17700786439205 -50 27025637199843328;-95498\
    01328287 -50 27025637199839744;-9297537420639 -51 27025637199839296;3739396807559 -51 2702\
    5637199839240;15862482248445 -51 27025637199839233;-10895867153447 -50 27025637199839232;3\
    8171812473087 -51 27025637189386240;32720698490399 -51 27025637189357568;-41541244725871 -\
    51 27025637189353984;-17641708170991 -51 27025637189353536;927201372549 -50 27025637189353\
    480;27215187292031 -51 27025637189353473;257427848455865 -51 27025637189353472;-2587557432\
    149 -49 27025637187289088;13503835068855 -50 27025637187260416;-8704957456099 -49 27025637\
    187256832;-8587175858525 -51 27025637187256384;5346081270823 -50 27025637187256328;1375083\
    7506947 -50 27025637187256321;64350003548253 -49 27025637187256320;13176366546819 -51 2702\
    5637180968960;20344477178191 -51 27025637180965376;576976302601 -47 27025637180964872;9721\
    762526603 -50 27025637180964865;99699769447641 -51 27025637180964864;2246654368121 -50 270\
    25444331061256;-7090492906401 -50 27025444331061249;-4559760261953 -50 27025444328964160;-\
    2434412133353 -50 27025444328964104;-12427649202793 -50 27025444328964097;20895497571527 -\
    51 27025444324769800;1650453778645 -47 27025444324769793;-6879142905087 -49 27025444322672\
    704;34632231405 -48 27025444322672648;29104874429227 -51 27025444322672641;-896953678165 -\
    49 27025444255563840;-513365430789 -46 27025444255563784;239896736899 -45 2702544425556377\
    7;36233780514775 -52 27025444253466625;-41278300865523 -51 27025444188454976;-109525336698\
    17 -48 27025444188454920;-1298909638093 -48 27025444188454913;-40338712736203 -51 27025444\
    186357768;1055428985007 -51 27025444186357761;55268451985529 -52 27025444184260609;-248681\
    35436563 -50 27025444056334400;-2723935669781 -49 27025444056334344;6495360404541 -50 2702\
    5444056334337;-40789939206449 -51 27025444054237248;-842248195337 -51 27025444054237192;-3\
    2336258691161 -51 27025444054237185;-3451649141033 -51 27025444052140096;-4655288642313 -5\
    1 27025444052140040;10442423437481 -50 27025444052140033;10097818221541 -49 27025444050042\
    944;6616643149047 -49 27025444050042888;-16274622579657 -51 27025444050042881;-24123554307\
    855 -51 27025444047945736;10512432534545 -50 27025444047945729;-21976939974259 -51 2702544\
    4045848640;-7631284476925 -51 27025444045848584;-4556373216925 -51 27025444045848577;88590\
    19189051 -50 27025443926310976;-16715274757671 -51 27025443926310920;-2647732810355 -50 27\
    025443926310913;-17886135562221 -51 27025443920019520;-16098534324777 -50 2702544392001946\
    4;-8839620391863 -51 27025443920019457;-852407871689 -51 27025443917922312;2875469544977 -\
    50 27025443917922305;49195111001063 -51 27025443915825160;-3819138196681 -48 2702544391582\
    5153;-43310733040455 -51 27025443911630912;-5620903632665 -50 27025443911630856;-675951374\
    7873 -50 27025443911630849;-125205750269 -49 27025443909533704;-2159877279685 -49 27025443\
    909533697;487187529631 -48 27025443907436552;79677896475927 -52 27025443907436545;-2617598\
    244907 -50 27025440237453312;1739123479537 -50 27025440237421056;-14864464876021 -51 27025\
    440235356160;1946312890593 -50 27025440235323904;-7762056435995 -50 27025440036126720;-346\
    101688991 -45 27025440036094464;-24715958990431 -51 27025440036094016;-9510400103647 -51 2\
    7025440036093960;-99729508284505 -51 27025440036093953;-6040030745227 -51 2702544003402956\
    8;-15152532640529 -50 27025440033997312;-141142153053 -48 27025440033996864;934098377791 -\
    50 27025440033996808;-2009552498209 -50 27025440033996801;1092798909317 -47 27025440029835\
    264;-9004915620811 -50 27025440029803008;9248402928105 -50 27025440029802504;-128509608030\
    37 -49 27025440029802497;-6490518391929 -50 27025440027738112;17607103355669 -50 270254400\
    27705856;586524907545 -47 27025440027705408;3587294664791 -48 27025440027705352;1242243773\
    6015 -49 27025440027705345;-27299563413531 -51 27025439966920704;-39327482975029 -51 27025\
    439966888448;-20726521974577 -51 27025439960629248;369407835665 -48 27025439960596992;-140\
    42360104997 -50 27025439960596544;5121610207337 -50 27025439960596488;65240687624913 -51 2\
    7025439960596481;18568918509301 -51 27025439958532096;-7991864769495 -50 27025439958499840\
    \x3b-6685602009601 -50 27025439899811840;41190081822191 -51 27025439899779584;109166662603\
    77 -51 27025439899779136;-11566741630217 -51 27025439899779080;-42964490400253 -51 2702543\
    9899779073;-110514429281 -48 27025439893520384;5867569406155 -51 27025439893488128;-133624\
    18898561 -51 27025439893487680;-35506452994361 -51 27025439893487624;354690829217 -48 2702\
    5439893487617;-11018438612855 -51 27025439891423232;-1062221249337 -51 27025439891390976;-\
    47403596795355 -51 27025439891390472;24556126670559 -51 27025439891390465;15353705323343 -\
    51 27025439889293313;-4093532959651 -49 27025439767691264;195906494151 -51 270254397676590\
    08;10463037165003 -51 27025439767658560;353005615325 -46 27025439767658504;-1267541593818\
    1 -51 27025439767658497;6427116859363 -50 27025439765594112;-41357374009903 -51 2702543976\
    5561856;-3984379900769 -50 27025439765561408;-4577949565245 -51 27025439765561352;36101594\
    71031 -50 27025439765561345;11571393890879 -50 27025439761399808;-69662562592519 -51 27025\
    439761367552;-3348949410131 -48 27025439761367104;-2830350079333 -49 27025439761367048;-33\
    38539447813 -50 27025439761367041;-6837985837339 -51 27025439759302656;6044892253907 -49 2\
    7025439759270400;-2949180210373 -48 27025439759269952;11173952295731 -51 27025439759269896\
    \x3b9333246749443 -51 27025439759269889;686231517927 -49 27025439757205504;-1290630040291\
    9 -51 27025439757173248;5096227111959 -51 27025439757172800;-1892905817345 -48 27025439757\
    172744;13084566935445 -51 27025439757172737;6885212574423 -51 27025439755108352;-209576899\
    65957 -51 27025439755076096;11415700417099 -51 27025439755075648;17436439146669 -51 270254\
    39755075592;-19119283844081 -50 27025439755075585;-2147422401997 -50 27025439753011200;-95\
    19573593433 -50 27025439752978944;-21273169558023 -51 27025439752978440;3922032974377 -51 \
    27025439752978433;11075045407099 -51 27025439750914048;9659596448263 -51 27025439750881792\
    \x3b-10758040154981 -51 27025439750881344;-4539333289429 -51 27025439750881288;75228178643\
    5 -51 27025439750881281;-11966276968515 -51 27025439631376384;-34683638826645 -50 27025439\
    631344128;590891265851 -51 27025439631343680;-929294214511 -51 27025439631343624;-10706171\
    10171 -49 27025439631343617;-6040098447805 -50 27025439625084928;14464642836533 -51 270254\
    39625052672;-8641341320403 -51 27025439625052224;-22097510867725 -51 27025439625052168;-61\
    69624612317 -51 27025439625052161;-2024657702345 -47 27025439622987776;-37789850473683 -5\
    1 27025439622955520;-2003187494599 -49 27025439622955016;2799374497475 -51 270254396229550\
    09;-5391180259041 -50 27025439620890624;1268846449249 -48 27025439620858368;4896660467759\
    3 -51 27025439620857864;2729582555771 -48 27025439620857857;3869397920913 -49 270254396166\
    96320;-26314715333431 -50 27025439616664064;-19064198025295 -51 27025439616663616;-1362340\
    54573 -46 27025439616663560;26082911243535 -51 27025439616663553;3391165882349 -49 2702543\
    9612502016;6778523920685 -50 27025439612469760;-193464689835 -46 27025439612469256;-145311\
    5575241 -48 27025439612469249;49338311887 -50 27025437888643072;-8352062003637 -48 2702543\
    7888610816;-42729181418773 -51 27025437888610312;-40682301954983 -50 27025437888610305;-20\
    5399347845 -41 27025437888610304;-11098428896793 -50 27025437886545920;20017489444877 -50 \
    27025437886513664;-1949297848715 -51 27025437886513216;-34772128244877 -51 270254378865131\
    53;45135793323 -50 27025437886513152;18263782671133 -51 27025437882351616;53592415988739 -\
    50 27025437882322944;-30994725905359 -51 27025437882319360;21279393656927 -50 270254378823\
    18856;37079997905181 -50 27025437882318849;47692264919405 -51 27025437882318848;9038193213\
    41 -51 27025437880254464;4244792159823 -50 27025437880225792;-35768352330203 -51 270254378\
    80222208;-19843081084775 -51 27025437880221760;19202854829955 -50 27025437880221697;934980\
    97278377 -51 27025437880221696;3571772910227 -50 27025437813145600;-8553325667717 -51 2702\
    5437813116928;12803828175241 -49 27025437813113344;712365606713 -48 27025437813112896;9270\
    625485647 -51 27025437813112840;-14998860296269 -51 27025437813112833;-7315685424101 -51 2\
    7025437813112832;3303937465607 -51 27025437811048448;-769736305101 -48 27025437811016192;-\
    2647131972467 -49 27025437811015688;8084088937667 -51 27025437811015681;-6238190003251 -5\
    1 27025437811015680;126417375249 -45 27025437746036736;25347194945181 -49 2702543774600806\
    4;-143925517499895 -51 27025437746004480;-7977567244187 -50 27025437746004032;-3431963082\
    1 -46 27025437746003976;12805109653435 -51 27025437746003969;-52960272950005 -51 270254377\
    46003968;32485096582965 -51 27025437743939584;2228210731469 -51 27025437743907328;-6941897\
    314239 -51 27025437743906824;-668582933919 -48 27025437743906817;85624131897605 -51 270254\
    37743906816;5135714420897 -50 27025437741842432;1304338259055 -51 27025437741810176;-95095\
    35345923 -51 27025437741809672;-70952389425 -47 27025437741809665;54883831644125 -51 27025\
    437741809664;25864354501161 -50 27025437613916160;23871770017555 -51 27025437613887488;-14\
    093746448971 -50 27025437613883904;-13504247902349 -51 27025437613883456;2127450673631 -5\
    1 27025437613883400;997250695317 -49 27025437613883393;39834792356589 -50 2702543761388339\
    2;-2197920002975 -50 27025437611819008;11585209714381 -51 27025437611790336;-2490020428422\
    9 -51 27025437611786752;-5672432198019 -48 27025437611786304;13177434687049 -51 2702543761\
    1786241;5718788709263 -50 27025437611786240;-26142726670845 -51 27025437609721856;-1927782\
    71675 -48 27025437609689600;7925939776539 -51 27025437609689152;3609094032301 -51 27025437\
    609689096;-2900049439365 -51 27025437609689089;-2035305090487 -46 27025437609689088;-15781\
    974371263 -51 27025437607624704;10532248793735 -49 27025437607592448;16887910873847 -51 27\
    025437607592000;-19000960400063 -51 27025437607591944;19279283326693 -51 27025437607591937\
    \x3b-71500768828215 -50 27025437607591936;1110882674089 -48 27025437605527552"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-21764221194\
    203 -51 27025437605495296;6002653211183 -51 27025437605494792;-19745818921071 -51 27025437\
    605494785;1190765811671 -46 27025437605494784;-19704034693405 -51 27025437603430400;-38324\
    32940343 -51 27025437603398144;1089281878589 -50 27025437603397696;-4388357139053 -49 2702\
    5437603397633;12253145338231 -49 27025437603397632;-4854175361107 -51 27025427218333696;-5\
    700107847037 -50 27025427218300936;11278330346771 -51 27025427212042240;7089380125269 -50 \
    27025427212009480;-10046053626029 -51 27025427151224832;-3725054821213 -51 270254271511920\
    72;-43858266039703 -50 27025427151192065;2001756115701 -47 27025427149094920;-320858240322\
    1 -49 27025427149094913;123927318877 -50 27025427144933376;30078537586533 -51 270254271449\
    00616;19792939318735 -50 27025427144900609;-1774405528899 -49 27025427142803464;1433106750\
    029 -48 27025427142803457;6336459879677 -49 27025427077824512;-60484288779 -50 27025427077\
    791752;26776681665603 -51 27025427077791745;-233113722431 -45 27025427075727360;-101095648\
    6759 -49 27025427075694600;-4617901387263 -49 27025427075694593;5714268301687 -50 27025427\
    073630208;-1683316391523 -48 27025427073597448;1713046126657 -51 27025427073597441;-882601\
    061223 -49 27025427010715648;-13661868137743 -51 27025427010682888;11325349269473 -50 2702\
    5427010682881;11404916801023 -51 27025427008618496;25085077900915 -51 27025427008585736;-2\
    763386082299 -49 27025427008585729;1612671884641 -48 27025427006521344;13018294809143 -50 \
    27025427006488584;207669927993 -48 27025427006488577;-10819937041155 -49 27025427004391425\
    \x3b-3036734801997 -51 27025426876497920;45525362883759 -51 27025426876465160;246885041436\
    9 -48 27025426876465153;8684488585529 -50 27025426874368008;1863150136069 -50 270254268743\
    68001;-229827484995 -47 27025426872303616"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1708).take 190) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows).drop 172).take 190 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 172 190 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 17419).take 378) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows).drop 11).take 378 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 11
    378 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 568
    (certificateNumeral% "396568394356791709488186038860063393005426645178504937987808687331485\
    8661176329929009957399362898456853541019102097327648535963797626442536402367595179344945\
    1818308125797888587518613460968649749692686554944625077522701343164973707218806483388966\
    6772721612087483683262406545303059400503686697566331007821145")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1708).take 190)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 17419).take 378) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-29749598009151 -51 27025426872270856\
    \x3b-11814206475531 -51 27025426872270849;-2245903650351 -51 27025426870206464;49555513772\
    11 -50 27025426870173704;-13869229618103 -51 27025426870173697;8492378674051 -51 270254268\
    65979400;17759135617331 -51 27025426865979393;-1125064487821 -50 27025426748571648;-462261\
    71042925 -50 27025426748538888;-10289298659211 -51 27025426748538881;-80421277281 -50 2702\
    5426746474496;-12682749695083 -50 27025426746441736;-25369911803061 -51 27025426746441729;\
    -13953619571001 -50 27025426742280192;-28282197675007 -51 27025426742247432;-425875389079\
    1 -49 27025426742247425;-7271661602329 -51 27025426740183040;2009481345641 -47 27025426740\
    150280;2423788035937 -50 27025426740150273;-23545882371913 -51 27025426738085888;-10232353\
    593989 -51 27025426738053128;-28055050817897 -51 27025426738053121;19188448105 -47 2702542\
    6735988736;-4229403567231 -50 27025426735955976;10966211389863 -51 27025426735955969;14505\
    1062227 -46 27025426731794432;-58079617231361 -51 27025426731761672;-20075799841 -46 27025\
    426731761665;262149555769 -51 27025426729697280;-37385641608563 -50 27025426729664520;9660\
    569449693 -50 27025426729664513;13835668176437 -51 27025426727600128;-27379640197789 -51 2\
    7025426727567368;-35017061073627 -51 27025426727567361;5464264069413 -51 27025423124692992\
    \x3b1299066622691 -50 27025423124664320;-5905794121243 -51 27025423124660736;370046928358\
    3 -50 27025423124660232;-8986791808643 -51 27025423124660225;39540819902699 -51 2702542312\
    4660224;1881884164759 -51 27025423057584128;-8394946362659 -51 27025423057555456;-22553453\
    64253 -50 27025423057551872;20689152461721 -51 27025423057551368;-444322392067 -50 2702542\
    3057551361;38405684806023 -50 27025423057551360;24559211317621 -51 27025423055486976;10534\
    371425549 -51 27025423055454720;-346294489277 -51 27025422923366400;26417787190815 -51 270\
    25422923337728;-1018097715439 -46 27025422923334144;721531821151 -48 27025422923333640;147\
    52057044699 -49 27025422923333633;-33543278525839 -50 27025422923333632;-47415548456079 -5\
    1 27025422921269248;30405444559243 -51 27025422921240576;2400892709391 -51 270254229212369\
    92;-20370268134371 -51 27025422921236488;-213496039863033 -51 27025422921236481;-102397101\
    680761 -51 27025422921236480;5140635323027 -51 27025422917074944;-882515950523 -49 2702542\
    2917046272;1449105698915 -51 27025422917042688;12730904865383 -51 27025422917042184;-24502\
    63666035 -49 27025422917042177;493555149741 -47 27025422917042176;1565512254437 -51 270254\
    22856257536;2543520951515 -50 27025422856228864;-28748253180001 -51 27025422856225280;2266\
    789917909 -51 27025422856224776;-5735797198907 -50 27025422856224769;-932288904273 -47 270\
    25422856224768;-15159283177905 -51 27025422854160384;-18258390331861 -51 27025422854128128\
    \x3b7278955029685 -51 27025422854127624;3118195734029 -50 27025422854127617;1787006543365 \
    -48 27025422849966080;-651610707573 -47 27025422849937408;4418079568885 -51 27025422849933\
    824;688411126171 -51 27025422849933320;-14803079243421 -50 27025422849933313;1239353197510\
    1 -49 27025422849933312;305482464959 -47 27025422847868928;13868912203283 -51 270254228478\
    36672;203632508075 -48 27025422847836168;39946400269759 -51 27025422847836161;663381340049\
    9 -50 27025422789148672;-8711861712171 -51 27025422789120000;-36203418524819 -51 270254227\
    89116416;5984719292589 -51 27025422789115912;-4264502933779 -49 27025422789115905;-4469711\
    0903647 -51 27025422789115904;-506724611809 -45 27025422787051520;636333267797 -48 2702542\
    2787022848;-20233577590181 -51 27025422787019264;-14201908007673 -51 27025422787018760;275\
    34502148753 -51 27025422787018753;-45867725081959 -51 27025422787018752;-3802843330835 -4\
    9 27025422782857216;-1808943213981 -51 27025422782828544;3530681719853 -49 270254227828249\
    60;-4503264835223 -51 27025422782824456;140511472114501 -51 27025422782824449;530211887017\
    9 -49 27025422782824448;1694840173699 -49 27025422780760064;135583620977 -45 2702542278073\
    1392;-5078489840669 -50 27025422780727808;18120859269895 -51 27025422780727304;19584653941\
    99 -51 27025422780727297;86939683085153 -51 27025422780727296;7942462822621 -51 2702542277\
    8662912;-566264021087 -51 27025422778634240;-736814043863 -51 27025422778630656;-160011596\
    54995 -51 27025422778630152;-21560713397327 -51 27025422778630145;11808765181267 -51 27025\
    422778630144;4709232633251 -48 27025422722039808;345733853437 -49 27025422722011136;-69063\
    20580259 -51 27025422722007552;2110571525937 -49 27025422722007048;20782682874417 -51 2702\
    5422722007041;11974356571949 -50 27025422722007040;35346736195863 -51 27025422719942656;-1\
    92815601161 -47 27025422719913984;99680407909 -43 27025422719910400;-13514167255213 -51 27\
    025422719909896;20029609593897 -51 27025422719909889;31082516878525 -49 27025422719909888;\
    -1667853753777 -51 27025422715748352;5264752518761 -51 27025422715719680;54225291872537 -5\
    1 27025422715716096;15969528929711 -51 27025422715715592;-49868224584987 -51 2702542271571\
    5585;10193072504509 -50 27025422715715584;-5182003663615 -51 27025422713651200;14073051818\
    297 -51 27025422713622528;23848940053951 -51 27025422713618944;-55777215324329 -51 2702542\
    2713618440;8841285155897 -51 27025422713618433;-4202506119013 -49 27025422713618432;-31014\
    768281 -47 27025422711554048;-3410167341221 -50 27025422711525376;5226600944843 -48 270254\
    22711521792;-27266736053817 -51 27025422711521288;8340781204861 -50 27025422711521281;-707\
    4205299917 -51 27025422711521280;537169838589 -49 27025422709456896;-808063480667 -51 2702\
    5422709428224;-5293145025815 -50 27025422709424640;-13780500787819 -50 27025422709424136;1\
    8599479312559 -50 27025422709424129;24679699119949 -49 27025422709424128;7015660261843 -5\
    0 27025422587822080;2477548972437 -48 27025422587793408;-14646617642035 -51 27025422587789\
    824;-27088051653 -46 27025422587789320;682032975465 -49 27025422587789313;1840902853699 -4\
    9 27025422587789312;-6963698143991 -50 27025422585724928;-297861262441 -49 270254225856926\
    72;5681286727003 -51 27025422585692168;319004353815 -50 27025422585692161;8813822919403 -5\
    1 27025422581530624;-2513683089687 -51 27025422581501952;-27676225582641 -51 2702542258149\
    8368;-1149651699057 -46 27025422581497864;-7289270435241 -48 27025422581497857;-1101817358\
    6337 -49 27025422581497856;12850065373617 -51 27025422579433472;2013359470677 -49 27025422\
    579401216;2061063232045 -48 27025422579400712;20713193119611 -51 27025422579400705;-953349\
    939161 -48 27025422577336320;524198068363 -50 27025422577307648;-8157662408183 -50 2702542\
    2577304064;1919787197463 -50 27025422577303560;4511538673653 -49 27025422577303553;3490916\
    5457305 -51 27025422577303552;29342773372251 -51 27025422575239168;-285354434653 -50 27025\
    422575210496;5852372648935 -49 27025422575206912;-10685777860337 -51 27025422575206408;164\
    86160841913 -50 27025422575206401;16279228650917 -51 27025422575206400;-982539110345 -49 2\
    7025422571044864;-5288078100937 -51 27025422571012608;-3372238240837 -51 27025422571012104\
    \x3b80004132647 -49 27025422571012097;-27559292891385 -51 27025422453604352;8613619914863 \
    -50 27025422453575680;-2900119083685 -50 27025422453572096;-20448656416687 -51 27025422453\
    571592;-26832837221665 -51 27025422453571585;16053187528999 -51 27025422453571584;48811043\
    67519 -51 27025422451507200;36685267120479 -51 27025422451478528;-19381344532791 -50 27025\
    422451474944;-1905538130657 -48 27025422451474440;185185217313 -49 27025422451474433;-7231\
    6141446897 -51 27025422451474432;-45961607074585 -51 27025422447312896;-6037405494873 -51 \
    27025422447284224;6277613094645 -49 27025422447280640;-9405129129145 -49 27025422447280136\
    \x3b35542329947337 -51 27025422447280129;81187461161457 -51 27025422447280128;186908371206\
    15 -51 27025422445215744;-31281229075481 -51 27025422445187072;6045256964701 -50 270254224\
    45183488;-5760625878943 -50 27025422445182984;397573899865 -45 27025422445182977;-18328827\
    245443 -51 27025422445182976;-3149039463955 -49 27025422443118592;-20334485639249 -51 2702\
    5422443089920;-13826647061107 -50 27025422443086336;-24208602627969 -51 27025422443085832;\
    -5371834702321 -51 27025422443085825;60699926998807 -51 27025422443085824;-17995341336813 \
    -51 27025422441021440;-18502445563447 -51 27025422440992768;-4145253813513 -50 27025422440\
    989184;11249501010079 -49 27025422440988680;-699488828113 -48 27025422440988673;-102665285\
    458777 -51 27025422440988672;4531944771177 -48 27025422436827136;-6412905778635 -50 270254\
    22436798464;-992880126955 -51 27025422436794880;-799282298817 -50 27025422436794376;-96849\
    00441227 -51 27025422436794369;-3199905967805 -51 27025422436794368;327018435675 -51 27025\
    422432632832;-10892544325377 -51 27025422432604160;7808828391725 -51 27025422432600576;-12\
    20199384753 -49 27025422432600072;21823160564005 -51 27025422432600065;-13893701981597 -5\
    0 27025422432600064;25508064675821 -51 27025420708773888;-54287551019135 -51 2702542070874\
    5216;-782784373557 -48 27025420708741632;-1467903293057 -47 27025420708741184;-52258865701\
    933 -51 27025420708741121;-39208236419247 -51 27025420708741120;15664377044267 -50 2702542\
    0706676736;-17319768495677 -51 27025420706644480;1144576126761 -48 27025420706644032;95654\
    50557335 -50 27025420706643969;9168199754047 -49 27025420706643968;30937781549631 -51 2702\
    5420702482432;6492105059365 -51 27025420702453760;-5616752830679 -49 27025420702450176;103\
    10440169943 -51 27025420702449728;78832008360405 -51 27025420702449665;30189154398709 -51 \
    27025420702449664;16830554137321 -51 27025420700385280;546898913121 -47 27025420700356608;\
    -15111115721655 -51 27025420700353024;-988402460487 -48 27025420700352576;-20122162563793 \
    -51 27025420700352513;63655260608375 -51 27025420700352512;-4659633595611 -51 270254206353\
    73568;-25903357919097 -51 27025420635344896;-13890300406867 -51 27025420635341312;20427222\
    05685 -47 27025420635340864;-987506468425 -48 27025420635340801;-7687266930271 -48 2702542\
    0635340800;-39996762706293 -51 27025420633276416;-17330946158597 -51 27025420633247744;-20\
    313646162621 -50 27025420633244160;-9413711758967 -51 27025420633243712;8214117353639 -50 \
    27025420633243649;-35382053425145 -50 27025420633243648;10793300126193 -49 270254206311792\
    64;17793322109 -50 27025420631147008;8084777248527 -50 27025420631146560;-692336077287 -5\
    1 27025420631146497;22707006974837 -51 27025420631146496;-7397295464697 -51 27025420568264\
    704;1793186831465 -46 27025420568236032;-9331206326923 -50 27025420568232448;396833253783\
    1 -50 27025420568232000;-4274289438621 -50 27025420568231937;-195977374540527 -51 27025420\
    568231936;-36423870674239 -51 27025420566167552;42503094528079 -51 27025420566138880;-1197\
    2702360521 -50 27025420566135296;21975089696325 -51 27025420566134848;-257537289461 -49 27\
    025420566134785;-264358295717285 -51 27025420566134784;8088477752127 -51 27025420564070400\
    \x3b496731113809 -51 27025420564038144;-114214655723 -48 27025420564037696;10080894336035 \
    -50 27025420564037633;-843448091917 -48 27025420564037632;7370765639841 -51 27025420561973\
    248;-9242734663147 -51 27025420561940992;4544423433159 -51 27025420561940544;739184305625\
    3 -51 27025420561940481;27554295947901 -50 27025420561940480;-62550780841 -49 270254204340\
    46976;1509435744561 -51 27025420434018304;-24116473499899 -51 27025420434014720;-479351107\
    6367 -50 27025420434014272;-6610903606981 -49 27025420434014209;190679781897147 -51 270254\
    20434014208;95777671308075 -51 27025420431949824;-2284607209015 -48 27025420431921152;-454\
    68486536565 -51 27025420431917568;-3356986168745 -51 27025420431917120;-1116290286217 -51 \
    27025420431917057;4700350562483 -49 27025420431917056;1171798010469 -49 27025420429852672;\
    -2410445013197 -49 27025420429820416;216075587703 -49 27025420429819968;2861914106663 -51 \
    27025420429819905;-25531167075743 -50 27025420429819904;-5782614203251 -50 270254204277555\
    20;15148370801895 -49 27025420427723264;14794124506139 -50 27025420427722816;-612460107823\
    5 -50 27025420427722753;-84018714205905 -51 27025420427722752;-30831900276911 -51 27025420\
    423561216;-7055945536161 -50 27025420423528960;-3941322578057 -50 27025420423528512;-28091\
    396084359 -51 27025420423528449;139767968191329 -51 27025420423528448;6551676749137 -51 27\
    025375611584520;1850446617709 -49 27025375611584513;-3809506725941 -50 27025375605297152;2\
    502598296119 -48 27025375605293568;-22002416021831 -50 27025375605293064;-11021475232417 -\
    49 27025375605293057;5193176259459 -50 27025375603195968;3001478324831 -51 270253756031959\
    12;29787897153783 -51 27025375603195905;-26741760154557 -51 27025375468978240;-41164164316\
    601 -51 27025375468978184;-1974008819433 -49 27025375468978177;-1262257637767 -48 27025375\
    464783873;-1475523416927 -50 27025375206838272;-7509556676453 -50 27025375206834688;407404\
    8546463 -51 27025375206834240;-7863597825473 -49 27025375206834184;-15142327306783 -51 270\
    25375206834177;-7562539314883 -51 27025375200546816;28037506277789 -51 27025375200543232;1\
    53135647317 -46 27025375200542784;1535609052077 -50 27025375200542728;-8052876888539 -51 2\
    7025375200542721;-1421307329471 -48 27025375196352512;366271960607 -47 27025375196348928;4\
    7333373456331 -51 27025375196348424;-17013920953077 -51 27025375196348417;-16289350496129 \
    -51 27025375192154176;-7824708774073 -51 27025375192154120;11541570655129 -51 270253751921\
    54113;-10170683093749 -50 27025375190057472;-3042076460097 -51 27025375190056968;157872056\
    2177 -51 27025375190056961;-403467483087 -46 27025375187963904;2744965986901 -50 270253751\
    87960320;-9063136628901 -51 27025375187959816;1455265474191 -49 27025375187959809;16014456\
    358109 -51 27025358498824200;-11892551640487 -51 27025358492532744;-565039324397 -51 27025\
    358431719424;-7996931054979 -51 27025358431715840;11977431398983 -51 27025358431715336;-86\
    937723007031 -51 27025358431715329;-5334506356241 -51 27025358429618688;76023332343 -50 27\
    025358429618184;-3502601921577 -51 27025358429618177;-8921163678887 -50 27025358425427968;\
    10033783802101 -51 27025358425424384;-2458236543221 -49 27025358425423880;-14900868548757 \
    -51 27025358425423873;-15829399714489 -51 27025358423330816;-46551837401 -50 2702535842332\
    7232;-391605673615 -50 27025358423326728;31498604757465 -51 27025358423326721;-69648522498\
    21 -49 27025358291210240;-1469994199493 -48 27025358291206656;1967815962399 -51 2702535829\
    1206152;-68182571261065 -51 27025358291206145;-25892408497383 -51 27025358289113088;-70019\
    79776129 -49 27025358289109504;3085026878521 -50 27025358289109000;8280746735075 -51 27025\
    358289108993;-10926699434455 -50 27025358284914689;-10182915504201 -50 27025358156992512;-\
    12598882901475 -51 27025358156988928;-1461099441757 -51 27025358156988424;-8066639899599 -\
    50 27025358156988417;-7811599617175 -50 27025358154895360;185403005445 -49 270253581548917\
    76;7062795497473 -49 27025358154891272;8067128253449 -51 27025358154891265;6288045653145 -\
    50 27025358150697472;-19868592984319 -51 27025358150696968;14873182926631 -51 270253581506\
    96961;1794857236241 -50 27025358146503168;18454721056433 -51 27025358146502664;35583754677\
    09 -50 27025358146502657;464689968809 -50 27025358029066240;-43712085705 -46 2702535802906\
    2656;408161981563 -47 27025358029062152;-2308061779235 -49 27025358029062145;-143195333272\
    7 -50 27025358026969088;-3611027402567 -51 27025358026965504;21503158219437 -51 2702535802\
    6965000;-29197568150413 -51 27025358026964993;-34723591325519 -51 27025358022774784;-91290\
    929605 -50 27025358022771200;-9532724942465 -51 27025358022770696;13590760067385 -51 27025\
    358022770689;10264132712541 -51 27025358020677632;7066540387811 -51 27025358020674048;9427\
    922319613 -51 27025358020673544;15454213337383 -51 27025358020673537;2339089107335 -51 270\
    25358016483328;4275587346021 -50 27025358016479744;-11938772453209 -51 27025358016479240;-\
    256743384619 -48 27025358016479233;3184916913683 -51 27025358012289024;-184127296629 -46 2\
    7025358012285440;-8484370233985 -50 27025358012284936;-21902260148841 -51 2702535801228492\
    9;-1286685474081 -50 27025358010188288;-6103333155793 -49 27025358010187784;1224423813267\
    1 -51 27025358010187777;-558117189335 -51 27025358008094720;-500372780295 -46 270253580080\
    91136;-13575644055151 -51 27025358008090632;2556734359461 -51 27025358008090625;1880152203\
    0593 -51 27025354203856904;6937903663945 -51 27025354201759752;-16616008355707 -49 2702535\
    4201759745;-1691781534793 -51 27025354197565448;-1945623281915 -49 27025354136748040;13487\
    206175729 -51 27025354130457088;29231174248009 -51 27025354130456584;-5659965064859 -50 27\
    025354130456577;-1059042614055 -51 27025354128359432;12184246909935 -51 27025354128359425;\
    14456683062177 -51 27025354002530312;-2949982513549 -48 27025353996239360;-34305371612269 \
    -51 27025353996238856;-9360352943185 -50 27025353996238849;3553640502667 -51 2702535399414\
    1704;4163172492529 -49 27025353994141697;1517829873419 -51 27025353989947393;1293353368934\
    9 -51 27025353734095360;6531709072787 -50 27025353734094856;6894850316095 -49 270253537319\
    98208;3128627241819 -51 27025353731997704;18989131727591 -51 27025353731997697;36625719515\
    123 -51 27025353727803904;-1018337743443 -46 27025353727803400;-12670107503443 -51 2702535\
    3727803393;851827885953 -50 27025353725706752;13130245814541 -49 27025353725706248;8789685\
    971553 -51 27025353725706241;-2061471053947 -49 27025353721512448;1065918231829 -49 270253\
    53721511944;11485433939665 -50 27025353721511937;9540448770945 -51 27025353717317640"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-6703\
    51356491 -51 27025353717317633;21406058996465 -51 27025353713123840;-25646952409411 -51 27\
    025353713123336;-1712120030935 -51 27025353713123329;3350860103729 -50 27023795262849025;2\
    738246087579 -51 27023794860195904;5843974465745 -50 27023794860195848;16189345996595 -51 \
    27023794860195841;-14259704218013 -51 27023794858098752;21467335690663 -51 270237948580986\
    89;-2164564358693 -50 27023794856001600;3611124858265 -51 27023794856001544;-639204785103 \
    -47 27023794856001537;4795018457747 -51 27023794849710144;-1938456237423 -50 2702379484971\
    0081;-10860112330319 -51 27023794847612992;43649762292191 -52 27023794847612936;8709168481\
    0743 -52 27023794847612929;-111049452751 -48 27023794725978624;-20821811297815 -50 2702379\
    4725978113;-5998818496633 -49 27023794721784320;-26297109807991 -50 27023794721783872;3889\
    5000296053 -51 27023794721783816;-52570719349015 -51 27023794721783809;1350599413567 -49 2\
    7023794719686720;-37095363726907 -50 27023794719686657;3962078933395 -49 27023794717590016\
    \x3b2508620494539 -50 27023794717589505;-9586495173559 -49 27023794713395712;4892303887775\
    3 -51 27023794713395264;-71263367898587 -51 27023794713395208;21190270024229 -50 270237947\
    13395201;-2343705020631 -49 27023794711298112;62384660394223 -51 27023794711298049;-754169\
    5055599 -51 27023794709201408;-8104013992253 -51 27023794709200897;1918332817815 -51 27023\
    794658869312;-8860935025599 -51 27023794658869249;-3721814381795 -51 27023794646286400;281\
    805839635 -47 27023794646286344;6732699155231 -51 27023794646286337;13383576496917 -50 270\
    23794642092544;15313011560181 -51 27023794642092096;-12387944224253 -51 27023794642092033;\
    1204791910141 -48 27023794639994944;21083399057721 -52 27023794639994881;4828683497007 -5\
    0 27023793115369472"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1898).take 227) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows).drop 362).take 227 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 362 227 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 17797).take 402) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows).drop 389).take 402 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 389 402
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 629
    (certificateNumeral% "165242057736874208849349232961128388875118303207895655804272992592298\
    4909313066107120509595237235513299726766041872470478335067714420431842349958569725732985\
    8167992129359100782190825557845506551845909268779947731892401940470517086474836045563464\
    01856145619793061670688773193322540486514373344363905362837650")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 1898).take 227)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 17797).take 402) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4088331225521 -50 27023793115365377;\
    -4254896215289 -51 27023792712744960;1312741675533 -51 27023792712716288;16292998837615 -5\
    1 27023792712712200;9760234541583 -51 27023792712712193;-9950018769141 -51 270237927106191\
    36;-797895400083 -49 27023792710615041;-987537674809 -51 27023792708517896;14265361561749 \
    -50 27023792702259200;34276361506601 -52 27023792702230528;-988127042993 -48 2702379270222\
    6433;-2020727466999 -49 27023792700129288;-3174135793471 -51 27023792578527232;2790138755\
    9 -46 27023792578498560;-3183452599647 -48 27023792578494465;19338587617645 -51 2702379257\
    4332928;5092593856175 -51 27023792574304256;1074694331071 -49 27023792574300168;-370437460\
    4337 -49 27023792574300161;13740262796497 -51 27023792572207104;5591932859351 -51 27023792\
    572203009;-6999695274203 -51 27023792570109952;-12776075787273 -51 27023792570105857;20316\
    601153 -51 27023792565944320;-10699498507861 -51 27023792565915648;-1105010650763 -51 2702\
    3792565911560;-3669368089791 -51 27023792565911553;-192074745371 -51 27023792563847168;-53\
    30305892921 -50 27023792563818496;-695379349135 -49 27023792563814401;51366212735137 -52 2\
    7023792561750016;75970472493393 -52 27023792561721344;-9335308866189 -50 27023792561717249\
    \x3b81214966225863 -52 27023657823899648;37907187495467 -51 27023657823895616;-71509529996\
    87 -51 27023657823895553;29597760214599 -51 27023657689681920;10320280038581 -51 270236576\
    89678336;11290131657253 -50 27023657689677888;-6677165977289 -51 27023657689677832;-745342\
    5135365 -51 27023657689677825;75070429689875 -52 27023657687584768;-470059804963 -48 27023\
    657687581184;64303203315819 -52 27023657687580736;-4776874896421 -49 27023657687580673;130\
    27883642033 -51 27023657685484032;8371851887537 -50 27023657685483584;7902750720985 -51 27\
    023657685483528;15912857851787 -50 27023657685483521;-1722612954489 -50 27023657555464192;\
    -47825510625 -44 27023657555460608;1001850580013 -50 27023657555460160;-8098833042481 -50 \
    27023657555460097;11172773045247 -51 27023657551269888;-4697070799507 -49 2702365755126630\
    4;23199955332305 -51 27023657551265856;-11065823416615 -51 27023657551265800;1554680679356\
    7 -49 27023657551265793;60175720859591 -51 27023657547075584;-6443312468333 -50 2702365754\
    7072000;88347814257253 -52 27023657547071552;3734712574133 -48 27023657547071489;-28736712\
    114965 -51 27023657421246464;4655723814041 -49 27023657421242880;-11472348747543 -49 27023\
    657421242432;3851697972571 -49 27023657421242376;1255292869437 -51 27023657421242369;-1272\
    0352126825 -51 27023657419149312;-11727781237883 -51 27023657419145728;1799557604131 -51 2\
    7023657419145280;34495498411325 -51 27023657419145224;-3270033491615 -50 27023657419145217\
    \x3b-18333532597521 -51 27023657417048576;-10622738643129 -50 27023657417048128;1306438168\
    705 -50 27023657417048072;-12596031399225 -50 27023657417048065;18176277602693 -51 2702365\
    7412857856;-5595503906849 -49 27023657412854272;-39417398997045 -51 27023657412853824;-616\
    6627118371 -51 27023657412853768;-48765484003655 -51 27023657412853761;81501253160925 -52 \
    27023657410760704;31864029423121 -51 27023657410757120;41323770775109 -51 2702365741075667\
    2;-36412763014463 -51 27023657410756609;34963331697911 -51 27023657408659968;-238226266700\
    9 -51 27023657408659520;-3613942470851 -50 27023657408659464;6359488196591 -50 27023657408\
    659457;-17816058602041 -51 27023657354137600;2133234137857 -50 27023657354133568;-11267117\
    159909 -50 27023657354133505;-218374517511 -49 27023657349943296;-29380343926659 -51 27023\
    657349939712;199906588025 -44 27023657349939264;59413524066651 -51 27023657349939208;-5380\
    4720384571 -51 27023657349939201;-22958227299925 -51 27023657345748992;-7563288590545 -50 \
    27023657345745408;-980563568933 -49 27023657345744960;-39087218229759 -50 2702365734574489\
    7;-5838557424447 -51 27023657341554688;-1988682672689 -48 27023657341551104;-3427531924107\
    7 -51 27023657341550656;-13324261201367 -49 27023657341550600;81888770247107 -51 270236573\
    41550593;74135706715379 -52 27023657339457536;25869198886753 -50 27023657339453504;-442093\
    566651 -48 27023657339453441;-5226364884605 -50 27023657287028736;4335146096001 -49 270236\
    57287025152;-13196586510901 -51 27023657287024704;-1159013813617 -47 27023657287024641;-34\
    6809545223 -48 27023657282834432;2596915309153 -49 27023657282830848;12215867421557 -51 27\
    023657282830400;1525706016707 -50 27023657282830344;-6937953285039 -50 27023657282830337;-\
    2446321919681 -51 27023657278640128;13158323926427 -51 27023657278636544;-2339440514711 -5\
    1 27023657278636096;-11995404083231 -50 27023657278636033;6415610739397 -51 27023657274445\
    824;-46087410787931 -51 27023657274442240;2765484051899 -51 27023657274441792;-65383641851\
    3 -46 27023657274441736;14257815619567 -50 27023657274441729;-11706215479213 -51 270236572\
    72348672;-7205502581547 -51 27023657272345088;4937923278253 -50 27023657272344640;13070388\
    525243 -49 27023657272344577;38887792322255 -51 27023657270251520;-873090873369 -49 270236\
    57270247936;74355264505453 -52 27023657270247488;-101578212195 -51 27023657270247425;20128\
    128774073 -51 27023657219919872;-1287981430221 -51 27023657219916288;-9103232555703 -51 27\
    023657219915840;11707051912921 -50 27023657219915777;-6810669099805 -50 27023657215725568;\
    -17305942398447 -51 27023657215721984;9065184839797 -51 27023657215721536;-5162159467611 -\
    50 27023657215721480;-2109073656507 -51 27023657215721473;-5622144459271 -49 2702365721153\
    1264;1033328896127 -50 27023657211527680;-3969461631809 -51 27023657211527232;107487782752\
    77 -50 27023657211527169;-11495775192359 -51 27023657207336960;-1960391358975 -50 27023657\
    207333376;14869790109221 -51 27023657207332928;-8837181798219 -51 27023657207332872;-18255\
    107300403 -51 27023657207332865;-9979905999551 -50 27023657205239808;-2072851811827 -51 27\
    023657205236224;-625176745733 -48 27023657205235776;13506292553815 -50 27023657205235713;1\
    542268106913 -48 27023657203142656;9509990155857 -50 27023657203139072;-11587893385677 -5\
    1 27023657203138624;6675206660215 -51 27023657203138561;19887494757451 -50 270236572010455\
    04;1649192007077 -51 27023657201041920;38385655259747 -51 27023657201041472;-407739276595 \
    -49 27023657201041409;70452395917063 -52 27023655676416000;-262692309433 -48 2702365567641\
    1905;4904609471801 -51 27023655542198272;-12046189566543 -51 27023655542194184;42876009997\
    667 -51 27023655540101120;12375210594367 -51 27023655407980544;9119007349831 -50 270236554\
    07976449;920317358985 -48 27023655403786240;84071767486611 -52 27023655399591936;-62901500\
    98515 -51 27023655273762816;42776232337663 -51 27023655273758728;18950643321637 -50 270236\
    55273758721;-1384306104993 -51 27023655271665664;6192809600047 -49 27023655271661569;13572\
    997352107 -51 27023655269564424;1388484570997 -48 27023655265374208;27926414917463 -51 270\
    23655265370120;-3920080931381 -49 27023655265370113;23186591579985 -50 27023655263277056;-\
    2848764275009 -48 27023655263272961;16810920250325 -51 27023655261175816;4037771481805 -5\
    1 27023655206653952;11162419130503 -51 27023655206649857;11054137482539 -50 27023655202459\
    648;15248279934267 -50 27023655202455560;-456521679051 -51 27023655198265344;-287590340109\
    05 -51 27023655198261249;18082819245041 -51 27023655194071040;-2167046288291 -51 270236551\
    94066952;1377025635027 -49 27023655194066945;84273736618841 -52 27023655191973888;-4170356\
    032297 -50 27023655191969793;-8544339736499 -51 27023655139545088;656736466521 -47 2702365\
    5139540993;5988488824437 -49 27023655135350784;2955423628707 -50 27023655135346696;-146059\
    80504137 -51 27023655131156480;8011842844843 -51 27023655131152385;1049447811555 -50 27023\
    655126962176;1498785808891 -51 27023655126958088;903684171851 -50 27023655126958081;633800\
    5774941 -50 27023655124865024;23126364925791 -51 27023655124860929;45636704460245 -51 2702\
    3655122767872;-19385704957221 -51 27023655122763777;-2304905349739 -50 27023653126275584;-\
    6065767565053 -50 27023653126275136;-1767822368169 -50 27023653124177984;3109791929351 -4\
    9 27023653124177921;-380729671997 -51 27023653122080832;-810393598035 -50 2702365312208077\
    6;-6680453313865 -51 27023653122080769;-25129223157661 -51 27023653115789824;-526890442019\
    5 -51 27023653115789376;-261705017973 -48 27023653115789313;5926889863465 -49 270236531136\
    92672;10544630392925 -51 27023653113692224;6424676193283 -51 27023653113692168;62396049905\
    53 -49 27023653113692161;-12860106621915 -51 27023653059166272;-12441585052381 -50 2702365\
    3054972416;25551651045017 -50 27023653054971968;23595001060833 -50 27023653054971912;-2149\
    0697615207 -51 27023653054971905;297835942223 -48 27023653050777664;-52235087510127 -51 27\
    023653050777601;11365373075353 -50 27023653046583808;-15533900000021 -51 27023653046583360\
    \x3b-8969284027253 -51 27023653046583304;16397497880173 -50 27023653046583297;263619133244\
    3 -48 27023653044486208;-1543714040367 -51 27023652924948544;-2758720771019 -50 2702365291\
    2366080;1667813462033 -47 27023652912365632;19941613700631 -50 27023652912365576;-39703042\
    30405 -51 27023652912365569;239378159049 -50 27023652910268928;-9636226755473 -51 27023652\
    910268480;-414071337903 -47 27023652910268417;-220175874507 -46 27023652906074176;64500561\
    0475 -51 27023652906074113;18671775913497 -51 27023649233961024;7006227490961 -51 27023648\
    831308288;-1461689366955 -51 27023648831307840;-2790297502609 -50 27023648831307784;969435\
    7238717 -50 27023648831307777;1909739236377 -51 27023648829211136;-75243829332769 -51 2702\
    3648829210688;36886014253407 -51 27023648829210625;-2036907413565 -49 27023648827113984;11\
    920121611175 -51 27023648827113480;5212293120123 -50 27023648820822528;24692665420703 -49 \
    27023648820822080;2860203689385 -51 27023648820822017;12552160977279 -50 27023648818725376\
    \x3b-9032512629375 -51 27023648818724872;-260050476165 -48 27023648697090560;147599970751 \
    -50 27023648697090112;-32849922346057 -51 27023648697090049;-4710976653877 -50 27023648692\
    896256;203244222569 -51 27023648692895808;21444249841735 -51 27023648692895752;78453617835\
    87 -51 27023648692895745;-1126668572355 -48 27023648688701952;-5119342718819 -50 270236486\
    88701504;-2906299363229 -50 27023648688701441;-43970113460551 -51 27023648684507648;741859\
    6194899 -49 27023648684507200;-19265545978119 -51 27023648684507144;59303679307431 -51 270\
    23648684507137;342717150447 -48 27023648680313344;63808373195547 -52 27023648680312896;314\
    70162939711 -50 27023648680312833;2849651593329 -51 27023648629981696;-9150035254871 -51 2\
    7023648629981248;1660250383691 -50 27023648629981185;1463704362689 -50 27023648617398784;9\
    94699112029 -49 27023648617398336;-10378469353767 -51 27023648617398280;17342782661139 -5\
    1 27023648617398273;-1758315245267 -48 27023648613204480;238574670473 -46 2702364861320403\
    2;8632194482687 -50 27023648613203969;-2045637713153 -50 27023648611107328;53655267872559 \
    -52 27023648611106880;2848800342181 -51 27023648611106817;13712812173571 -51 2702358910442\
    2912;124610794539 -51 27023589104418817;-1070225019261 -50 27023588970205184;66279594219 -\
    51 27023588970201152;-1998394391649 -49 27023588970201096;18882217970345 -51 2702358896810\
    8032;18858708545183 -51 27023588968104000;-1401883519607 -49 27023588968103937;-1551323747\
    9547 -51 27023588966006848;35927524469729 -51 27023588966006792;72963356494161 -52 2702358\
    8966006785;-2179601415371 -50 27023588701769728;7151188907399 -51 27023588701765696;-26779\
    471000941 -51 27023588701765640;-47467517115 -48 27023588701765633;2235221721093 -50 27023\
    588699672576;-2708121802439 -51 27023588699668544;2376898354575 -49 27023588699668488;7468\
    612530101 -49 27023588699668481;-2165848915389 -49 27023588697571392;-1621183295829 -50 27\
    023588697571336;-2198471312027 -49 27023588697571329;41490308394059 -52 27023588691283968;\
    6011094710655 -51 27023588691279936;4647593732911 -51 27023588691279873;-4384358691263 -5\
    1 27023588689182784;24761112439359 -50 27023588689182728;3972587859097 -48 270235886891827\
    21;401655966099 -50 27023588567552000;4328160229223 -51 27023588567548416;-2342697702137 -\
    49 27023588567547905;733126602373 -48 27023588563357696;17737090267555 -50 270235885633541\
    12;-22416611853343 -50 27023588563353664;3502403874663 -49 27023588563353608;-303435010725\
    83 -51 27023588563353601;9273796998255 -51 27023588554969088;-5916043586025 -51 2702358855\
    4965504;35710890338567 -51 27023588554965056;3648851150405 -50 27023588554965000;671458410\
    0983 -50 27023588554964993;7833860555109 -51 27023588552871936;-1619510556347 -47 27023588\
    552867904;5195429086281 -47 27023588552867841;29844542205247 -51 27023588550774784;4745780\
    88633 -47 27023588550771200;-9506924770871 -50 27023588550770689;-3502529208119 -50 270235\
    88500443136;-4345100773301 -49 27023588500439104;-1655683715911 -51 27023588500439041;1255\
    5800251051 -51 27023588496248832;-1717915439517 -47 27023588496244800;408258223229 -47 270\
    23588496244744;-3345363023189 -50 27023588496244737;1672854830967 -51 27023588487860224;-4\
    923809010757 -51 27023588487856192;1653174870451 -48 27023588487856136;11230250357599 -49 \
    27023588487856129;3181551158031 -49 27023588483665920;-10871477187071 -51 2702358848366233\
    6;7861923551273 -51 27023588483661888;2106990755121 -47 27023588483661825;33079809133695 -\
    52 27023588481568768;-135101258939 -47 27023588481564736;27867025350453 -51 27023588481564\
    673;747024159323 -48 27023586956967936;158624910205 -49 27023586956939264;3740115774381 -5\
    1 27023586956935232;10162739240629 -51 27023586956935169;2979629656359 -50 270235869569351\
    68;-15638556245595 -51 27023586822750208;49685358339799 -51 27023586822721536;872578036177\
    5 -49 27023586822717504;9604577581921 -51 27023586822717448;1702040203125 -50 270235868227\
    17441;90448623178763 -51 27023586822717440;23306868975159 -51 27023586820653056;-637766712\
    923 -46 27023586820624384;-15590383780751 -51 27023586820620352;-15311333763595 -50 270235\
    86820620289;-17144709487939 -51 27023586820620288;-2723319142121 -50 27023586818555904;837\
    5343807351 -50 27023586818527232;-10695756980783 -50 27023586818523200;877754257613 -48 27\
    023586818523144;90353206455425 -51 27023586818523136;10122840901639 -51 27023586554314752;\
    -12212143387919 -51 27023586554286080;1513280285517 -50 27023586554282048;195469217815 -4\
    8 27023586554281992;-14279153617697 -50 27023586554281985;-45032379478359 -50 270235865542\
    81984;46512540162411 -51 27023586552217600;-5949457975127 -49 27023586552188928;1989090603\
    43 -43 27023586552184896;14025912562055 -51 27023586552184840;-6115478160613 -50 270235865\
    52184833;-50026270467861 -50 27023586552184832;34271824703593 -51 27023586550120448;-37308\
    48158253 -49 27023586550091776;15682017207449 -50 27023586550087744;2847072203333 -50 2702\
    3586550087688;-3859264807291 -47 27023586550087680;-28402040411075 -51 27023586543828992;6\
    124562068237 -51 27023586543800320;-8063038031987 -50 27023586543796288;17904397366549 -5\
    1 27023586543796225;6045352280841 -47 27023586543796224;-201146409119 -51 2702358654173184\
    0;10280826277333 -51 27023586541703168;3287187051203 -51 27023586541699136;-815061973783 -\
    51 27023586541699080;5248178008753 -49 27023586541699072;14582554489793 -50 27023586420097\
    024;-6471076702271 -49 27023586420068352;-4025647534405 -49 27023586420064768;-32141919648\
    941 -51 27023586420064320;5601178816349 -50 27023586420064257;-55874589592757 -50 27023586\
    420064256;24599268502407 -51 27023586415902720;31435897117621 -50 27023586415874048;982346\
    47867301 -51 27023586415870464;-33642360633469 -49 27023586415870016;-52962421671469 -51 2\
    7023586415869960;14108637226767 -51 27023586415869953;-562798158589797 -51 270235864158699\
    52;-26778021603901 -50 27023586407514112;21326046697525 -51 27023586407485440;-78499855650\
    09 -51 27023586407481856;-30744087369333 -50 27023586407481408;17334271441809 -50 27023586\
    407481352;40687889344305 -51 27023586407481345;84009755508491 -50 27023586407481344;-25022\
    796293751 -51 27023586405416960;-33535637771841 -51 27023586405388288;-17838964854727 -51 \
    27023586405384256;7299520509565 -50 27023586405384193;51029730670653 -51 27023586405384192\
    \x3b5506087637785 -51 27023586403319808;7266053860469 -50 27023586403291136;2721146871067\
    9 -50 27023586403287552;-3880819801379 -47 27023586403287104;24799584719695 -50 2702358640\
    3287041;134373332743053 -50 27023586403287040;-14710591242609 -50 27023580514516992;-53453\
    70257847 -51 27023580514488320;19802036517205 -50 27023580514484736;13741687626409 -50 270\
    23580514484288;-633101673495 -49 27023580514484225;27484795142241 -49 27023580514484224;-2\
    2264859196169 -51 27023580380299264;1822289273853 -47 27023580380270592;49253909575165 -5\
    1 27023580380267008;-18358796308737 -51 27023580380266560;14068463023919 -51 2702358038026\
    6504;-4533237039027 -51 27023580380266497;68432462202497 -51 27023580380266496;-3792875732\
    261 -50 27023580378202112;-1211529842869 -48 27023580378173440;-20882364762337 -51 2702358\
    0378169856;777583158555 -51 27023580378169408;2531074635531 -51 27023580378169345;-8229640\
    014455 -51 27023580378169344;8400495443729 -51 27023580376104960;20353195981969 -51 270235\
    80376076288;27073785538871 -50 27023580376072704;-68822625509 -46 27023580376072256;131065\
    02453357 -51 27023580376072200;5268117579373 -48 27023580376072192;-20777216012835 -51 270\
    23580111863808;-3648883744439 -49 27023580111835136;-81901698898893 -51 27023580111831552;\
    -48085656127839 -51 27023580111831104;32270272315797 -50 27023580111831048"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-5534239055711 \
    -51 27023580111831041;-40309056217743 -49 27023580111831040;-3387639555653 -51 27023580109\
    766656;4049169209405 -51 27023580109737984;-13911157928103 -51 27023580109734400;-13987974\
    92143 -49 27023580109733952;-6714944046525 -50 27023580109733896;-22286930683273 -51 27023\
    580109733889;15731614890495 -50 27023580109733888;48800701891333 -51 27023580107669504;-29\
    395199044349 -50 27023580107640832;-24800948821861 -51 27023580107637248;-217619871473 -4\
    8 27023580107636800;4317925363019 -51 27023580107636744;-139882700231055 -51 2702358010763\
    6736;881145559703 -48 27023580101378048;3121167830997 -50 27023580101349376;3397447802665 \
    -51 27023580101345792;-976323872425 -48 27023580101345344;-7814781102399 -51 2702358010134\
    5281;39567406872151 -51 27023580101345280;-6545756064599 -51 27023580099280896;10254552915\
    33 -51 27023580099252224;-2224328090981 -51 27023580099248640;-706307392699 -50 2702358009\
    9248192;31614737901555 -51 27023580099248136;200788166703181 -51 27023580099248128;-350515\
    0335933 -51 27023579977646080;-46203222011873 -51 27023579977617408;-13215408019161 -51 27\
    023579977613824;41717932947375 -51 27023579977613376;19257679925737 -49 27023579977613313;\
    -6932713027277 -46 27023579977613312;-12384881113077 -51 27023579973451776;-747694513927 -\
    51 27023579973423104;-14053631236595 -51 27023579973419520;7252576561697 -49 2702357997341\
    9072;-332588600005 -46 27023579973419016;-4224492100935 -51 27023579973419009;-35422759707\
    783 -50 27023579973419008;-45968033545407 -51 27023579965063168;-32088583282895 -50 270235\
    79965034496;32467365627885 -51 27023579965030912;-5102396092167 -51 27023579965030464;4575\
    474439711 -48 27023579965030408;-5919755169549 -50 27023579965030401;106533736691105 -50 2\
    7023579965030400"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2125).take 229) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows).drop 77).take 229 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 77 229 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 18199).take 367) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows).drop 279).take 367 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 279 367 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 596
    (certificateNumeral% "409641314839293919731812591742556749945924075632806222926534364480597\
    8540360569793263703577481214466532130021015279730739906176873523044167265426049005600994\
    8248767092168895991866265901006618219360582316497771197954585200979150745435147761271179\
    7186332311372875184997357131665786294906730864454023067796500")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2125).take 229)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 18199).take 367) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1122697773887 -50 27023579960868864;\
    -27507692931049 -51 27023579960840192;-40797272527345 -51 27023579960836608;-211816900122\
    3 -48 27023579960836160;31081026545615 -51 27023579960836097;43477141522471 -50 2702357996\
    0836096;-13953646457445 -50 27023579910537216;-1752786967721 -50 27023579910508544;-575375\
    11128785 -51 27023579910504960;-15227135348451 -51 27023579910504512;77760216317687 -51 27\
    023579910504449;-23715000371931 -51 27023579910504448;-23764700560803 -51 2702357990634291\
    2;-3633139142387 -48 27023579906314240;3585118459521 -51 27023579906310656;-2665082748998\
    7 -51 27023579906310208;-2577879377067 -49 27023579906310152;-5059656883713 -51 2702357990\
    6310145;-4514149531937 -47 27023579906310144;-12742047875075 -51 27023579897954304;-127796\
    12088399 -50 27023579897925632;-22262750869795 -51 27023579897922048;-82160172187217 -51 2\
    7023579897921600;74836978164629 -51 27023579897921544;1647100275177 -51 27023579897921537;\
    416909430295847 -51 27023579897921536;-14336836062985 -51 27023579893760000;-9687001267635\
    3 -51 27023579893731328;-3151066535857 -48 27023579893727744;-17952951990137 -51 270235798\
    93727296;1592780737375 -46 27023579893727233;-126073390698245 -51 27023579893727232;-13756\
    022699621 -51 27023579891662848;-53953195034715 -51 27023579891634176;910126199047 -51 270\
    23579891630592;-4831914649499 -49 27023579891630144;5486256134993 -50 27023579891630081;87\
    96901504497 -48 27023579891630080;3350860103729 -50 27023245507035144;-2274074740949 -50 2\
    7023245507035137;-1120426405835 -49 27023245372817472;-3087035521033 -51 27023245372817416\
    \x3b-2939339850411 -50 27023245372817409;-2900256123661 -51 27023245368623168;-24518679493\
    87 -50 27023245368623112;47592673528245 -51 27023245368623105;4809473346753 -51 2702324523\
    8600192;-14273394840601 -51 27023245238599688;-8400012830717 -50 27023245238599681;-157162\
    89042849 -51 27023245234405888;-349383422257 -51 27023245234405440;-6899573998015 -51 2702\
    3245234405384;-36533740455371 -51 27023245234405377;-11102698305891 -51 27023245232308288;\
    2714453568743 -51 27023245232308232;144021450076271 -52 27023245232308225;-5200813115033 -\
    51 27023245230211584;-255291622931 -48 27023245230211080;29104874429227 -51 27023245230211\
    073;861538179931 -50 27023245171490880;-3514996739929 -49 27023245171490824;-2260713975721\
    3 -51 27023245171490817;-39591135584281 -51 27023245167296576;-29050104894539 -51 27023245\
    167296520;4598604563863 -49 27023245167296513;2667783777901 -48 27023245163102720;-4169152\
    4639329 -51 27023245163102272;-119029784857659 -51 27023245163102216;71742003753189 -51 27\
    023245163102209;32583511046965 -51 27023245161005057;-27293412253511 -51 27023245104382016\
    \x3b-124834459955 -47 27023245104381960;192142895861 -50 27023245104381953;403561056901 -4\
    7 27023245100187712;4042429884423 -51 27023245100187656;-8347662848147 -51 270232451001876\
    49;240725559567 -49 27023245095993856;1206210843961 -51 27023245095993408;-505640432445 -4\
    8 27023245095993352;-18471081212627 -50 27023245095993345;-47950677977 -51 270232450938962\
    56;7558348161943 -51 27023245093896200;-9505158278681 -49 27023245093896193;2740155481445 \
    -50 27023245091799104;-5652006259669 -49 27023245091799048;83657428320515 -52 270232450917\
    99041;-1063081222179 -47 27023244970164736;-8247348697691 -51 27023244970164232;4753496550\
    265 -50 27023244970164225;-11631904321239 -50 27023244965970432;-9196764944637 -51 2702324\
    4965969984;20820307906873 -51 27023244965969928;1401441230441 -51 27023244965969921;-10083\
    708799803 -51 27023244963873280;-9998763739007 -51 27023244963872832;-23099302614721 -51 2\
    7023244963872776;-396880434043 -50 27023244963872769;1444460483135 -51 27023244961776128;-\
    2037949382983 -49 27023244961775624;-1885947359821 -47 27023244961775617;7051041227829 -5\
    1 27023244959678976;7492511692269 -50 27023244959678528;27564286045103 -50 270232449596784\
    72;-11338206268303 -50 27023244959678465;-40400820770877 -51 27023244957581824;22219729723\
    37 -51 27023244957581376;-59191120774487 -51 27023244957581320;-2868330324805 -49 27023244\
    957581313;-4980532051275 -51 27023244955484224;15225598258273 -51 27023244955484168;692642\
    48705243 -52 27023244955484161;-15713334651407 -51 27023244953387520;-9300270077395 -50 27\
    023244953387016;-10441723380015 -50 27023244953387009;2832086386779 -51 27023244903055424;\
    -6884891388473 -51 27023244903055368;2813778329787 -48 27023244903055361;-14208930468979 -\
    50 27023244898861120;-2394682945199 -48 27023244898861064;15209452979269 -51 2702324489886\
    1057;-3635213064367 -50 27023244894667264;5701736889479 -49 27023244894666816;160659938141\
    59 -51 27023244894666760;-351500207161 -45 27023244894666753;10675948701735 -51 2702324489\
    2569664;2007031591565 -50 27023244892569608;7816532314139 -50 27023244892569601;4075607223\
    265 -51 27023244890472512;-465270953047 -46 27023244890472456;-15825906530025 -51 27023244\
    890472449;-273149200945 -50 27023244886278656;821210171993 -51 27023244886278208;-29491818\
    23047 -50 27023244886278152;-31982646296339 -51 27023244886278145;3335188332919 -51 270232\
    44884181056;-7947903072607 -51 27023244884181000;60343028723333 -52 27023244884180993;-326\
    4443559009 -51 27023243359584256;610188062561 -51 27023243359555584;-4088331225521 -50 270\
    23243359551496;-13099378918427 -51 27023243359551489;1129955689409 -50 27023243225366528;-\
    11996834453065 -51 27023243225337856;1862618400673 -50 27023243225333768;-14341112364277 -\
    51 27023243091148800;-22482485892645 -51 27023243091120128;940476272479 -51 27023243091116\
    040;15971065813821 -51 27023243091116033;-1702010333143 -51 27023243086954496;179333915825\
    3 -49 27023243086925824;-365743981725 -47 27023243084857344;7115873651485 -51 270232430848\
    28672;1302033647719 -51 27023243082760192;-1809051132771 -49 27023243082731520;-2692488415\
    81 -51 27023243024039936;392897098497 -50 27023243024011264;9760234541583 -51 270232430240\
    07176;-66447088881 -47 27023243024007169;-10306342563667 -51 27023243019845632;66921367485\
    15 -50 27023243019816960;-797895400083 -49 27023243019812872;964818347573 -51 270232430156\
    51328;-264114608363 -47 27023243015622656;-3704374604337 -49 27023243015618568;38154031607\
    43 -51 27023243015618561;8750497048673 -51 27023243013521409;3162672496067 -50 27023242956\
    931072;-9454079507021 -50 27023242956902400;12567762036269 -51 27023242956898312;703025021\
    2031 -49 27023242956898305;-987537674809 -51 27023242952704008;-2976405876311 -50 27023242\
    948542464;-1907580609693 -50 27023242948513792;10127474306645 -51 27023242948509704;774595\
    7415875 -50 27023242948509697;3426097163595 -51 27023242946445312;6229061329197 -51 270232\
    42946416640;-988127042993 -48 27023242946412552;-368261714025 -49 27023242946412545;-20207\
    27466999 -49 27023242944315400;5941218775969 -51 27023242822713344;3620875565639 -50 27023\
    242822684672;-26408097069655 -51 27023242822680584;32132574505 -41 27023242822680577;-1248\
    092809873 -51 27023242818519040;-21733789349951 -51 27023242818490368;-5828696982361 -51 2\
    7023242818486280;2632881595177 -50 27023242816421888;-33299743589423 -51 27023242816393216\
    \x3b5591932859351 -51 27023242816389128;-1754772711059 -50 27023242816389121;-270145577789\
    7 -50 27023242814324736;2899703927687 -49 27023242814296064;-12776075787273 -51 2702324281\
    4291976;11448615006099 -51 27023242814291969;-3749269341343 -51 27023242812227584;10453114\
    01403 -50 27023242812198912;-3669368089791 -51 27023242812194824;3988074851491 -49 2702324\
    2812194817;3001466825735 -51 27023242810130432;-8478752316993 -49 27023242810101760;-11050\
    10650763 -51 27023242810097672;6130021801031 -50 27023242810097665;8254960915245 -51 27023\
    242808033280;-4051601572355 -50 27023242808004608;-695379349135 -49 27023242808000520;-470\
    0347381899 -50 27023242808000513;-1283954810787 -51 27023242805936128;12561356802209 -51 2\
    7023242805907456;-9335308866189 -50 27023242805903368;17976465707707 -51 27023242805903361\
    \x3b858611757109 -48 27023236917133312;12109654435083 -50 27023236917100608;-350274411797\
    1 -51 27023236782915584;11442010688811 -51 27023236782883328;9165850687927 -51 27023236782\
    882880;-9981461758121 -51 27023236782882824;-99729508284505 -51 27023236782882817;23422304\
    351919 -51 27023236778689024;-2344566714871 -51 27023236778688576;-3924240253021 -50 27023\
    236778688520;19856669711135 -50 27023236778688513;-10792922809045 -51 27023236715806720;69\
    35513728439 -51 27023236715774016;-10541267615191 -51 27023236711612416;-6026840568093 -5\
    1 27023236711580160;-3445678165561 -50 27023236711579712;-21109631220067 -51 2702323671157\
    9656;27006924956335 -50 27023236711579649;19463505583793 -51 27023236709515264;-1674745000\
    771 -49 27023236709482560;-24113246471093 -51 27023236648697856;9792129369131 -51 27023236\
    648665600;6395124126495 -51 27023236648665152;3739685047511 -51 27023236648665096;-2009552\
    498209 -50 27023236648665089;-7180795055857 -51 27023236644503552;-10572863077391 -51 2702\
    3236644471296;-649663886741 -48 27023236644470848;-4695287424391 -51 27023236644470792;-21\
    333333122501 -49 27023236644470785;-26597590445223 -51 27023236642406400;-13465789884485 -\
    50 27023236642374144;-6139826169461 -50 27023236642373696;2472767403405 -49 27023236642373\
    640;101237237822025 -51 27023236642373633;-1054424330761 -49 27023236640309248;-2711067732\
    37 -51 27023236640276992;-749086084427 -49 27023236640276544;-9424454099971 -51 2702323664\
    0276488;12422437736015 -49 27023236640276481;-855897649241 -51 27023236581588992;146664440\
    06485 -50 27023236581556736;-4106806451067 -48 27023236581556288;-24397384386035 -50 27023\
    236581556232;-42964490400253 -51 27023236581556225;-2646039229151 -50 27023236577394688;-4\
    4745514229225 -51 27023236577362432;-2705113668139 -48 27023236577361984;-12316965478225 -\
    50 27023236577361928;-4351922120469 -51 27023236577361921;-4978406575293 -51 2702323657529\
    7536;-15458690496615 -51 27023236575265280;7882322333765 -49 27023236575264832;-2934711205\
    5643 -50 27023236575264776;41395877210205 -50 27023236575264769;304800602681 -47 270232365\
    73200384;-21251957078869 -51 27023236573168128;7661169477799 -50 27023236573167680;-255227\
    22679837 -51 27023236573167624;-1617960684079 -47 27023236573167617;12189957126805 -50 270\
    23236571070465;7574057013081 -50 27023236514480128;13517362864835 -51 27023236514447872;21\
    17239609535 -49 27023236514447424;3044909984521 -50 27023236514447368;-12675415938181 -51 \
    27023236514447361;-4896106282965 -51 27023236510253568;21925437574507 -51 2702323651025312\
    0;-12041514115289 -50 27023236510253064;-89541758907 -50 27023236510253057;1602765867457 -\
    49 27023236508188672;-3222923642699 -50 27023236508156416;-5877066958395 -49 2702323650815\
    5968;7334558454217 -51 27023236508155912;3218273815391 -48 27023236508155905;503902471238\
    3 -51 27023236506091520;1559012194645 -47 27023236506059264;-14729817508201 -51 2702323650\
    6058816;-1672942825071 -50 27023236506058760;1475031925149 -49 27023236506058753;323994297\
    8243 -51 27023236503994368;16350121165943 -51 27023236503962112;-741081813751 -47 27023236\
    503961664;26227121583239 -51 27023236503961608;-2746433396333 -51 27023236503961601;-25663\
    53189063 -51 27023236501864960;-3231034175149 -51 27023236501864512;-6849977975129 -51 270\
    23236501864456;-20415870665709 -51 27023236501864449;-7345064292631 -51 27023236380262400;\
    -4108478800783 -49 27023236380230144;-136368217185 -44 27023236380229696;-8187830181959 -5\
    0 27023236380229640;3610159471031 -50 27023236380229633;6597844227713 -51 2702323637606809\
    6;-5484473114249 -49 27023236376035840;-47741961832813 -51 27023236376035392;-15654118887\
    7 -46 27023236376035336;-6165009386425 -51 27023236376035329;-346756030205 -45 27023236373\
    970944;-946545386519 -51 27023236373938688;-83911809829023 -51 27023236373938240;-14113359\
    194209 -51 27023236373938184;501165467255 -47 27023236373938177;6367931362941 -48 27023236\
    371873792;-3715093480967 -49 27023236371841536;2223477472299 -50 27023236371841088;-253509\
    7358793 -51 27023236371841032;9333246749443 -51 27023236371841025;2619464124811 -48 270232\
    36369776640;7301168891865 -48 27023236369744384;-6641409007249 -49 27023236369743936;26944\
    655240277 -51 27023236369743880;-39452308862545 -51 27023236369743873;-8099099991297 -51 2\
    7023236367679488;-8648300338981 -50 27023236367647232;-52605878095995 -51 2702323636764678\
    4;-13380653881045 -51 27023236367646728;-3583025386657 -51 27023236367646721;112340491980\
    1 -51 27023236363485184;-21975779170181 -51 27023236363452928;27298560777573 -51 270232363\
    63452480;1607640075201 -50 27023236363452424;752281786435 -51 27023236363452417;-100505876\
    9611 -48 27023236313153536;8829845787073 -51 27023236313121280;-37968635711969 -51 2702323\
    6313120832;-7500494755253 -51 27023236313120776;-1070617110171 -49 27023236313120769;61116\
    62846595 -50 27023236308959232;527425164203 -51 27023236308926976;23908994170967 -50 27023\
    236308926528;-38421022058291 -51 27023236308926472;146741632711 -44 27023236308926465;-553\
    0716418045 -50 27023236306862080;-9142443741787 -51 27023236306829824;5857354520065 -51 27\
    023236306829376;-1428305770793 -50 27023236306829320;3383986990113 -49 27023236306829313;5\
    788167839247 -51 27023236304764928;-1740555325567 -51 27023236304732672;4106045714201 -48 \
    27023236304732224;-1831210352373 -51 27023236304732168;-24902364005565 -50 270232363047321\
    61;4183264543857 -51 27023236302667776;22428053874345 -51 27023236302635520;-583440361121\
    1 -51 27023236302635072;2006920833361 -51 27023236302635016;5838842706059 -49 270232363026\
    35009;-1326507038083 -48 27023236300570624;-90937542001 -47 27023236300538368;-42902468810\
    79 -49 27023236300537920;2283612104189 -49 27023236300537864;17077647649647 -51 2702323630\
    0537857;9075470849639 -49 27023236296376320;-3515080881055 -49 27023236296344064;-79342227\
    113953 -51 27023236296343616;35595698069 -46 27023236296343560;32183435187479 -51 27023236\
    296343553;-7740214775015 -50 27023236294279168;363482983457 -47 27023236294246912;58153333\
    20955 -49 27023236294246464;-848928329317 -46 27023236294246408;-29789774503215 -51 270232\
    36294246401;-10206667465621 -51 27023234769649664;579450391425 -48 27023234769620992;51509\
    63551767 -51 27023234769617408;39515229401347 -51 27023234769616960;-5950121580711 -50 270\
    23234769616897;176398188528521 -51 27023234769616896;-31210550300471 -51 27023234635431936\
    \x3b20114966918245 -49 27023234635403264;-27917831947071 -51 27023234635399680;-1082514449\
    81045 -51 27023234635399232;-6144707645541 -47 27023234635399169;-69718857933891 -49 27023\
    234635399168;-2998105644147 -51 27023234568323072;-42573202432533 -51 27023234568294400;-1\
    1313905562233 -50 27023234568290816;-18837219460283 -51 27023234568290368;1266914490637 -4\
    8 27023234568290305;-397911211671047 -51 27023234568290304;32333933181603 -51 270232345641\
    28768;-4090692217967 -49 27023234564100096;-19660178943495 -51 27023234564096512;100224403\
    12067 -49 27023234564096064;7010224505489 -49 27023234564096001;19893956758447 -50 2702323\
    4564096000;1565633136265 -51 27023234562031616;42244361631479 -51 27023234562002944;-10243\
    548654369 -51 27023234561999360;27789459173565 -51 27023234561998912;46014787980411 -51 27\
    023234561998849;7127804269777 -47 27023234561998848;-4918016412897 -51 27023234501214208;-\
    26234111623559 -51 27023234501185536;-7638394854645 -50 27023234501181952;-3688351908785 -\
    49 27023234501181504;-67446504738119 -51 27023234501181441;298012110726639 -51 27023234501\
    181440;17586223908935 -50 27023234497019904;126424684436889 -51 27023234496991232;43496222\
    306455 -51 27023234496987648;-91389850307533 -51 27023234496987200;99067130710339 -51 2702\
    3234496987137;79460056154039 -51 27023234496987136;7706592482263 -50 27023234494922752;107\
    70696851597 -50 27023234494894080;47197591614013 -51 27023234494890496;-8824562345639 -48 \
    27023234494890048;832289082149 -48 27023234494889985;-269282071689971 -51 2702323449488998\
    4;-1814843415639 -48 27023234492825600;6661674899113 -49 27023234492796928;-1882740561969 \
    -49 27023234492793344;1595195016669 -47 27023234492792896;-9095111211169 -50 2702323449279\
    2833;219604566542879 -51 27023234492792832;-73025795177261 -51 27023234434105344;-19191295\
    104079 -50 27023234434076672;-345874753741 -51 27023234434073088;19953915961407 -50 270232\
    34434072640;-12513839944589 -50 27023234434072577;-378057315633345 -51 27023234434072576;2\
    4840151500387 -50 27023234429911040;114047412359051 -51 27023234429882368;-2594420633781 -\
    51 27023234429878784;-139564358242033 -51 27023234429878336;643721905683 -48 2702323442987\
    8273;52585147285471 -50 27023234429878272;111558922170545 -51 27023234427813888;2504097614\
    3585 -50 27023234427785216;7637885686451 -50 27023234427781632;-11146270517885 -49 2702323\
    4427781184;71827125862857 -51 27023234427781121;91323822827929 -49 27023234427781120;-2738\
    7577216667 -51 27023234425716736;74081302216979 -51 27023234425688064;-3146802028559 -49 2\
    7023234425684480;-5516832344511 -50 27023234425684032;73801074107139 -51 27023234425683969\
    \x3b-267523083214269 -51 27023234425683968;5906038364293 -48 27023234423619584;-2667211613\
    979 -47 27023234423590912;-23491626383681 -51 27023234423587328;-24771284532755 -50 270232\
    34423586880;33738322879011 -51 27023234423586817;209041614826097 -51 27023234423586816;956\
    4891120001 -51 27023234366996480;4703579259993 -49 27023234366967808;836360769557 -51 2702\
    3234366964224;-9580818992941 -50 27023234366963776;5147300934517 -51 27023234366963713"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-90\
    732298029601 -50 27023234366963712;22083004360949 -51 27023234360705024;-1010559647529 -5\
    1 27023234360676352;-565298447921 -49 27023234360672768;3501316162621 -51 2702323436067232\
    0;6300724071475 -50 27023234360672257;21420110248757 -50 27023234360672256;4158309612809 -\
    50 27023234358607872;10669955257631 -50 27023234358579200;15187770977253 -51 2702323435857\
    5616;-23242768451819 -51 27023234358575168;4327960679829 -49 27023234358575105;71103712311\
    39 -51 27023234358575104;58226027454157 -51 27023234356510720;25626668689409 -51 270232343\
    56482048;-229427296193 -48 27023234356478464;-13496718966383 -50 27023234356478016;5859932\
    215451 -49 27023234356477953;1906230061065 -46 27023234356477952;-2240909023255 -49 270232\
    34232778752;33899584499923 -51 27023234232750080;-17426770732325 -50 27023234232746496;-28\
    041342327377 -50 27023234232746048;6012228034125 -51 27023234232745985;-273776381735313 -5\
    1 27023234232745984;6790218347833 -50 27023234228584448;71874588880727 -51 270232342285557\
    76;40006933858683 -51 27023234228552192;-51482459243433 -51 27023234228551744;-86458209759\
    95 -50 27023234228551681;-16993603581487 -50 27023234228551680;4454579993475 -50 270232342\
    26487296;23142965469573 -50 27023234226458624;47758083713117 -51 27023234226455040;2257913\
    0226975 -50 27023234226454592;4990642926389 -50 27023234226454529;-15090122797971 -51 2702\
    3234226454528;37170313122345 -51 27023234224390144;9489003311151 -51 27023234224361472;-85\
    10708072895 -51 27023234224357888;-34125736570445 -50 27023234224357440;50240125654377 -5\
    1 27023234224357377;-19840160592959 -48 27023234224357376;38983066840937 -51 2702323422229\
    2992;16326686043633 -49 27023234222264320;58416900814363 -51 27023234222260736;-9866732498\
    973 -51 27023234222260288;24044041623291 -50 27023234222260225"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2354).take 178) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows).drop 306).take 178 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 306 178 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 18566).take 410) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows).drop 134).take 410 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 134 410 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 588
    (certificateNumeral% "409673467947389413877948536782182388724712369319818184137806109236444\
    8660344172364874958249099541380370025977621364646016279417247089368540071245318743976256\
    7812981487662865080722101573729246142628879804262738164253125369748961509867485291018299\
    1815020218693198173946949235607502873446879159924013793695077")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2354).take 178)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 18566).take 410) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15608641932189 -50 27023234222260224\
    \x3b24024957754653 -51 27023234220195840;47141209727161 -51 27023234220167168;219940201408\
    67 -51 27023234220163584;-24752482875825 -51 27023234220163136;-16940812582441 -50 2702323\
    4220163073;317847240591 -46 27023234220163072;-1647791948615 -51 27023234216001536;3560764\
    7187957 -51 27023234215972864;18312568162539 -51 27023234215969280;14812344217831 -51 2702\
    3234215968832;-27858736992129 -51 27023234215968769;91979912039951 -51 27023234215968768;-\
    1862729518711 -51 27023232622166016;8405694065415 -51 27023232622137344;-337570436707 -45 \
    27023232622133312;-14041195065509 -51 27023232622133249;-175090654113 -51 2702323262213324\
    8;5921142792713 -51 27023232487948288;7181192028645 -51 27023232487919616;1910652990171 -5\
    0 27023232487915584;-6445130732179 -51 27023232487915521;-216340693187 -51 270232324879155\
    20;-2147264052037 -51 27023232483721280;80322075809131 -52 27023232483721217;-551048230555\
    9 -50 27023232353730560;6738317555853 -49 27023232353701888;-25925422315975 -51 2702323235\
    3698304;5004612955081 -51 27023232353697856;-17715224507395 -51 27023232353697793;20149423\
    673389 -49 27023232353697792;-2708440852461 -50 27023232349536256;-2284191473135 -48 27023\
    232349507584;-11754828720445 -51 27023232349504000;8270364720603 -51 27023232349503552;-22\
    974231487961 -50 27023232349503489;-17508792126529 -51 27023232349503488;7945207103471 -5\
    0 27023232347439104;-2483268965509 -49 27023232347410432;-7941182522151 -51 27023232347406\
    400;35854195116709 -49 27023232347406337;7875908847255 -49 27023232347406336;1088177692965\
    9 -50 27023232345341952;-6011337304069 -51 27023232345313280;-30035202153163 -51 270232323\
    45309696;-2602815985371 -48 27023232345309248;-2899781316211 -51 27023232345309185;1799587\
    3569499 -50 27023232345309184;-2145362899657 -49 27023232286621696;4921160741751 -51 27023\
    232286593024;5868701531359 -49 27023232286588992;2313732538509 -50 27023232286588929;-7178\
    1076909805 -51 27023232286588928;33666383961479 -51 27023232282427392;968359047785 -48 270\
    23232282398720;4925006083569 -49 27023232282394688;6921163348423 -51 27023232282394625;475\
    4701609111 -49 27023232282394624;15337172623783 -50 27023232278233088;632142568827 -51 270\
    23232278204416;3505455845081 -50 27023232278200832;-19476907053779 -50 27023232278200384;7\
    096564679839 -49 27023232278200321;-66066184791945 -49 27023232278200320;-13706939192789 -\
    51 27023232276135936;37772949607 -49 27023232276107264;11695778816817 -51 2702323227610323\
    2;41184508083611 -52 27023232276103169;-10625927850227 -48 27023232276103168;425722410768\
    3 -49 27023232219512832;-5158063983287 -50 27023232219484160;17609922434477 -50 2702323221\
    9480128;1361466640189 -48 27023232219480065;8607288836145 -51 27023232219480064;-220920648\
    8395 -48 27023232215285824;6245629983601 -49 27023232215285761;-5466222493299 -51 27023232\
    211124224;1085041400561 -50 27023232211095552;5830369210027 -49 27023232211091968;52323860\
    475 -50 27023232211091520;-3457636559407 -51 27023232211091457;-38312370018267 -51 2702323\
    2211091456;10419024596513 -50 27023232209027072;330648300083 -50 27023232208998400;3279053\
    23525 -49 27023232208994368;-240079281753 -47 27023232208994305;-7625675809525 -51 2702323\
    2208994304;-13105068288061 -51 27023232206897216;13639308770963 -50 27023232206897153;2019\
    8046343689 -51 27023232018186240;-4571357269411 -50 27023232018157568;-5027133907483 -51 2\
    7023232018153536;-15060751247725 -51 27023232018153473;38239720208127 -51 2702323201815347\
    2;8140558185191 -51 27023232013991936;-23568656211567 -51 27023232013963264;1317207369543 \
    -50 27023232013959232;909197819025 -49 27023232013959169;444776501533 -51 2702323201395916\
    8;20392818499021 -51 27023232009797632;-19968407250601 -51 27023232009768960;-519750741632\
    9 -49 27023232009765376;-7158781832231 -51 27023232009764928;9300835656967 -50 27023232009\
    764865;144165433472293 -51 27023232009764864;365306889305 -48 27023232007700480;1046179145\
    07 -44 27023232007671808;-331107825035 -47 27023232007667776;-12440291252147 -51 270232320\
    07667713;67557208610867 -51 27023232007667712;232911930397 -44 27023232005603328;270275692\
    9591 -49 27023232005574656;-8284568479339 -51 27023232005570624;-3440482049803 -50 2702323\
    2005570561;3000961855307 -51 27023232005570560;12791274884529 -50 27023231999311872;776807\
    9037885 -51 27023231999283200;-147274989745 -49 27023231999279168;14174102300813 -49 27023\
    231999279105;-13129382065693 -51 27023231999279104;1343208845 -47 27023230474682368;114314\
    25820685 -51 27023230474653696;-3838458779881 -51 27023230474649664;-2361747380881 -51 270\
    23230474649608;824620202895 -48 27023230474649600;35180052504983 -51 27023230340464640;-30\
    87593401787 -50 27023230340435968;1165470924671 -47 27023230340431936;-2876384559923 -51 2\
    7023230340431880;23842982596171 -51 27023230340431872;-31673828708823 -51 2702323033627033\
    6;131569060741 -44 27023230336241664;7322620294861 -49 27023230336237632;8415566888853 -5\
    1 27023230336237576;99435625378349 -51 27023230336237568;1360597125727 -47 270232302062469\
    12;885342431187 -49 27023230206218240;-32770632627117 -51 27023230206214656;-92489936751 -\
    43 27023230206214208;-15586570597627 -51 27023230206214152;-3487943416649 -46 270232302062\
    14144;22668659890223 -51 27023230202052608;-12731160726781 -50 27023230202023936;325036828\
    82365 -51 27023230202020352;-92298760810051 -51 27023230202019904;10708399287533 -51 27023\
    230202019848;-3144402518811 -49 27023230202019840;-10856412143255 -49 27023230199955456;-5\
    252556558377 -48 27023230199926784;-20164746393921 -50 27023230199922752;9984954350855 -5\
    1 27023230199922696;-99379608599729 -51 27023230199922688;60556713608863 -51 2702323019785\
    8304;9252119931253 -50 27023230197829632;58432376447313 -51 27023230197826048;-12739678737\
    477 -49 27023230197825600;18956571889633 -50 27023230197825544;197734440821143 -51 2702323\
    0197825536;45289461592275 -50 27023230139138048;-32090452843947 -51 27023230139109376;1393\
    38628370213 -51 27023230139105344;13313736144287 -50 27023230139105288;7427475946961 -46 2\
    7023230139105280;15048798310485 -50 27023230134943744;64407681218941 -50 27023230134915072\
    \x3b56622855440561 -50 27023230134911040;12729672447393 -50 27023230134910984;-84047330052\
    225 -50 27023230134910976;80447137944317 -50 27023230130749440;31049118760569 -50 27023230\
    130720768;22440747019107 -49 27023230130717184;-18755824271161 -48 27023230130716736;-1805\
    102548489 -51 27023230130716680;-59217849281547 -47 27023230130716672;1084414955221 -51 27\
    023230072029184;-18421809784307 -51 27023230072000512;31259592011597 -51 27023230071996480\
    \x3b-11312783877763 -51 27023230071996424;-64557264962095 -51 27023230071996416;-816876575\
    0261 -51 27023230067834880;12374076974669 -51 27023230067806208;15221591411965 -51 2702323\
    0067802176;-19170227139215 -51 27023230067802120;-25866520186263 -51 27023230067802112;-36\
    534584854903 -51 27023230063640576;-12948967905983 -51 27023230063611904;26045954739353 -4\
    9 27023230063608320;4391814578309 -51 27023230063607872;-12537071474759 -51 27023230063607\
    816;-127857482291837 -50 27023230063607808;14866112196245 -51 27023230061543424;3288873595\
    6483 -51 27023230061514752;-75694432889413 -50 27023230061510720;9287223691063 -51 2702323\
    0061510664;83307371912839 -49 27023230061510656;1110083935085 -50 27023230059446272;-32771\
    533788951 -51 27023230059417600;19998524075841 -50 27023230059413568;1497454833025 -47 270\
    23230059413512;48427997936589 -50 27023230059413504;-34076121968281 -51 27023227991621640;\
    -282548043791 -49 27023227991621633;27828478459603 -51 27023227987427329;-9479279824611 -5\
    0 27023227981135873;-3208582403221 -49 27023227790295048;-3028610727923 -51 27023227790295\
    041;-20879558807403 -51 27023227786100744;-8070347330169 -50 27023227786100737;-4029516884\
    775 -51 27023227784003585;6754911000061 -51 27023227781906433;23500934408721 -51 270232277\
    79809288;4949984624887 -51 27023227779809281;8907926977167 -51 27023227775614984;-73160144\
    333 -49 27023227775614977;1433106750029 -48 27023227773517832;17759135617331 -51 270232277\
    73517825;-26027118849801 -51 27023227723186177;-5671144474053 -50 27023227712700424;275437\
    368087 -51 27023227712700417;-16368911900101 -51 27023227706408968;-4689061281879 -51 2702\
    3227706408961;-27035628232063 -51 27023227704311809;-10012423964245 -51 27023226179686400;\
    523820785767 -51 27023225844170752;3938863708985 -50 27023225844142080;4092396385389 -50 2\
    7023225839947776;7560991431419 -51 27023225642844160;3392346532631 -48 27023225642815488;5\
    922438015881 -51 27023225638649856;-1250779837241 -51 27023225638621184;-3663768452257 -4\
    8 27023225636524032;-6146693730417 -49 27023225634426880;16568139453425 -51 27023225632358\
    400;10364678963365 -51 27023225632329728;689142915483 -47 27023225628164096;-353516691457 \
    -47 27023225628135424;3765458084709 -50 27023225626066944;9722927398879 -49 27023225626038\
    272;35411591248515 -51 27023107933864448;3336326610097 -51 27023107933863944;185044661770\
    9 -49 27023107933863937;23160285830413 -51 27023107929670144;-7150952999687 -51 2702310792\
    9669696;-6779236207313 -51 27023107929669640;-3687666431783 -50 27023107929669633;-1580324\
    5587579 -51 27023107795456000;-6020559340545 -50 27023107795452416;-3686326422641 -49 2702\
    3107795451968;-1877717556929 -48 27023107795451912;-7797641073983 -49 27023107795451905;-1\
    4902902245257 -50 27023107791258112;9178141921565 -50 27023107791257608;29787897153783 -5\
    1 27023107791257601;-2192446324761 -48 27023107728347136;-12965119495079 -50 2702310772834\
    3552;1930136760205 -49 27023107728343104;-39078155388715 -51 27023107728343048;11385768959\
    61 -48 27023107728343041;-5631106014469 -48 27023107724149248;-200130451589 -43 2702310772\
    4148744;-16958188161997 -51 27023107724148737;-8425297353365 -51 27023107722051585;4292112\
    257569 -49 27023107598323712;16402495013297 -50 27023107598319680;-11267117159909 -50 2702\
    3107598319624;45724977726289 -51 27023107598319617;9353982282675 -51 27023107594129408;-99\
    10292267869 -51 27023107594125824;8191610649141 -51 27023107594125376;-490320525005 -51 27\
    023107594125320;-5497478090177 -51 27023107594125313;-5628038758135 -49 27023107589935104;\
    11768784109185 -51 27023107589931520;4255218795267 -49 27023107589931072;-35938813829595 -\
    51 27023107589931016;-35817193784359 -50 27023107589931009;42589775480459 -51 270231075878\
    37952;644647660163 -50 27023107587834368;-26144145474701 -51 27023107587833920;48155146889\
    429 -51 27023107587833864;-19364121733109 -51 27023107587833857;-4096772167365 -51 2702310\
    7585737216;-11165795832603 -50 27023107585736712;5233871006043 -49 27023107585736705;93008\
    4476027 -51 27023107583643648;-39543520861469 -51 27023107583639616;-442093566651 -48 2702\
    3107583639560;4829766582763 -50 27023107583639553;9162079672159 -51 27023107464105984;-467\
    2837783597 -51 27023107464102400;-12094615044789 -51 27023107464101952;7868648490785 -50 2\
    7023107464101896;-7483672219101 -50 27023107464101889;8893251506147 -51 27023107459911680;\
    1768054954239 -49 27023107459908096;-16247094573171 -51 27023107459907648;-3531172872989 -\
    51 27023107459907592;26687787450929 -51 27023107459907585;18135732973609 -50 2702310745571\
    7376;-10466694322919 -50 27023107455713792;1393097716433 -51 27023107455713344;75889985480\
    77 -50 27023107455713288;-871459264399 -49 27023107455713281;-561902032613 -48 27023107453\
    620224;2932436884849 -51 27023107453616640;5281788715761 -50 27023107453616192;19038348645\
    475 -51 27023107453616136;54315523365983 -51 27023107453616129;-5762914673477 -51 27023107\
    451523072;11762364103607 -51 27023107451519488;-18428218796639 -51 27023107451519040;-9358\
    555902751 -50 27023107451518984;11753181463591 -51 27023107451518977;-7347943643645 -51 27\
    023107449425920;-9903490481119 -50 27023107449422336;2568485842703 -49 27023107449421888;2\
    255942575701 -49 27023107449421832;-146201992639 -50 27023107449421825;1218220750423 -50 2\
    7023107447325184;20544215282991 -50 27023107447324680;7541732336551 -50 27023107447324673;\
    5280795259859 -51 27023107445231616;2265515276319 -50 27023107445228032;-7125188738797 -5\
    1 27023107445227584;-2390141530421 -51 27023107445227528;2452807123985 -50 270231074452275\
    21;15169082044441 -50 27023103638897152;-12046189566543 -51 27023103638896704;-21649831743\
    69 -50 27023103634702848;-262692309433 -48 27023103634702400;97729257073 -51 2702310363470\
    2337;2650394860229 -51 27023103504679424;-97410141811 -50 27023103500485120;9119007349831 \
    -50 27023103500484672;-16158241953829 -51 27023103500484609;-2609015693913 -49 27023103496\
    290816;-278239729677 -44 27023103437570560;6192809600047 -49 27023103437570112;-1044346422\
    0957 -51 27023103433376256;18950643321637 -50 27023103433375808;19787749793535 -51 2702310\
    3433375745;-11377750855407 -51 27023103429181952;-3920080931381 -49 27023103429181504;-498\
    3785633739 -49 27023103429181441;9180098733955 -50 27023103427084289;47159532843037 -51 27\
    023103370461696;15248279934267 -50 27023103370461248;1438240046219 -49 27023103366267392;1\
    1162419130503 -51 27023103366266944;7160423059315 -49 27023103366266881;1663601670365 -46 \
    27023103362073088;-28759034010905 -51 27023103362072640;-2803118950187 -49 270231033620725\
    77;-8046464695577 -50 27023103359975936;1377025635027 -49 27023103359975488;-343532814441 \
    -46 27023103359975425;21119048637501 -51 27023103357878784;-4170356032297 -50 270231033578\
    78336;-218501419625 -51 27023103357878273;13572997352107 -51 27023103303352384;97945719997\
    43 -51 27023103299158528;42776232337663 -51 27023103299158080;18299293274117 -51 270231032\
    99158017;1619823978727 -48 27023103294964224;27926414917463 -51 27023103294963776;-9053521\
    389843 -51 27023103294963713;-15756426283891 -50 27023103292867072;-2848764275009 -48 2702\
    3103292866624;3058501083503 -50 27023103292866561;15099800307079 -51 27023103290769920;-21\
    67046288291 -51 27023103290769472;6359421869555 -51 27023103290769409;16810920250325 -51 2\
    7023103288672320;40451766557 -43 27023103169135104;2955423628707 -50 27023103169134656;162\
    66731573389 -51 27023103164940800;656736466521 -47 27023103164940352;-3892808766367 -51 27\
    023103164940289;-2122730557855 -49 27023103160746496;8011842844843 -51 27023103160746048;6\
    376171121925 -51 27023103160745985;3380696084667 -50 27023103158649344;903684171851 -50 27\
    023103158648896;3168747127735 -49 27023103158648833;40866357543893 -51 27023103156552192;2\
    3126364925791 -51 27023103156551744;-3421807507403 -49 27023103156551681;-26602777228067 -\
    51 27023103154455040;1498785808891 -51 27023103154454592;20129133226801 -50 27023103154454\
    529;-4421004629903 -51 27023103150260736;-19385704957221 -51 27023103150260288;21428500366\
    07 -47 27023103150260225;1690616853697 -51 27023090888216576;-2842626298181 -51 2702309088\
    8212544;-3908340503597 -50 27023090753998848;4055254417139 -51 27023090753994816;808307590\
    31 -47 27023090753994760;-86937723007031 -51 27023090753994753;3269939205507 -48 270230907\
    49800456;8530909235181 -50 27023090619781120;7352526143023 -51 27023090619777088;319004353\
    815 -50 27023090619777032;-3502601921577 -51 27023090619777025;-6500328029799 -51 27023090\
    615586816;-7925011996269 -51 27023090615582784;21110635239783 -51 27023090615582728;-14900\
    868548757 -51 27023090615582721;-243596394181 -45 27023090611392512;15734320715419 -51 270\
    23090611388480;80004132647 -49 27023090611388424;31498604757465 -51 27023090611388417;-553\
    68409387021 -51 27023090552672256;-9327935259085 -49 27023090552668224;-167402511754431 -5\
    1 27023090552668168;-11303900698771 -50 27023090552668161;779940388379 -48 270230905484779\
    52;-19157067807571 -51 27023090548473920;-12105328905721 -50 27023090548473864;-6818257126\
    1065 -51 27023090548473857;39236274930697 -51 27023090544283648;-17069739347257 -49 270230\
    90544279616;-46677136320101 -51 27023090544279560;30888548132617 -51 27023090544279553;-10\
    926699434455 -50 27023090542182401;16996464237 -41 27023090418454528;27870876622377 -51 27\
    023090418450496;83224216787 -49 27023090414260224;-10805823430341 -51 27023090414256192;70\
    67425210477 -50 27023090414256136;-2308061779235 -49 27023090414256129;10122801980405 -51 \
    27023090410065920;24898048558939 -50 27023090410061888;8958097669667 -51 27023090410061832\
    \x3b6958897296125 -51 27023090410061825;7041266308207 -49 27023090407968768;5804016144695 \
    -49 27023090407964736;32233031059835 -49 27023090407964680;12751048011217 -51 270230904079\
    64673;1496084545467 -48 27023090403774464;-7966640702969 -51 27023090403770432;-8431258341\
    7 -46 27023090351345664;26408849975671 -51 27023090351341632;3118195734029 -50 27023090351\
    341576;9611793049847 -50 27023090351341569;12141196748875 -51 27023090347151360;-194143995\
    7453 -49 27023090347147328;7460442639567 -50 27023090347147272;-8066639899599 -50 27023090\
    347147265;2571645822779 -50 27023090342957056;9478325779509 -51 27023090342953024;20713193\
    119611 -51 27023090342952968;-11156457846245 -51 27023090342952961;424581893031 -51 270230\
    90340859904;4228164362687 -51 27023090340855872;647343824297 -50 27023090340855816;1487318\
    2926631 -51 27023090340855809;94535516907 -44 27023090336665600;2879669034295 -50 27023090\
    336661568;1308523903177 -49 27023090336661512;1391929515691 -51 27023090336661505;-2188174\
    867339 -49 27023090334568448;14246999379823 -51 27023090334564416;39946400269759 -51 27023\
    090334564360;3558375467709 -50 27023090334564353;18564008227955 -51 27023090284236800"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "2719\
    1767141393 -50 27023090284232768;17203421695023 -51 27023090284232712;-18078232723269 -50 \
    27023090284232705;586249714199 -48 27023090280042496;179670560155 -47 27023090280038464;-1\
    8210544328895 -51 27023090280038408;13590760067385 -51 27023090280038401;-1193392128627 -5\
    1 27023090275848192;-193896590183 -51 27023090275844160;-9299900615771 -51 270230902758441\
    04;15454213337383 -51 27023090275844097;-4978848993351 -49 27023090273751040;1347589409865\
    5 -48 27023090273747008;20444820218039 -51 27023090273746952;-14804995088169 -51 270230902\
    73746945;-5116347347729 -50 27023090269556736;3098606386269 -49 27023090269552704;50558031\
    09117 -51 27023090269552648;12244238132671 -51 27023090269552641;-14583153673961 -51 27023\
    090267459584;38388683299343 -51 27023090267455552;12367928851525 -51 27023090267455496;-58\
    23547416133 -49 27023090267455489;-788675798655 -47 27023090265362432;57757424579359 -51 2\
    7023090265358400;22872501574335 -51 27023090265358344;2556734359461 -51 27023090265358337;\
    929622625169 -49 27023088740761600;2026191397661 -51 27023088740732928;3146594496033 -51 2\
    7023088740729344;-5046948281707 -51 27023088740728896;8041462202415 -50 27023088740728840;\
    -7952461622745 -50 27023088740728832;-3875204493479 -48 27023088606543872;36628451083763 -\
    51 27023088606515200;10967717301095 -49 27023088606511616;9985016718673 -48 27023088606511\
    168;85300642919973 -51 27023088606511112;13544563350753 -49 27023088606511104;-91450787642\
    727 -51 27023088602349568;1602673982293 -51 27023088602320896;-5354521236347 -51 270230886\
    02317312;99156106560489 -51 27023088602316864;-4301270709373 -50 27023088602316808;1705084\
    9369127 -51 27023088602316800;-27851794629027 -51 27023088472326144"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2532).take 248) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows).drop 484).take 248 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 484 248
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 18976).take 345) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows).drop 32).take 345 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 32 345 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 593
    (certificateNumeral% "250042783133088674369087827000195380856641110829549280840872161458736\
    4160149255720111061794360794126170469516871877402232425264260041122713641712175857426606\
    2608243140010071558652417020213653305607665186691979098121457678392164256426885818465692\
    765871114259873534293653218573590347895719387168758928729")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2532).take 248)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 18976).take 345) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "37141033964913 -51 27023088472297472;\
    -901876261389 -48 27023088472293888;20182713858135 -51 27023088472293440;-14625267261903 -\
    51 27023088472293384;66993398324191 -51 27023088472293376;3785402951189 -50 27023088468131\
    840;-5692129475311 -51 27023088468103168;11863517621047 -49 27023088468099584;202445771252\
    29 -51 27023088468099136;-18260105142739 -51 27023088468099080;-79416651092129 -51 2702308\
    8468099072;-12157675244901 -51 27023088463937536;-10003236139483 -50 27023088463908864;-66\
    07512275107 -51 27023088463905280;8757504789027 -50 27023088463904832;-2106477195987 -48 2\
    7023088463904776;94011414135959 -51 27023088463904768;489700455259 -50 27023088405217280;2\
    8859063651869 -51 27023088405188608;7663725046067 -51 27023088405185024;-7181918321019 -5\
    0 27023088405184576;-74069592843207 -51 27023088405184520;-8909759363277 -47 2702308840518\
    4512;20065706086693 -51 27023088401022976;-13243374010637 -51 27023088400994304;-358104621\
    95 -51 27023088400990720;-30243050222045 -51 27023088400990272;6375735689059 -51 270230884\
    00990216;96235675200421 -51 27023088400990208;-6634100517399 -50 27023088396828672;-308157\
    72171301 -51 27023088396800000;2899449634901 -50 27023088396796416;-7387412823121 -51 2702\
    3088396795968;-13511092602597 -51 27023088396795912;25036309622377 -50 27023088396795904;1\
    446427891549 -49 27023088270999552;-3103172758875 -51 27023088270970880;-4606248516971 -4\
    9 27023088270967296;10705565639893 -50 27023088270966848;13118792405183 -51 27023088270966\
    792;20353416378351 -51 27023088270966784;22183785117001 -51 27023088266805248;127500892847\
    77 -51 27023088266776576;-5262735621591 -50 27023088266772992;-945261269173 -50 2702308826\
    6772544;8950457475867 -51 27023088266772488;-93608172650277 -51 27023088266772480;-6143669\
    942869 -51 27023088262610944;17861377499579 -50 27023088262582272;-1273727906107 -47 27023\
    088262578688;-1037046979483 -48 27023088262578240;-5309626590545 -51 27023088262578184;110\
    01721938779 -49 27023088262578176;4399755455903 -49 27023088260513792;834445827467 -49 270\
    23088260485120;-379675808455 -49 27023088260481536;17484682438153 -50 27023088260481088;41\
    3148167099 -47 27023088260481032;-10458357909625 -50 27023088260481024;-8001342274335 -50 \
    27023088256319488;22618262141641 -51 27023088256290816;-710631757531 -51 27023088256287232\
    \x3b-4472569293787 -51 27023088256286784;5817774652635 -51 27023088256286728;-328067341738\
    73 -51 27023088256286720;15823157800131 -51 27023088203890688;5715675629853 -49 2702308820\
    3862016;977005431845 -48 27023088203858432;-18313974786491 -50 27023088203857984;-22821926\
    629031 -51 27023088203857928;14179115737217 -51 27023088203857920;-12021548421741 -49 2702\
    3088199696384;5642415814751 -49 27023088199667712;-23974375189965 -51 27023088199664128;13\
    847488592761 -49 27023088199663680;-38170178472689 -50 27023088199663624;-97067809360581 -\
    50 27023088199663616;-32052620463609 -51 27023088195502080;50577249865065 -51 270230881954\
    73408;5604048842443 -51 27023088195469824;-9737128202129 -51 27023088195469376;78406842502\
    1 -48 27023088195469320;21694564796301 -51 27023088195469312;10887770139079 -50 2702308819\
    3404928;31794562771315 -51 27023088193376256;-11944191416031 -51 27023088193372672;-513722\
    266853 -47 27023088193372224;53012584096947 -51 27023088193372168;-156452329792413 -51 270\
    23088193372160;-7037970846941 -49 27023088189210624;7620517548071 -50 27023088189181952;18\
    228933598921 -51 27023088189178368;-23666132487071 -51 27023088189177920;2067097053449 -5\
    1 27023088189177864;-31124424375229 -50 27023088189177856;15804937663267 -51 2702308818711\
    3472;523506673511 -46 27023088187084800;-4825266979095 -51 27023088187081216;-168945024488\
    3 -49 27023088187080768;-29996100902617 -51 27023088187080712;109089823476917 -51 27023088\
    187080704;-16616008355707 -49 27023081958539328;-9360352943185 -50 27023081958539265;15178\
    29873419 -51 27023081952247809;4163172492529 -49 27023081694298176;18989131727591 -51 2702\
    3081694298113;-5659965064859 -50 27023081683812416;-12670107503443 -51 27023081683812360;1\
    1485433939665 -50 27023081683812353;8789685971553 -51 27023081677520904;-670351356491 -51 \
    27023081677520897;12184246909935 -51 27023081675423808;-1712120030935 -51 2702308167542374\
    5;-1998394391649 -49 27023039214387208;124610794539 -51 27023039210192960;32675194022203 -\
    52 27023039210192897;-47467517115 -48 27023039008866368;15260721762337 -51 270230390088663\
    12;2737208284595 -51 27023039008866305;24213258595313 -51 27023039002574849;-2677947100094\
    1 -51 27023038744629248;7079079642063 -51 27023038744625216;-1655683715911 -51 27023038744\
    625160;-2503072529813 -49 27023038744625153;-460039914775 -51 27023038740434944;-234269770\
    2137 -49 27023038740430912;168904114583 -51 27023038740430849;857288832647 -48 27023038734\
    143488;-1148666934091 -48 27023038734139456;3118473909777 -48 27023038734139400;-224044041\
    0209 -51 27023038734139393;-11853854315107 -51 27023038732042304;11549467714935 -51 270230\
    38732042248;22399805225733 -51 27023038732042241;35279212303539 -51 27023038727848448;1351\
    6223238211 -51 27023038727847944;6833917966609 -49 27023038727847937;3137013095637 -49 270\
    23038725754880;-9506924770871 -50 27023038725750848;46220389563635 -51 27023038725750785;2\
    288345317697 -50 27023022168768512;399287230285 -48 27023022168739840;2315598897887 -50 27\
    023022168735808;-4801817344981 -50 27023022168735752;18142443668421 -51 27023022168735744;\
    5826445134521 -51 27023022034550784;46651543666635 -51 27023022034522112;25570026747025 -5\
    0 27023022034518080;27173884053727 -51 27023022034518024;83748170410537 -51 27023022034518\
    016;-4329989187055 -49 27023022030356480;30228755174693 -51 27023022030327808;-54719987310\
    285 -51 27023022030323776;27693048724741 -51 27023022030323720;4933827970055 -47 270230220\
    30323712;13207715080213 -51 27023021833224192;-9698551704991 -51 27023021833195520;-262084\
    8428495 -47 27023021833191488;-2886914804345 -48 27023021833191432;-56269718417463 -51 270\
    23021833191424;14287567573413 -51 27023021829029888;-940336564991 -48 27023021829001216;10\
    51634151407 -49 27023021828997184;-15699504955955 -51 27023021828997128;-21444995831301 -4\
    9 27023021828997120;373723500227 -47 27023021631897600;-7083204431131 -51 2702302163186892\
    8;-5527362522983 -50 27023021631865344;-4423322417691 -51 27023021631864896;-847906496096\
    7 -50 27023021631864840;2736641126735 -51 27023021631864832;-19874194344559 -50 2702302162\
    7703296;-8103942296631 -49 27023021627674624;26035747633415 -50 27023021627671040;-1175678\
    8358243 -51 27023021627670592;9085677203259 -49 27023021627670536;-26571197356423 -49 2702\
    3021627670528;-4013162790599 -49 27023021621411840;2038449222261 -48 27023021621383168;-51\
    90280864053 -50 27023021621379584;7423098428205 -50 27023021621379136;-25287981532525 -51 \
    27023021621379080;48252361316207 -49 27023021621379072;-6108488014349 -51 2702302161721753\
    6;446887339575 -50 27023021617188864;-4479814018419 -51 27023021617184832;-7748863073397 -\
    49 27023021617184776;2649873519609 -50 27023021617184768;5405606790767 -51 270230216151203\
    84;6732645065449 -50 27023021615091712;16958497422399 -50 27023021615088128;230188994441 -\
    47 27023021615087680;1501826712119 -50 27023021615087624;3928733633143 -48 270230216150876\
    16;20809598837011 -51 27023021564788736;-5059801325553 -50 27023021564760064;-241192844638\
    65 -51 27023021564756032;-7490193797327 -51 27023021564755976;-1603212528391 -46 270230215\
    64755968;6882226147411 -50 27023021560594432;1692849962549 -49 27023021560565760;132494529\
    5837 -49 27023021560561728;20685943374527 -50 27023021560561672;-151514301791061 -51 27023\
    021560561664;-42905904958549 -51 27023021554302976;16672708962513 -51 27023021554274304;-4\
    584265845227 -49 27023021554270272;11920022718011 -51 27023021554270216;47271396670425 -5\
    1 27023021554270208;-5359507990787 -50 27023021548011520;79646526117901 -51 27023021547982\
    848;-4426252049613 -49 27023021547979264;-8667179932381 -50 27023021547978816;109600633314\
    07 -50 27023021547978760;-114023669579109 -51 27023021547978752;-20927613111299 -51 270230\
    21545914368;-4797491790769 -51 27023021545885696;8834700078651 -51 27023021545881664;-7149\
    143635207 -51 27023021545881608;105718872364211 -51 27023021545881600;1006909093019 -48 27\
    022970354401281;-2274074740949 -50 27022970352304129;-2048095463317 -51 27022970218086408;\
    -6336731369453 -51 27022970218086401;-426552980133 -49 27022970215989249;-14354253238909 -\
    50 27022970213892104;950828569733 -48 27022970025148417;11668094034555 -51 270229700167598\
    09;1116342580973 -49 27022970012565512;-19575612949697 -51 27022970012565505;-759746947626\
    1 -51 27022970008371201;-16327073543105 -51 27022970006274049;4938346198269 -51 2702296183\
    7899776;-799727289653 -48 27022961837867072;75677363198909 -52 27022961831608320;110926437\
    286649 -52 27022961831575616;9274508661695 -50 27022961764499456;6700603949029 -51 2702296\
    1764466752;15971065813821 -51 27022961764466689;25324916822703 -52 27022961762402304;19526\
    413846289 -51 27022961762369600;-13099378918427 -51 27022961762369537;2781088685013 -50 27\
    022961630281728;8281202393765 -49 27022961630249024;3815403160743 -51 27022961630248968;77\
    45957415875 -50 27022961630248961;360165724235 -47 27022961628184576;-335144484057 -47 270\
    22961628151872;-66447088881 -47 27022961628151816;7030250212031 -49 27022961628151809;1821\
    6885656287 -52 27022961626087424;44427462353371 -52 27022961626054720;-368261714025 -49 27\
    022961626054657;8750497048673 -51 27022961623957512;-5272452909497 -51 27022961435246592;1\
    109264627143 -51 27022961435213888;-1754772711059 -50 27022961435213825;-13992542307407 -5\
    0 27022961428955136;58999990624347 -51 27022961428922432;11448615006099 -51 27022961428922\
    369;-1337139988057 -49 27022961426857984;24191124275055 -50 27022961426825280;32132574505 \
    -41 27022961426825217;1587349073735 -49 27022961422663680;-2016076573589 -49 2702296142263\
    0976;3988074851491 -49 27022961422630920;6130021801031 -50 27022961422630913;506698886132\
    9 -51 27022961418469376;28778510036761 -51 27022961418436672;-4700347381899 -50 2702296141\
    8436609;70192808876123 -52 27022961416372224;264820541519701 -52 27022961416339520;1797646\
    5707707 -51 27022961416339457;5015957285587 -49 27022957744259072;849006724765 -51 2702295\
    7744230400;1336219335829 -47 27022957744226368;5594959224569 -51 27022957744226305;1506135\
    476761 -50 27022957744226304;49439809883395 -51 27022957475823616;16387625510599 -51 27022\
    957475794944;16819425630345 -51 27022957475791360;-3792779891499 -50 27022957475790912;267\
    32008393363 -51 27022957475790849;-56153993404307 -50 27022957475790848;-11255191379537 -5\
    1 27022957469532160;-10244464405401 -49 27022957469503488;5823707877169 -49 27022957469499\
    456;-9449338695269 -51 27022957469499393;-190239479306813 -51 27022957469499392;6346259330\
    7309 -52 27022957467435008;281123885443 -45 27022957467406336;24560579389577 -50 270229574\
    67402752;-39080127189617 -51 27022957467402304;754513045503 -49 27022957467402241;-2357702\
    5756455 -51 27022957467402240;48254072880791 -51 27022957341605888;-4764811096583 -50 2702\
    2957341577216;8996568582001 -50 27022957341573184;-2654130418099 -49 27022957341573128;-15\
    748354915891 -51 27022957341573121;127079815418839 -51 27022957341573120;-28803245072785 -\
    51 27022957333217280;-8866725730145 -50 27022957333188608;34699933966883 -51 2702295733318\
    5024;-12310934760533 -49 27022957333184576;15278149884791 -51 27022957333184520;-307855459\
    295 -46 27022957333184513;296273447626227 -51 27022957333184512;34709744702903 -50 2702295\
    7331120128;-4217812920297 -48 27022957331091456;-5647192833617 -49 27022957331087424;24117\
    176909677 -51 27022957331087361;93755635147227 -51 27022957331087360;-547832034031 -51 270\
    22957329022976;525153291013 -48 27022957328994304;-3271715231129 -51 27022957328990272;-53\
    94557083343 -51 27022957328990216;319996643927 -49 27022957328990208;23905501092571 -51 27\
    022957140279296;2820983602415 -48 27022957140250624;-33740303226177 -51 27022957140246592;\
    -182995312931 -47 27022957140246529;-2976488904527 -50 27022957140246528;-8866623125233 -5\
    0 27022957131890688;-18756148556425 -51 27022957131862016;17943271967759 -51 2702295713185\
    8432;-2274998598999 -50 27022957131857984;23152340548543 -51 27022957131857921;79474790922\
    901 -51 27022957131857920;2834543402771 -48 27022957127696384;13590048731143 -51 270229571\
    27667712;-9964928589367 -50 27022957127663680;1033033477521 -50 27022957127663624;35804127\
    161599 -51 27022957127663617;-157227718094237 -50 27022957127663616;36324371902713 -52 270\
    22957121404928;-9080225206977 -50 27022957121376256;-6413736094853 -50 27022957121372224;2\
    092212291595 -51 27022957121372161;32848170728045 -51 27022957121372160;38997697614497 -5\
    1 27022695208058944;-28904311452643 -50 27022695208058881;-3146657564623 -51 2702269520596\
    2240;-639204785103 -47 27022695205961729;-2680590603741 -48 27022695199670336;434661789346\
    99 -50 27022695199670273;56950644952569 -52 27022695197573632;87091684810743 -52 270226951\
    97573121;5289853079947 -50 27022695130464768;2880961297017 -51 27022695130464257;296617667\
    53873 -52 27022695128367105;5009639747093 -51 27022145720680512;23157289571361 -51 2702214\
    5720680456;81302859597329 -52 27022145720680449;559010254937 -51 27022145718583808;1591285\
    7851787 -50 27022145718583304;47592673528245 -51 27022145718583297;43805691127143 -51 2702\
    2145651474944;-7606023752505 -48 27022145651474440;82629501905033 -51 27022145651474433;56\
    303251808463 -51 27022145649377281;4153014174103 -48 27022145452245504;-611439412543 -51 2\
    7022145452245056;-2108808636429 -48 27022145452245000;-23981387673747 -51 2702214545224499\
    3;-4461732316583 -49 27022145450148352;-12596031399225 -50 27022145450147848;-834766284814\
    7 -51 27022145450147841;-12160446252021 -50 27022145448051200;47008730467371 -50 270221454\
    48050696;-15286798210229 -51 27022145448050689;-9962845600049 -51 27022145443856448;278316\
    93585621 -51 27022145443856392;28095674859275 -52 27022145443856385;1314449142601 -48 2702\
    2145441759744;6359488196591 -50 27022145441759240;83657428320515 -52 27022145441759233;-22\
    27957399999 -49 27022145383039488;2408930607327 -49 27022145383038984;1604269278267 -48 27\
    022145383038977;2829053996603 -51 27022145380941832;16799006488245 -51 27022145380941825;-\
    2245834632575 -51 27022145374650880;-16080909201233 -51 27022145374650376;-1595490374455 -\
    50 27022145374650369;2319867994727 -51 27022145372553224;55580099140455 -52 27022145372553\
    217;-52235087510127 -51 27022128475799616;58235627749851 -51 27022128475799553;90262089302\
    67 -51 27022128469508097;23595001060833 -50 27022128274473472;-21490697615207 -51 27022128\
    274473024;-33076819699469 -51 27022128274472968;20680271063763 -51 27022128274472961;31097\
    91929351 -49 27022128272375872;6412197209797 -51 27022128272375809;-810393598035 -50 27022\
    128270279168;-6680453313865 -51 27022128270278720;-89541758907 -50 27022128270278657;-8969\
    284027253 -51 27022128268182016;16397497880173 -50 27022128268181568;45005200054891 -50 27\
    022128268181512;-990043642679 -49 27022128268181505;-261705017973 -48 27022128263987264;-1\
    060296539933 -46 27022128263987208;-3752529180517 -50 27022128263987201;6424676193283 -51 \
    27022128261890560;6239604990553 -49 27022128261890112;19856669711135 -50 27022128261890056\
    \x3b-20415870665709 -51 27022128261890049;-414071337903 -47 27022128201072704;107365734629\
    77 -51 27022128201072648;379677594517 -49 27022128201072641;19941613700631 -50 27022128194\
    781696;-3970304230405 -51 27022128194781248;-24852174411805 -51 27022128194781192;23178171\
    593591 -51 27022128194781185;645005610475 -51 27022128192684096;-18164849901287 -51 270221\
    28192684033;-1401883519607 -49 27021870842773568;1611917079217 -48 27021870842773505;35927\
    524469729 -51 27021870840676864;72963356494161 -52 27021870840676416;-3687666431783 -50 27\
    021870840676353;6930535856589 -51 27021870706459136;-30343501072583 -51 27021870706458688;\
    46462283423 -51 27021870706458632;-21726965938479 -51 27021870706458625;94980719695603 -5\
    1 27021870704361536;-2387836562289 -51 27021870704361473;1672763748771 -51 270218707022643\
    28;2376898354575 -49 27021870574338560;14613728358067 -51 27021870574338112;-5522991685183\
    5 -51 27021870574338049;-2782326676883 -51 27021870572241408;-2198471312027 -49 2702187057\
    2240960;45724977726289 -51 27021870572240897;-27981510002729 -51 27021870568047104;1130925\
    1837347 -50 27021870568046656;9948775681183 -50 27021870568046600;351292287451 -45 2702187\
    0568046593;-2210716928265 -51 27021870565949504;1525941184567 -51 27021870565949441;184870\
    86248085 -50 27021870563852800;3972587859097 -48 27021870563852352;4829766582763 -50 27021\
    870563852289;408258223229 -47 27021870505132544;-3345363023189 -50 27021870505132096;19534\
    26705117 -47 27021870505132033;20195628843725 -51 27021870500937792;17227803892937 -50 270\
    21870500937736;-1698532866011 -50 27021870500937729;1675931248673 -51 27021870496743936;49\
    93302538045 -49 27021870496743488;1718481638609 -48 27021870496743425;27867025350453 -51 2\
    7021870494646336;-457723824397 -50 27021870494646273;63945858145263 -52 27021862319947840;\
    6884965767797 -51 27021862252838976;-16158241953829 -51 27021862252838913;13639308770963 -\
    50 27021862250741824;97729257073 -51 27021862250741761;-2901822309629 -51 2702186211862124\
    8;-4983785633739 -49 27021862118621192;-9053521389843 -51 27021862118621185"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-2468086991600\
    1 -51 27021862116524096;19787749793535 -51 27021862116524040;18299293274117 -51 2702186211\
    6524033;56102901205931 -50 27021862114426944;3058501083503 -50 27021862114426881;918009873\
    3955 -50 27021862112329736;7520525163983 -51 27021861984403520;-2803118950187 -49 27021861\
    984403457;6245629983601 -49 27021861982306368;7160423059315 -49 27021861982306305;-5283203\
    673767 -48 27021861978112064;-343532814441 -46 27021861978112008;6359421869555 -51 2702186\
    1978112001;80322075809131 -52 27021861973917760;-218501419625 -51 27021861973917697;687411\
    8874885 -51 27021861917294656;6376171121925 -51 27021861917294593;-13889297217289 -51 2702\
    1861915197504;-3892808766367 -51 27021861915197441;2145833522713 -50 27021861911003200;316\
    8747127735 -49 27021861911003144;20129133226801 -50 27021861911003137;-2596546963501 -49 2\
    7021861906808896;-3421807507403 -49 27021861906808833;56079319343827 -51 27021861904711744\
    \x3b2142850036607 -47 27021861904711681;32675194022203 -52 27021733401722881;273720828459\
    5 -51 27021733200396352;-2503072529813 -49 27021733200396289;-855491846537 -51 27021733196\
    201992;21026261992355 -51 27021733196201985;24213258595313 -51 27021733194104896;168904114\
    583 -51 27021733066178561;-173118570459 -48 27021733059887168;6833917966609 -49 2702173305\
    9887105;686771616689 -50 27021733057789953;46220389563635 -51 27021733055692801;-214141384\
    32779 -51 22519095647797768;-215614893257417 -51 22519095647797761;-99346740745 -49 225190\
    95647797313;-184164062151 -49 22519095647797257;-165919441698721 -51 22519095647797250;-51\
    936656344619 -51 22519095647797249;-2592092351277 -47 22519095645700616;14331857566167 -5\
    1 22519095645700609;2913372292591 -49 22519095645700168;-20941503642879 -51 22519095645700\
    161"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2780).take 200) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows).drop 220).take 200 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 220 200
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 19321).take 354) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows).drop 377).take 354 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 377 354
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 554
    (certificateNumeral% "933407548059336368641291955207424850842257684951653081289187180084517\
    6727238519700454714872242148354160658976663515936124362153780442933068767657029628891992\
    2824548387032501739182465339833094596953548343018860484567892298334084215040904270976943\
    07324891052670775674375857494")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0970.rows.drop 2780).take 200)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0971.rows.drop 19321).take 354) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040
end
end
