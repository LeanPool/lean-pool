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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource339
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource340
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge00Part0972Slice003 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.windowLength
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.windowLength
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.leftWindowLength12 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.leftWindowLength13 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength14 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.leftWindowLength14 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength15 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.leftWindowLength15 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 7680).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.leftWindowLength16 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 8192).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017.leftWindowLength17 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 8704).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017
end
end

/- ENReplay.Coefficients.Merge00Part0972Slice018 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.windowLength
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.windowLength
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.windowLength
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.windowLength
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.windowLength
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.windowLength
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.windowLength
private theorem leftWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.windowLength
private theorem leftWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.windowLength
private theorem leftWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.windowLength
private theorem leftWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.windowLength
private theorem leftWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.windowLength
private theorem leftWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.windowLength
private theorem leftWindowLength14 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.windowLength
private theorem leftWindowLength15 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.windowLength
private theorem leftWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.windowLength
private theorem leftWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.windowLength
private theorem leftWindowLength18 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 9216).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength19 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 9728).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength20 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 10240).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength21 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 10752).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength22 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 11264).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength23 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 11776).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength24 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 12288).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength25 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 12800).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength26 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.leftWindowLength26 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 13312).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength27 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 13824).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.leftWindowLength27 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 13824).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength28 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 14336).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.leftWindowLength28 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 14336).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength29 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 14848).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.leftWindowLength29 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 14848).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength30 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 15360).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.leftWindowLength30 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 15360).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength31 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 15872).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.rows).drop
        0).take 512 := by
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.leftWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031.leftWindowLength31 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 15872).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031
end
end
