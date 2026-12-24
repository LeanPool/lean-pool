/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource331
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource332
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge00Part0965Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0004Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0004Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.BlockSource332.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0004Slice000.prefixPageLength
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.rows).drop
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.rows).drop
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 3584).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 4096).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rightWindowLength9 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 4608).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rightWindowLength10 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 5120).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rightWindowLength11 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 5632).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rightWindowLength12 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 6144).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rightWindowLength13 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 6656).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength14 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rightWindowLength14 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 7168).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014
end
end

/- ENReplay.Coefficients.Merge00Part0965Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0004Slice000.prefixPageLength
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.windowLength
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.windowLength
private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.windowLength
private theorem rightWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.windowLength
private theorem rightWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.windowLength
private theorem rightWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.windowLength
private theorem rightWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.windowLength
private theorem rightWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.windowLength
private theorem rightWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.windowLength
private theorem rightWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.windowLength
private theorem rightWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.windowLength
private theorem rightWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.windowLength
private theorem rightWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.windowLength
private theorem rightWindowLength14 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.windowLength
private theorem rightWindowLength15 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength18 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength19 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength20 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 10240).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength21 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 10752).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength22 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 11264).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength23 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rightWindowLength23 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 11776).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength24 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rightWindowLength24 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 12288).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength25 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rightWindowLength25 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 12800).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength26 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rightWindowLength26 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 13312).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength27 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 13824).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rightWindowLength27 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 13824).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength28 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 14336).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rightWindowLength28 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 14336).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028
end
end
