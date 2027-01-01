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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource337
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource338
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource339
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource340

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge00Part0971Slice014 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.windowLength
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.windowLength
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.windowLength
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.windowLength
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.windowLength
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.windowLength
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.windowLength
private theorem leftWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.windowLength
private theorem leftWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.windowLength
private theorem leftWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.windowLength
private theorem leftWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.windowLength
private theorem leftWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.windowLength
private theorem leftWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.windowLength
private theorem leftWindowLength14 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength15 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 7680).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 8192).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 8704).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength18 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 9216).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength19 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 9728).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength20 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 10240).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength21 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 10752).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength22 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.leftWindowLength22 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 11264).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength23 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.leftWindowLength23 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 11776).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength24 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.leftWindowLength24 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 12288).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength25 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.leftWindowLength25 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 12800).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength26 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.leftWindowLength26 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 13312).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4390201148545 -51 2614275;7129465512731 \
    -50 2614272;42592360849179 -52 2613611;11566802846155 -51 2613515;17642389475125 -49 2613512;4\
    313071747241 -50 2613451;136941652191867 -51 2613448;-24904157154865 -51 2613447;7476510344553\
    7 -50 2613446;981077898693 -49 2613387;29622040000973 -51 2613384;-193304878638933 -51 2613382;\
    758373744757293 -52 2613381;-7968257593273 -50 2613355;-3021121298307 -49 2613352;48727954600\
    23 -51 2613350;-28296945671947 -49 2613348;226390356389989 -52 2613347;-3939504481189 -50 2607\
    467;45101893692349 -51 2607371;-14721745773947 -51 2607339;63300025689357 -51 2607336;99800458\
    873 -50 2607335;-29754075177629 -51 2607307;9358557529765 -51 2607304;-32292902230363 -51 2607\
    303;17876070435853 -51 2607302;25851551678513 -51 2607243;-91117516466583 -51 2607240;-4711985\
    5283465 -51 2607239;-62608915171175 -51 2607238;-25744066817819 -50 2607237;-6640970440653 -5\
    0 2607236;4245416362415 -51 2607147;-52012883014313 -51 2607144;1955119044983 -48 2607143;-422\
    81092367023 -51 2607142;-3424742342367 -46 2607140;14064265603995 -50 2607137;-1172298249457 -\
    48 2606443;-590454907829 -49 2606347;3958998751237 -51 2606283;-1429995374439 -47 2606280;-166\
    46457061965 -51 2606279;24259753709129 -51 2606278;11229314190071 -51 2606219;3602358001135 -5\
    1 2606216;50607640261065 -51 2606214;47535824729393 -50 2606213;15506419337963 -51 2606212;287\
    30146140685 -51 2606091;13531043291517 -51 2606088;-30896205659827 -51 2606086;-4870147644738\
    3 -50 2606084;14830944078917 -51 2606080;22244476955111 -51 2480491;542124412091 -48 2480395;2\
    47891710223897 -52 2480392;13538101625825 -51 2480331;-15407706327203 -50 2480328;483332336869\
    11 -51 2480326;-18712644280811 -51 2480267;-10193868322909 -49 2480264;3808858751715 -51 24802\
    62;94891850251303 -51 2480261;3674380340685 -50 2480203;-21836921769217 -51 2480200;2652714065\
    3523 -51 2480198;3022450004869 -50 2480196;63381460844881 -52 2480194;-4020175112995 -51 24801\
    71;-14919211403169 -51 2480168;-25769799334065 -51 2480166;-30018074216561 -51 2480164;-770537\
    7170273 -50 2480162;9590698689359 -49 2480161;38759573668831 -52 2415979;-6173556316865 -51 24\
    15883;113094330504737 -52 2415880;-5432156317285 -50 2415755;-28100239903943 -51 2415752;15565\
    948703137 -50 2415749;-12851191803613 -51 2415659;-1779948696909 -49 2415656;-1816667718867 -4\
    8 2415652;-6992975247763 -50 2415650;98973022749543 -52 2415649;-4863371133121 -50 2415627;-10\
    263750668107 -51 2415624;6972736981675 -51 2415620;-24350772804297 -51 2415617;42631593264479 \
    -51 2415616;43118734663243 -52 2352491;9583770527067 -50 2352331;-7435204987189 -50 2352327;15\
    9548607893337 -52 2352326;-3129928820017 -47 2352235;12424732280259 -50 2352230;24010914741396\
    1 -52 2352228;1806890381447 -47 2352227;-8089272464137 -50 2352139;-24457575772631 -51 2352134;\
    -6930258646237 -51 2352131;42141016930613 -52 2352128;2904167096901 -51 27056780206931969;165\
    51422469663 -50 27056780204834824;5237907888691 -49 27056780204834817;3588957527253 -49 270567\
    80198543361;201249889079 -43 27056780196446216;20243984319441 -50 27056780196446209;-943508722\
    6015 -50 27056780009799688;-10959456405657 -51 27056780009799681;2884976441297 -50 27056780007\
    702529;14779660607325 -51 27056779995119624;8742592578557 -51 27056779995119617;11064219965519\
    3 -52 27056779990925313;969410874393 -47 27056779988828161;23792595279629 -51 2705568117555200\
    1;6254400479723 -51 27055681171358208;20702762558559 -50 27055681171357760;7263840606023 -50 2\
    7055681171357697;8809947601299 -50 27055681169260552;11476219961195 -51 27055681169260545;1464\
    4634711387 -49 27055680569475584;-57700134863987 -51 27055680569475136;28102408307607 -51 2705\
    5680569475080;-15200741682321 -49 27055680569475073;691980352985 -50 27055680565281280;2251037\
    0552003 -51 27055680565280832;1768891757383 -49 27055680565280776;744451752779 -50 27055680565\
    280769;-4026140952279 -51 27055680558989320;-69936066073669 -51 27055680558989313;290173881734\
    57 -51 27055680556892224;-1540451057577 -49 27055680556892161;-2749156777189 -51 2705568055479\
    5520;3710027489745 -51 27055680554795072;-1525148298313 -50 27055680554795009;11842149144637 -\
    51 27055680550600712;24888217021415 -51 27055680550600705;15559257067427 -51 27055680548503616;\
    137548298112825 -52 27055680548503553;72859006881633 -51 27055680546406912;8710635153497 -48 \
    27055680546406464;246023481815 -49 27055680546406401;-1848551090227 -51 27055680498171912;-170\
    08407357401 -51 27055680498171905;2247163106173 -49 27055680479298048;-2943535988113 -50 27055\
    680479297600;34090644927779 -51 27055680479297537;969410874393 -47 27055680477200385;-16997818\
    675497 -51 27055678411509760;5744961814049 -49 27055678411505672;-39837792216143 -51 270556784\
    11505665;14060509472025 -50 27055678409408576;-7994167276923 -50 27055678409408513;57278954549\
    25 -49 27055678403149824;21832785051727 -51 27055678403121152;1544641765493 -47 27055678403117\
    064;-15229262911149 -51 27055678403117057;-14421541074021 -51 27055678401052672;799115103775 -\
    46 27055678401024000;5805795959877 -51 27055678401019968;-12247132682681 -51 27055678401019905;\
    7746477802449 -50 27055678398923264;170137358153 -49 27055678398922816;153375275411 -46 27055\
    678398922753;2439730267205 -50 27039188096385032;11990666739599 -51 27039188096385025;15800390\
    743095 -51 27039188087996424;-9015970931581 -50 27039188087996417;812602379101 -47 27039188079\
    607816;12097670477881 -50 27039188079607809;-3716115522515 -50 27039187962167360;2361594013169\
    9 -51 27039187962167297;12510121103989 -50 27039187953778752;176683902939 -46 2703918795377869\
    6;-15381376785383 -50 27039187953778689;2646965539071 -49 27039187951681544;-2672971357001 -4\
    9 27039187951681537;-3380269880033 -50 27039187949584448;18229539226267 -50 27039187949584385;\
    -93942480383 -44 27039187945390144;979650640325 -47 27039187945390088;10699842638187 -49 27039\
    187945390081;2957019635199 -50 27039187943292936;26077124429933 -51 27039187943292929;27074132\
    349781 -51 27039187941195840;16019932348691 -50 27039187941195777;830052239303 -48 27039187827\
    949576;4086943587785 -50 27039187827949569;-13576592818477 -50 27039187825852424;-36020249236\
    5 -46 27039187825852417;736894439609 -47 27039187821658176;-18436830427647 -51 270391878216581\
    20;-42436760187529 -51 27039187821658113;7987980115205 -51 27039187811172360;-63070780067 -49 \
    27039187811172353;50701374743497 -51 27039187806978112;8908122308937 -50 27039187806978056;244\
    36277679631 -50 27039187806978049;13980289566259 -51 27039187804880904;-1137406864475 -49 2703\
    9187804880897;13288278059109 -51 27039187802783752;-2903978945761 -50 27039187802783745;932932\
    5226325 -51 27039119913779712;12119822090173 -50 27039119645347840;-33435325137843 -51 2703911\
    9645344256;-9281664499113 -49 27039119645343752;3654474404677 -49 27039119645343745;-567200213\
    0575 -51 27039119643247104;13837837531563 -51 27039119643246600;-1454075091989 -50 27039119643\
    246593;74826112931193 -52 27039119636959232;74099389896877 -52 27039119636955648;545365842989\
    7 -50 27039119636955144;12434734893061 -50 27039119636955137;107066454139 -43 2703911951113011\
    2;-13010987362713 -51 27039119511126528;-5897538094609 -50 27039119511126080;168460823353 -44 \
    27039119511126017;44137997064989 -51 27039119509032960;-5182507724057 -50 27039119509029376;-9\
    467819859927 -50 27039119509028928;19825921395291 -51 27039119509028872;806155543885 -51 27039\
    119509028865;-5664994031541 -50 27039119506932224;7412145240369 -50 27039119506931720;46404242\
    68257 -51 27039119506931713;23475838490117 -51 27039119504835072;3821846618779 -49 27039119504\
    834624;24578852574029 -51 27039119504834561;926199583343 -50 27039119502741504;64737097695755 \
    -51 27039119502737920;7362149492749 -50 27039119502737472;13538634323967 -50 27039119502737416;\
    1863019090101 -49 27039119502737409;96643737982211 -52 27039119500644352;48691397737073 -51 2\
    7039119500640768;-15180190047171 -51 27039119500640264;4072988686827 -49 27039119500640257;814\
    2426317063 -50 27039119498547200;42986132919897 -51 27039119498543616;22487338697797 -51 27039\
    119498543168;2967669483713 -51 27039119498543105;-5965878556451 -50 27039119376908800;-1065240\
    726173 -48 27039119376908296;3121875620497 -49 27039119376908289;6537445102099 -50 27039119368\
    523776;14760543167689 -51 27039119368520192;2444379234955 -48 27039119368519688;2031579316136\
    7 -51 27039119368519681;4590578004173 -50 27039119364329472;-6084488226133 -48 270391193643258\
    88;-690693718269 -46 27039119364325440;10578264451251 -51 27039119364325384;24087278955187 -5\
    1 27039119364325377;61853427895995 -51 27039119360131584;5577053287537 -50 27039119360131080;2\
    805081626127 -51 27039119360131073;-11288950963907 -51 27039119242691072;13368747069907 -51 27\
    039119242690624;1242582489917 -47 27039119242690561;5878790533663 -50 27039119234306048;-17202\
    619392275 -50 27039119234302464;23635756989463 -51 27039119234302016;956849392321 -47 27039119\
    234301960;-22525077197771 -51 27039119234301953;-8935770749565 -51 27039119232208896;-44992279\
    74651 -47 27039119232205312;-16158917028889 -51 27039119232204864;12773639329073 -51 270391192\
    32204808;-22946427791917 -50 27039119232204801;-391535487755 -47 27039119230111744;22288804362\
    17 -51 27039119230108160;4313892028275 -51 27039119230107712;15040608258161 -51 27039119230107\
    649;34959610809539 -51 27039119225913856;559845198279 -51 27039119225913408;1389305036297 -48 \
    27039119225913352;23157284510523 -51 27039119225913345;97348626393983 -52 27039119223816704;-6\
    660312902357 -51 27039119223816200;5694161003721 -51 27039119223816193;246023481815 -49 270391\
    19221719552;3787903649279 -50 27039119221719104;41625514687521 -51 27039119221719041;256795264\
    4649 -49 27039119108476928;-2729419568419 -50 27039119108473344;6703622685747 -51 270391191084\
    72840;-4956734217833 -49 27039119108472833;7819187113385 -50 27039119106379776;4267875799295 -\
    50 27039119106376192;-344963361357 -45 27039119106375688;10365790097265 -51 27039119106375681;\
    14677780014865 -50 27039119102185472;-2817528280255 -49 27039119102181888;44965014814669 -51 2\
    7039119102181440;-15804240162243 -51 27039119102181384;-26263874647267 -51 27039119102181377;2\
    150177901261 -48 27039119100088320;17543763644515 -51 27039119100084736;-25261076714583 -50 27\
    039119100084232;30160811156505 -51 27039119100084225;-26648373051299 -51 27039119095894016;294\
    10771909 -44 27039119095890432;1029835494503 -49 27039119095889984;-6596861086061 -51 27039119\
    095889928;-6234115210855 -51 27039119095889921;9672156958497 -50 27039119091699712;15856054621\
    307 -51 27039119091696128;-22480579876937 -51 27039119091695624;15089891288207 -51 27039119091\
    695617;-1817536585457 -47 27039119087505408;-24719134831013 -51 27039119087501824;-35883388705\
    75 -51 27039119087501376;-424515749027 -48 27039119087501320;12115632311275 -50 27039119087501\
    313;-8753244053515 -51 27039119085404672;17836709747081 -51 27039119085404168;-2155683877829 -\
    50 27039119085404161;52965377403965 -51 27039119083311104;159797156327537 -52 2703911908330752\
    0;8806833494929 -51 27039119083307016;814992015917 -49 27039119083307009;10014397789625 -50 27\
    039115079843848;4515790067943 -49 27039115079843841;-560257990441 -51 27039115075649600;117064\
    54528209 -51 27039115075649537;-2096077289517 -51 27039115073552392;-11088028798267 -51 270391\
    15073552385;19444974349957 -51 27039115065163784;12433189804759 -51 27039115065163777;45346857\
    43069 -51 27039114945626176;-10641263713701 -51 27039114945626120;40301826768181 -51 270391149\
    45626113;7561528883885 -50 27039114939338752;3033714152253 -50 27039114939335168;550706490912\
    9 -51 27039114939334720;-6219686832341 -50 27039114939334664;38309218990185 -51 27039114939334\
    657;3734801066741 -51 27039114937237512;-3279946562613 -50 27039114937237505;-9406479461099 -5\
    1 27039114930978816;4788688142935 -50 27039114930946560;14881844780271 -51 27039114930946112;2\
    3350882024315 -51 27039114930946056;-7253999723885 -51 27039114930946049;9707839772029 -50 270\
    39114928881664;-4787201405597 -51 27039114928849408;-1872016843599 -50 27039114928848904;25939\
    00863515 -48 27039114928848897;-8991939348621 -51 27039114926751808;8497603758701 -49 27039114\
    926751745;1188939980903 -49 27039114813505544;124571205239 -51 27039114813505537;-56321673765\
    3 -47 27039114811412480;11353560669161 -51 27039114811408896;-1530087154941 -48 27039114811408\
    392;358224150243 -47 27039114811408385;560011285923 -47 27039114807218176;23874614908515 -51 2\
    7039114807214592;-3016128030871 -51 27039114807214144;2948192950455 -49 27039114807214081;-313\
    6316029077 -50 27039114796761088;15035344016477 -51 27039114796728832;-12428196747335 -51 2703\
    9114796728328;17564761307669 -51 27039114796728321;-8684369776995 -51 27039114792566784;834630\
    3335677 -51 27039114792534528;3101911553907 -49 27039114792534080;541747105409 -50 27039114792\
    534024;-344942527601 -49 27039114792534017;-7299991247083 -51 27039114788339720;-27870991909 -\
    48 27039114788339713;1796516570765 -50 27036989542891584;-8749699168733 -51 27036989542891521;\
    3428239357947 -51 27036989540794432;-249478510667 -48 27036989540794369;-4959505527679 -51 270\
    36989406577152;7158803714591 -51 27036989406576704;3027649514459 -48 27036989406576648;1581829\
    813027 -47 27036989406576641;58842713304605 -51 27036989402382400;5191048075349 -51 2703698940\
    2382337;2189838988351 -51 27036989006021120;1903523815053 -50 27036989006020616;5444466087881 \
    -49 27036989006020609;-4736823164731 -51 27036989003923968;192569236771 -48 27036989003923520;\
    9036968678941 -51 27036989003923464;3773393300119 -51 27036989003923457;-49628642685315 -51 27\
    036988999729664;197650606395 -45 27036988999729216;-22349812442617 -50 27036988999729160;-6976\
    194272779 -49 27036988999729153;-11418740930593 -51 27036988997632064;-24191134900897 -51 2703\
    6988997632001;1630129423017 -51 27036988995535360;-31507002860375 -51 27036988995534856;219351\
    71804361 -51 27036988995534849;7035694824905 -50 27036988989243456;44416421684413 -51 27036988\
    989243393;32605355437879 -51 27036988987146752;52743758448007 -51 27036988987146248;1200492700\
    4743 -50 27036988987146241;-7442696951911 -51 27036988871803392;-10411617335489 -51 2703698887\
    1802944;-284601916519 -45 27036988871802888;2953675150897 -50 27036988871802881;2325638578825 \
    -49 27036988869706240;-3898097801479 -51 27036988869705792;23146759933765 -50 2703698886970573\
    6;55734971085479 -51 27036988869705729;9352918265129 -49 27036988865511936;63488096588733 -51 \
    27036988865511488;10222069768191 -50 27036988865511432;-12194928534493 -51 27036988865511425;8\
    457192310687 -50 27036988863414784;-30294084584207 -51 27036988863414336;-22607526347809 -51 2\
    7036988863414280;39100272575 -50 27036988863414273;5716017666335 -51 27036988861317632;-253831\
    48015005 -50 27036988861317184;-14795202232617 -50 27036988861317128;-19326591050813 -50 27036\
    988861317121;22973093284945 -51 27036988859220032;-2463390342245 -46 27036988859219969;-124406\
    98433957 -50 27036988857123328;8404402481959 -50 27036988857122880;5438645739867 -50 270369888\
    57122824;3461735623571 -51 27036988857122817;10433398416721 -51 27036988855026176;-22102054821\
    259 -51 27036988855025728;29993637954887 -50 27036988855025672;-35879051114235 -51 27036988855\
    025665;-5351235816843 -50 27036988852929024;9817781276015 -51 27036988852928576;5210127669655\
    9 -51 27036988852928520;124253843555 -42 27036988852928513;7209749096469 -51 27036988850831424;\
    12886886747029 -50 27036988850831361;26232485784051 -51 27036988848734720;1388549567809 -51 2\
    7036988848734272;24694062844753 -50 27036988848734216;-12995495993949 -51 27036988848734209;-2\
    01725658007 -51 27036988802597376;-5057056377329 -49 27036988802596928;12201931474845 -50 2703\
    6988802596872;-31448268462667 -51 27036988802596865;-28266244820721 -51 27036988798402624;-281\
    9772076963 -49 27036988798402561;-4877929492587 -49 27036988785820160;24281118999427 -51 27036\
    988785819712;38916057267757 -51 27036988785819656;14752746108137 -51 27036988785819649;2747596\
    3503399 -50 27036988781625856;24904844673681 -51 27036988781625408;12937638847465 -51 27036988\
    781625352;1202158180975 -50 27036988781625345;13288278059109 -51 27036988779528256;-4060976499\
    31 -45 27036988779528193;-7994167276923 -50 27036987395411968;398374207363 -45 270369873954079\
    36;18497123363757 -51 27036987395407873;8336570645711 -50 27036987393314816;526621787207 -46 2\
    7036987393310784;-130573629437 -45 27036987393310721;-2094274085697 -48 27036987259097088;-843\
    0937023619 -50 27036987259093504;-14715774410903 -50 27036987259093056;-1145441111455 -49 2703\
    6987259093000;38955663771 -46 27036987259092993;153375275411 -46 27036987254902784;-1779363307\
    167 -48 27036987254898752;3878463127041 -50 27036987254898689;-14980853553119 -51 270369868585\
    69728;-15590297669935 -50 27036986858541056;9917028581321 -51 27036986858537472;3791530030445 \
    -51 27036986858536968;505373226723 -47 27036986856472576;-9841748709153 -51 27036986856443904;\
    59990689229 -48 27036986856440320;-1009961055285 -48 27036986856439872;12171041108035 -51 2703\
    6986856439816;-2780096651863 -51 27036986856439809;18175332215205 -51 27036986852278272;-23465\
    555530347 -50 27036986852249600;-25123055074373 -51 27036986852246016;7132398075273 -50 270369\
    86852245568;-294067278139 -45 27036986852245512;-26081410371207 -51 27036986852245505;32048907\
    884045 -51 27036986850152448;2823747636055 -50 27036986850148416;2613926229189 -49 27036986850\
    148353;-4217620105901 -50 27036986848055296;12129348635883 -51 27036986848051712;339236635186\
    5 -50 27036986848051208;-4414150668225 -51 27036986841792512;3014765739713 -49 270369868417638\
    40;368511105989 -47 27036986841759808;177804794717 -51 27036986841759745;3848569966217 -50 270\
    36986839695360;2153174842971 -51 27036986839666688;102488101227 -50 27036986839663104;13390591\
    1467 -43 27036986839662600;1463158436219 -50 27036986724352000;-5933152894577 -49 270369867243\
    23328;3952644795699 -49 27036986724319744;-2274203198049 -51 27036986724319296;5362503403635 -\
    51 27036986724319240;-13328078579147 -51 27036986724319233"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength27 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 13824).take 104) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows).drop
        0).take 104 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 104 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.leftWindowLength27 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 13824).take 104)
      (EN.Certificate.ReplayResidualRows.BlockSource338.rows.take 408) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2884976852883 -49 27036986722254848;-1691\
    094815729 -51 27036986722226176;3014845928657 -50 27036986722222592;-1588568810751 -51 2703698\
    6722222144;4509032480011 -49 27036986722222088;30835500994109 -51 27036986722222081;5818472252\
    275 -50 27036986718060544;-8371961584983 -51 27036986718031872;15444225692797 -51 270369867180\
    28288;79242091275 -43 27036986718027840;-16489150215731 -51 27036986718027784;-15405058703883 \
    -51 27036986718027777;926526547745 -47 27036986715963392;658496833729 -51 27036986715934720;10\
    204820611233 -51 27036986715931136;-50361175806115 -51 27036986715930688;6008534845571 -49 270\
    36986715930632;2713288161975 -51 27036986715930625;2201198881989 -50 27036986713866240;7131550\
    594153 -49 27036986713837568;-5368879828641 -51 27036986713833984;-7028956279905 -51 270369867\
    13833536;-2068460025469 -49 27036986713833480;-22689959199483 -51 27036986713833473;7183952747\
    39 -47 27036986711740416;-6322959460451 -51 27036986711736384;-5540337160111 -49 2703698671173\
    6321;-1435281779925 -51 27036986709643264;-623390263201 -48 27036986709639680;149687791455 -4\
    5 27036986709639232;1416565834309 -49 27036986709639176;2696719758785 -50 27036986709639169;69\
    47009794211 -50 27036986707574784;11008424309679 -51 27036986707546112;2057503788353 -50 27036\
    986707542528;3830868298503 -50 27036986707542080;35191710183007 -51 27036986707542024;14244481\
    374371 -50 27036986707542017;4444616038223 -51 27036986705477632;36960431554355 -50 2703698670\
    5448960;-13914187768589 -51 27036986705445376;-649795861587 -46 27036986705444928;-13387469974\
    655 -51 27036986705444872;-5331450618715 -51 27036986705444865;39340459731989 -51 270369867033\
    80480;-5459041511289 -50 27036986703351808;-2599881202085 -51 27036986703347776;3044948969887 \
    -51 27036986703347713;755815714567 -48 27036986701283328;1458328312181 -51 27036986701254656;3\
    83529397087 -45 27036986701251072;8695152232727 -50 27036986701250624;7247555284159 -50 270369\
    86701250568;5636449580763 -50 27036986701250561;201450032485 -50 27036852171047424;-3054950553\
    49 -51 27036852171046920;-4277612756505 -49 27036851902615552;19825921395291 -51 2703685190261\
    1968;2277746638305 -49 27036851902611520;7106487339863 -51 27036851902611464;6073230071885 -5\
    0 27036851902611457;-6669087937061 -51 27036851900514312;-1361825138647 -51 27036851900514305;\
    17277933585105 -51 27036851894222856;-4438542320259 -50 27036851894222849;38998339748717 -51 2\
    7036851835506688;4329454738241 -51 27036851835503104;1006565077849 -48 27036851835502656;-1231\
    2791544269 -51 27036851835502600;-522629697045 -48 27036851835502593;7412145240369 -50 2703685\
    1833409536;-11014266019237 -51 27036851833405952;4640424268257 -51 27036851833405504;309726720\
    7771 -51 27036851833405448;13075088199657 -51 27036851833405441;-9049908790105 -51 27036851829\
    211648;-17142234753067 -51 27036851829211144;-17202172755011 -51 27036851827118080;13538634323\
    967 -50 27036851827114496;26047402299173 -51 27036851827114048;806582306133 -48 27036851827113\
    992;-14010375465761 -50 27036851827113985;15367593477705 -51 27036851825020928;5453658429897 -\
    50 27036851825017344;372534671425 -47 27036851825016896;8158215795897 -49 27036851825016840;34\
    59025464399 -51 27036851825016833;-3531147698785 -49 27036851701285376;-9080175629615 -51 2703\
    6851701284872;-14260276069055 -51 27036851701284865;13038642655581 -51 27036851692900352;-1518\
    0190047171 -51 27036851692896768;4278195629429 -50 27036851692896320;20172266392719 -51 270368\
    51692896264;-290852248451 -47 27036851692896257;30699295658607 -51 27036851690803200;736214949\
    2749 -50 27036851690799616;30414205931951 -51 27036851690799168;1463531213287 -51 270368516907\
    99112;3053476399831 -48 27036851690799105;22487338697797 -51 27036851686605312;2967669483713 -\
    51 27036851686604808;1478856389915 -49 27036851634176512;-7156488242993 -50 27036851634176008;\
    -6353678832543 -51 27036851634176001;2328886163865 -50 27036851625787456;615568064155 -47 2703\
    6851625787400;23366605768133 -51 27036851625787393;30456353411071 -51 27036851623694336;195298\
    25625267 -51 27036851623690752;-13991125941163 -50 27036851623690304;6833421669755 -50 2703685\
    1623690248;3350724188353 -50 27036851623690241;-1943832305961 -50 27036851619496448;-410073621\
    30047 -50 27036851619495944;2476723204439 -50 27036851619495937;9696680545167 -51 270368516173\
    98792;14597026964873 -51 27036851617398785;19154850279461 -51 27036851499962368;-517152884234\
    3 -50 27036851499958784;12138507751785 -49 27036851499958336;6579483852437 -49 270368514999582\
    80;10515822902737 -50 27036851499958273;10578264451251 -51 27036851497865216;-1690530151663 -5\
    0 27036851497861632;5249456990155 -50 27036851497861184;14528284897145 -50 27036851497861128;-\
    19063075579781 -51 27036851497861121;1904863708153 -51 27036851493670912;12564594377857 -51 27\
    036851493667328;12504343952157 -51 27036851493666880;1790543169877 -51 27036851493666824;-2113\
    291994349 -49 27036851493666817;4025601671927 -49 27036851491573760;-15804240162243 -51 270368\
    51491570176;7628851968387 -49 27036851491569728;-12757283360109 -49 27036851491569672;19594701\
    928227 -51 27036851491569665;-76651241598287 -51 27036851489476608;-21113333533325 -51 2703685\
    1489473024;-8131477141631 -51 27036851489472576;10592996336865 -51 27036851489472520;-27653366\
    28307 -51 27036851489472513;48560332643 -49 27036851485282304;1910696626901 -51 27036851485278\
    720;10179600880805 -51 27036851485278272;-737891990753 -48 27036851485278216;-8721651491895 -5\
    0 27036851485278209;2132148135337 -50 27036851483185152;42934847159759 -51 27036851483181568;7\
    25461864713 -50 27036851483181120;4659335682875 -49 27036851483181064;-6032285226767 -51 27036\
    851483181057;1355444717335 -51 27036851481084416;-5814272145867 -51 27036851481083912;11871794\
    047161 -51 27036851481083905;13421036368723 -50 27036851478990848;-371083284015 -50 2703685147\
    8987264;6202233366821 -49 27036851478986816;2994037148183 -50 27036851478986760;1130877166473\
    9 -51 27036851478986753;-8499337353649 -51 27036851365744640;-18870028432873 -50 2703685136574\
    1056;-72263856512715 -51 27036851365740608;-3320210117729 -51 27036851365740552;-67288605157 -\
    48 27036851365740545;-16158917028889 -51 27036851363647488;-2190091275853 -49 2703685136364390\
    4;-3461514113447 -50 27036851363643456;-18158690535493 -51 27036851363643400;-22650043578109 -\
    51 27036851363643393;3188563858783 -49 27036851359453184;11272976738605 -49 27036851359449600;\
    -23708414067061 -50 27036851359449152;2036178761623 -51 27036851359449096;-17407896811731 -51 \
    27036851359449089;9885309283699 -51 27036851357356032;-6596861086061 -51 27036851357352448;217\
    39148061537 -50 27036851357352000;8050174008907 -51 27036851357351944;12975520205847 -51 27036\
    851357351937;292783026853 -45 27036851355258880;-25261076714583 -50 27036851355255296;27055487\
    575517 -51 27036851355254848;6980537603129 -51 27036851355254792;4908409501329 -50 27036851355\
    254785;7482406901663 -51 27036851351064576;1029835494503 -49 27036851351060992;-968499021993 -\
    50 27036851351060544;-21690958322275 -51 27036851351060488;5986942166985 -51 27036851351060481;\
    -11224641561501 -50 27036851348967424;-3647505155473 -50 27036851348963840;18052958186913 -5\
    1 27036851348963392;29410031644433 -51 27036851348963336;-5174109795871 -51 27036851348963329;\
    669505570619 -47 27036851346870272;-14734946817171 -51 27036851346866688;-8857102295089 -51 27\
    036851346866240;10156771525849 -51 27036851346866184;27971256705985 -51 27036851346866177;9450\
    828939229 -51 27036851344773120;15915006403629 -51 27036851344769536;30399642745173 -51 270368\
    51344769088;-31608074393063 -51 27036851344769032;4499137016441 -48 27036851344769025;-6771946\
    289293 -51 27036851342672384;18593964710571 -51 27036851342671880;-27087913576161 -51 27036851\
    342671873;1833869475945 -48 27036851340578816;8806833494929 -51 27036851340575232;308059038689\
    27 -50 27036851340574784;-3940846707499 -51 27036851340574728;-552505858821 -48 27036851340574\
    721;-583512943351 -50 27036847808970753;5823625741841 -50 27036847806906368;15218716560905 -5\
    1 27036847806874112;-10440082880283 -51 27036847672688640;6066987472193 -50 27036847672656384;\
    -19536166349877 -51 27036847339212800;-2645118850515 -51 27036847339208768;9790083770587 -50 2\
    7036847339208712;-4254046976233 -50 27036847339208705;2092658692541 -48 27036847337144320;1262\
    4147116683 -50 27036847337112064;-3190721225683 -49 27036847337111560;1581732459365 -50 270368\
    47337111553;-9855842782255 -51 27036847332950016;4651246769237 -50 27036847332921344;-17366258\
    650227 -51 27036847332917760;177786613067 -46 27036847332917312;-331081206405 -49 270368473287\
    27040;-1978983615215 -47 27036847328723008;-8020950062813 -49 27036847328722945;1496561693644\
    7 -51 27036847322464256;-3143265287443 -51 27036847322432000;29529701260049 -51 27036847322431\
    496;21004962742343 -51 27036847322431489;-9256638864309 -51 27036847272103936;-5686451383191 -\
    51 27036847272099904;-4717129330505 -49 27036847272099848;5646564416333 -51 27036847272099841;\
    -11100566789683 -51 27036847270035456;2371707354451 -50 27036847270003200;8151688494965 -50 27\
    036847270002696;-1070425593135 -48 27036847270002689;984956449021 -51 27036847265841152;-21746\
    56500977 -50 27036847265812480;7858285663499 -51 27036847265808896;10801225955377 -51 27036847\
    265808448;-1310866366879 -47 27036847263715328;-1174379375801 -51 27036847263711296;-422492257\
    2701 -48 27036847263711233;-12901137837529 -51 27036847261618176;-545868213813 -47 27036847261\
    614144;-11385552982361 -51 27036847261614088;-4265754289899 -50 27036847261614081;-22648423394\
    83 -51 27036847255355392;9017937134427 -51 27036847255326720;-11795709560203 -50 2703684725532\
    3136;-367143838991 -51 27036847255322688;-15936547373155 -51 27036847255322632;7658015635017 -\
    50 27036847255322625;854082636235 -47 27036847253229568;-4725529389093 -50 27036847253225536;3\
    494717335705 -50 27036847253225480;-5540803513241 -50 27036847253225473;-11609966069007 -50 27\
    036847204995072;-7604740255945 -51 27036847204991040;2939243159923 -50 27036847202926592;48955\
    25866527 -51 27036847202894336;-14831986863703 -51 27036847202893832;431034183491 -47 27036847\
    202893825;3406961318185 -51 27036847198703616;30539508097569 -51 27036847198699584;-1091995342\
    7529 -51 27036847196635136;-5166696743025 -50 27036847196606464;-4065066605127 -51 27036847196\
    602880;6342551270525 -49 27036847196602432;-5207156448357 -49 27036847196602376;-756673322764\
    3 -50 27036847196602369;-5950205929153 -51 27036847194537984;190498338097 -51 2703684719450931\
    2;-6781038983851 -51 27036847194505728;-2882421436141 -51 27036847194505280;13018254862381 -5\
    1 27036847194505224;-6932258129099 -49 27036847194505217;-1920632401439 -48 27036847190315008;\
    2236761553365 -50 27036847190310976;-8072418354639 -50 27036847190310913;13032420101003 -51 27\
    036847188246528;12584559148069 -50 27036847188217856;554083817535 -47 27036847188214272;486149\
    1430653 -51 27036847188213824;2368094316093 -51 27036847188213768;48835576444393 -51 270368471\
    88213761;-1250819216789 -49 27036847186149376;-1844860332163 -49 27036847186120704;29139850125\
    717 -51 27036847186117120;3131169166573 -49 27036847186116672;14567237378669 -51 2703684718611\
    6616;3582826572471 -50 27036847186116609;20131134363657 -51 27036847184023552;8134854376219 -5\
    0 27036847184019520;-6484756958209 -49 27036847068708864;-319727039691 -47 27036847068676608;-\
    6025531497617 -51 27036847068676104;4832248512277 -51 27036847068676097;295005304733 -48 27036\
    847064485888;1286242009217 -51 27036847064481856;-1341640644707 -50 27036847054028800;30256626\
    15147 -50 27036847054000128;-4313706790435 -49 27036847053996544;4197076498101 -48 27036847053\
    996096;-364522783663 -51 27036847053996040;32405710287501 -51 27036847053996033;-631963819813\
    5 -50 27036847051931648;-4605322163257 -51 27036847051902976;4504937923943 -51 270368470518993\
    92;-673532786691 -49 27036847051898944;-22403917329753 -51 27036847051898888;-20234304704419 -\
    51 27036847051898881;13494078532791 -51 27036847049834496;-65481676449 -49 27036847049805824;1\
    737914385951 -51 27036847049802240;-3527924191149 -51 27036847049801792;4967912501941 -51 2703\
    6847049801736;-12710539831455 -51 27036847049801729;4251766107243 -50 27036847045611520;209824\
    65364413 -51 27036847045607488;-15361197858081 -51 27036847045607425;-37608212611889 -51 27036\
    783109734912;2731057449671 -49 27036783109734408;-2120962249829 -49 27036783107641344;-1477581\
    0416165 -51 27036783107637312;-52336362139 -44 27036783107637249;853343148581 -46 270367831055\
    40104;6917689712077 -50 27036783105540097;4555898712015 -50 27036782644170752;-2225002731525 -\
    48 27036782644167168;-7858126969401 -50 27036782644166720;-5721765881515 -51 27036782644166664;\
    872793465505 -51 27036782644166657;2073505021847 -48 27036782639976448;58068414589 -49 270367\
    82639972416;3495285284741 -51 27036782639972353;-10742784482165 -51 27036782635782144;11301289\
    437557 -51 27036782635778560;-604751160937 -49 27036782635778112;-13040587190905 -51 270367826\
    35778056;81336609529 -48 27036782635778049;15765021459781 -51 27036782627389952;3560524614134\
    9 -51 27036782627389448;655169557747 -50 27036782627389441;12918832375491 -50 2703678262319564\
    8;7132189651299 -50 27036782623195144;7616694772077 -51 27036782623195137;14472775728669 -51 2\
    7036782621102080;12572278790023 -51 27036782621098048;10540840458885 -51 27036782621097985;-13\
    23227895695 -51 27035890031263745;5974975549641 -51 27035889360175616;-4473521514667 -50 27035\
    889360175112;35909407387 -43 27035889360175105;524527634417 -49 27035889358078464;544446608788\
    1 -49 27035889358077960;-12860881750733 -51 27035889351786504;2741172193667 -51 27035889351786\
    497;411425987217 -51 27035889347592256;-21458565470711 -51 27035889347592193;-3867316611251 -5\
    1 27035889345495552;21935171804361 -51 27035889345495048;13641060631143 -51 27035889343397896;\
    -16901333808521 -51 27035889343397889;8970172782203 -51 27035889339203648;21453178480161 -50 2\
    7035889339203585;9342838637755 -51 27035889337106944;12004927004743 -50 27035889337106440;-453\
    0143787213 -50 27035889290969096;-44663844315 -43 27035889290969089;4739137090811 -49 27035889\
    269998080;-13189405717453 -50 27035889269997576;-3368802886135 -49 27035889269997569;-10091145\
    852031 -50 27035889267900417;4828683497007 -50 27035887881687040;-4254896215289 -51 2703588721\
    2724224;1312741675533 -51 27035887212695552;-3174135793471 -51 27035887210627072;27901387559 -\
    46 27035887210598400;947561006839 -49 27035887204306944;6107795368455 -49 27035887200112640;-6\
    999695274203 -51 27035887198015488;28338648378127 -51 27035887195947008;12955137934917 -52 270\
    35887195918336;20316601153 -51 27035887191752704;-10699498507861 -51 27035887191724032;5136621\
    2735137 -52 27035887189655552;75970472493393 -52 27035887189626880;39531373594331 -52 27034790\
    381224448;3012286724671 -48 27034790381223937;-678699143969 -48 27034790043582528;228478649520\
    55 -51 27034790043582465;4911250870257 -51 27034790041485320;-756494144145 -49 270347900414853\
    13;63382316208199 -52 27034790033096712;41794072990003 -51 27034790033096705;-1451215601071 -5\
    0 27034789848547336;4244416140091 -51 27034789848547329;5946618574035 -50 27034789842256384;26\
    962411236443 -51 27034789842255873;3857696822147 -50 27034789840159232;-9122184152617 -51 2703\
    4789840158728;5907087982167 -51 27034789840158721;3054876583403 -50 27034789835964480;87034955\
    7355 -51 27034789835964424;-11181643106057 -51 27034789835964417;859128913113 -49 270347898338\
    67776;-4423854134891 -50 27034789833867265;-1159749377689 -48 27034789831770624;7974070901619 \
    -51 27034789831770120;10657856264207 -51 27034789831770113;-14872699362233 -51 270347898275758\
    72;23697168719945 -50 27034789827575816;20002886535057 -50 27034789827575809;4515152135101 -4\
    8 27034789825479168;111577425096539 -52 27034789825478657;1371891783863 -50 27034789775147072;\
    4262599527833 -51 27034789775147009;-26863642150133 -51 27034789764661256;2065357586067 -50 27\
    034789764661249;2632737623369 -51 27034789758370304;2221801589399 -48 27034789758369800;318905\
    76910897 -51 27034789758369793;4379470639869 -48 27034789756272648;26547394082605 -52 27034789\
    756272641;-8238654367281 -51 27034788233744384;9329325226325 -51 27034788231647232;10950999816\
    869 -51 27034787896131584;-10749662552497 -51 27034787896102912;-582842927781 -47 270347877010\
    96448;-13755919382033 -51 27034787701067776;3517219356493 -49 27034787694804992;-613550521602\
    7 -50 27034787694776320;965733711377 -50 27034787692707840;39389792761215 -51 2703478769267916\
    8;2948657146625 -51 27034787688484864;8948157278071 -51 27034787686387712;26652073627631 -51 2\
    7034787684319232;12946235888697 -51 27034787684290560;14006794151077 -51 27034787680124928;-49\
    59595456087 -50 27034787680096256;-166880321059 -48 27034787678027776;15754956479351 -50 27034\
    787677999104;1997198137095 -50 27034515574624256;-33657902882203 -51 27034515574620168;2803597\
    3945919 -51 27034515570429952;2619734091763 -48 27034515570425864;19968220258271 -51 270345155\
    03321088;-2693031307881 -51 27034515503317504;-2273336262551 -48 27034515503317000;29172231951\
    299 -51 27034515503316993;3873958373767 -51 27034515501223936;-156368459913 -47 27034515501219\
    848;-18222670864703 -51 27034515436212224;-828781197219 -51 27034515436208640;-12291853521815 \
    -51 27034515436208136;447395379917 -46 27034515436208129;15619318777639 -51 27034515434115072;\
    -2280065884043 -50 27034515434111040;-3378947683961 -50 27034515434110984;23660181760441 -51 2\
    7034515434110977;5382054969811 -50 27034515432013888;7456623613733 -51 27034515432013825;-9917\
    429262069 -49 27034515239079936;-291274069175 -48 27034515239075904;-22344293576219 -49 270345\
    15239075848;-6570058904471 -51 27034515239075841;-13474068171687 -50 27034515234885632;-323277\
    3652125 -49 27034515234882048;41434153136595 -51 27034515234881544;4410503311681 -51 270345152\
    34881537;26948840655851 -51 27034515232788480;-993094959865 -50 27034515232784896;-82866218932\
    91 -51 27034515232784392;-2218607048501 -49 27034515232784385;15832431026755 -51 2703451523069\
    1328;-1885084511457 -49 27034515230687744;14991773648921 -51 27034515230687296"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "33985219330237 \
    -51 27034515230687240;16958348522597 -50 27034515230687233;6917147996527 -49 27034515226497024;\
    -4318630596357 -51 27034515226492992;-20313530245343 -51 27034515226492936;704224014785 -50 2\
    7034515226492929;32387075741879 -50 27034515224399872;5984352475823 -50 27034515224396288;3159\
    3282154575 -51 27034515224395784;4121280928953 -50 27034515224395777;-15532071930473 -51 27034\
    515167776768;-4826774711865 -50 27034515167773184;61555978397 -51 27034515167772680;2196558688\
    2265 -51 27034515167772673;-32329465602363 -51 27034515165679616;5241842533641 -51 27034515165\
    675584;-16992879166487 -51 27034515165675528;21160142163529 -51 27034515165675521;-16651722750\
    399 -51 27034515163578432;2426315035351 -50 27034515163578369;9488080637185 -50 27034515157291\
    008;-11205514214183 -51 27034515157287424;-18714128226613 -50 27034515157286976;-673988406504\
    7 -49 27034515157286920"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 408).take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028
end
end

/- ENReplay.Coefficients.Merge00Part0971Slice029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "10070840324399 -51 27034515157286913;4051\
    508400799 -49 27034515155189824;5812013446203 -48 27034515155189761;-23683383002893 -51 270345\
    15100667904;2347464261087 -49 27034515100663816;-20693192535197 -51 27034515098570752;17956851\
    30663 -51 27034515098566720;-1999398441047 -50 27034515098566664;5616101691567 -51 27034515098\
    566657;-729975226459 -51 27034515096473600;-8963352625437 -51 27034515096469568;1602064262637 \
    -51 27034515096469512;443854236703 -51 27034515096469505;-64356694274191 -51 27034515090182144;\
    7185102872617 -51 27034515090178560;-4530541118313 -51 27034515090178112;-25963726034423 -50 \
    27034515090178056;-55897315628407 -51 27034515090178049;-801510297695 -50 27034515088084992;64\
    98210919405 -51 27034515088080960;36319472447825 -51 27034515088080904;510404440147 -48 270345\
    15088080897;19603717372263 -51 27034515085987840;9602789427245 -50 27034515085983752;-14090674\
    278845 -51 27034514970644480;5778320282557 -50 27034514970640448;-6427296282811 -48 2703451497\
    0640392;16578308488845 -51 27034514970640385;-7565318090461 -51 27034514966450176;-20708627638\
    675 -51 27034514966446592;48086390683719 -51 27034514966446088;29112606196281 -51 270345149664\
    46081;10864149279441 -50 27034514964353024;1611073446691 -51 27034514964349440;9089303173565 -\
    51 27034514964348936;-3612294244539 -51 27034514964348929;-19222626693831 -51 2703451496225587\
    2;-351749615317 -51 27034514962252288;168266528949 -47 27034514962251840;6048002817439 -49 270\
    34514962251784;-27876643614643 -51 27034514962251777;-11061809909863 -51 27034514958061568;213\
    37457510679 -51 27034514958057984;20996414190465 -51 27034514958057536;-74178952867339 -51 270\
    34514958057480;-45204186663595 -51 27034514958057473;36880142107215 -51 27034514955964416;1829\
    6890175861 -51 27034514955960832;13563361441959 -50 27034514955960328;-22116390600373 -51 2703\
    4514955960321;508832989299 -46 27034514953867264;-2633630046883 -49 27034514953863680;19441898\
    297445 -51 27034514953863232;45663531745149 -51 27034514953863176;2417607951847 -48 2703451495\
    3863169;-12400438226703 -49 27034514951770112;6175917551199 -51 27034514951766528;236186742128\
    59 -51 27034514951766080;1234074719067 -51 27034514951766024;33906343022787 -51 27034514951766\
    017;5462277553711 -50 27034514949672960;-18741700328019 -51 27034514949668928;10214577682195 -\
    50 27034514949668872;1191440940991 -47 27034514949668865;1388549567809 -51 27034514947575808;2\
    015546798749 -50 27034514947572224;-12995495993949 -51 27034514947571720;27896473778327 -51 27\
    034514947571713;-2987311395629 -51 27034514899341312;37810250139821 -51 27034514899337728;-501\
    7943888007 -48 27034514899337224;7714774634927 -51 27034514899337217;5196811289097 -50 2703451\
    4897244160;12598514495905 -51 27034514897240128;-4889978724771 -48 27034514897240072;-17359652\
    231801 -51 27034514897240065;5340318460527 -51 27034514895147008;373226331003 -49 270345148951\
    42976;11608313553085 -50 27034514895142920;-2328411329645 -48 27034514895142913;2106847875055\
    5 -51 27034514888855552;65713589990405 -51 27034514888851968;811341557289 -50 2703451488885152\
    0;-9009500849157 -50 27034514888851464;-17157034231607 -51 27034514888851457;4519359146323 -5\
    1 27034514886758400;944977040371 -49 27034514886754368;10134545424349 -50 27034514886754312;-1\
    103470023901 -51 27034514886754305;661082927669 -50 27034514884661248;12454340443733 -51 27034\
    514884657216;2107170649549 -49 27034514884657160;-1724799785059 -48 27034514884657153;57301506\
    79885 -50 27034514880466944;-8414438260813 -51 27034514880463360;6930964750571 -51 27034514880\
    462912;6018493719993 -51 27034514880462856;3892904258139 -51 27034514880462849;-420823282865 -\
    50 27034514878369792;-8619720481239 -50 27034514878365760;4337065248031 -49 27034514878365704;\
    2243067715961 -49 27034514878365697;10343615459659 -51 27034513427140608;-13213069662053 -50 2\
    7034513427136520;121124303569 -46 27034513422946304;5068258436511 -51 27034513422942216;541747\
    105409 -50 27034513355866112;-4063939365827 -50 27034513355837440;-26860449389799 -51 27034513\
    355833352;-7299991247083 -51 27034513353768960;55582753385 -49 27034513353740288;45505334725 -\
    50 27034513353736200;-10641263713701 -51 27034513288757248;2476958289825 -48 27034513288728576;\
    5529558132125 -51 27034513288724488;-1530087154941 -48 27034513286660096;-2355712947053 -51 2\
    7034513286631424;-1190208986297 -50 27034513286627336;-6219686832341 -50 27034513091624960;121\
    70964230801 -51 27034513091596288;-2003022784203 -48 27034513091592200;23350882024315 -51 2703\
    4513087430656;2206513762355 -51 27034513087401984;-17337872906787 -51 27034513087397896;-12428\
    196747335 -51 27034513085333504;4202476107853 -48 27034513085304832;-1160014437291 -49 2703451\
    3085300744;10014397789625 -50 27034513083236352;3229273413529 -48 27034513083207680;-222110469\
    011 -50 27034513083203592;-2096077289517 -51 27034513079042048;-4952799014807 -50 270345130790\
    13376;-29576784512539 -51 27034513079009288;19444974349957 -51 27034513076944896;760786421517 \
    -49 27034513076916224;-21124433762047 -51 27034513076912136;7561528883885 -50 2703451302032179\
    2;3033714152253 -50 27034513020293120;-3016128030871 -51 27034513018224640;2948192950455 -49 2\
    7034513018195968;-560257990441 -51 27034513009836032;11706454528209 -51 27034513009807360;-110\
    994581955 -47 27034512953184256;-23736891556679 -51 27034512953180168;1188939980903 -49 270345\
    12951115776;760034017377 -50 27034512951087104;6166337695209 -50 27034512951083016;-5632167376\
    53 -47 27034512949018624;5536480680043 -49 27034512948989952;-4234854216597 -50 27034512948985\
    864;560011285923 -47 27034512942727168;38542500982187 -51 27034512942698496;-27445020096563 -5\
    1 27034512942694408;-3136316029077 -50 27034512940630016;15035344016477 -51 27034512940601344;\
    3734801066741 -51 27034512823189504;-17287279126219 -50 27034512823160832;23974143342033 -51 2\
    7034512823156744;-1872016843599 -50 27034512818995200;44180639896431 -51 27034512818966528;-12\
    11120055475 -51 27034512818962440;3101911553907 -49 27034512816898048;-137424228219 -48 270345\
    12816869376;9592236739525 -51 27034512816865288;4534685743069 -51 27034512814800896;3108417439\
    861 -50 27034512814772224;16726871263927 -51 27034512814768136;5507064909129 -51 2703451281060\
    6592;42122485177963 -51 27034512810577920;-1203759737015 -49 27034512810573832;14881844780271 \
    -51 27034512808509440;-3853535220509 -51 27034512808480768;31459393995519 -51 2703451280847668\
    0;-9406479461099 -51 27034512806412288;4788688142935 -50 27034512806383616;-8684369776995 -51 \
    27034512804315136;8346303335677 -51 27034512804286464;9707839772029 -50 27034512802217984;-478\
    7201405597 -51 27034512802189312;-8991939348621 -51 27034512800120832;8497603758701 -49 270345\
    12800092160;-14864464876021 -51 27034507118907392;1946312890593 -50 27034507118903304;-2247816\
    43537 -45 27034506917609472;-6040030745227 -51 27034506917580800;-232104568247 -44 27034506917\
    576768;-15152532640529 -50 27034506917576712;-8793009692403 -50 27034506913386496;103234146970\
    25 -51 27034506913382912;1632867944601 -49 27034506913382408;4617111139835 -51 270345069133824\
    01;35420815699925 -51 27034506911318016;-6490518391929 -50 27034506911289344;-12170220911479 -\
    50 27034506911285312;17607103355669 -50 27034506911285256;-645883692715 -49 27034506582065152;\
    2823747636055 -50 27034506582036480;33073928126915 -51 27034506582032448;2613926229189 -49 270\
    34506582032392;-4437266845141 -51 27034506577870848;-1009961055285 -48 27034506577842176;-6844\
    492881691 -51 27034506577838592;-1148081074053 -48 27034506577838144;-2780096651863 -51 270345\
    06577838088;1728272148491 -48 27034506577838081;14477510658377 -51 27034506575773696;-70289562\
    79905 -51 27034506575745024;16986545442759 -51 27034506575741440;4358725528605 -49 27034506575\
    740992;-22689959199483 -51 27034506575740936;-8182715916445 -50 27034506575740929;-60621161892\
    75 -49 27034506573644288;4627849374561 -50 27034506573643777;12001312793711 -50 27034506565255\
    680;778831214643 -50 27034506565255169;6427116859363 -50 27034506514956288;6894152146069 -51 2\
    7034506514927616;-41357374009903 -51 27034506514923584;2565744915701 -49 27034506514923528;-68\
    37985837339 -51 27034506510761984;-1498254822921 -50 27034506510733312;6044892253907 -49 27034\
    506510729280;-728321026121 -48 27034506510729224;2146342281255 -50 27034506508664832;-47270998\
    893135 -51 27034506508636160;-1650834063155 -49 27034506508632576;-22018214481423 -51 27034506\
    508632128;-2777448330133 -50 27034506508632072;-22445369224675 -51 27034506508632065;102048206\
    11233 -51 27034506506567680;-5153871867255 -50 27034506506539008;-4486089146963 -50 2703450650\
    6535424;6008534845571 -49 27034506506534976;20287194803311 -51 27034506506534920;-355701716299\
    3 -50 27034506506534913;-13670099620877 -51 27034506502344704;-3565067206811 -51 2703450650234\
    1120;-10908714663045 -51 27034506502340616;-20484407647793 -51 27034506502340609;296917698138\
    1 -49 27034506498179072;368511105989 -47 27034506498150400;2399939168127 -48 27034506498146816;\
    7136550683835 -51 27034506498146368;177804794717 -51 27034506498146312;923733360167 -48 27034\
    506498146305;11075045407099 -51 27034506496081920;102488101227 -50 27034506496053248;965959644\
    8263 -51 27034506496049216;133905911467 -43 27034506496049160;-7790882702535 -50 2703450638073\
    8560;-9307144892485 -50 27034506380709888;-6071306497905 -48 27034506380705856;-1388232327318\
    3 -51 27034506380705800;42629712839109 -51 27034506376544256;-2364535700261 -50 27034506376515\
    584;-7745399044179 -50 27034506376512000;20652620337849 -51 27034506376511552;27259291901025 -\
    51 27034506376511496;1743634605093 -47 27034506376511489;-30913036029663 -50 27034506374447104;\
    1691550075137 -47 27034506374418432;-1148161119031 -51 27034506374414848;-36543269233011 -51 \
    27034506374414400;-3154097931013 -49 27034506374414344;-8712239991155 -51 27034506374414337;71\
    32398075273 -50 27034506372349952;319737053211 -49 27034506372321280;-23156889022637 -51 27034\
    506372317696;-26081410371207 -51 27034506372317248;215517427429 -48 27034506372317192;-1003930\
    9902275 -51 27034506372317185;-10753783318909 -50 27034506368155648;19208347100097 -51 2703450\
    6368126976;-605985629615 -48 27034506368123392;-19808565735473 -50 27034506368122944;-55828023\
    962997 -51 27034506368122888;-9796987391185 -50 27034506368122881;-34423934368319 -51 27034506\
    366029824;17336939155 -48 27034506366026240;-21593036205199 -51 27034506366025736;-16099284268\
    801 -51 27034506366025729;-3455529320665 -48 27034506363961344;-649795861587 -46 2703450636393\
    2672;-25424228693887 -51 27034506363929088;1392251787043 -49 27034506363928640;-5331450618715 \
    -51 27034506363928584;-1637502219715 -50 27034506363928577;6748032098483 -49 27034506361864192;\
    3830868298503 -50 27034506361835520;7476313377753 -50 27034506361831936;-24987876771737 -51 2\
    7034506361831488;14244481374371 -50 27034506361831432;22868072502743 -51 27034506361831425;-16\
    7560731985 -49 27034506357669888;8695152232727 -50 27034506357641216;5073324528661 -50 2703450\
    6357637632;5328493523863 -49 27034506357637184;5636449580763 -50 27034506357637128;13551801926\
    205 -51 27034506357637121;-252278501449 -46 27034506313601024;353847631915 -48 270345063135969\
    36;7131410345997 -50 27034506307338240;-1194259389395 -50 27034506307309568;-9706630356165 -5\
    1 27034506307305984;14474417482139 -51 27034506307305536;-17997943634983 -50 27034506307305480;\
    -6365938020685 -50 27034506307305473;1038196506213 -51 27034506296852480;2057503788353 -50 27\
    034506296823808;-1278970549711 -49 27034506296820224;-2514527682437 -49 27034506296819776;3519\
    1710183007 -51 27034506296819720;11568552343389 -50 27034506296819713;-4640983454801 -50 27034\
    506294755328;-13914187768589 -51 27034506294726656;-3993417867429 -49 27034506294723072;-66864\
    41924815 -50 27034506294722624;-13387469974655 -51 27034506294722568;-1597767393361 -50 270345\
    06294722561;3929688982517 -51 27034506290561024;-2599881202085 -51 27034506290532352;-31692105\
    56799 -49 27034506290528768;-5516338013857 -48 27034506290528320;3044948969887 -51 27034506290\
    528264;-17212627361413 -50 27034506290528257;383529397087 -45 27034506288435200;-459437491268\
    7 -51 27034506288431616;7247555284159 -50 27034506288431112;-4701646013735 -50 270345062884311\
    05;24559211317621 -51 27034504971423744;10534371425549 -51 27034504971419656;-24062891952973 -\
    51 27034504770125824;-15159283177905 -51 27034504770097152;-25303203983283 -51 270345047700931\
    20;-18258390331861 -51 27034504770093064;-829940697111 -51 27034504765902848;-1473725609431 -4\
    8 27034504765898760;-1208632212011 -49 27034504763834368;305482464959 -47 27034504763805696;16\
    979471161387 -51 27034504763801664;13868912203283 -51 27034504763801608;-11002505268125 -51 27\
    034504434581504;13134444502163 -51 27034504434548800;-5992137828843 -51 27034504430387200;1156\
    925418819 -51 27034504430354496;-995240077527 -50 27034504428290048;625635654829 -46 270345044\
    28257344;-6963698143991 -50 27034504367472640;3211044330365 -51 27034504367443968;-29786126244\
    1 -49 27034504367439936;-804045347355 -49 27034504367439880;12850065373617 -51 270345043632783\
    36;4262465221545 -49 27034504363249664;2013359470677 -49 27034504363245632;-14495216907805 -5\
    1 27034504363245576;-8745521283841 -50 27034504361181184;-3147373087321 -51 27034504361152512;\
    -2249438486693 -47 27034504361148480;-9277817734367 -51 27034504361148424;-4989519926529 -51 2\
    7034504359055360;-12480947275189 -51 27034504359051272;-2566138355313 -50 27034504354861056;16\
    12429934631 -50 27034504354856968;2309136218171 -51 27034504350695424;1869798150777 -50 270345\
    04350662720;-982539110345 -49 27034504348598272;-5288078100937 -51 27034504348565568;-21558692\
    749865 -51 27034504233254912;-17429881792227 -51 27034504233226240;-6445057278873 -48 27034504\
    233222208;-1329542929807 -48 27034504233222152;5615325853739 -49 27034504229060608;14071285269\
    9 -50 27034504229031936;527437189161 -46 27034504229027904;5557323159663 -50 27034504229027848;\
    -13065370664605 -51 27034504226963456;2793331094143 -50 27034504226934784;-19078850725941 -5\
    1 27034504226930752;1073420177583 -50 27034504226930696;3226743469731 -49 27034504224837632;30\
    95123431603 -49 27034504224833544;-15207877747993 -51 27034504220672000;10461271675735 -51 270\
    34504220643328;-1931247331731 -50 27034504220639296;-5834528331643 -48 27034504220639240;-2209\
    3892749525 -51 27034504218546176;3444961352439 -50 27034504218542088;5985504324289 -51 2703450\
    4216477696;-2128205225465 -48 27034504216444992;37824006831269 -51 27034504214380544;-10915144\
    089511 -51 27034504214347840;12172422767701 -51 27034504210186240;12840819412519 -51 270345042\
    10153536;-882601061223 -49 27034497987904000;20431970315967 -51 27034497987903489;-48541753611\
    07 -51 27034497983709248;-5801123384319 -50 27034497983709185;11278330346771 -51 2703449797532\
    0640;13585231562235 -51 27034497975320577;11404916801023 -51 27034497782386688;-1125064487821 \
    -50 27034497782383104;-10046053626029 -51 27034497782382656;881749311017 -46 27034497782382600;\
    -24035565765579 -49 27034497782382593;-80421277281 -50 27034497778188352;-29603698859427 -51 \
    27034497778188289;19188448105 -47 27034497774026752;-13953619571001 -50 27034497773994496;1239\
    27318877 -50 27034497773994048;-5920793587775 -51 27034497773993992;57184941235689 -51 2703449\
    7773993985;262149555769 -51 27034497769832448;-7271661602329 -51 27034497769799744;-3637261322\
    5645 -50 27034497769799688;9811126089445 -49 27034497769799681;13835668176437 -51 270344977677\
    03040;-2302296349201 -51 27034497767702529;-3036734801997 -51 27034497719472128;1612671884641 \
    -48 27034497719468544;25237951324429 -51 27034497719468040;7908119635593 -51 27034497719468033;\
    -229827484995 -47 27034497717370944;-1881752080759 -48 27034497717370881;-2245903650351 -51 2\
    7034497706917888;6336459879677 -49 27034497706885184;18280031975619 -51 27034497706885128;-101\
    4779602517 -50 27034497706885121;145051062227 -46 27034497700626432;-23545882371913 -51 270344\
    97700594176;-233113722431 -45 27034497700593728;-127361023487 -42 27034497700593672;-552233481\
    8345 -49 27034497700593665;5714268301687 -50 27034497698496576;-1683316391523 -48 270344976984\
    96513;-170050341343 -48 27034378269888512;4659093352099 -51 27034378269884928;8369803288407 -5\
    1 27034378269884424;-425750070213 -47 27034378269884417;659144310667 -51 27034378269884416;208\
    172097217 -49 27034378068561920;2691479307521 -50 27034378068558336;-26884208973791 -51 270343\
    78068557888;-29092356474199 -51 27034378068557832;-5423548955659 -51 27034378068557825;5034775\
    706771 -50 27034378068557824;21321168003477 -51 27034378064367616;75860520938235 -52 270343780\
    64364032;3542263437555 -48 27034378064363528;67907490384591 -52 27034378064363521;780682204439\
    7 -51 27034378064363520;18223797524589 -50 27034378062270464;-12310721864457 -51 2703437806226\
    6880;-212339171639 -49 27034378062266432;-10728658201691 -51 27034378062266376;-2643204948053 \
    -49 27034378062266369;27140492230091 -51 27034378062266368;-11503835227731 -50 270343780014530\
    56;5138189839719 -51 27034378001449472;20287005408667 -51 27034378001448968;-12347178633763 -5\
    1 27034378001448961;-124976613313 -44 27034378001448960;-42142851010669 -51 27034377995161600;\
    35885916188329 -51 27034377995158016;11621904903877 -50 27034377995157568;-49664254407259 -51 \
    27034377995157512;-10888020364467 -51 27034377995157505;-10597844253295 -50 27034377995157504;\
    210107090473 -45 27034377993064448;86194000067829 -52 27034377993060864;-11651283437671 -51 27\
    034377993060360;26825870950033 -50 27034377993060353;18497143946763 -51 27034377993060352;5004\
    698409309 -51 27034377800126464;3286651544291 -49 27034377800122880;-381994776055 -49 27034377\
    800122376;-4844544774975 -51 27034377800122369;2326879432023 -51 27034377800122368;13723912572\
    01 -50 27034377793835008;-25218163847 -42 27034377793831424;-18909946760883 -50 27034377793830\
    976;2529233932489 -48 27034377793830920;826485097177 -47 27034377793830913;-43455900554403 -5\
    1 27034377793830912;-1914684666151 -50 27034377791737856;-4814081024065 -49 27034377791734272;\
    -70782991807 -46 27034377791733768;8750149514349 -51 27034377791733761"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-9970814735 -46 2703437\
    7791733760;317768509459 -49 27034377785446400;56878289684977 -51 27034377785442816;12396969425\
    565 -51 27034377785442312;93316589856329 -52 27034377785442305;7502402669129 -50 2703437778544\
    2304;-3234857522479 -50 27034377733017600;-6665041496601 -51 27034377733014016;4359524036497 -\
    50 27034377733013512;906188624825 -48 27034377733013505;28808158502999 -51 27034377733013504;-\
    5131847263625 -49 27034377726726144;8288927167979 -50 27034377726722560;27924563600623 -51 270\
    34377726722112;-4256576943621 -49 27034377726722056;2195402555273 -47 27034377726722049;-12638\
    290296033 -49 27034377726722048;-5056978166933 -51 27034377724628992;-12120290147851 -51 27034\
    377724625408;-13170808341067 -51 27034377724624904;2213036216471 -51 27034377724624897;1623691\
    3761793 -51 27034377724624896;27871376542267 -51 27034377718337536;-6442237818337 -51 27034377\
    718333952;7074288455809 -51 27034377718333448"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.windowLength
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.windowLength
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.windowLength
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.windowLength
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.windowLength
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.windowLength
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.windowLength
private theorem leftWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.windowLength
private theorem leftWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.windowLength
private theorem leftWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.windowLength
private theorem leftWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.windowLength
private theorem leftWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.windowLength
private theorem leftWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.windowLength
private theorem leftWindowLength14 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.windowLength
private theorem leftWindowLength15 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice015.windowLength
private theorem leftWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice016.windowLength
private theorem leftWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice017.windowLength
private theorem leftWindowLength18 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice018.windowLength
private theorem leftWindowLength19 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice019.windowLength
private theorem leftWindowLength20 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice020.windowLength
private theorem leftWindowLength21 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice021.windowLength
private theorem leftWindowLength22 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice022.windowLength
private theorem leftWindowLength23 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice023.windowLength
private theorem leftWindowLength24 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice024.windowLength
private theorem leftWindowLength25 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice025.windowLength
private theorem leftWindowLength26 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice026.windowLength
private theorem leftWindowLength27 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 13928).take 78) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows).drop
        104).take 78 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 104 78 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice001.rows.length = 512
    := by decide +kernel
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice002.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 920).take 478) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice002.rows).drop
        408).take 478 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 408
    478 EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 556
    (certificateNumeral% "118347125164905841656714779519666459775403883994092838876615964726314\
    1816629328925161841256775200877550535104444883159840418309813644611254045199132866148394\
    9590990683142597452127109442678839177097773415687620453884679891290320181020974800116438\
    5994395430284159621439663614568736609687893839900367202114950485")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 13928).take 78)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 920).take 478) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-10796847906833 -50 27034377718333441;-19\
    248542621393 -51 27034377718333440;74135706715379 -52 27034377716236800;40452282911733 -51 270\
    34377716236289;144348533495 -51 27034377598799872;-3902832215883 -50 27034377598796288;6202470\
    04911 -47 27034377598795840;344508483061 -49 27034377598795784;7341779215341 -51 2703437759879\
    5777;-11128134061795 -51 27034377598795776;-16483471193875 -50 27034377594605568;-281835644335\
    75 -51 27034377594601984;19948669795199 -51 27034377594601536;-3419483176199 -49 2703437759460\
    1480;-3081017961211 -51 27034377594601473;-16400996544979 -50 27034377594601472;3741634847755\
    9 -51 27034377592508416;14419181305593 -50 27034377592504832;48556939492453 -51 27034377592504\
    384;-14864623024143 -50 27034377592504328;10179583612067 -50 27034377592504321;8574780863691 -\
    51 27034377592504320;-25379324930989 -50 27034377590411264;-3199459167215 -48 2703437759040768\
    0;-4056955388823 -51 27034377590407232;-6307133307811 -49 27034377590407176;-13502418887135 -5\
    0 27034377590407169;-2798821441851 -50 27034377590407168;-1024420033585 -49 27034377584119808;\
    30760097495025 -51 27034377584116224;-1538892982425 -49 27034377584115776;-9903270959231 -51 2\
    7034377584115720;-12907335986241 -51 27034377584115713;2557478269991 -50 27034377584115712;303\
    64368211485 -51 27034377582022656;-5838557424447 -51 27034377582019072;-737463857749 -49 27034\
    377582018624;14451145050241 -50 27034377582018568;1618719937623 -48 27034377582018561;60269720\
    98523 -50 27034377579925504;81501253160925 -52 27034377579921920;-8013449323631 -51 2703437757\
    9921416;43300695966669 -51 27034377579921409;9696680545167 -51 27034377577828352;1459702696487\
    3 -51 27034377577824320;-12598607431449 -51 27034377531691008;188744356919 -51 270343775316874\
    24;-9315760715159 -51 27034377531686920;14904773429 -47 27034377531686913;953421754143 -49 270\
    34377531686912;-1194165541945 -50 27034377525399552;-2534109945137 -51 27034377525395968;59863\
    6958821 -50 27034377525395520;-14342404000701 -51 27034377525395464;15265480784761 -51 2703437\
    7525395457;-51876185964503 -51 27034377525395456;-905758227723 -49 27034377523302400;126702106\
    29403 -51 27034377523298816;19071537178755 -51 27034377523298312;-20928535697075 -51 270343775\
    23298305;20936820785911 -51 27034377523298304;-6538127790281 -50 27034377517010944;-4221883259\
    603 -50 27034377517007360;404346664267 -50 27034377517006856;-15447236018461 -51 2703437751700\
    6849;137749410199 -44 27034377517006848;-1376776924047 -48 27034377514913792;-9979905999551 -5\
    0 27034377514910208;19387557118125 -51 27034377514909704;-1556536583719 -49 27034377514909697;\
    -22386291661749 -51 27034377510719488;-11495775192359 -51 27034377510715904;177458720485 -47 2\
    7034377510715456;-27087913576161 -51 27034377510715400;31593345824941 -51 27034377510715393;-7\
    200814771167 -51 27034377508622336;19887494757451 -50 27034377508618752;-552505858821 -48 2703\
    4377508618248;3958103168839 -48 27034377508618241;6583655565881 -51 27034377464582144;39773376\
    8545 -51 27034377464578560;15184433747297 -51 27034377464578056;-720787947055 -48 270343774645\
    78049;1352397032549 -50 27034377464578048;11397751817821 -50 27034377458290688;1419732714787 -\
    50 27034377458287104;-22473647125817 -51 27034377458286656;-8171152932203 -51 2703437745828660\
    0;-2317064649815 -49 27034377458286593;-171821965237 -46 27034377458286592;2230080955881 -49 2\
    7034377456193536;-12636915379269 -51 27034377456189952;37051219198335 -51 27034377456189448;-1\
    5154443138099 -51 27034377456189441;-14613626672529 -51 27034377456189440;41927677869 -48 2703\
    4377449902080;-3958107716685 -51 27034377449898496;-7166370272063 -50 27034377449897992;-31029\
    37499165 -50 27034377449897985;8401844538385 -50 27034377449897984;-843712671983 -50 270343774\
    47804928;-11706215479213 -51 27034377447801344;11871794047161 -51 27034377447800840;-340584318\
    963 -50 27034377447800833;11558419735817 -51 27034377443610624;6415610739397 -51 2703437744360\
    7040;-3082429795771 -51 27034377443606592;16605539013403 -51 27034377443606536;-2054111304813 \
    -50 27034377443606529;-1294138478977 -51 27034377441513472;1542268106913 -48 27034377441509888;\
    -931033394497 -51 27034377441509384;-6642972361801 -51 27034377441509377;2468712690185 -49 27\
    034377439416320;38887792322255 -51 27034377439412736;11308771664739 -51 27034377439412232;7435\
    5264505453 -52 27034377439412225;3893073872871 -51 27034376122401280;-1929198504685 -51 270343\
    76122400776;-1188210423565 -49 27034376122400769;18473761025957 -51 27034376122400768;60270677\
    09 -45 27034375853965824;4783091018511 -50 27034375853965320;35503654239279 -51 27034375853965\
    313;-8069720072145 -50 27034375853965312;-6706628025429 -51 27034375845577216;-2799993582101 -\
    50 27034375845576712;-1944866638363 -50 27034375845576705;3533101902927 -49 27034375845576704;\
    818770190295 -48 27034375585562624;2568030491355 -50 27034375585533952;1205829787905 -51 27034\
    375585530368;2555610374341 -50 27034375585529864;7793296207895 -50 27034375585529857;-12878325\
    85605 -49 27034375585529856;23643049525033 -51 27034375577174016;3782452982379 -49 27034375577\
    145344;-11133041225855 -51 27034375577141760;-679255786857 -48 27034375577141256;1717607714577\
    1 -51 27034375577141249;-4125175052281 -51 27034375577141248;4468614428363 -49 270343755708503\
    04;2360768284565 -49 27034375570849800;-842838826267 -49 27034375570849793;-15532127603253 -5\
    0 27034375570849792;-20584434858183 -51 27034375568785408;5030279090253 -50 27034375568756736;\
    1021430165873 -50 27034375568752648;-3068544353763 -51 27034375568752641;10026821788305 -49 27\
    034375568752640;6728887330409 -50 27034375451344896;20355419686001 -51 27034375451316224;55747\
    8412619 -49 27034375451312640;-4662049060223 -51 27034375451312192;107021805101 -45 2703437545\
    1312136;9733666042769 -50 27034375451312129;8586178864475 -50 27034375451312128;-470317897864\
    9 -50 27034375447118336;19496451215279 -51 27034375447117832;-5696820845891 -51 27034375447117\
    825;929685289601 -46 27034375447117824;414936474443 -50 27034375445021184;-4437278923275 -49 2\
    7034375445020736;844051033991 -49 27034375445020680;-13684382989665 -51 27034375445020673;-926\
    8538292723 -50 27034375445020672;-14563010088209 -51 27034375442956288;2806443717685 -50 27034\
    375442927616;3313736461561 -51 27034375442924032;-13370218992675 -49 27034375442923584;4209926\
    0997235 -51 27034375442923528;-555732585065 -51 27034375442923521;40193631776011 -51 270343754\
    42923520;2683696596687 -50 27034375436664832;22842489015873 -51 27034375436636160;-55811235890\
    87 -51 27034375436632576;-183275255069 -51 27034375436632128;-5327783871927 -51 27034375436632\
    072;173897360815 -48 27034375436632065;-164211683867723 -51 27034375436632064;-18151384954917 \
    -50 27034375434567680;11106797233909 -50 27034375434539008;3435936810985 -49 27034375434534976;\
    31871353149 -45 27034375434534920;209223998855 -46 27034375434534913;9216981169117 -51 270343\
    75434534912;-2300010484125 -50 27034375432470528;-5516002577099 -49 27034375432441856;-1160085\
    0921571 -50 27034375432437768;-4023048710451 -50 27034375432437761;1266638834957 -50 270343754\
    32437760;-20225801753563 -51 27034375430373376;7561578936859 -49 27034375430344704;11787110525\
    345 -50 27034375430340672;20974185757581 -51 27034375430340616;-19790321707817 -51 27034375430\
    340609;-2328204453183 -51 27034375430340608;-1396097973261 -51 27034375384203776;2126939153528\
    3 -51 27034375384203272;312605299841 -48 27034375384203265;-14604184046657 -51 270343753842032\
    64;-15093026367549 -51 27034375375815168;6253916933741 -50 27034375375814664;764301443741 -51 \
    27034375375814657;-3707813062363 -49 27034375375814656;4448428415767 -50 27034375367458816;707\
    668732923 -50 27034375367430144;-5998140043155 -50 27034375367426056;139508621355 -51 27034375\
    367426049;2469601598021 -49 27034375367426048;6804802877807 -51 27034375363264512;330589499921\
    7 -51 27034375363235840;-1454051395657 -51 27034375363231808;-8366586827087 -51 27034375363231\
    752;787907134253 -50 27034375363231745;1543248371281 -51 27034375363231744;-3264443559009 -51 \
    27034373974949888;-6215517432417 -51 27034373974921216;-3691640337587 -49 27034373974917632;41\
    1535838303 -47 27034373974917128;6317662077591 -51 27034373974917121;16762897267637 -51 270343\
    73974917120;-14341112364277 -51 27034373773623296;5100021591649 -51 27034373773594624;88582832\
    77057 -51 27034373773591040;3364159039317 -50 27034373773590592;836057354175 -50 2703437377359\
    0536;6624840512581 -51 27034373773590529;-11537745299043 -50 27034373773590528;-365743981725 -\
    47 27034373769428992;18511458528729 -51 27034373769400320;6874217201369 -51 27034373769396736;\
    -18481116273077 -51 27034373769396232;1085130943363 -50 27034373769396225;-28259819538893 -51 \
    27034373769396224;1302033647719 -51 27034373767331840;1861487636795 -49 27034373767303168;-213\
    66061014893 -51 27034373767299584;20792336054473 -51 27034373767299136;-4973749229395 -50 2703\
    4373767299080;1451763635313 -48 27034373767299073;6245131203487 -51 27034373767299072;-1349451\
    785667 -48 27034373706485760;-3984661334983 -50 27034373706482176;-13793900780461 -51 27034373\
    706481672;-2262168964275 -51 27034373706481665;34209638178577 -51 27034373706481664;-260489007\
    4659 -48 27034373700194304;15990036227435 -51 27034373700190720;9525108785349 -51 270343737001\
    90272;-10828801077689 -50 27034373700190216;6356756171411 -51 27034373700190209;-2242867448586\
    7 -49 27034373700190208;10920655847929 -51 27034373698097152;1411662274923 -49 270343736980935\
    68;1801625266575 -49 27034373698093064;-622707246659 -51 27034373698093057;12017373056239 -51 \
    27034373698093056;1129955689409 -50 27034373505187840;5482251320531 -51 27034373505159168;-183\
    24985421477 -51 27034373505155584;20771912207059 -51 27034373505155080;7685282244037 -51 27034\
    373505155073;-13872193305591 -50 27034373505155072;-1702010333143 -51 27034373498896384;-41349\
    55808931 -50 27034373498867712;-640550795137 -50 27034373498864128;-1528314593965 -51 27034373\
    498863680;-8588365645207 -51 27034373498863624;-36264341035 -45 27034373498863617;487139247071\
    75 -51 27034373498863616;196783550401 -47 27034373496770560;2393385227651 -49 2703437349676697\
    6;-3698531477269 -51 27034373496766472;-2999930158509 -50 27034373496766465;-573438607955 -51 \
    27034373496766464;-5700673818943 -50 27034373490479104;15115801727821 -51 27034373490475520;34\
    73559408007 -51 27034373490475016;3705034519407 -50 27034373490475009;-20035959194487 -51 2703\
    4373490475008;-269248841581 -51 27034373438078976;-3050997434881 -51 27034373438050304;-445370\
    975717 -51 27034373438046720;2856649735779 -49 27034373438046216;70799217739 -46 2703437343804\
    6209;1729962825031 -51 27034373438046208;964818347573 -51 27034373431787520;17375867697845 -5\
    1 27034373431758848;-202101999299 -49 27034373431755264;-571729886343 -48 27034373431754816;-1\
    6956378021767 -51 27034373431754760;7410340167607 -50 27034373431754753;-51640356587231 -50 27\
    034373431754752;-4733657090631 -51 27034373429661696;10096182037301 -51 27034373429658112;-233\
    780097649 -49 27034373429657608;1457719547079 -50 27034373429657601;19779920703741 -51 2703437\
    3429657600;-10306342563667 -51 27034373423398912;-2705027597555 -50 27034373423370240;41862156\
    63375 -49 27034373423366656;3181122000941 -50 27034373423366152;-1622739762623 -51 27034373423\
    366145;4006301379153 -49 27034373423366144;5941218775969 -51 27034373303861248;-1658539624855\
    7 -51 27034373303832576;11428465461773 -50 27034373303828992;-2482475418935 -50 27034373303828\
    544;-18900926826561 -51 27034373303828488;302392822097 -51 27034373303828481;-3314657225257 -4\
    9 27034373303828480;2632881595177 -50 27034373299666944;4460496975045 -51 27034373299638272;-4\
    1287226264137 -51 27034373299634688;3180803731093 -50 27034373299634240;-8940263507421 -50 270\
    34373299634184;-1298339452613 -51 27034373299634177;6512503712557 -50 27034373299634176;-27014\
    55777897 -50 27034373297569792;-6300592156033 -51 27034373297541120;13697253238205 -50 2703437\
    3297537536;9612103631467 -50 27034373297537088;2453370712453 -50 27034373297537032;-6378276474\
    49 -49 27034373297537025;37053840633475 -51 27034373297537024;3918197067059 -50 27034373295443\
    968;-4782664217511 -49 27034373295440384;6263421460787 -49 27034373295439936;-3379207375575 -4\
    9 27034373295439880;5447345319909 -50 27034373295439873;-15115833390127 -51 27034373295439872;\
    -1248092809873 -51 27034373289181184;11719704914451 -50 27034373289152512;-13721677758265 -50 \
    27034373289148928;94826292487 -51 27034373289148480;2750316069655 -51 27034373289148424;-15642\
    845676483 -51 27034373289148417;17190162367237 -50 27034373289148416;-3749269341343 -51 270343\
    73287084032;1045311401403 -50 27034373287051776;8254960915245 -51 27034373284986880;-405160157\
    2355 -50 27034373284954624;-1283954810787 -51 27034373282889728;12561356802209 -51 27034373282\
    857472;3162672496067 -50 27034373169643520;6825833241219 -51 27034373169614848;-4297693213241 \
    -49 27034373169611264;5652344784835 -50 27034373169610760;6568888152863 -51 27034373169610753;\
    13279750872051 -51 27034373169610752;-2976405876311 -50 27034373163352064;4783264664557 -51 27\
    034373163323392;-4459142924101 -51 27034373163319808;1563331914111 -48 27034373163319360;-2996\
    355352303 -50 27034373163319304;2267830691669 -51 27034373163319297;-48291358560343 -50 270343\
    73163319296;821738813853 -47 27034373161226240;1448099024319 -51 27034373161222656;-1635287462\
    8557 -50 27034373161222152;4638099751633 -51 27034373161222145;31230743560103 -51 270343731612\
    22144;-451208057999 -49 27034373154934784;158713901753 -51 27034373154931200;1951876029531 -4\
    9 27034373154930696;3023946260173 -50 27034373154930689;-521675844495 -48 27034373154930688;34\
    26097163595 -51 27034373152866304;6229061329197 -51 27034373152834048;3001466825735 -51 270343\
    73148672000;-8478752316993 -49 27034373148639744;-199234310725 -45 27034371827433984;468731878\
    775 -49 27034371827433480;13732301609593 -51 27034371827433473;1724755716091 -48 2703437182743\
    3472;-1389249405971 -49 27034371558998528;-414162169523 -49 27034371558998024;41769135979143 -\
    51 27034371558998017;37772835652747 -50 27034371558998016;-12404468615771 -51 2703437155060992\
    0;24624853476331 -51 27034371550609416;11325018994761 -51 27034371550609409;-31449313781907 -5\
    1 27034371550609408;-14902830853005 -51 27034371290595328;17193020467289 -51 27034371290566656;\
    3165372723587 -50 27034371290563072;427676613747 -47 27034371290562568;-2878973967177 -50 270\
    34371290562561;-3220366243795 -47 27034371290562560;14337324092513 -50 27034371282206720;-9110\
    401361511 -51 27034371282178048;1612988972041 -48 27034371282174464;-19182278134373 -51 270343\
    71282173960;-29412370753497 -51 27034371282173953;-135879424104861 -51 27034371282173952;28151\
    3931131 -45 27034371275883008;5404556686129 -51 27034371275882504;-9638991780893 -50 270343712\
    75882497;1239822010447 -47 27034371275882496;780751463773 -48 27034371273818112;-712919900284\
    1 -51 27034371273789440;3681686896613 -50 27034371273785352;3473792502725 -50 2703437127378534\
    5;17531807165455 -51 27034371273785344;4978710329483 -50 27034371156377600;-3233651031497 -48 \
    27034371156348928;36195797904665 -51 27034371156345344;-13952515850279 -50 27034371156344896;-\
    37011499588705 -51 27034371156344840;-1785986665619 -47 27034371156344833;-109922836200527 -5\
    1 27034371156344832;-77656346047283 -51 27034371152151040;393764913467 -48 27034371152150536;-\
    34918301467743 -51 27034371152150529;-18204879017305 -50 27034371152150528;28195662807697 -51 \
    27034371150053888;20179961391565 -50 27034371150053440;-12464853550533 -51 27034371150053384;2\
    4867945212563 -51 27034371150053377;59862346924705 -51 27034371150053376;16369795422099 -51 27\
    034371147988992;37747103287609 -51 27034371147960320;-2314558806051 -50 27034371147956736;2361\
    5519267349 -51 27034371147956288;-45444054365861 -50 27034371147956232;-25543139934319 -50 270\
    34371147956225;-2664135879967 -47 27034371147956224;3312931095939 -49 27034371141697536;213883\
    90791897 -51 27034371141668864;-5121859410989 -49 27034371141665280;2486183006511 -50 27034371\
    141664832;-4939619886097 -49 27034371141664776;-721117380015 -50 27034371141664769;-1271467901\
    6681 -50 27034371141664768;-33927990429325 -51 27034371139600384;687997072099 -49 270343711395\
    71712;10364678963365 -51 27034371139568128;2198223509393 -47 27034371139567680;-7728699481723 \
    -49 27034371139567624;5396706010735 -50 27034371139567617;18644307397537 -48 27034371139567616;\
    -9088999004559 -50 27034371137503232;-9941235859579 -51 27034371137474560;-353516691457 -47 2\
    7034371137470976;-2251159048309 -51 27034371137470472;4300680420563 -49 27034371137470465;4136\
    912864963 -48 27034371137470464;29934408257087 -51 27034371135406080;-2864871775099 -48 270343\
    71135377408;9722927398879 -49 27034371135373824;10284310413501 -50 27034371135373376;234203306\
    489 -48 27034371135373320;7948449430675 -50 27034371135373313;13794793894759 -48 2703437113537\
    3312;11770023428365 -51 27034360821580288;22833446649785 -51 27034360821579840;3548167376439 -\
    48 27034360821579777;136193216768435 -51 27034360821579776;-13976955964637 -50 270343608132239\
    36;10666472321385 -49 27034360813195264;9090963454883 -51 27034360813191680;-10895158681879 -5\
    0 27034360813191232;-2004001179143 -48 27034360813191176;5975866000497 -48 27034360813191169;1\
    38535161996879 -51 27034360813191168;1003511027211 -47 27034360553177088;-157106449525 -49 270\
    34360553148416;25731865436341 -51 27034360553144832;-3082668229995 -48 27034360553144384;-1356\
    781217415 -47 27034360553144328;-31814752539575 -51 27034360553144321;-21904827908897 -49 2703\
    4360553144320;-13177895421267 -50 27034360548950528;-18183795987287 -51 27034360548950080;1657\
    3945949993 -50 27034360548950017;41789792113037 -51 27034360548950016;-3251077199885 -51 27034\
    360544788480;26984731953615 -51 27034360544759808;-21568197821623 -51 27034360544756224;969097\
    4254841 -49 27034360544755776;796453626711 -50 27034360544755720;-6712325789691 -51 2703436054\
    4755713;-103403607002509 -51 27034360544755712;700006705963 -48 27034360536399872;-59339237725\
    19 -51 27034360536371200;19463505583793 -51 27034360536367616"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "16160937598161 -51 2703436053636\
    7168;-1432552686503 -49 27034360536367112;3226487204685 -51 27034360536367105;15904792769087 -\
    50 27034360536367104;364372634397 -46 27034360418959360;7987585531671 -51 27034360418930688;-1\
    121402348899 -50 27034360418927104;11125176590863 -51 27034360418926656;-4222792517771 -51 270\
    34360418926600;-4579830058821 -48 27034360418926593;-30892401268303 -50 27034360418926592;-108\
    58987871325 -49 27034360414765056;-8783828673113 -50 27034360414736384;2720499345841 -49 27034\
    360414732800;20966286186963 -50 27034360414732352;-118190491115967 -51 27034360414732296;-7910\
    5893043517 -51 27034360414732289;7167051014441 -48 27034360414732288;11216803710493 -49 270343\
    60410570752;8466401108495 -51 27034360410542080;-14974027013977 -51 27034360410538496;42970660\
    318207 -51 27034360410538048;-19301589398859 -51 27034360410537992;3927849710885 -51 270343604\
    10537985;-14792702956825 -49 27034360410537984"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength28 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows.length = 512
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14006).take 440) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows).drop
        182).take 440 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 182 440 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice003.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 1398).take 177) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice003.rows).drop
        374).take 177 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 374 177
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 617
    (certificateNumeral% "243163301610284155980791782822371975778219899525822651459593859675646\
    7427660879768342440747775117819833697161930225742018757125498468166233063702223416382266\
    8586699896684241084918968779433065488003699991515516626457962998698815329031368766943616\
    774114815047552435534507712695059767867229047843082152347443794")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14006).take 440)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 1398).take 177) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5127866837917 -50 27034360404247040;-5578\
    104786095 -48 27034360404246592;-97189417457735 -51 27034360404246529;23573685994779 -51 27034\
    360404246528;4752100889683 -50 27034360402182144;8335775846889 -51 27034360402153472;-10541267\
    615191 -51 27034360402149888;35022952264595 -51 27034360402149440;-1115266533407 -49 270343604\
    02149384;13970436613871 -51 27034360402149377;-47955990008491 -51 27034360402149376;-162527718\
    19459 -51 27034360397987840;7936815014961 -50 27034360397959168;18765384892101 -51 27034360397\
    955136;6298873713049 -49 27034360397955080;3649247481999 -49 27034360397955073;27375790364523 \
    -51 27034360397955072;5431327207703 -49 27034360343461888;564965552015 -47 27034360343433216;-\
    3305141804855 -49 27034360343429632;-532098706141 -48 27034360343429184;-338597344607 -47 2703\
    4360343429128;-8255346272587 -49 27034360343429121;-4190812113401 -50 27034360343429120;-41528\
    33907539 -50 27034360335073280;3423429041769 -51 27034360335044608;-5530716418045 -50 27034360\
    335041024;-4850999769745 -50 27034360335040576;-4233143328577 -51 27034360335040520;-105064216\
    9551 -49 27034360335040513;1187735093897 -48 27034360335040512;7112312915737 -50 2703436033087\
    8976;4545533565945 -51 27034360330850304;6111662846595 -50 27034360330846720;21703428795877 -5\
    0 27034360330846272;-63927979689157 -51 27034360330846216;1696380452915 -47 27034360330846209;\
    29635317097197 -51 27034360330846208;-7740214775015 -50 27034360328749568;-15361197858081 -51 \
    27034360328749120;43631322620541 -51 27034360328749057;38358020185069 -51 27034360284741632;-4\
    7936578695495 -51 27034360284712960;-929170188797 -46 27034360284709376;5220635004059 -51 2703\
    4360284708928;6747223270977 -51 27034360284708872;15752095678677 -51 27034360284708865;-107368\
    814914837 -51 27034360284708864;3042106284959 -49 27034360280547328;-4253625554309 -48 2703436\
    0280518656;9544033014151 -50 27034360280515072;-1807377440307 -50 27034360280514624;-210137013\
    57473 -50 27034360280514568;6384180830271 -51 27034360280514561;76668901272999 -51 27034360280\
    514560;2146701609647 -50 27034360278417920;25702710924039 -51 27034360278417472;-361867018694\
    7 -48 27034360278417409;7333236967851 -50 27034360278417408;1129176168769 -48 2703436027635302\
    4;-40523022075607 -51 27034360276324352;-11216567510215 -51 27034360276320768;15038086265821 -\
    51 27034360276320320;-8057667169779 -49 27034360276320264;-5773289573665 -48 27034360276320257;\
    -38548113478413 -50 27034360276320256;-1948367559765 -49 27034360270061568;4951496528579 -49 \
    27034360270032896;62330749598917 -51 27034360270029312;2209245808449 -50 27034360270028864;-15\
    96883878623 -50 27034360270028808;-18201251298979 -51 27034360270028801;21010064170167 -49 270\
    34360270028800;11762406374605 -51 27034360267964416;-5000893176723 -49 27034360267935744;-2659\
    7590445223 -51 27034360267932160;23355615249623 -51 27034360267931712;-18915450767273 -51 2703\
    4360267931656;12324024652145 -50 27034360267931649;-8830994275359 -49 27034360267931648;-15468\
    445904699 -51 27034360263770112;-10485137349977 -49 27034360263741440;-7180795055857 -51 27034\
    360263737856;15001815606691 -50 27034360263737408;-69714160755589 -51 27034360263737352;-36773\
    78805299 -50 27034360263737345;-1771164876009 -48 27034360263737344;2578562425559 -50 27034360\
    261672960;-19399427763685 -51 27034360261644288;5788167839247 -51 27034360261640704;-241911309\
    93029 -51 27034360261640256;-25746409294795 -51 27034360261640200;5477077489163 -49 2703436026\
    1640193;5605686753483 -50 27034360261640192;543034815607 -51 27034360259575808;-2254507146040\
    9 -51 27034360259547136;-1054424330761 -49 27034360259543552;-12324178750855 -51 2703436025954\
    3104;-13018614318847 -50 27034360259543048;44174626425771 -51 27034360259543041;-6873112921062\
    9 -51 27034360259543040;-42359433399647 -51 27034356258177536;-731543074533 -49 27034356258177\
    088;227710055707 -46 27034356258177025;-22567957987543 -48 27034356258177024;13358614194319 -5\
    0 27034356253983232;16162601180921 -50 27034356253982784;-25472297624981 -51 27034356253982721;\
    120188721284443 -51 27034356253982720;-20919955214825 -51 27034356249792512;16543293790433 -4\
    9 27034356249788480;-53266849915173 -51 27034356249788424;-81055849554747 -51 2703435624978841\
    7;-41867582643647 -51 27034356249788416;12091899859251 -50 27034356241432576;12343222527029 -5\
    1 27034356241403904;824243828883 -47 27034356241400320;8571451186581 -50 27034356241399872;-41\
    597612194589 -50 27034356241399816;41241722465821 -51 27034356241399809;176531841102797 -51 27\
    034356241399808;40879856926765 -51 27034356115603456;-1172626415029 -48 27034356115574784;-769\
    2378384179 -51 27034356115571200;17302010289345 -50 27034356115570752;-1711643925557 -49 27034\
    356115570696;-52912125314275 -51 27034356115570689;-52389458501289 -51 27034356115570688;16780\
    82788841 -49 27034356109279296;-2278664843147 -48 27034356109279233;3576886195437 -48 27034356\
    109279232;-18961286929845 -51 27034356107214848;-35866716184831 -51 27034356107186176;-3027348\
    0706225 -51 27034356107182592;7825859164349 -51 27034356107182144;39391592143925 -51 270343561\
    07182088;8499179283905 -51 27034356107182081;-17656555543987 -51 27034356107182080;70526741209\
    71 -51 27034356102988288;-10400853333949 -50 27034356102987840;9268964506213 -51 2703435610298\
    7777;-6595402505067 -50 27034356102987776;19747884140529 -50 27034355985580032;8706109879211 -\
    51 27034355985551360;27656822617509 -51 27034355985547776;4926980107611 -51 27034355985547328;\
    10781943730309 -51 27034355985547272;-16040210686087 -49 27034355985547265;-54210893043 -51 27\
    034355985547264;2694446790315 -51 27034355983450176;-16991411320011 -51 27034355983450113;-459\
    8896007495 -49 27034355983450112;7676458827847 -50 27034355972997120;6495983669989 -51 2703435\
    5972968448;31484645989165 -51 27034355972964864;19961140356605 -51 27034355972964416;715619523\
    26445 -51 27034355972964360;795770440879 -48 27034355972964353;33865714757541 -51 270343559729\
    64352;-2033613357659 -48 27034355968802816;30869517193729 -51 27034355968774144;7903853405851 \
    -51 27034355968770560;9419346485493 -51 27034355968770112;2321791559521 -51 27034355968770056;\
    17591609509 -42 27034355968770049;-64839677512831 -51 27034355968770048;-4268589973659 -50 270\
    34355964579840;-6247437282729 -50 27034355964575808;-5415708368039 -51 27034355964575752;-5404\
    080431223 -51 27034355964575745;-18801628330079 -51 27034355964575744;8990191066301 -50 270342\
    92236353536;-743074339339 -48 27034292236320832;-635267864263 -50 27034292236320776;-600879698\
    1869 -50 27034292236320769;-10197381109783 -49 27034292236320768;56498872632839 -52 2703429223\
    2159232;-680256360277 -48 27034292232126976;106087726906453 -52 27034292232126472;-16662165747\
    89 -50 27034292232126465;-3932369983835 -49 27034292232126464;7189710135409 -50 27034292165050\
    368;8325750959179 -51 27034292165018112;4650703349219 -50 27034292165017608;6610635214361 -51 \
    27034292165017601;11991742575497 -51 27034292165017600;25324916822703 -52 27034292162953216;19\
    526413846289 -51 27034292162920456;2929473681423 -48 27034292097941504;-14885353127311 -50 270\
    34292097909248;14605213591917 -51 27034292097908800;-3335430623673 -48 27034292097908744;-1581\
    980375553 -50 27034292097908737;-25114524011569 -49 27034292097908736;-156012112597 -46 270342\
    92095844352;2745724008755 -51 27034292095811648;1734415038451 -50 27034292095811592;8517347126\
    927 -50 27034292095811585;9768662108293 -50 27034292095811584;-609572060673 -50 27034292093747\
    200;-371668809155 -50 27034292093714496;-11999368347361 -51 27034292093714440;-24755243650197 \
    -51 27034292093714433;-42706296203633 -51 27034292093714432;-3306468250227 -48 270342916323737\
    60;594708221509 -51 27034291632341504;3378656386523 -51 27034291632341056;22743440121829 -51 2\
    7034291632341000;-11620186068407 -51 27034291632340993;4601389127861 -50 27034291632340992;-21\
    845973551511 -51 27034291628179456;-661830912383 -47 27034291628147200;62876386347933 -51 2703\
    4291628146696;-717876916103 -48 27034291628146689;1352390348779 -50 27034291628146688;75674456\
    43949 -51 27034291626082304;-609539823963 -50 27034291626050048;744703650509 -45 2703429162604\
    9544;2184955820977 -50 27034291626049537;-26584854836153 -51 27034291626049536;-2111723686518\
    5 -51 27034291623985152;978460529637 -49 27034291623952896;11797425106905 -51 2703429162395244\
    8;-2369632706419 -49 27034291623952392;-7336582267727 -51 27034291623952385;13294307930851 -4\
    9 27034291623952384;1090418348901 -47 27034291611402240;-6838479367641 -51 27034291611369536;3\
    0618080979569 -51 27034291611369480;11058947018715 -51 27034291611369473;-2656804369779 -48 27\
    034291611369472;104102664238803 -52 27034291609305088;-298660548491 -50 27034291609272832;2569\
    75085171295 -52 27034291609272328;-3703566892621 -50 27034291609272321;-31244239165 -41 270342\
    91609272320;1298340850385 -50 27034291561070592;14026078756029 -50 27034291561041920;-15054435\
    23 -47 27034291561038336;-8308132081493 -51 27034291561037888;57439830254171 -51 2703429156103\
    7832;-16904225625025 -51 27034291561037825;127244928592649 -51 27034291561037824;652488531106\
    9 -50 27034291558973440;-1402053098723 -51 27034291558944768;-1182582069351 -47 27034291558940\
    736;1314517174667 -51 27034291558940680;-1447632788009 -49 27034291558940673;2489355712857 -5\
    0 27034291558940672;14733503596313 -51 27034291556876288;-6211262814313 -50 27034291556847616;\
    19011799415757 -51 27034291556843584;-46699012859215 -51 27034291556843528;1726367840257 -50 2\
    7034291556843521;10410538317453 -47 27034291556843520;-34068994885191 -52 27034291548487680;-3\
    140560971891 -49 27034291548454976;61474951738111 -52 27034291548454920;-1282040679377 -51 270\
    34291548454913;11064162900549 -51 27034291548454912;-1543415539907 -49 27034291542196224;13598\
    952167579 -50 27034291542167552;-5290549024071 -51 27034291542163968;-8940388213621 -50 270342\
    91542163520;-15299431351627 -51 27034291542163464;-10332642048459 -50 27034291542163457;-73368\
    01779745 -51 27034291542163456;5231155607079 -49 27034291540099072;9284157824761 -50 270342915\
    40070400;-2965406946035 -50 27034291540066368;-14742170207199 -50 27034291540066312;7703005052\
    197 -51 27034291540066305;71227975921021 -51 27034291540066304;-7891972703257 -51 270342835121\
    68960;-372859007077 -49 27034283512168449;-965708255169 -49 27034283512168448;-978188809387 -5\
    0 27034283503812608;-3104200096209 -51 27034283503780352;1759183318617 -49 27034283503779848;1\
    9204510806907 -51 27034283503779841;12508289871859 -51 27034283503779840;10849493837239 -50 27\
    034283034050560;1801855446479 -47 27034283034018304;-2180545639341 -50 27034283034017800;-2391\
    7180740529 -51 27034283034017793;-41639415189083 -51 27034283034017792;-2459430596601 -49 2703\
    4283019338240;3514318233927 -50 27034283019337729;-3454383767839 -51 27034283019337728;7730382\
    6005 -48 27034282975330304;-1167361608459 -48 27034282975301632;-8633406197515 -51 27034282975\
    298048;-11197102788827 -51 27034282975297544;-2711272076365 -49 27034282975297537;158206672799\
    7 -49 27034282975297536;-1269824579625 -47 27034282969006592;-37423886180565 -51 2703428296900\
    6144;9108991984875 -50 27034282969006081;201529822241449 -51 27034282969006080;7238373835903 -\
    50 27034282966941696;7870962474907 -51 27034282966913024;-10263644637079 -51 27034282966909440;\
    4047935607913 -51 27034282966908936;-16244604795925 -51 27034282966908929;-52531671794359 -5\
    1 27034282966908928;-4573574544781 -50 27034282958553088;1825314044475 -50 27034282958520832;-\
    3543344139477 -49 27034282958520328;-19171686184091 -51 27034282958520321;-893314350011 -50 27\
    034282958520320;-2783605719729 -51 27034282952261632;27848383891257 -51 27034282952232960;-495\
    0959166147 -50 27034282952229376;-24141994047045 -49 27034282952228872;9313560091903 -51 27034\
    282952228865;-5263029667223 -49 27034282952228864;8153354632857 -51 27034282950164480;23919293\
    224577 -51 27034282950135808;-36939113938261 -51 27034282950132224;-214530272053 -51 270342829\
    50131720;24288040472331 -51 27034282950131713;124100419558013 -51 27034282950131712;-481785274\
    811 -47 27034223311355904;-16369238544331 -51 27034223311323144;6151933646993 -49 270342233050\
    64448;1434606301215 -47 27034223305031688;-11414742357473 -51 27034223181332480;-2213317546685\
    9 -50 27034223181299720;16300999969289 -51 27034223170846720;-3229408812771 -48 27034223170813\
    960;1229873398741 -49 27034223168749568;2813783774997 -50 27034223168716808;3873958373767 -51 \
    27034223166652416;-156368459913 -47 27034223166619656;-12929395533551 -51 27034223103737856;56\
    65355624159 -51 27034223103705096;853153311983 -47 27034223099543552;-2285344728717 -50 270342\
    23099510792;-30638158539227 -51 27034222841593856;-53881349251901 -50 27034222841561096;164152\
    75237851 -51 27034222839496704;-16356556532229 -49 27034222839463944;-34106940057965 -51 27034\
    222835302400;16124876128163 -51 27034222835269640;340886174333 -51 27034222831108096;242461168\
    165 -44 27034222831075336;9397469654631 -51 27034222829010944;1287883823113 -48 27034222828978\
    184;29446254783995 -51 27034222822719488;-33194884507239 -51 27034222822686728;5931438179153 -\
    51 27034222820622336;13201117039613 -50 27034222820589576;-14260021661 -50 27034215061159936;1\
    950725790147 -51 27034215061127680;-4469382253671 -51 27034215061127176;-10277388972641 -51 27\
    034215061127169;-9912695352029 -51 27034215061127168;-18813268736743 -50 27034214658506752;-27\
    199391230897 -51 27034214658478080;8737772535531 -51 27034214658474496;-14469568831083 -50 270\
    34214658474048;13654572300861 -51 27034214658473992;6755821455305 -49 27034214658473985;858953\
    332983 -45 27034214658473984;-38410008659913 -51 27034214654312448;3034242647857 -51 270342146\
    54280192;4463712143935 -48 27034214654279688;-834532671225 -46 27034214654279681;-284328820266\
    541 -51 27034214654279680;16462197767851 -51 27034214652215296;4146230637191 -50 2703421465218\
    3040;51650357155377 -51 27034214652182592;-53975900544213 -51 27034214652182536;4731305641296\
    9 -51 27034214652182529;-125357901057053 -51 27034214652182528;10185639902455 -50 270342146480\
    20992;343519708241 -50 27034214647992320;11328136464391 -51 27034214647988232;-10566673596009 \
    -51 27034214647988225;34095242104177 -50 27034214647988224;28696956347023 -51 2703421464592384\
    0;29178868913097 -51 27034214645895168;19862384657133 -51 27034214645891136;-11858391265261 -5\
    1 27034214645891080;-8043508663845 -50 27034214645891073;41579837202943 -50 27034214645891072;\
    -238999079311 -49 27034214591397888;-2005469969059 -48 27034214591365632;-999175477479 -50 270\
    34214591365128;-8147224880835 -51 27034214591365121;-4987425758493 -51 27034214591365120;-4814\
    107863481 -50 27034214578814976;805952132713 -51 27034214578786304;-8446073039535 -49 27034214\
    578782272;20212018651947 -51 27034214578782216;-17441147260795 -51 27034214578782209;408207302\
    77875 -50 27034214578782208;111324737203 -49 27034214576717824;45505334725 -50 270342145766850\
    64;5052047735191 -49 27034214524289024;2838005568327 -50 27034214524256768;8496859167019 -51 2\
    7034214524256264;9612612250409 -51 27034214524256257;-17833928113295 -51 27034214524256256;-37\
    459103006725 -51 27034214511706112;3027787487901 -51 27034214511677440;9119257238759 -51 27034\
    214511673856;31432708865953 -51 27034214511673408;-56011191440225 -51 27034214511673352;-17282\
    85347765 -50 27034214511673345;53688757962955 -49 27034214511673344;-7754474252805 -50 2703421\
    4509608960;10389407064849 -51 27034214509576704;922821381863 -49 27034214509576200;-7534871271\
    559 -51 27034214509576193;-1694421020231 -51 27034214509576192;1219645507707 -48 2703421450751\
    1808;-1544399581005 -48 27034214507479552;-7495547614843 -51 27034214507479048;5890279610597 -\
    51 27034214507479041;10345952347997 -50 27034214507479040;-11813037732117 -51 2703421425585356\
    8;-1559378668691 -50 27034214255824896;-2004629350699 -50 27034214255821312;-46673294324675 -5\
    1 27034214255820808;1060891976849 -51 27034214255820801;1802087876769 -49 27034214255820800;28\
    000151673699 -51 27034214249562112;8263087998603 -51 27034214249533440;4223296893669 -51 27034\
    214249529856;15969593680859 -50 27034214249529408;14826353746001 -51 27034214249529352;-665753\
    6060407 -50 27034214249529345;21739225482913 -51 27034214249529344;5480082009609 -51 270342142\
    43270656;16424341694609 -51 27034214243241984;2704663289479 -51 27034214243237952;301953409944\
    1 -48 27034214243237896;-21581580299817 -51 27034214243237889;4872060413515 -49 27034214243237\
    888;665901621891 -50 27034214241173504;1739638966083 -51 27034214241144832;-5971121508957 -50 \
    27034214241140744;-16613002425 -47 27034214241140737;-15658880797733 -50 27034214241140736;105\
    9672667423 -49 27034214239076352;13200684513701 -51 27034214239047680;-2819250177289 -50 27034\
    214239044096;-414021291647 -46 27034214239043592;12714372519079 -51 27034214239043585;-1701442\
    2997547 -51 27034214239043584;4301396713593 -51 27034214232784896;-80131939877 -47 27034214232\
    752640;-33786200257903 -51 27034214232752136;-1874300708845 -50 27034214232752129;-83287327828\
    25 -50 27034214232752128;-10226496919 -49 27034214230687744;-3341453532057 -51 270342142306590\
    72;-1969135473619 -49 27034214230654984;-3858947084905 -51 27034214230654977;-4987216150899 -5\
    0 27034214230654976;16606139330805 -51 27034210560671744;18931827862605 -51 27034210560643072;\
    -2966096919565 -48 27034210560639488;-2550340314363 -50 27034210560638984;-16251405301245 -51 \
    27034210560638977;-4218711196071 -48 27034210560638976;-1326600468959 -48 27034210558574592;-5\
    870859970933 -50 27034210558545920;6251009428107 -51 27034210558541888;3327279876447 -49 27034\
    210558541825;32573351921009 -51 27034210558541824;-2917510378307 -51 27034210296430592;9343857\
    8851 -48 27034210296401920;-26731322259153 -51 27034210296398336;-307857989117 -48 27034210296\
    397832;-22818684685111 -51 27034210296397825;155957886097 -51 27034210296397824;1578663180049\
    1 -50 27034210290139136;3967093256085 -49 27034210290110464;1211963951923 -48 2703421029010688\
    0;-8504828240665 -49 27034210290106432;-1528572438847 -50 27034210290106376;18158901024641 -5\
    0 27034210290106369;-19851739826853 -51 27034210290106368;-290518003963 -45 27034210283847680"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "\
    -3821024337197 -51 27034210283819008;6723890751985 -51 27034210283814976;10343019883611 -50 27\
    034210283814920;-37131998922083 -50 27034210283814913;116224715982327 -51 27034210283814912;32\
    88612806841 -51 27034210281750528;203790796837 -48 27034210281721856;39382161706251 -51 270342\
    10281718272;-7083362835185 -49 27034210281717768;32370398821699 -51 27034210281717761;17899992\
    360431 -49 27034210281717760;-1344869299527 -47 27034210223030272;22540691186687 -51 270342102\
    23001600;-28160867947341 -51 27034210222997568;-3313950191317 -49 27034210222997512;-138236237\
    41497 -51 27034210222997505;-72558260759039 -50 27034210222997504;-6048455503151 -51 270342102\
    14641664;809201696089 -48 27034210214612992;13766193741451 -51 27034210214609408;-329817318842\
    9 -51 27034210214608904;-13153351384999 -50 27034210214608897;176140777285699 -51 270342102146\
    08896;-4194264604433 -51 27034210212544512;776478572767 -51 27034210212515840;5677942533269 -5\
    1 27034210212511752"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength29 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows.length = 512
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14446).take 468) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows).drop
        110).take 468 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 110 468 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 1575).take 171) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice003.rows).drop
        39).take 171 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 39 171 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 639
    (certificateNumeral% "117830919561765161974297941104398313718352590015976669626998458577489\
    8537721733369346750659399358127551380996378403404645994942741137608958194161773746479013\
    1425921444020650788421921821238212940015091573639233878611240156552790293964763469218153\
    74786833515454159873516539386410")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14446).take 468)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 1575).take 171) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1409396295095 -50 27034210212511745;-292\
    97406923691 -51 27034210212511744;1310993498253 -51 27034209954594816;-1022402793437 -48 27034\
    209954566144;2477866155281 -50 27034209954562112;-11053576466399 -50 27034209954562056;-270961\
    54728813 -51 27034209954562049;48604320477187 -51 27034209954562048;-484036066427 -49 27034209\
    946206208;-52970439489419 -51 27034209946177536;-8803411639861 -50 27034209946173952;-19854036\
    37623 -49 27034209946173448;-6968355105355 -49 27034209946173441;60126483482229 -49 2703420994\
    6173440;-21487756563081 -51 27034209944109056;-3384163471933 -48 27034209944080384;93651442697\
    31 -51 27034209944076296;-8708659380899 -51 27034209944076289;-84196574191455 -51 270342099440\
    76288;-7346658614287 -50 27034209935720448;-631074622077 -50 27034209935691776;-1920249493768\
    5 -50 27034209935687688;4371881048415 -49 27034209935687681;-808448080725 -45 2703420993568768\
    0;-38720120797519 -51 27030391858659336;-8972682099491 -51 27030391858659329;9980953025743 -5\
    0 27030391856562240;-7553867240479 -51 27030391856562177;2618501657741 -50 27030391850270728;1\
    046270855403 -48 27030391850270721;-21953335898259 -51 27030391848173632;1211350263125 -50 270\
    30391848173569;13259729132063 -51 27030391728635968;-2771346544901 -49 27030391728635905;17326\
    443125925 -51 27030391713955904;-10315849776083 -51 27030391713955841;20054294166741 -51 27030\
    391711858689;6443829139669 -50 27030391709761537;-501669259111 -46 27030323413910016;-10237599\
    35591 -51 27030323413909512;-3543478312661 -51 27030323413909505;-5672002130575 -51 2703032341\
    1812864;12227816778381 -51 27030323411812416;280407760985 -47 27030323411812353;6014041631472\
    1 -52 27030323407622144;64018651880165 -51 27030323407618560;-1121697080151 -48 27030323407618\
    056;10499250427633 -51 27030323407618049;74826112931193 -52 27030323405524992;74099389896877 -\
    52 27030323405521408;-9790545900005 -51 27030323405520960;7544235641453 -50 27030323405520897;\
    3791017395545 -51 27030323139186688;-8167347693371 -49 27030323139183104;-12589480311829 -50 2\
    7030323139182656;-10245693091685 -49 27030323139182600;-3078731778371 -49 27030323139182593;65\
    37445102099 -50 27030323137089536;14760543167689 -51 27030323137085952;-3038971256775 -51 2703\
    0323137085504;-4893751251197 -48 27030323137085441;72180459699871 -52 27030323130794496;845977\
    9044521 -51 27030323130793992;-9179151279895 -51 27030323130793985;61853427895995 -51 27030323\
    128697344;-8699714144651 -50 27030323128696896;-162358272695 -51 27030323128696833;-6139432123\
    483 -51 27030323009163264;-4079361482721 -50 27030323009159680;34738333598965 -51 270303230091\
    59232;-13262753192717 -49 27030323009159169;-894058544333 -50 27030323002871808;2101684942090\
    5 -51 27030323002868224;13147316674813 -51 27030323002867776;49926775675781 -51 27030323002867\
    713;-7893706206161 -50 27030322994483200;-9560816338169 -50 27030322994479616;344294222019 -4\
    9 27030322994479168;13854026587795 -50 27030322994479105;-4978335505965 -50 27030322992382464;\
    7989018730761 -50 27030322992381953;7906585531639 -49 27030322990288896;101402931149349 -52 27\
    030322990285312;5619231394821 -51 27030322990284801;-2157451066469 -50 27030318850506816;-5648\
    535347869 -51 27030318850506760;-9945740675769 -51 27030318850506753;5041464606979 -50 2703031\
    8848409664;-5045856652515 -49 27030318848409601;-23938191243495 -51 27030318844215304;-4707322\
    274893 -50 27030318844215297;-397528171143 -49 27030318842118208;-1295942495807 -48 2703031884\
    2118145;-39077109237817 -51 27030318835826696;5318322657791 -50 27030318835826689;139288749346\
    1 -48 27030318833729600;946495995539 -51 27030318833729537;-282481814765 -48 27030318714191936;\
    -909539213267 -50 27030318714191873;-7023938887781 -51 27030318699511872;-5691824712393 -49 2\
    7030318699511809;-3723014457079 -51 27030318695317505;39531373594331 -52 27025994288202240;208\
    95497571527 -51 27025994288201736;3012286724671 -48 27025994288201729;-6879142905087 -49 27025\
    994286104640;34632231405 -48 27025994286104584;-678699143969 -48 27025993950560768;-4313372489\
    8215 -51 27025993950560320;-35688545818589 -50 27025993950560264;4887698795101 -49 27025993950\
    560257;4911250870257 -51 27025993948463616;-2164564358693 -50 27025993948463112;465473143919 -\
    50 27025993948463105;63382316208199 -52 27025993940075008;-10860112330319 -51 2702599394007450\
    4;40023753751641 -51 27025993940074497;-1451215601071 -50 27025993818440192;-25753355868925 -5\
    1 27025993818439744;-9462614453275 -50 27025993818439688;3212800651209 -50 27025993818439681;-\
    34446554340737 -51 27025993816342592;-6071542564543 -51 27025993816342536;-4379178331737 -48 2\
    7025993816342529;-9122184152617 -51 27025993814245888;-47107853306149 -51 27025993814245440;-1\
    9737782019431 -50 27025993814245384;1668560081903 -48 27025993814245377;870349557355 -51 27025\
    993812148736;-5618497849541 -49 27025993812148232;-6924270006569 -50 27025993812148225;3040456\
    37085 -45 27025993810051136;-7193397137979 -51 27025993810051080;3868610415817 -51 27025993810\
    051073;7974070901619 -51 27025993805857280;9217024692117 -51 27025993805856832;39631757897159 \
    -51 27025993805856776;-8045865000243 -50 27025993805856769;23697168719945 -50 2702599380376012\
    8;-13029141746281 -50 27025993803759624;366718685533 -45 27025993803759617;-51471970928117 -5\
    1 27025993801662528;-5208583950675 -51 27025993801662472;-943952328233 -49 27025993801662465;5\
    946618574035 -50 27025993749234176;-21473950274881 -51 27025993749233728;-24312381217401 -50 2\
    7025993749233672;26962411236443 -51 27025993749233665;3857696822147 -50 27025993747137024;-936\
    0346917259 -48 27025993747136520;18034549090421 -51 27025993747136513;3054876583403 -50 270259\
    93742942720;-4750668957 -43 27025993742942272;-35799591922439 -51 27025993742942216;-687331149\
    54761 -51 27025993742942209;859128913113 -49 27025993740845568;-852407871689 -51 2702599374084\
    5064;-4423854134891 -50 27025993740845057;-1159749377689 -48 27025993738748416;-5481960949339 \
    -50 27025993738747912;2028344212043 -50 27025993738747905;-14872699362233 -51 2702599373455411\
    2;-21983166923209 -51 27025993734553664;27194528395267 -51 27025993734553608;7911904304463 -4\
    9 27025993734553601;4515152135101 -48 27025993732456960;487187529631 -48 27025993732456456;111\
    577425096539 -52 27025993732456449;1371891783863 -50 27025993682125312;36063020094207 -51 2702\
    5993682124864;-7353257335631 -50 27025993682124808;111717757661 -47 27025993682124801;-2686364\
    2150133 -51 27025993671639552;58991151264161 -51 27025993671639048;10355268401347 -51 27025993\
    671639041;2221801589399 -48 27025993667445248;13391209919989 -51 27025993667444800;-1191539652\
    571 -50 27025993667444744;11994474107001 -51 27025993667444737;2632737623369 -51 2702599366534\
    8096;17433241362923 -50 27025993665347592;-1294729150809 -51 27025993665347585;4379470639869 -\
    48 27025993663250944;11262996780233 -50 27025993663250440;17969026386453 -52 27025993663250433;\
    -4507060002895 -51 27025992140722176;9248402928105 -50 27025992140718088;8336570645711 -50 27\
    025992138625024;586524907545 -47 27025992138620992;3587294664791 -48 27025992138620936;-408293\
    1087527 -51 27025991803109376;-1143794887933 -51 27025991803080704;-13362418898561 -51 2702599\
    1803076672;-35506452994361 -51 27025991803076616;5145352273271 -50 27025991670988800;-39523884\
    244079 -51 27025991670960128;-36301995384695 -51 27025991670956096;-36037359307763 -51 2702599\
    1670956040;-14980853553119 -51 27025991668891648;-15590297669935 -50 27025991668862976;-154516\
    1181713 -47 27025991668858944;13042149051313 -51 27025991668858888;20092314495585 -51 27025991\
    666794496;13543359224321 -51 27025991666765824;10916666260377 -51 27025991666761792;-115667416\
    30217 -51 27025991666761736;-81076454529 -49 27025991664668672;21759216855403 -51 270259916646\
    64584;-4217620105901 -50 27025991662571520;-3984379900769 -50 27025991662567488;-457794956524\
    5 -51 27025991662567432;999041418813 -51 27025991658405888;4378420279005 -48 27025991658377216;\
    11415700417099 -51 27025991658373184;17436439146669 -51 27025991658373128;-3830845279385 -50 \
    27025991656308736;3105650942663 -48 27025991656280064;-21273169558023 -51 27025991656275976;38\
    48569966217 -50 27025991654211584;2153174842971 -51 27025991654182912;-10758040154981 -51 2702\
    5991654178880;-4539333289429 -51 27025991654178824;-768708165903 -50 27025991601782784;5166206\
    510437 -51 27025991601754112;-36726061530397 -51 27025991601750080;-11854290453051 -51 2702599\
    1601750024;5154753755341 -50 27025991599685632;-2588810248013 -50 27025991599656960;-474035967\
    95355 -51 27025991599652872;8671262268681 -49 27025991595491328;7703249758385 -51 270259915954\
    62656;2843559188905 -50 27025991595458624;-16072540753271 -51 27025991595458568;-362053886990\
    1 -50 27025991593365504;-2003187494599 -49 27025991593361416;13263923835507 -50 27025991591297\
    024;11751986123303 -50 27025991591268352;48966604677593 -51 27025991591264264;24909705413673 -\
    51 27025991587102720;-22355371518907 -50 27025991587074048;-19064198025295 -51 270259915870700\
    16;-136234054573 -46 27025991587069960;-4723214944181 -50 27025991585005568;777778879569 -51 2\
    7025991584976896;-193464689835 -46 27025991584972808;-4754191396661 -50 27025925568729088;2159\
    926798453 -51 27025925568725504;-22002416021831 -50 27025925568725000;201450032485 -50 2702592\
    5566631936;-305495055349 -51 27025925566628352;5193176259459 -50 27025925566627904;30014783248\
    31 -51 27025925566627848;9001940951195 -51 27025925499523072;3146793748951 -50 270259254995194\
    88;21289877774707 -51 27025925499519040;-3543478312661 -51 27025925499518984;4494969903693 -5\
    1 27025925499518977;13027883642033 -51 27025925497421832;57372972391 -44 27025925497421825;-42\
    38859865391 -51 27025925367402496;-343684881519 -47 27025925367398912;5909708055135 -51 270259\
    25367398464;-11351388977715 -51 27025925367398408;-7453425135365 -51 27025925367398401;3899833\
    9748717 -51 27025925365305344;1006565077849 -48 27025925365301760;-1512862033501 -51 270259253\
    65301312;3063413818089 -48 27025925365301256;-1762114678177 -48 27025925365301249;190788652244\
    7 -49 27025925363208192;13040808168847 -51 27025925363204608;2104371450823 -49 270259253632041\
    60;6738771987929 -51 27025925363204104;-2198935171837 -47 27025925363204097;15411909183491 -5\
    1 27025925361111040;2917676678961 -50 27025925361107456;-1130604551329 -46 27025925361106952;3\
    9029937602907 -51 27025925361106945;15367593477705 -51 27025925359013888;372534671425 -47 2702\
    5925359010304;-22677170836671 -51 27025925359009856;7544235641453 -50 27025925359009800;373471\
    2574133 -48 27025925359009793;10135660907791 -51 27025925231087616;-1635103442181 -51 27025925\
    231084032;-8247405488753 -51 27025925231083584;-38987077768047 -51 27025925231083528;254340572\
    9723 -50 27025925231083521;-18333532597521 -51 27025925228986376;8063794464821 -51 27025925228\
    986369;3448762367519 -49 27025925224796160;-2064306268925 -47 27025925224792576;-1211005167656\
    7 -50 27025925224792128;-29602535825519 -50 27025925224792072;-8594292918619 -51 2702592522479\
    2065;34963331697911 -51 27025925220597768;-695186563519 -48 27025925220597761;-36775735272223 \
    -51 27025925098967040;-3355459808191 -50 27025925098963456;-728292115699 -51 27025925098963008;\
    -10014126225007 -51 27025925098962952;9895155001179 -51 27025925098962945;-5171528842343 -50 \
    27025925096869888;6579483852437 -49 27025925096866304;19355031317151 -51 27025925096865856;570\
    7278727787 -50 27025925096865800;-7483911243391 -51 27025925096865793;-18845048092485 -51 2702\
    5925094772736;29627474111963 -51 27025925094769152;-31264342662141 -51 27025925094768704;32985\
    276751117 -51 27025925094768648;4271183604733 -51 27025925094768641;509397191663 -49 270259250\
    92675584;-5860217492977 -51 27025925092672000;3562572139235 -49 27025925092671552;-44021131178\
    541 -51 27025925092671496;-42681203500737 -51 27025925092671489;12564594377857 -51 27025925090\
    578432;1790543169877 -51 27025925090574848;271183210811 -50 27025925090574400;-22527061187361 \
    -51 27025925090574344;-11050350471865 -50 27025925090574337;39035962841029 -51 270259250863841\
    28;6761230306605 -49 27025925086380544;-50255136794953 -51 27025925086380096;14272614756469 -5\
    0 27025925086380040;-7106808436413 -49 27025925086380033;-480425835863 -49 27025925084286976;-\
    16282491245029 -51 27025925084283392;-19084319771723 -51 27025925084282888;17219813575485 -51 \
    27025925084282881;-371083284015 -50 27025925082189824;2994037148183 -50 27025925082186240;-169\
    01375620781 -50 27025925082185792;5327573701107 -51 27025925082185736;2904263063515 -51 270259\
    25082185729;752340053987 -50 27025925029761024;43973826084329 -51 27025925029757440;1531356473\
    17 -46 27025925029756992;1535609052077 -50 27025925029756936;6156083124273 -49 270259250276638\
    72;408501134023 -50 27025925027660288;-23513574602681 -50 27025925027659784;10959100646375 -5\
    1 27025925027659777;-54354801283107 -51 27025925023469568;-29527497574071 -51 2702592502346598\
    4;12634932293491 -51 27025925023465536;-4413953187137 -48 27025925023465480;-61496651679695 -5\
    1 27025925023465473;-3425072009851 -50 27025925019275264;-536838445373 -49 27025925019271680;6\
    091891160627 -51 27025925019271176;-3930343494541 -49 27025925019271169;9101077777101 -51 2702\
    5925015080960;-3882914042641 -50 27025925015077376;-35965867755089 -51 27025925015076928;55261\
    10851373 -50 27025925015076872;15807342901917 -49 27025925015076865;3921991540593 -49 27025925\
    012983808;12129001080417 -51 27025925012980224;-9063136628901 -51 27025925012979720;-484520972\
    6995 -49 27025924962652160;-45384231936785 -51 27025924962648576;4881445620313 -50 27025924962\
    648128;-31546973296961 -51 27025924962648072;15898868569659 -51 27025924962648065;-10885743081\
    9 -46 27025924960555008;11798488142201 -50 27025924960551424;-6716195555661 -51 27025924960550\
    920;-706244667613 -50 27025924960550913;5476657147995 -49 27025924956360704;5038940636685 -50 \
    27025924956357120;15213974467067 -51 27025924956356672;39337028832995 -51 27025924956356616;97\
    52760464739 -51 27025924956356609;-15788970220645 -51 27025924952166400;152426493073 -50 27025\
    924952162816;20622117670913 -50 27025924952162312;-4699728011703 -50 27025924952162305;3764240\
    855593 -50 27025924947972096;-1470025607291 -51 27025924947968512;32868171877203 -51 270259249\
    47968064;-11001874446813 -51 27025924947968008;-6185823520091 -49 27025924947968001;4445491870\
    475 -50 27025924945874944;-717783990249 -51 27025924945871360;5431554594799 -50 27025924945870\
    856;14195432370725 -51 27025924945870849;3547574254501 -50 27025924943777792;19986293050333 -5\
    1 27025924943774208;3634211700949 -50 27025924943773704;-3950825101107 -51 27025924943773697;-\
    5334506356241 -51 27025923421241352;-15829399714489 -51 27025923419144256;-46551837401 -50 270\
    25923419144200;-7996931054979 -51 27025923219914816;-565039324397 -51 27025923219914760;-89211\
    63678887 -50 27025923217817664;10033783802101 -51 27025923217817608;-25892408497383 -51 270259\
    23083599936;-7001979776129 -49 27025923083599880;-6964852249821 -49 27025923077308480;-1469994\
    199493 -48 27025923077308424;-1431953332727 -50 27025922951479360;-3611027402567 -51 270259229\
    51479304;10264132712541 -51 27025922949382208;7066540387811 -51 27025922949382152;46468996880\
    9 -50 27025922945187904;-43712085705 -46 27025922945187848;-34723591325519 -51 270259229430907\
    52;-91290929605 -50 27025922943090696;2339089107335 -51 27025922938896448;4275587346021 -50 27\
    025922938896392;-1286685474081 -50 27025922936799240;-558117189335 -51 27025922934702144;-5003\
    72780295 -46 27025922934702088;-7811599617175 -50 27025922882273344;185403005445 -49 270259228\
    82273288;-10182915504201 -50 27025922875981888;-12598882901475 -51 27025922875981832;628804565\
    3145 -50 27025922871787528;3184916913683 -51 27025922867593280;-184127296629 -46 2702592286759\
    3224;1794857236241 -50 27025922865496072;1879085901201 -50 27025920936116288;-9945740675769 -5\
    1 27025920936116232;-2790297502609 -50 27025920936116225;-2036907413565 -49 27025920934019080;\
    11920121611175 -51 27025920934019073;12552160977279 -50 27025920925630472;-9032512629375 -51 2\
    7025920925630465;-2157451066469 -50 27025920803995712;-1200239829655 -50 27025920803995656;969\
    4357238717 -50 27025920803995649;4001262702319 -50 27025920801898560;-5045856652515 -49 270259\
    20801898504;-32849922346057 -51 27025920801898497;-5862787462005 -50 27025920799801408;-750490\
    5313409 -51 27025920799801352;29165132047571 -50 27025920799801345;-21634569627239 -51 2702592\
    0797704200;7845361783587 -51 27025920797704193;-2650865315853 -49 27025920795607104;-129594249\
    5807 -48 27025920795607048;-2906299363229 -50 27025920795607041;-24551723203629 -50 2702592079\
    1412800;5265307888957 -49 27025920791412744;-8202671144367 -50 27025920791412737;-169718881455\
    55 -50 27025920789315592;59303679307431 -51 27025920789315585;433901160977 -46 270259207872184\
    96;946495995539 -51 27025920787218440;31470162939711 -50 27025920787218433;589797075209 -51 27\
    025920667680832;-909539213267 -50 27025920667680776;1660250383691 -50 27025920667680769;444426\
    5777235 -51 27025920657195016;-10378469353767 -51 27025920657195009;-21090460849917 -51 270259\
    20653000768;-24284155901429 -51 27025920653000712;34607171626513 -51 27025920653000705;-781428\
    9883385 -51 27025920648806408;2848800342181 -51 27025920648806401;-828781197219 -51 2702571934\
    3186432;447395379917 -46 27025719343185921;5382054969811 -50 27025719338992128;-2900256123661 \
    -51 27025719338991680;2552887714959 -51 27025719338991617;-2280065884043 -50 27025719208972288;\
    -291274069175 -48 27025719208968704;-1120426405835 -49 27025719208968256;797077189123 -47 270\
    25719208968200;-6570058904471 -51 27025719208968193;4809473346753 -51 27025719206871104;-29427\
    11099419 -51 27025719206871041;-2693031307881 -51 27025719204777984;14991773648921 -51 2702571\
    9204774400;-15716289042849 -51 27025719204773952;29172231951299 -51 27025719204773896;-1150965\
    84649 -51 27025719204773889;-5200813115033 -51 27025719200579648;-255291622931 -48 27025719200\
    579585;-3232773652125 -49 27025719137669120;-1885084511457 -49 27025719137665536;-34938342225\
    7 -51 27025719137665088;4410503311681 -51 27025719137665032"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "6783054907957 -49 2702571913766502\
    5;-993094959865 -50 27025719133474816;-4318630596357 -51 27025719133471232;-11102698305891 -5\
    1 27025719133470784;-2218607048501 -49 27025719133470728;4122901598313 -51 27025719133470721;5\
    984352475823 -50 27025719131374080;4121280928953 -50 27025719131373569;-16651722750399 -51 270\
    25719007645696;403561056901 -47 27025719007641664;6094200396655 -51 27025719007641608;-1871412\
    8226613 -50 27025719005548544;1795685130663 -51 27025719005544960;1342989299065 -50 2702571900\
    5544512;19771299850957 -51 27025719005544456;-22452046102417 -51 27025719005544449;-4826774711\
    865 -50 27025719003451392;-8963352625437 -51 27025719003447808;-39591135584281 -51 27025719003\
    447360;21965586882265 -51 27025719003447304;-21808130054447 -51 27025719003447297;524184253364\
    1 -51 27025718999257088;-4530541118313 -51 27025718999253504;-5951142030303 -51 27025718999253\
    056;2999420828637 -49 27025718999253000;-87284639049759 -51 27025718999252993"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14914).take 24) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows).drop
        66).take 24 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 66 24 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice004.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 1746).take 488) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice004.rows).drop
        210).take 488 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 210 488 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14914).take 24)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 1746).take 488) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-11205514214183 -51 27025718997159936;718\
    5102872617 -51 27025718997156352;-5060664224421 -48 27025718997155904;-2423289252755 -51 27025\
    718997155848;-93610914709673 -51 27025718997155841;6498210919405 -51 27025718995059200;-479506\
    77977 -51 27025718995058752;15884349940065 -51 27025718995058689;4051508400799 -49 27025718992\
    965632;2740155481445 -50 27025718992961600;28768204622775 -51 27025718992961544;5778320282557 \
    -50 27025718936342528;168266528949 -47 27025718936338944;-11631904321239 -50 27025718936338496;\
    16578308488845 -51 27025718936338440;-6515720588939 -51 27025718936338433;-15564839071729 -5\
    1 27025718932144192;-12967836497139 -51 27025718932144136;-9300428105193 -51 27025718932144129;\
    20996414190465 -51 27025718930047488;-10083708799803 -51 27025718930047040;-12648401799855 -5\
    0 27025718930046977;19441898297445 -51 27025718925856768;23618674212859 -51 27025718925853184;\
    -4168722442881 -48 27025718925852736;856222218037 -49 27025718925852680;11114900682859 -51 270\
    25718925852673;-15713334651407 -51 27025718923755584;-14272335475469 -51 27025718923755521;-35\
    1749615317 -51 27025718806319104;37810250139821 -51 27025718806315520;-9196764944637 -51 27025\
    718806315072;-3637431516081 -49 27025718806315016;7714774634927 -51 27025718806315009;21337457\
    510679 -51 27025718804221952;12598514495905 -51 27025718804218368;-1791669338057 -49 270257188\
    04217920;-39485420369539 -51 27025718804217864;-4464680999983 -49 27025718804217857;-207086276\
    38675 -51 27025718802124800;373226331003 -49 27025718802121216;-14208930468979 -50 27025718802\
    120768;29112606196281 -51 27025718802120712;-1180773568711 -46 27025718802120705;161107344669\
    1 -51 27025718797930496;811341557289 -50 27025718797926912;-3635213064367 -50 2702571879792646\
    4;-3612294244539 -51 27025718797926408;1639788942105 -47 27025718797926401;18296890175861 -51 \
    27025718795833344;65713589990405 -51 27025718795829760;5701736889479 -49 27025718795829312;-22\
    116390600373 -51 27025718795829256;-3415957936391 -48 27025718795829249;6175917551199 -51 2702\
    5718793736192;944977040371 -49 27025718793732608;19060630607803 -51 27025718793732160;73694791\
    266213 -51 27025718793732104;-1848387283229 -50 27025718793732097;-2633630046883 -49 270257187\
    91639040;12454340443733 -51 27025718791635456;1612240209259 -48 27025718791635008;-16515254585\
    907 -51 27025718791634952;-7549247652967 -50 27025718791634945;-18741700328019 -51 27025718789\
    541888;6930964750571 -51 27025718789538304;-5526830453165 -51 27025718789537856;3579287392661\
    7 -51 27025718789537800;5076674573003 -51 27025718789537793;-8414438260813 -51 270257187874411\
    52;821210171993 -51 27025718787440704;-1802824917629 -48 27025718787440641;2015546798749 -50 2\
    7025718785347584;-8619720481239 -50 27025718785344000;3335188332919 -51 27025718785343552;2789\
    6473778327 -51 27025718785343496;1024367791237 -51 27025718785343489;-10440082880283 -51 27025\
    715115360256;6066987472193 -50 27025715115328000;5823625741841 -50 27025715113263104;152187165\
    60905 -51 27025715113230848;4651246769237 -50 27025715048251392;177786613067 -46 2702571504821\
    9136;-19536166349877 -51 27025715046154240;-2645118850515 -51 27025715046121984;1144201068881\
    1 -51 27025715046121536;-9981461758121 -51 27025715046121473;23422304351919 -51 27025715044024\
    384;-3924240253021 -50 27025715044024321;-2174656500977 -50 27025714914033664;10801225955377 -\
    51 27025714914001408;-9256638864309 -51 27025714911936512;-5686451383191 -51 27025714911904256;\
    9792129369131 -51 27025714911903808;3739685047511 -51 27025714911903745;9017937134427 -51 270\
    25714909839360;-367143838991 -51 27025714909807104;-10572863077391 -51 27025714909806656;-4695\
    287424391 -51 27025714909806593;854082636235 -47 27025714905645056;-4725529389093 -50 27025714\
    905612800;-271106773237 -51 27025714905612352;-9424454099971 -51 27025714905612289;34069613181\
    85 -51 27025714846924800;30539508097569 -51 27025714846892544;-11609966069007 -50 270257148448\
    27648;-7604740255945 -51 27025714844795392;12584559148069 -50 27025714842730496;4861491430653 \
    -51 27025714842698240;-6026840568093 -51 27025714842697792;-21109631220067 -51 270257148426977\
    29;-1844860332163 -49 27025714838536192;3131169166573 -49 27025714838503936;-13465789884485 -5\
    0 27025714838503488;2472767403405 -49 27025714838503425;20131134363657 -51 27025714836439040;8\
    134854376219 -50 27025714836406784;984956449021 -51 27025714779815936;7858285663499 -51 270257\
    14779783680;-11100566789683 -51 27025714777718784;2371707354451 -50 27025714777686528;13517362\
    864835 -51 27025714777686080;3044909984521 -50 27025714777686017;-4896106282965 -51 2702571477\
    5588928;-12041514115289 -50 27025714775588865;-1310866366879 -47 27025714771427328;-1174379375\
    801 -51 27025714771395072;1559012194645 -47 27025714771394624;-1672942825071 -50 2702571477139\
    4561;-5166696743025 -50 27025714769330176;6342551270525 -49 27025714769297920;-3222923642699 -\
    50 27025714769297472;7334558454217 -51 27025714769297409;-2566353189063 -51 27025714767200320;\
    -6849977975129 -51 27025714767200257;2939243159923 -50 27025714710609920;4895525866527 -51 270\
    25714710577664;14666444006485 -50 27025714710577216;-24397384386035 -50 27025714710577153;-595\
    0205929153 -51 27025714708512768;-6781038983851 -51 27025714708480512;-44745514229225 -51 2702\
    5714708480064;-12316965478225 -50 27025714708480001;-10919953427529 -51 27025714704318464;-406\
    5066605127 -51 27025714704286208;-21251957078869 -51 27025714704285760;-25522722679837 -51 270\
    25714704285697;-1920632401439 -48 27025714702221312;2236761553365 -50 27025714702189056;-15458\
    690496615 -51 27025714702188608;-29347112055643 -50 27025714702188545;-1250819216789 -49 27025\
    714700124160;29139850125717 -51 27025714700091904;16350121165943 -51 27025714700091456;2622712\
    1583239 -51 27025714700091393;-9855842782255 -51 27025714645598208;-17366258650227 -51 2702571\
    4645565952;2092658692541 -48 27025714643501056;12624147116683 -50 27025714643468800;-410847880\
    0783 -49 27025714643468352;-8187830181959 -50 27025714643468289;-331081206405 -49 270257146414\
    03904;-1978983615215 -47 27025714641371648;-5484473114249 -49 27025714641371200;-156541188877 \
    -46 27025714641371137;-12901137837529 -51 27025714637209600;-545868213813 -47 2702571463717734\
    4;-3715093480967 -49 27025714637176896;-2535097358793 -51 27025714637176833;190498338097 -51 2\
    7025714635112448;-2882421436141 -51 27025714635080192;-946545386519 -51 27025714635079744;-141\
    13359194209 -51 27025714635079681;-2264842339483 -51 27025714633015296;-11795709560203 -50 270\
    25714632983040;-8648300338981 -50 27025714632982592;-13380653881045 -51 27025714632982529;1303\
    2420101003 -51 27025714630918144;554083817535 -47 27025714630885888;7301168891865 -48 27025714\
    630885440;26944655240277 -51 27025714630885377;14965616936447 -51 27025714628820992;-314326528\
    7443 -51 27025714628788736;-21975779170181 -51 27025714628788288;1607640075201 -50 27025714628\
    788225;295005304733 -48 27025714511380480;1286242009217 -51 27025714511348224;-6484756958209 -\
    49 27025714509283328;-319727039691 -47 27025714509251072;8829845787073 -51 27025714509250624;-\
    7500494755253 -51 27025714509250561;3025662615147 -50 27025714507186176;4197076498101 -48 2702\
    5714507153920;527425164203 -51 27025714507153472;-38421022058291 -51 27025714507153409;-460532\
    2163257 -51 27025714502991872;-673532786691 -49 27025714502959616;-1740555325567 -51 270257145\
    02959168;-1831210352373 -51 27025714502959105;-65481676449 -49 27025714500894720;-352792419114\
    9 -51 27025714500862464;-9142443741787 -51 27025714500862016;-1428305770793 -50 27025714500861\
    953;-6319638198135 -50 27025714498797568;4504937923943 -51 27025714498765312;-90937542001 -47 \
    27025714498764864;2283612104189 -49 27025714498764801;13494078532791 -51 27025714496700416;173\
    7914385951 -51 27025714496668160;22428053874345 -51 27025714496667712;2006920833361 -51 270257\
    14496667649;-1341640644707 -50 27025714494603264;-4313706790435 -49 27025714494571008;-3515080\
    881055 -49 27025714494570560;35595698069 -46 27025714494570497;4251766107243 -50 2702571449040\
    8960;20982465364413 -51 27025714490376704;363482983457 -47 27025714490376256;-848928329317 -4\
    6 27025714490376193;-6062116189275 -49 27025710417711104;4627849374561 -50 27025710417707016;-\
    1650834063155 -49 27025710413545472;-6844492881691 -51 27025710413516800;-4486089146963 -50 27\
    025710413513216;-22445369224675 -51 27025710413512768;1728272148491 -48 27025710413512712;-355\
    7017162993 -50 27025710413512705;16986545442759 -51 27025710409322496;-3565067206811 -51 27025\
    710409318912;-8182715916445 -50 27025710409318408;-20484407647793 -51 27025710409318401;103234\
    14697025 -51 27025710405156864;2399939168127 -48 27025710405124608;4617111139835 -51 270257104\
    05124160;923733360167 -48 27025710405124097;12001312793711 -50 27025710403031040;778831214643 \
    -50 27025710403026952;-23156889022637 -51 27025710214316032;-605985629615 -48 2702571021428736\
    0;-9706630356165 -51 27025710214283776;-10039309902275 -51 27025710214283328;-9796987391185 -5\
    0 27025710214283272;-6365938020685 -50 27025710214283265;-7745399044179 -50 27025710203830272;\
    7476313377753 -50 27025710203801600;-1278970549711 -49 27025710203798016;1743634605093 -47 270\
    25710203797568;22868072502743 -51 27025710203797512;11568552343389 -50 27025710203797505;-1148\
    161119031 -51 27025710201733120;-25424228693887 -51 27025710201704448;-3993417867429 -49 27025\
    710201700864;-8712239991155 -51 27025710201700416;-1637502219715 -50 27025710201700360;-159776\
    7393361 -50 27025710201700353;17336939155 -48 27025710197538816;-3169210556799 -49 27025710197\
    506560;-16099284268801 -51 27025710197506112;-17212627361413 -50 27025710197506049;50733245286\
    61 -50 27025710195412992;-4594374912687 -51 27025710195409408;13551801926205 -51 2702571019540\
    8904;-4701646013735 -50 27025710195408897;-19478404212655 -51 27025650623709696;2316028583041\
    3 -51 27025650619514944;-6779236207313 -51 27025650619514881;-9064904199617 -50 27025650489495\
    552;2731057449671 -49 27025650489491968;35411591248515 -51 27025650489491520;14508462491079 -5\
    1 27025650489491464;-52336362139 -44 27025650487394816;-15803245587579 -51 27025650487394368;-\
    6322278515509 -50 27025650487394305;-2120962249829 -49 27025650485301248;-14775810416165 -51 2\
    7025650485297664;-6020559340545 -50 27025650485297216;-1877717556929 -48 27025650485297153;853\
    343148581 -46 27025650481106944;6917689712077 -50 27025650481103360;-14902902245257 -50 270256\
    50481102912;9178141921565 -50 27025650481102849;4292112257569 -49 27025650288164928;2040897888\
    7673 -51 27025650288164872;-7858126969401 -50 27025650286071808;7143769731255 -51 270256502860\
    68224;-10012931407657 -49 27025650286067776;13321824362319 -51 27025650286067720;818020458628\
    1 -50 27025650286067713;-8581886344257 -51 27025650283974656;3503089568721 -50 270256502839710\
    72;-12965119495079 -50 27025650283970624;-37090542001859 -51 27025650283970561;-1816322163563 \
    -50 27025650279780352;3495285284741 -51 27025650279776768;-35694865833077 -51 2702565027977632\
    0;-2128369781697 -51 27025650279776264;-12035919406305 -49 27025650279776257;20316170930897 -5\
    1 27025650275582464;42589775480459 -51 27025650275582016;4051408270143 -51 27025650275581953;9\
    30084476027 -51 27025650273484864;-27361535287111 -51 27025650273484808;-3135488132875 -50 270\
    25650216865792;-12727945018957 -51 27025650216862208;9162079672159 -51 27025650216861760;-6933\
    829289639 -51 27025650216861697;-13040587190905 -51 27025650212671488;81336609529 -48 27025650\
    212667904;45164717453365 -51 27025650212667456;-2593392399345 -50 27025650212667400;3283204939\
    165 -51 27025650212667393;17159388786547 -51 27025650206380032;7616694772077 -51 2702565020637\
    6448;-11843159904549 -51 27025650206376000;-488080656427 -50 27025650206375944;13549726676747 \
    -50 27025650206375937;10540840458885 -51 27025650204279296;5280795259859 -51 27025650204278848;\
    -4119347463087 -51 27025650204278785;2073505021847 -48 27025650086842368;1932458992741 -50 27\
    025650086838784;-9910292267869 -51 27025650086838336;-2569526409069 -50 27025650086838280;4555\
    898712015 -50 27025650084745216;-9218135507943 -51 27025650084741632;1773986581397 -49 2702565\
    0084741184;-26304498685241 -51 27025650084741128;8222061725387 -51 27025650084741121;-12360514\
    361687 -51 27025650082648064;11301289437557 -51 27025650082644480;1768054954239 -49 2702565008\
    2644032;-3531172872989 -51 27025650082643969;808864939761 -50 27025650078453760;-604751160937 \
    -49 27025650078450176;-10466694322919 -50 27025650078449728;7588998548077 -50 2702565007844966\
    5;12986616973101 -51 27025650074259456;15765021459781 -51 27025650074255872;13051659423933 -5\
    1 27025650074255424;57702850098649 -51 27025650074255368;-672663145727 -46 27025650074255361;1\
    9526572663643 -51 27025650072162304;-2895009483949 -51 27025650072158720;-291083820629 -49 270\
    25650072158272;-1134601667743 -48 27025650072158216;3509067164153 -51 27025650072158209;282732\
    8646031 -48 27025650070065152;-19005831815403 -51 27025650070061568;-3326473172631 -51 2702565\
    0070061120;-612426726441 -48 27025650070061064;27373409405895 -51 27025650070061057;6311092087\
    339 -51 27025650067964416;-9903490481119 -50 27025650067963968;-482164218749 -50 2702565006796\
    3905;14472775728669 -51 27025650065870848;12572278790023 -51 27025650065867264;2265515276319 -\
    50 27025650065866816;-2390141530421 -51 27025650065866753;-131046239453 -45 27025646462992384;\
    -5126134384035 -48 27025646462963712;30287401392795 -51 27025646462960128;21039336061981 -51 2\
    7025646462959624;-33107880599383 -51 27025646462959617;237806174586145 -51 27025646462959616;-\
    765299487123 -48 27025646395883520;11415744460305 -50 27025646395854848;-1740051682787 -50 270\
    25646395851264;-1404563389781 -48 27025646395850760;-2031963864739 -49 27025646395850753;-1252\
    1567353071 -49 27025646395850752;-712353340293 -47 27025646328774656;3911274151125 -50 2702564\
    6328745984;39751896625195 -51 27025646328742400;21654531866269 -50 27025646328741896;237780295\
    82293 -50 27025646328741889;10227326952447 -47 27025646328741888;1243785778865 -49 27025646326\
    677504;-1362096439997 -51 27025646326648832;-6548073983583 -50 27025646326645248;-390834050359\
    7 -50 27025646326644800;-279740011171 -50 27025646326644744;7247524613063 -51 2702564632664473\
    7;11571474075117 -51 27025646326644736;-85130711195 -51 27025646324580352;3546872425029 -49 27\
    025646324551680;11202222601949 -51 27025646324548096;1690616853697 -51 27025646324547648;-5474\
    212387531 -51 27025646324547592;-16902662087201 -51 27025646324547585;-1593472519007 -51 27025\
    646324547584;-1310029662241 -50 27025646194556928;20010746729209 -51 27025646194528256;1718386\
    43977 -45 27025646194524672;651794639177 -49 27025646194524168;-19067919846455 -50 27025646194\
    524161;8769474369791 -49 27025646194524160;-6500328029799 -51 27025646192427072;-792501199626\
    9 -51 27025646192427009;-795203495959 -51 27025646190362624;225864588255 -45 27025646190333952;\
    3508060960955 -51 27025646190330368;8530909235181 -50 27025646190329920;-4374282125035 -51 27\
    025646190329864;7854452700697 -51 27025646190329857;3533209259731 -51 27025646190329856;-24359\
    6394181 -45 27025646186135616;15734320715419 -51 27025646186135553;1587457085073 -50 270256460\
    60339200;-7236728550141 -50 27025646060310528;-7673634622793 -49 27025646060306944;-5517811100\
    015 -50 27025646060306440;40034038257593 -51 27025646060306433;-50637023606963 -49 27025646060\
    306432;-5362124734523 -51 27025646058242048;-782947943547 -49 27025646058213376;-337900485485\
    3 -49 27025646058209792;83224216787 -49 27025646058209344;-1748097685699 -50 27025646058209288;\
    -38940604790573 -51 27025646058209281;8694269009977 -51 27025646058209280;-812186686709 -48 2\
    7025646056144896;-19730116083151 -50 27025646056116224;-250291042583 -49 27025646056112640;169\
    96464237 -41 27025646056112192;1057421305179 -47 27025646056112136;24326305574403 -50 27025646\
    056112129;-37313853967189 -50 27025646056112128;-3141653888267 -50 27025646051950592;259604754\
    75041 -51 27025646051921920;-15216360897137 -51 27025646051918336;10122801980405 -51 270256460\
    51917888;-9677843571 -46 27025646051917832;25993113298717 -50 27025646051917825;-124193126733\
    5 -46 27025646051917824;9433454297975 -51 27025646047756288;3806262247655 -50 2702564604772761\
    6;1137995293557 -50 27025646047724032;1496084545467 -48 27025646047723584;-14178664067723 -51 \
    27025646047723528;-2384394304087 -50 27025646047723521;191110776307099 -51 27025646047723520;2\
    8487546816037 -50 27025645993230336;32224771970745 -51 27025645993201664;-4837472029777 -50 27\
    025645993198080;13297031914365 -51 27025645993197576;50553559546681 -51 27025645993197569;-212\
    424120888603 -51 27025645993197568;3228320381149 -50 27025645991133184;-4615453047055 -51 2702\
    5645991104512;9530979618295 -51 27025645991100928;779940388379 -48 27025645991100480;-46153315\
    1067 -49 27025645991100424;-8885498258585 -49 27025645991100417;-7491657563841 -50 27025645991\
    100416;3071311284773 -51 27025645989036032;8010838598039 -51 27025645989007360;-7477115208547 \
    -49 27025645989003776;-55368409387021 -51 27025645989003328;-28389887756183 -51 27025645989003\
    272;-37582647089463 -50 27025645989003265;-23799806615869 -51 27025645989003264;1086468148795\
    9 -51 27025645984841728;584335620869 -47 27025645984813056;-14376059428545 -51 270256459848094\
    72;39236274930697 -51 27025645984809024;-5555233785035 -50 27025645984808968;-40987251572543 -\
    50 27025645984808961;-3116811915697 -51 27025645984808960;-5182861063733 -48 27025645980647424;\
    -11389556672263 -50 27025645980618752;-4608188404575 -51 27025645980615168;7041266308207 -49 \
    27025645980614720;-2021318644781 -51 27025645980614664;-4125433959263 -51 27025645980614657;50\
    01205738919 -49 27025645980614656;-443289888623 -48 27025645978550272;-7451922406045 -51 27025\
    645978521600;-20798437567989 -51 27025645978518016;-10480476112781 -51 27025645978517512;46601\
    54975629 -51 27025645978517505;40151573775579 -50 27025645978517504;2647868759843 -49 27025645\
    926121472;-3239708719557 -50 27025645926092800;-15972664435409 -51 27025645926089216;-11252289\
    854595 -50 27025645926088712;9287452902297 -51 27025645926088705"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-107253100584361 -51 27025645\
    926088704;586249714199 -48 27025645923991616;179670560155 -47 27025645923991553;2091573895353 \
    -50 27025645921927168;-2804890532379 -49 27025645921898496;-13549007206129 -51 270256459218949\
    12;18564008227955 -51 27025645921894464;-16918454685381 -51 27025645921894408;25266811558975 -\
    50 27025645921894401;-10173190202361 -49 27025645921894400;-1193392128627 -51 2702564591770016\
    0;-193896590183 -51 27025645917700097;13759170179503 -51 27025645913538560;6042148091439 -51 2\
    7025645913509888;13756711431251 -51 27025645913506304;-5116347347729 -50 27025645913505856;182\
    4727130735 -48 27025645913505800;32239194284547 -51 27025645913505793;15461524724109 -49 27025\
    645913505792;-4910494596529 -50 27025645911441408;-5715305291263 -51 27025645911412736;-123968\
    1653593 -51 27025645911409152;-4978848993351 -49 27025645911408704;-1831407413739 -50 27025645\
    911408648;105635824539549 -51 27025645911408641;26589890344611 -50 27025645911408640"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14938).take 132) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows).drop
        90).take 132 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 90 132 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 2234).take 394) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows).drop
        186).take 394 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 186 394 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 526
    (certificateNumeral% "231748026726213249073133836706141526534044848170380437896314862192711\
    8159031334127369553952424873566793579760439725659938275683665784860525567015288152743992\
    7968720791620432309708485042785621685876053215218203694079144759340699953142417416068995\
    192289134297442645667772255229815425513785965238943045821748565")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 14938).take 132)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 2234).take 394) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-788675798655 -47 27025645909311552;57757\
    424579359 -51 27025645909311489;-2226060818375 -50 27025645791903744;70772007014549 -51 270256\
    45791875072;43443350535115 -51 27025645791871488;-24544464649011 -51 27025645791870984;4274187\
    63121 -50 27025645791870977;-285229712279429 -51 27025645791870976;-4180261183491 -51 27025645\
    789806592;4646005757453 -50 27025645789777920;11686808986509 -50 27025645789774336;12141196748\
    875 -51 27025645789773888;-9848990169455 -51 27025645789773832;-15900518673183 -51 27025645789\
    773825;56229671289535 -51 27025645789773824;5374045096655 -49 27025645787709440;-4569722150524\
    3 -51 27025645787680768;-38701062351089 -51 27025645787677184;-84312583417 -46 270256457876767\
    36;-7096258392235 -50 27025645787676680;58746183639415 -51 27025645787676673;-135493299791079 \
    -51 27025645787676672;8845538072741 -51 27025645783515136;-2908369194927 -50 27025645783486464;\
    -15370254965505 -51 27025645783482880;2571645822779 -50 27025645783482432;27397003461 -46 270\
    25645783482376;-512748340853 -49 27025645783482369;-209748645275 -46 27025645783482368;-619790\
    1566115 -49 27025645779320832;-13488306564699 -51 27025645779292160;-25928719941831 -50 270256\
    45779288576;94535516907 -44 27025645779288128;-11861675658325 -51 27025645779288072;4979831309\
    887 -48 27025645779288065;220977745608807 -51 27025645779288064;-14236789070993 -51 2702564577\
    7223680;-5075075435611 -51 27025645777195008;3959599601525 -49 27025645777191424;424581893031 \
    -51 27025645777190976;2076989771315 -48 27025645777190920;-3362046299183 -51 27025645777190913;\
    49009024010185 -50 27025645777190912;-7129741486265 -50 27025645775126528;-6867750855901 -49 \
    27025645775097856;-1928912702877 -51 27025645775094272;-14583153673961 -51 27025645775093824;1\
    4109686462587 -51 27025645775093768;39440885185053 -51 27025645775093761;38313309352719 -51 27\
    025645775093760;-10210599259775 -51 27025645770932224;-10968987111127 -50 27025645770903552;-1\
    7909165601203 -51 27025645770899968;-2188174867339 -49 27025645770899520;757956429625 -48 2702\
    5645770899464;37105404281449 -51 27025645770899457;18912691594691 -50 27025645770899456;480102\
    41329013 -51 27025637805920256;-13199116389843 -50 27025637805916672;-29200704903549 -51 27025\
    637805916168;8997939979767 -51 27025637805916161;-101040073084247 -51 27025637805916160;-18896\
    682922111 -49 27025637803851776;-21319674477 -45 27025637803823104;30865508141 -43 27025637803\
    819520;13012401743765 -51 27025637803819072;29156276823239 -51 27025637803819009;-134235889556\
    45 -50 27025637803819008;6012763097619 -50 27025637470404608;-9872811935523 -48 27025637470375\
    936;52064170591011 -51 27025637470372352;209038586513 -46 27025637470371904;-10380252690571 -5\
    0 27025637470371848;25650027489655 -50 27025637470371841;-43726158850151 -51 27025637470371840;\
    6686730432991 -50 27025637468307456;-16246297949815 -50 27025637468278784;-1660867924099 -47 \
    27025637468275200;14416735560787 -50 27025637468274752;2600231028995 -51 27025637468274696;338\
    119680487 -46 27025637468274689;134200684319173 -50 27025637468274688;7640114312705 -51 270256\
    37466181632;-71301856203289 -51 27025637466178048;7184640663 -46 27025637466177544;-4524062721\
    0753 -50 27025637466177537;-100847627175725 -51 27025637466177536;-9482046998319 -51 270256374\
    57821696;7313014443013 -49 27025637457793024;-16346612585497 -50 27025637457789440;-1522082187\
    6669 -51 27025637457788992;-3250739701701 -51 27025637457788936;-33463050091495 -51 2702563745\
    7788929;97793089241733 -51 27025637457788928;24957716293641 -51 27025637403295744;149625038432\
    45 -50 27025637403267072;16563618946281 -51 27025637403263488;8297955351233 -51 27025637403262\
    984;-9623278940179 -50 27025637403262977;-90514109145371 -50 27025637403262976;10237256539219\
    1 -51 27025637401198592;-3514045825917 -48 27025637401169920;-50565006311593 -51 2702563740116\
    6336;-1840005364067 -47 27025637401165888;-12252542352141 -50 27025637401165832;-2192171539366\
    1 -50 27025637401165825;-98428780685251 -51 27025637401165824;-7418475420955 -51 2702563739910\
    1440;-20075439701441 -51 27025637399072768;-31051400353305 -50 27025637399069184;152683149392\
    1 -48 27025637399068736;2109608154217 -51 27025637399068680;-60050691726285 -51 27025637399068\
    673;176334493972221 -51 27025637399068672;-1964493172185 -49 27025637394878464;940046719635 -4\
    9 27025637394874880;-1678490193951 -48 27025637394874376;-25076744651013 -50 27025637394874369;\
    -1768915584475 -51 27025637394874368;-24784122341859 -51 27025637390712832;-54469134314125 -5\
    1 27025637390684160;1155575763041 -49 27025637390680576;570228176629 -51 27025637390680128;145\
    0617807177 -48 27025637390680072;-4209312770399 -48 27025637390680065;-13789171759657 -50 2702\
    5637390680064;-4634711998201 -50 27025637388615680;13317140689131 -51 27025637388587008;277540\
    38170179 -51 27025637388583424;-17449983682009 -51 27025637388582920;-132082890839 -44 2702563\
    7388582913;-13891897317595 -51 27025637388582912;18199458571201 -50 27025637199872000;-1770078\
    6439205 -50 27025637199843328;-9549801328287 -50 27025637199839744;-644749678001 -45 270256371\
    99839296;3739396807559 -51 27025637199839240;15862482248445 -51 27025637199839233;-10895867153\
    447 -50 27025637199839232;38171812473087 -51 27025637189386240;32720698490399 -51 270256371893\
    57568;-41541244725871 -51 27025637189353984;-9026543335939 -50 27025637189353536;-673938710022\
    7 -50 27025637189353480;27215187292031 -51 27025637189353473;257427848455865 -51 2702563718935\
    3472;-2587557432149 -49 27025637187289088;13503835068855 -50 27025637187260416;-8704957456099 \
    -49 27025637187256832;-10278353725109 -51 27025637187256384;-24992369296281 -51 27025637187256\
    328;13750837506947 -50 27025637187256321;64350003548253 -49 27025637187256320;13176366546819 -\
    51 27025637180968960;20344477178191 -51 27025637180965376;-2134901885863 -49 27025637180964872;\
    9721762526603 -50 27025637180964865;99699769447641 -51 27025637180964864;2246654368121 -50 27\
    025444331061256;-4559760261953 -50 27025444328964160;-2434412133353 -50 27025444328964104;2089\
    5497571527 -51 27025444324769800;-6879142905087 -49 27025444322672704;34632231405 -48 27025444\
    322672648;-896953678165 -49 27025444255563840;-513365430789 -46 27025444255563784;-41278300865\
    523 -51 27025444188454976;-10952533669817 -48 27025444188454920;-40338712736203 -51 2702544418\
    6357768;-24868135436563 -50 27025444056334400;-2723935669781 -49 27025444056334344;-4078993920\
    6449 -51 27025444054237248;-842248195337 -51 27025444054237192;-3451649141033 -51 270254440521\
    40096;-4655288642313 -51 27025444052140040;10097818221541 -49 27025444050042944;6616643149047 \
    -49 27025444050042888;-24123554307855 -51 27025444047945736;-21976939974259 -51 27025444045848\
    640;-7631284476925 -51 27025444045848584;8859019189051 -50 27025443926310976;-16715274757671 -\
    51 27025443926310920;-17886135562221 -51 27025443920019520;-16098534324777 -50 270254439200194\
    64;-852407871689 -51 27025443917922312;49195111001063 -51 27025443915825160;-43310733040455 -5\
    1 27025443911630912;-5620903632665 -50 27025443911630856;-125205750269 -49 27025443909533704;4\
    87187529631 -48 27025443907436552;-2617598244907 -50 27025440237453312;1739123479537 -50 27025\
    440237421056;-14864464876021 -51 27025440235356160;1946312890593 -50 27025440235323904;-776205\
    6435995 -50 27025440036126720;-346101688991 -45 27025440036094464;-24715958990431 -51 27025440\
    036094016;-9510400103647 -51 27025440036093960;-6040030745227 -51 27025440034029568;-151525326\
    40529 -50 27025440033997312;-141142153053 -48 27025440033996864;934098377791 -50 2702544003399\
    6808;1092798909317 -47 27025440029835264;-9004915620811 -50 27025440029803008;9248402928105 -5\
    0 27025440029802504;-6490518391929 -50 27025440027738112;17607103355669 -50 27025440027705856;\
    586524907545 -47 27025440027705408;3587294664791 -48 27025440027705352;-27299563413531 -51 270\
    25439966920704;-39327482975029 -51 27025439966888448;-20726521974577 -51 27025439960629248;369\
    407835665 -48 27025439960596992;-14042360104997 -50 27025439960596544;5121610207337 -50 270254\
    39960596488;18568918509301 -51 27025439958532096;-7991864769495 -50 27025439958499840;-6685602\
    009601 -50 27025439899811840;41190081822191 -51 27025439899779584;10916666260377 -51 270254398\
    99779136;-11566741630217 -51 27025439899779080;-110514429281 -48 27025439893520384;58675694061\
    55 -51 27025439893488128;-13362418898561 -51 27025439893487680;-35506452994361 -51 27025439893\
    487624;-11018438612855 -51 27025439891423232;-1062221249337 -51 27025439891390976;-47403596795\
    355 -51 27025439891390472;-4093532959651 -49 27025439767691264;195906494151 -51 27025439767659\
    008;10463037165003 -51 27025439767658560;353005615325 -46 27025439767658504;6427116859363 -50 \
    27025439765594112;-41357374009903 -51 27025439765561856;-3984379900769 -50 27025439765561408;-\
    4577949565245 -51 27025439765561352;11571393890879 -50 27025439761399808;-69662562592519 -51 2\
    7025439761367552;-3348949410131 -48 27025439761367104;-2830350079333 -49 27025439761367048;-68\
    37985837339 -51 27025439759302656;6044892253907 -49 27025439759270400;-2949180210373 -48 27025\
    439759269952;11173952295731 -51 27025439759269896;686231517927 -49 27025439757205504;-12906300\
    402919 -51 27025439757173248;5096227111959 -51 27025439757172800;-1892905817345 -48 2702543975\
    7172744;6885212574423 -51 27025439755108352;-20957689965957 -51 27025439755076096;114157004170\
    99 -51 27025439755075648;17436439146669 -51 27025439755075592;-2147422401997 -50 2702543975301\
    1200;-9519573593433 -50 27025439752978944;-21273169558023 -51 27025439752978440;1107504540709\
    9 -51 27025439750914048;9659596448263 -51 27025439750881792;-10758040154981 -51 27025439750881\
    344;-4539333289429 -51 27025439750881288;-11966276968515 -51 27025439631376384;-3468363882664\
    5 -50 27025439631344128;590891265851 -51 27025439631343680;-929294214511 -51 27025439631343624;\
    -6040098447805 -50 27025439625084928;14464642836533 -51 27025439625052672;-8641341320403 -51 \
    27025439625052224;-22097510867725 -51 27025439625052168;-2024657702345 -47 27025439622987776;-\
    37789850473683 -51 27025439622955520;-2003187494599 -49 27025439622955016;-5391180259041 -50 2\
    7025439620890624;1268846449249 -48 27025439620858368;48966604677593 -51 27025439620857864;3869\
    397920913 -49 27025439616696320;-26314715333431 -50 27025439616664064;-19064198025295 -51 2702\
    5439616663616;-136234054573 -46 27025439616663560;3391165882349 -49 27025439612502016;67785239\
    20685 -50 27025439612469760;-193464689835 -46 27025439612469256;1539505655941 -51 270254378886\
    43072;-8352062003637 -48 27025437888610816;-42729181418773 -51 27025437888610312;-406823019549\
    83 -50 27025437888610305;-205399347845 -41 27025437888610304;-16314025971041 -51 2702543788654\
    5920;20017489444877 -50 27025437886513664;-1949297848715 -51 27025437886513216;-3477212824487\
    7 -51 27025437886513153;45135793323 -50 27025437886513152;23195335101361 -51 27025437882351616;\
    53592415988739 -50 27025437882322944;-30994725905359 -51 27025437882319360;21279393656927 -5\
    0 27025437882318856;37079997905181 -50 27025437882318849;47692264919405 -51 27025437882318848;\
    17524637522849 -51 27025437880254464;4244792159823 -50 27025437880225792;-35768352330203 -51 2\
    7025437880222208;-19843081084775 -51 27025437880221760;19202854829955 -50 27025437880221697;93\
    498097278377 -51 27025437880221696;1659140222739 -51 27025437813145600;-8553325667717 -51 2702\
    5437813116928;12803828175241 -49 27025437813113344;712365606713 -48 27025437813112896;92706254\
    85647 -51 27025437813112840;-14998860296269 -51 27025437813112833;-7315685424101 -51 270254378\
    13112832;2123204088465 -49 27025437811048448;-769736305101 -48 27025437811016192;-264713197246\
    7 -49 27025437811015688;8084088937667 -51 27025437811015681;-6238190003251 -51 270254378110156\
    80;1222191620341 -49 27025437746036736;25347194945181 -49 27025437746008064;-143925517499895 -\
    51 27025437746004480;-7977567244187 -50 27025437746004032;-34319630821 -46 27025437746003976;1\
    2805109653435 -51 27025437746003969;-52960272950005 -51 27025437746003968;1225593418051 -47 27\
    025437743939584;2228210731469 -51 27025437743907328;-6941897314239 -51 27025437743906824;-6685\
    82933919 -48 27025437743906817;85624131897605 -51 27025437743906816;5135714420897 -50 27025437\
    741842432;1304338259055 -51 27025437741810176;-9509535345923 -51 27025437741809672;-7095238942\
    5 -47 27025437741809665;54883831644125 -51 27025437741809664;581386226013 -46 2702543761391616\
    0;23871770017555 -51 27025437613887488;-14093746448971 -50 27025437613883904;-13504247902349 -\
    51 27025437613883456;2127450673631 -51 27025437613883400;997250695317 -49 27025437613883393;39\
    834792356589 -50 27025437613883392;-5852527905955 -51 27025437611819008;11585209714381 -51 270\
    25437611790336;-24900204284229 -51 27025437611786752;-5672432198019 -48 27025437611786304;1317\
    7434687049 -51 27025437611786241;5718788709263 -50 27025437611786240;-20834478556691 -51 27025\
    437609721856;-192778271675 -48 27025437609689600;7925939776539 -51 27025437609689152;360909403\
    2301 -51 27025437609689096;-2900049439365 -51 27025437609689089;-2035305090487 -46 27025437609\
    689088;-927325992207 -50 27025437607624704;10532248793735 -49 27025437607592448;1688791087384\
    7 -51 27025437607592000;-19000960400063 -51 27025437607591944;19279283326693 -51 2702543760759\
    1937;-71500768828215 -50 27025437607591936;1525154420217 -48 27025437605527552;-2176422119420\
    3 -51 27025437605495296;6002653211183 -51 27025437605494792;-19745818921071 -51 27025437605494\
    785;1190765811671 -46 27025437605494784;-5820225191677 -50 27025437603430400;-3832432940343 -5\
    1 27025437603398144;1089281878589 -50 27025437603397696;-4388357139053 -49 27025437603397633;1\
    2253145338231 -49 27025437603397632;-4854175361107 -51 27025427218333696;-5801123384319 -50 27\
    025427218300936;11278330346771 -51 27025427212042240;13585231562235 -51 27025427212009480;-100\
    46053626029 -51 27025427151224832;-5178746098951 -51 27025427151192072;123927318877 -50 270254\
    27144933376;31811249877345 -51 27025427144900616;6336459879677 -49 27025427077824512;-10147796\
    02517 -50 27025427077791752;-233113722431 -45 27025427075727360;-394529725405 -50 270254270756\
    94600;5714268301687 -50 27025427073630208;-1683316391523 -48 27025427073597448;-882601061223 -\
    49 27025427010715648;20431970315967 -51 27025427010682888;11404916801023 -51 27025427008618496;\
    881749311017 -46 27025427008585736;1612671884641 -48 27025427006521344;7908119635593 -51 2702\
    5427006488584;-3036734801997 -51 27025426876497920;25237951324429 -51 27025426876465160;-22982\
    7484995 -47 27025426872303616;-1881752080759 -48 27025426872270856;-2245903650351 -51 27025426\
    870206464;18280031975619 -51 27025426870173704;-1125064487821 -50 27025426748571648;-909635169\
    63365 -51 27025426748538888;-80421277281 -50 27025426746474496;-29603698859427 -51 27025426746\
    441736;-13953619571001 -50 27025426742280192;3171711419793 -48 27025426742247432;-727166160232\
    9 -51 27025426740183040;9811126089445 -49 27025426740150280;-23545882371913 -51 27025426738085\
    888;-10650139911285 -50 27025426738053128;19188448105 -47 27025426735988736;-5920793587775 -5\
    1 27025426735955976;145051062227 -46 27025426731794432;-127361023487 -42 27025426731761672;262\
    149555769 -51 27025426729697280;-36372613225645 -50 27025426729664520;13835668176437 -51 27025\
    426727600128;-2302296349201 -51 27025426727567368;-9236762507673 -51 27025423124692992;1299066\
    622691 -50 27025423124664320;-5905794121243 -51 27025423124660736;3700469283583 -50 2702542312\
    4660232;-8986791808643 -51 27025423124660225;39540819902699 -51 27025423124660224;-29682299123\
    311 -51 27025423057584128;-8394946362659 -51 27025423057555456;-2255345364253 -50 270254230575\
    51872;20689152461721 -51 27025423057551368;-444322392067 -50 27025423057551361;38405684806023 \
    -50 27025423057551360;24559211317621 -51 27025423055486976;10534371425549 -51 2702542305545472\
    0;10317848060315 -51 27025422923366400;26417787190815 -51 27025422923337728;-1018097715439 -4\
    6 27025422923334144;8326906427205 -51 27025422923333640;14752057044699 -49 27025422923333633;-\
    33543278525839 -50 27025422923333632;-14679805026251 -50 27025422921269248;30405444559243 -51 \
    27025422921240576;2400892709391 -51 27025422921236992;-7301273388901 -51 27025422921236488;-23\
    046764054301 -50 27025422921236481;-102397101680761 -51 27025422921236480;2797772306321 -51 27\
    025422917074944;-882515950523 -49 27025422917046272;1449105698915 -51 27025422917042688;873469\
    3898469 -50 27025422917042184;-2450263666035 -49 27025422917042177;493555149741 -47 2702542291\
    7042176;3311778207041 -51 27025422856257536;2543520951515 -50 27025422856228864;-2874825318000\
    1 -51 27025422856225280;-10634015199701 -51 27025422856224776;-5735797198907 -50 2702542285622\
    4769;-932288904273 -47 27025422856224768;-15159283177905 -51 27025422854160384;-1825839033186\
    1 -51 27025422854128128;7465701758023 -51 27025422849966080;-651610707573 -47 2702542284993740\
    8;4418079568885 -51 27025422849933824;-579452105263 -49 27025422849933320;-7725211533859 -49 2\
    7025422849933313;12393531975101 -49 27025422849933312;305482464959 -47 27025422847868928;13868\
    912203283 -51 27025422847836672;14825498591591 -51 27025422789148672;-8711861712171 -51 270254\
    22789120000;-36203418524819 -51 27025422789116416;5984719292589 -51 27025422789115912;-4264502\
    933779 -49 27025422789115905;-44697110903647 -51 27025422789115904;-28059985627957 -51 2702542\
    2787051520;636333267797 -48 27025422787022848;-20233577590181 -51 27025422787019264;-142019080\
    07673 -51 27025422787018760;27534502148753 -51 27025422787018753;-45867725081959 -51 270254227\
    87018752;-4611032864207 -50 27025422782857216;-1808943213981 -51 27025422782828544;35306817198\
    53 -49 27025422782824960;-2806197906937 -49 27025422782824456;11579347875161 -51 2702542278282\
    4449;5302118870179 -49 27025422782824448;2127884580891 -51 27025422780760064;135583620977 -45 \
    27025422780731392;-5078489840669 -50 27025422780727808;11091637969249 -51 27025422780727304;-3\
    275630218509 -51 27025422780727297;86939683085153 -51 27025422780727296;206805676847 -49 27025\
    422778662912;-566264021087 -51 27025422778634240;-736814043863 -51 27025422778630656"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-16001159\
    654995 -51 27025422778630152;-21560713397327 -51 27025422778630145;11808765181267 -51 27025422\
    778630144;23668239994375 -51 27025422722039808;345733853437 -49 27025422722011136;-69063205802\
    59 -51 27025422722007552;4701014197677 -50 27025422722007048;20782682874417 -51 27025422722007\
    041;11974356571949 -50 27025422722007040;7500733256331 -50 27025422719942656;-192815601161 -4\
    7 27025422719913984;99680407909 -43 27025422719910400;-4039438822379 -49 27025422719909896;187\
    36317449401 -51 27025422719909889;31082516878525 -49 27025422719909888;-302789674293 -48 27025\
    422715748352;5264752518761 -51 27025422715719680;54225291872537 -51 27025422715716096;-1064073\
    89779 -51 27025422715715592;-25657566773545 -51 27025422715715585;10193072504509 -50 270254227\
    15715584;-6534623330793 -51 27025422713651200;14073051818297 -51 27025422713622528;23848940053\
    951 -51 27025422713618944;-7927548404391 -49 27025422713618440;-6079600123237 -51 270254227136\
    18433;-4202506119013 -49 27025422713618432"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength30 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows.length = 512
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15070).take 331) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows).drop
        222).take 331 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 222 331
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 2628).take 214) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows).drop
        68).take 214 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 68 214 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 545
    (certificateNumeral% "149259014860363225550174301555149580934688743827804747727089489385849\
    2969713830100896411417666125926596079722296429677984670427696500732793081405408828166186\
    2202394143671830596747215700120834466580920654509580654969818157883344199755715435589316\
    46966810413743485910739901213046163431064380322311768977178629")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15070).take 331)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 2628).take 214) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-8044155297119 -51 27025422711554048;-341\
    0167341221 -50 27025422711525376;5226600944843 -48 27025422711521792;8399757022271 -50 2702542\
    2711521288;79584749649 -46 27025422711521281;-7074205299917 -51 27025422711521280;53716983858\
    9 -49 27025422709456896;-808063480667 -51 27025422709428224;-5293145025815 -50 270254227094246\
    40;-13780500787819 -50 27025422709424136;5519722490531 -50 27025422709424129;24679699119949 -4\
    9 27025422709424128;-903979611303 -51 27025422587822080;2477548972437 -48 27025422587793408;-1\
    4646617642035 -51 27025422587789824;-16564193802289 -51 27025422587789320;682032975465 -49 270\
    25422587789313;1840902853699 -49 27025422587789312;-6963698143991 -50 27025422585724928;-29786\
    1262441 -49 27025422585692672;3286697028013 -51 27025422581530624;-2513683089687 -51 270254225\
    81501952;-27676225582641 -51 27025422581498368;-21492398833631 -51 27025422581497864;-11637027\
    161827 -51 27025422581497857;-11018173586337 -49 27025422581497856;12850065373617 -51 27025422\
    579433472;2013359470677 -49 27025422579401216;-14159035358045 -51 27025422577336320;5241980683\
    63 -50 27025422577307648;-8157662408183 -50 27025422577304064;-1907311494493 -48 2702542257730\
    3560;9088057024945 -51 27025422577303553;34909165457305 -51 27025422577303552;4178735562449 -5\
    0 27025422575239168;-285354434653 -50 27025422575210496;5852372648935 -49 27025422575206912;-6\
    253982723991 -49 27025422575206408;11861686444043 -51 27025422575206401;16279228650917 -51 270\
    25422575206400;-982539110345 -49 27025422571044864;-5288078100937 -51 27025422571012608;-26659\
    704759685 -51 27025422453604352;8613619914863 -50 27025422453575680;-2900119083685 -50 2702542\
    2453572096;-161918728831 -46 27025422453571592;-26832837221665 -51 27025422453571585;160531875\
    28999 -51 27025422453571584;-10096145218773 -51 27025422451507200;36685267120479 -51 270254224\
    51478528;-19381344532791 -50 27025422451474944;-11610836480217 -51 27025422451474440;-16462680\
    825771 -51 27025422451474433;-72316141446897 -51 27025422451474432;-17168556775097 -50 2702542\
    2447312896;-6037405494873 -51 27025422447284224;6277613094645 -49 27025422447280640;-685319770\
    2551 -51 27025422447280136;7548754864649 -50 27025422447280129;81187461161457 -51 270254224472\
    80128;13974344862709 -50 27025422445215744;-31281229075481 -51 27025422445187072;604525696470\
    1 -50 27025422445183488;-3166366505465 -49 27025422445182984;13076800739835 -51 27025422445182\
    977;-18328827245443 -51 27025422445182976;-9975591567729 -51 27025422443118592;-2033448563924\
    9 -51 27025422443089920;-13826647061107 -50 27025422443086336;-3556275463721 -50 2702542244308\
    5832;-5213818905719 -50 27025422443085825;60699926998807 -51 27025422443085824;3268386210039 -\
    51 27025422441021440;-18502445563447 -51 27025422440992768;-4145253813513 -50 2702542244098918\
    4;22814943254003 -51 27025422440988680;12614633703991 -51 27025422440988673;-102665285458777 -\
    51 27025422440988672;10750469457001 -49 27025422436827136;-6412905778635 -50 27025422436798464;\
    -992880126955 -51 27025422436794880;-4444232395239 -51 27025422436794376;-24062489091 -47 270\
    25422436794369;-3199905967805 -51 27025422436794368;6498243047509 -49 27025422432632832;-10892\
    544325377 -51 27025422432604160;7808828391725 -51 27025422432600576;1439927621419 -51 27025422\
    432600072;-524670505165 -50 27025422432600065;-13893701981597 -50 27025422432600064;1240647318\
    4493 -50 27025420708773888;-54287551019135 -51 27025420708745216;-782784373557 -48 27025420708\
    741632;-1467903293057 -47 27025420708741184;-52258865701933 -51 27025420708741121;-39208236419\
    247 -51 27025420708741120;28630110116545 -51 27025420706676736;-17319768495677 -51 27025420706\
    644480;1144576126761 -48 27025420706644032;9565450557335 -50 27025420706643969;9168199754047 -\
    49 27025420706643968;32502954972985 -51 27025420702482432;6492105059365 -51 27025420702453760;\
    -5616752830679 -49 27025420702450176;10310440169943 -51 27025420702449728;78832008360405 -51 2\
    7025420702449665;30189154398709 -51 27025420702449664;9703861087891 -50 27025420700385280;5468\
    98913121 -47 27025420700356608;-15111115721655 -51 27025420700353024;-988402460487 -48 2702542\
    0700352576;-20122162563793 -51 27025420700352513;63655260608375 -51 27025420700352512;-4586201\
    066933 -51 27025420635373568;-25903357919097 -51 27025420635344896;-13890300406867 -51 2702542\
    0635341312;2042722205685 -47 27025420635340864;-987506468425 -48 27025420635340801;-7687266930\
    271 -48 27025420635340800;-3826744667183 -49 27025420633276416;-17330946158597 -51 27025420633\
    247744;-20313646162621 -50 27025420633244160;-9413711758967 -51 27025420633243712;821411735363\
    9 -50 27025420633243649;-35382053425145 -50 27025420633243648;15462339471005 -50 2702542063117\
    9264;17793322109 -50 27025420631147008;8084777248527 -50 27025420631146560;-692336077287 -51 2\
    7025420631146497;22707006974837 -51 27025420631146496;-5348540392879 -49 27025420568264704;179\
    3186831465 -46 27025420568236032;-9331206326923 -50 27025420568232448;3968332537831 -50 270254\
    20568232000;-4274289438621 -50 27025420568231937;-195977374540527 -51 27025420568231936;-42652\
    87193539 -48 27025420566167552;42503094528079 -51 27025420566138880;-11972702360521 -50 270254\
    20566135296;21975089696325 -51 27025420566134848;-257537289461 -49 27025420566134785;-26435829\
    5717285 -51 27025420566134784;980961887253 -49 27025420564070400;496731113809 -51 270254205640\
    38144;-114214655723 -48 27025420564037696;10080894336035 -50 27025420564037633;-843448091917 -\
    48 27025420564037632;7370765639841 -51 27025420561973248;-9242734663147 -51 27025420561940992;\
    4544423433159 -51 27025420561940544;7391843056253 -51 27025420561940481;27554295947901 -50 270\
    25420561940480;-3798893548397 -49 27025420434046976;1509435744561 -51 27025420434018304;-24116\
    473499899 -51 27025420434014720;-4793511076367 -50 27025420434014272;-6610903606981 -49 270254\
    20434014209;190679781897147 -51 27025420434014208;18974058639601 -49 27025420431949824;-228460\
    7209015 -48 27025420431921152;-45468486536565 -51 27025420431917568;-3356986168745 -51 2702542\
    0431917120;-1116290286217 -51 27025420431917057;4700350562483 -49 27025420431917056;-882306464\
    2563 -51 27025420429852672;-2410445013197 -49 27025420429820416;216075587703 -49 2702542042981\
    9968;2861914106663 -51 27025420429819905;-25531167075743 -50 27025420429819904;-6641205944153 \
    -51 27025420427755520;15148370801895 -49 27025420427723264;14794124506139 -50 2702542042772281\
    6;-6124601078235 -50 27025420427722753;-84018714205905 -51 27025420427722752;-12722132565173 -\
    51 27025420423561216;-7055945536161 -50 27025420423528960;-3941322578057 -50 27025420423528512;\
    -28091396084359 -51 27025420423528449;139767968191329 -51 27025420423528448;6551676749137 -5\
    1 27025375611584520;-3809506725941 -50 27025375605297152;2502598296119 -48 27025375605293568;-\
    22002416021831 -50 27025375605293064;5193176259459 -50 27025375603195968;3001478324831 -51 270\
    25375603195912;-26741760154557 -51 27025375468978240;-41164164316601 -51 27025375468978184;-14\
    75523416927 -50 27025375206838272;-7509556676453 -50 27025375206834688;4074048546463 -51 27025\
    375206834240;-7863597825473 -49 27025375206834184;-7562539314883 -51 27025375200546816;2803750\
    6277789 -51 27025375200543232;153135647317 -46 27025375200542784;1535609052077 -50 27025375200\
    542728;-1421307329471 -48 27025375196352512;366271960607 -47 27025375196348928;47333373456331 \
    -51 27025375196348424;-16289350496129 -51 27025375192154176;-7824708774073 -51 270253751921541\
    20;-10170683093749 -50 27025375190057472;-3042076460097 -51 27025375190056968;-403467483087 -4\
    6 27025375187963904;2744965986901 -50 27025375187960320;-9063136628901 -51 27025375187959816;-\
    565039324397 -51 27025358431719424;-7996931054979 -51 27025358431715840;-5334506356241 -51 270\
    25358429618688;-8921163678887 -50 27025358425427968;10033783802101 -51 27025358425424384;-1582\
    9399714489 -51 27025358423330816;-46551837401 -50 27025358423327232;-6964852249821 -49 2702535\
    8291210240;-1469994199493 -48 27025358291206656;-25892408497383 -51 27025358289113088;-7001979\
    776129 -49 27025358289109504;-10182915504201 -50 27025358156992512;-12598882901475 -51 2702535\
    8156988928;-7811599617175 -50 27025358154895360;185403005445 -49 27025358154891776;62880456531\
    45 -50 27025358150697472;1794857236241 -50 27025358146503168;464689968809 -50 2702535802906624\
    0;-43712085705 -46 27025358029062656;-1431953332727 -50 27025358026969088;-3611027402567 -51 2\
    7025358026965504;-34723591325519 -51 27025358022774784;-91290929605 -50 27025358022771200;1026\
    4132712541 -51 27025358020677632;7066540387811 -51 27025358020674048;2339089107335 -51 2702535\
    8016483328;4275587346021 -50 27025358016479744;3184916913683 -51 27025358012289024;-1841272966\
    29 -46 27025358012285440;-1286685474081 -50 27025358010188288;-558117189335 -51 27025358008094\
    720;-500372780295 -46 27025358008091136;2738246087579 -51 27023794860195904;-3297069771651 -5\
    1 27023794860195848;2181185162327 -51 27023794860195841;-14259704218013 -51 27023794858098752;\
    7066364073513 -49 27023794858098689;-2164564358693 -50 27023794856001600;810265299795 -51 2702\
    3794856001544;-639204785103 -47 27023794856001537;4795018457747 -51 27023794849710144;91463445\
    525 -49 27023794849710081;-10860112330319 -51 27023794847612992;53410006475845 -52 27023794847\
    612936;87091684810743 -52 27023794847612929;-111049452751 -48 27023794725978624;-437917833173\
    7 -48 27023794725978113;-5998818496633 -49 27023794721784320;-26297109807991 -50 2702379472178\
    3872;36208183083923 -51 27023794721783816;-58539172622381 -51 27023794721783809;1350599413567 \
    -49 27023794719686720;-70669462144747 -51 27023794719686657;3962078933395 -49 2702379471759001\
    6;3868610415817 -51 27023794717589505;-9586495173559 -49 27023794713395712;48923038877753 -51 \
    27023794713395264;-44503476452635 -51 27023794713395208;38155316884537 -51 27023794713395201;-\
    2343705020631 -49 27023794711298112;63888881006711 -51 27023794711298049;-7541695055599 -51 27\
    023794709201408;-943952328233 -49 27023794709200897;1918332817815 -51 27023794658869312;-24751\
    15405257 -51 27023794658869249;-3721814381795 -51 27023794646286400;16804259389107 -51 2702379\
    4646286344;1418538946639 -51 27023794646286337;13383576496917 -50 27023794642092544;1531301156\
    0181 -51 27023794642092096;-19728409604327 -51 27023794642092033;1204791910141 -48 27023794639\
    994944;21083399057721 -52 27023794639994881;4828683497007 -50 27023793115369472;-425489621528\
    9 -51 27023792712744960;1312741675533 -51 27023792712716288;-9950018769141 -51 270237927106191\
    36;14265361561749 -50 27023792702259200;34276361506601 -52 27023792702230528;-3174135793471 -5\
    1 27023792578527232;27901387559 -46 27023792578498560;19338587617645 -51 27023792574332928;509\
    2593856175 -51 27023792574304256;13740262796497 -51 27023792572207104;-6999695274203 -51 27023\
    792570109952;20316601153 -51 27023792565944320;-10699498507861 -51 27023792565915648;-19207474\
    5371 -51 27023792563847168;-5330305892921 -50 27023792563818496;51366212735137 -52 27023792561\
    750016;75970472493393 -52 27023792561721344;81214966225863 -52 27023657823899648;3790718749546\
    7 -51 27023657823895616;29597760214599 -51 27023657689681920;10320280038581 -51 27023657689678\
    336;632933113193 -49 27023657689677888;4494969903693 -51 27023657689677832;-7453425135365 -51 \
    27023657689677825;75070429689875 -52 27023657687584768;-470059804963 -48 27023657687581184;782\
    81717810929 -52 27023657687580736;-4776874896421 -49 27023657687580673;13027883642033 -51 2702\
    3657685484032;7902750720985 -51 27023657685483528;15912857851787 -50 27023657685483521;-172261\
    2954489 -50 27023657555464192;-47825510625 -44 27023657555460608;1001850580013 -50 27023657555\
    460160;-1762114678177 -48 27023657555460097;11172773045247 -51 27023657551269888;-469707079950\
    7 -49 27023657551266304;-739675611171 -50 27023657551265856;-11065823416615 -51 27023657551265\
    800;15546806793567 -49 27023657551265793;60175720859591 -51 27023657547075584;-6443312468333 -\
    50 27023657547072000;88347814257253 -52 27023657547071552;3734712574133 -48 27023657547071489;\
    -28736712114965 -51 27023657421246464;4655723814041 -49 27023657421242880;-11217501977923 -51 \
    27023657421242432;2543405729723 -50 27023657421242376;9895155001179 -51 27023657421242369;-127\
    20352126825 -51 27023657419149312;-11727781237883 -51 27023657419145728;1299776394519 -47 2702\
    3657419145280;34495498411325 -51 27023657419145224;-2276226798187 -50 27023657419145217;-18333\
    532597521 -51 27023657417048576;-9783134801511 -51 27023657417048072;-12596031399225 -50 27023\
    657417048065;18176277602693 -51 27023657412857856;-5595503906849 -49 27023657412854272;-162992\
    24251043 -51 27023657412853824;-308302435535 -46 27023657412853768;-45675766022091 -51 2702365\
    7412853761;81501253160925 -52 27023657410760704;31864029423121 -51 27023657410757120;433006959\
    66669 -51 27023657410756672;-6217209269619 -51 27023657410756609;34963331697911 -51 2702365740\
    8659968;309631289541 -47 27023657408659464;6359488196591 -50 27023657408659457;-1781605860204\
    1 -51 27023657354137600;-2557649350801 -51 27023657354133568;-218374517511 -49 270236573499432\
    96;-29380343926659 -51 27023657349939712;4706370893813 -49 27023657349939264;27382395886759 -5\
    0 27023657349939208;-53804720384571 -51 27023657349939201;-22958227299925 -51 2702365734574899\
    2;-7563288590545 -50 27023657345745408;-3225088686949 -49 27023657345744960;-17135030328791 -4\
    9 27023657345744897;-5838557424447 -51 27023657341554688;-1988682672689 -48 27023657341551104;\
    1618719937623 -48 27023657341550656;-20021133241103 -50 27023657341550600;91436473456327 -51 2\
    7023657341550593;74135706715379 -52 27023657339457536;40452282911733 -51 27023657339453504;-52\
    26364884605 -50 27023657287028736;4335146096001 -49 27023657287025152;-13196586510901 -51 2702\
    3657287024704;-7483911243391 -51 27023657287024641;-346809545223 -48 27023657282834432;2596915\
    309153 -49 27023657282830848;-14691958458371 -51 27023657282830400;2053049447141 -49 270236572\
    82830344;-6937953285039 -50 27023657282830337;-2446321919681 -51 27023657278640128;13158323926\
    427 -51 27023657278636544;-2339440514711 -51 27023657278636096;-11050350471865 -50 27023657278\
    636033;6415610739397 -51 27023657274445824;-46087410787931 -51 27023657274442240;-205411130481\
    3 -50 27023657274441792;-16086435038041 -50 27023657274441736;22525753580553 -50 2702365727444\
    1729;-11706215479213 -51 27023657272348672;-7205502581547 -51 27023657272345088;-340584318963 \
    -50 27023657272344640;65810359086083 -51 27023657272344577;38887792322255 -51 2702365727025152\
    0;-873090873369 -49 27023657270247936;74355264505453 -52 27023657270247488;2904263063515 -51 2\
    7023657270247425;20128128774073 -51 27023657219919872;-1287981430221 -51 27023657219916288;-92\
    32137137909 -50 27023657219915840;15898868569659 -51 27023657219915777;-6810669099805 -50 2702\
    3657215725568;-17305942398447 -51 27023657215721984;1712863593973 -48 27023657215721536;-51621\
    59467611 -50 27023657215721480;-2109073656507 -51 27023657215721473;-5622144459271 -49 2702365\
    7211531264;1033328896127 -50 27023657211527680;-6086554811333 -51 27023657211527232;1074877827\
    5277 -50 27023657211527169;-11495775192359 -51 27023657207336960;-1960391358975 -50 2702365720\
    7333376;31593345824941 -51 27023657207332928;-11645290655981 -51 27023657207332872;-3378438878\
    1725 -51 27023657207332865;-9979905999551 -50 27023657205239808;-2072851811827 -51 27023657205\
    236224;-1556536583719 -49 27023657205235776;532015198979 -46 27023657205235713;1542268106913 -\
    48 27023657203142656;9509990155857 -50 27023657203139072;-6642972361801 -51 27023657203138624;\
    -219994203121 -46 27023657203138561;19887494757451 -50 27023657201045504;1649192007077 -51 270\
    23657201041920;3958103168839 -48 27023657201041472;-407739276595 -49 27023657201041409;3109791\
    929351 -49 27023653124177921;-810393598035 -50 27023653122080776;-6680453313865 -51 2702365312\
    2080769;-261705017973 -48 27023653115789313;6424676193283 -51 27023653113692168;6239604990553 \
    -49 27023653113692161;23595001060833 -50 27023653054971912;-21490697615207 -51 270236530549719\
    05;-52235087510127 -51 27023653050777601;-8969284027253 -51 27023653046583304;16397497880173 -\
    50 27023653046583297;19941613700631 -50 27023652912365576;-3970304230405 -51 27023652912365569;\
    -414071337903 -47 27023652910268417;645005610475 -51 27023652906074113;7006227490961 -51 2702\
    3648831308288;-2790297502609 -50 27023648831307784;9694357238717 -50 27023648831307777;1909739\
    236377 -51 27023648829211136;36886014253407 -51 27023648829210625;-2036907413565 -49 270236488\
    27113984;11920121611175 -51 27023648827113480;5212293120123 -50 27023648820822528;286020368938\
    5 -51 27023648820822017;12552160977279 -50 27023648818725376;-9032512629375 -51 27023648818724\
    872;-260050476165 -48 27023648697090560;-32849922346057 -51 27023648697090049;-4710976653877 -\
    50 27023648692896256;21444249841735 -51 27023648692895752;7845361783587 -51 27023648692895745;\
    -1126668572355 -48 27023648688701952;-2906299363229 -50 27023648688701441;-43970113460551 -51 \
    27023648684507648;-19265545978119 -51 27023648684507144;59303679307431 -51 27023648684507137;3\
    42717150447 -48 27023648680313344;31470162939711 -50 27023648680312833;2849651593329 -51 27023\
    648629981696;1660250383691 -50 27023648629981185;1463704362689 -50 27023648617398784;-10378469\
    353767 -51 27023648617398280;17342782661139 -51 27023648617398273;-1758315245267 -48 270236486\
    13204480;8632194482687 -50 27023648613203969;-2045637713153 -50 27023648611107328;284880034218\
    1 -51 27023648611106817;-1401883519607 -49 27023588968103937;35927524469729 -51 27023588966006\
    792;72963356494161 -52 27023588966006785;2376898354575 -49 27023588699668488;14613728358067 -5\
    1 27023588699668481;-2782326676883 -51 27023588697571336;-2198471312027 -49 27023588697571329;\
    -2210716928265 -51 27023588691279873;18487086248085 -50 27023588689182728;3972587859097 -48 27\
    023588689182721;6930535856589 -51 27023588563353608;-30343501072583 -51 27023588563353601;-279\
    81510002729 -51 27023588554965000;11309251837347 -50 27023588554964993;94980719695603 -51 2702\
    3588552867841;408258223229 -47 27023588496244744;-3345363023189 -50 27023588496244737"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "16759312\
    48673 -51 27023588487856136;4993302538045 -49 27023588487856129;20195628843725 -51 27023588483\
    661825;27867025350453 -51 27023588481564673;747024159323 -48 27023586956967936;158624910205 -4\
    9 27023586956939264;3740115774381 -51 27023586956935232;7147245953341 -51 27023586956935169;29\
    79629656359 -50 27023586956935168;-15638556245595 -51 27023586822750208;49685358339799 -51 270\
    23586822721536;8725780361775 -49 27023586822717504;8831272474953 -51 27023586822717448;1702040\
    203125 -50 27023586822717441;90448623178763 -51 27023586822717440;23306868975159 -51 270235868\
    20653056;-637766712923 -46 27023586820624384;-15590383780751 -51 27023586820620352;-1531133376\
    3595 -50 27023586820620289;-17144709487939 -51 27023586820620288;-2723319142121 -50 2702358681\
    8555904;8375343807351 -50 27023586818527232;-10695756980783 -50 27023586818523200;87775425761\
    3 -48 27023586818523144;90353206455425 -51 27023586818523136;10122840901639 -51 27023586554314\
    752"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15401).take 195) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows).drop
        41).take 195 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 41 195
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 2842).take 343) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows).drop
        282).take 343 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 282 343
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rightWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 538
    (certificateNumeral% "340623412827258847856020943024953781942178348447651420416434729375950\
    8295456365338939661594440764929859144442614088525216379627500191733180994853202406112290\
    6794763485031862212565977112648504529098305760750308402322188050911249785846279530022717\
    78464551853598372920022330982780119312536470290466")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15401).take 195)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 2842).take 343) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-12212143387919 -51 27023586554286080;151\
    3280285517 -50 27023586554282048;134546058613 -50 27023586554281992;-6526491755311 -49 2702358\
    6554281985;-45032379478359 -50 27023586554281984;46512540162411 -51 27023586552217600;-5949457\
    975127 -49 27023586552188928;198909060343 -43 27023586552184896;14025912562055 -51 27023586552\
    184840;-634773884851 -46 27023586552184833;-50026270467861 -50 27023586552184832;3427182470359\
    3 -51 27023586550120448;-3730848158253 -49 27023586550091776;15682017207449 -50 27023586550087\
    744;-2336261508471 -51 27023586550087688;-3859264807291 -47 27023586550087680;-28402040411075 \
    -51 27023586543828992;6124562068237 -51 27023586543800320;-8063038031987 -50 27023586543796288;\
    -177546466609 -49 27023586543796225;6045352280841 -47 27023586543796224;-201146409119 -51 270\
    23586541731840;10280826277333 -51 27023586541703168;3287187051203 -51 27023586541699136;402381\
    667647 -50 27023586541699080;5248178008753 -49 27023586541699072;14582554489793 -50 2702358642\
    0097024;-6471076702271 -49 27023586420068352;-4025647534405 -49 27023586420064768;-32141919648\
    941 -51 27023586420064320;-7948300213309 -51 27023586420064257;-55874589592757 -50 27023586420\
    064256;24599268502407 -51 27023586415902720;31435897117621 -50 27023586415874048;9823464786730\
    1 -51 27023586415870464;-33642360633469 -49 27023586415870016;-14777077428157 -49 270235864158\
    69960;14108637226767 -51 27023586415869953;-562798158589797 -51 27023586415869952;-26778021603\
    901 -50 27023586407514112;21326046697525 -51 27023586407485440;-7849985565009 -51 270235864074\
    81856;-30744087369333 -50 27023586407481408;3013319512013 -51 27023586407481352;8820760044963 \
    -49 27023586407481345;84009755508491 -50 27023586407481344;-25022796293751 -51 270235864054169\
    60;-33535637771841 -51 27023586405388288;-17838964854727 -51 27023586405384256;9440506968525 -\
    51 27023586405384193;51029730670653 -51 27023586405384192;5506087637785 -51 27023586403319808;\
    7266053860469 -50 27023586403291136;27211468710679 -50 27023586403287552;-3880819801379 -47 27\
    023586403287104;32122329043327 -51 27023586403287041;134373332743053 -50 27023586403287040;-14\
    710591242609 -50 27023580514516992;-5345370257847 -51 27023580514488320;19802036517205 -50 270\
    23580514484736;13741687626409 -50 27023580514484288;-633101673495 -49 27023580514484225;274847\
    95142241 -49 27023580514484224;-22264859196169 -51 27023580380299264;1822289273853 -47 2702358\
    0380270592;48013980656683 -51 27023580380267008;-18358796308737 -51 27023580380266560;14068463\
    023919 -51 27023580380266504;-4533237039027 -51 27023580380266497;68432462202497 -51 270235803\
    80266496;-3792875732261 -50 27023580378202112;-1211529842869 -48 27023580378173440;-4029836133\
    217 -51 27023580378169856;777583158555 -51 27023580378169408;2531074635531 -51 270235803781693\
    45;-8229640014455 -51 27023580378169344;8400495443729 -51 27023580376104960;20353195981969 -5\
    1 27023580376076288;2684158090759 -50 27023580376072704;-68822625509 -46 27023580376072256;131\
    06502453357 -51 27023580376072200;5268117579373 -48 27023580376072192;-20777216012835 -51 2702\
    3580111863808;-3648883744439 -49 27023580111835136;-30332764609713 -50 27023580111831552;-4808\
    5656127839 -51 27023580111831104;32270272315797 -50 27023580111831048;-5534239055711 -51 27023\
    580111831041;-40309056217743 -49 27023580111831040;-3387639555653 -51 27023580109766656;404916\
    9209405 -51 27023580109737984;-500608445723 -46 27023580109734400;-1398797492143 -49 270235801\
    09733952;-6714944046525 -50 27023580109733896;-22286930683273 -51 27023580109733889;1573161489\
    0495 -50 27023580109733888;48800701891333 -51 27023580107669504;-29395199044349 -50 2702358010\
    7640832;-10261493703875 -50 27023580107637248;-217619871473 -48 27023580107636800;431792536301\
    9 -51 27023580107636744;-139882700231055 -51 27023580107636736;881145559703 -48 27023580101378\
    048;3121167830997 -50 27023580101349376;2166161334693 -51 27023580101345792;-976323872425 -48 \
    27023580101345344;-7814781102399 -51 27023580101345281;39567406872151 -51 27023580101345280;-6\
    545756064599 -51 27023580099280896;1025455291533 -51 27023580099252224;3715795348987 -50 27023\
    580099248640;-706307392699 -50 27023580099248192;31614737901555 -51 27023580099248136;20078816\
    6703181 -51 27023580099248128;-3505150335933 -51 27023579977646080;-46203222011873 -51 2702357\
    9977617408;-78578823201 -47 27023579977613824;41717932947375 -51 27023579977613376;19257679925\
    737 -49 27023579977613313;-6932713027277 -46 27023579977613312;-12384881113077 -51 27023579973\
    451776;-747694513927 -51 27023579973423104;924698562409 -49 27023579973419520;7252576561697 -4\
    9 27023579973419072;-332588600005 -46 27023579973419016;-4224492100935 -51 27023579973419009;-\
    35422759707783 -50 27023579973419008;-45968033545407 -51 27023579965063168;-32088583282895 -5\
    0 27023579965034496;12028946038417 -50 27023579965030912;-5102396092167 -51 27023579965030464;\
    4575474439711 -48 27023579965030408;-5919755169549 -50 27023579965030401;106533736691105 -50 2\
    7023579965030400;-1122697773887 -50 27023579960868864;-27507692931049 -51 27023579960840192;-3\
    8280882537637 -51 27023579960836608;-2118169001223 -48 27023579960836160;31081026545615 -51 27\
    023579960836097;43477141522471 -50 27023579960836096;-13953646457445 -50 27023579910537216;-17\
    52786967721 -50 27023579910508544;-24944973902299 -50 27023579910504960;-15227135348451 -51 27\
    023579910504512;77760216317687 -51 27023579910504449;-23715000371931 -51 27023579910504448;-23\
    764700560803 -51 27023579906342912;-3633139142387 -48 27023579906314240;-6184345565805 -50 270\
    23579906310656;-26650827489987 -51 27023579906310208;-2577879377067 -49 27023579906310152;-505\
    9656883713 -51 27023579906310145;-4514149531937 -47 27023579906310144;-12742047875075 -51 2702\
    3579897954304;-12779612088399 -50 27023579897925632;-5860706256679 -50 27023579897922048;-8216\
    0172187217 -51 27023579897921600;74836978164629 -51 27023579897921544;1647100275177 -51 270235\
    79897921537;416909430295847 -51 27023579897921536;-14336836062985 -51 27023579893760000;-96870\
    012676353 -51 27023579893731328;17479653571 -48 27023579893727744;-17952951990137 -51 27023579\
    893727296;1592780737375 -46 27023579893727233;-126073390698245 -51 27023579893727232;-13756022\
    699621 -51 27023579891662848;-53953195034715 -51 27023579891634176;-3568248587671 -51 27023579\
    891630592;-4831914649499 -49 27023579891630144;5486256134993 -50 27023579891630081;87969015044\
    97 -48 27023579891630080;-1120426405835 -49 27023245372817472;-10906946734473 -51 270232453728\
    17416;-2900256123661 -51 27023245368623168;-2451867949387 -50 27023245368623112;4809473346753 \
    -51 27023245238600192;-2942711099419 -51 27023245238599688;-15716289042849 -51 270232452344058\
    88;-349383422257 -51 27023245234405440;-6899573998015 -51 27023245234405384;-11102698305891 -5\
    1 27023245232308288;2714453568743 -51 27023245232308232;-5200813115033 -51 27023245230211584;-\
    255291622931 -48 27023245230211080;861538179931 -50 27023245171490880;-438564809281 -45 270232\
    45171490824;-39591135584281 -51 27023245167296576;-11125992145575 -50 27023245167296520;266778\
    3777901 -48 27023245163102720;-41691524639329 -51 27023245163102272;-124998238131025 -51 27023\
    245163102216;-27293412253511 -51 27023245104382016;-9162458848981 -51 27023245104381960;403561\
    056901 -47 27023245100187712;1241570325953 -51 27023245100187656;240725559567 -49 270232450959\
    93856;1206210843961 -51 27023245095993408;7277170273803 -51 27023245095993352;-47950677977 -5\
    1 27023245093896256;11801114418889 -51 27023245093896200;2740155481445 -50 27023245091799104;-\
    17727902946849 -51 27023245091799048;-1063081222179 -47 27023244970164736;-12967836497139 -51 \
    27023244970164232;-11631904321239 -50 27023244965970432;-9196764944637 -51 27023244965969984;1\
    702799240345 -49 27023244965969928;-10083708799803 -51 27023244963873280;-9998763739007 -51 27\
    023244963872832;-9789018652827 -50 27023244963872776;1444460483135 -51 27023244961776128;-9300\
    428105193 -51 27023244961775624;7051041227829 -51 27023244959678976;7492511692269 -50 27023244\
    959678528;50903348926285 -51 27023244959678472;-40400820770877 -51 27023244957581824;222197297\
    2337 -51 27023244957581376;-32431229328535 -51 27023244957581320;-4980532051275 -51 2702324495\
    5484224;16729818870761 -51 27023244955484168;-15713334651407 -51 27023244953387520;-1427233547\
    5469 -51 27023244953387016;2832086386779 -51 27023244903055424;-499071768131 -51 2702324490305\
    5368;-14208930468979 -50 27023244898861120;-2394682945199 -48 27023244898861064;-363521306436\
    7 -50 27023244894667264;5701736889479 -49 27023244894666816;16065993814159 -51 270232448946667\
    60;10675948701735 -51 27023244892569664;-650048512731 -50 27023244892569608;4075607223265 -51 \
    27023244890472512;-2593304542557 -51 27023244890472456;-273149200945 -50 27023244886278656;821\
    210171993 -51 27023244886278208;-1654853628271 -48 27023244886278152;3335188332919 -51 2702324\
    4884181056;-7947903072607 -51 27023244884181000;-3264443559009 -51 27023243359584256;610188062\
    561 -51 27023243359555584;1129955689409 -50 27023243225366528;-11996834453065 -51 270232432253\
    37856;-14341112364277 -51 27023243091148800;-22482485892645 -51 27023243091120128;-17020103331\
    43 -51 27023243086954496;1793339158253 -49 27023243086925824;-365743981725 -47 270232430848573\
    44;7115873651485 -51 27023243084828672;1302033647719 -51 27023243082760192;-1809051132771 -49 \
    27023243082731520;-269248841581 -51 27023243024039936;392897098497 -50 27023243024011264;-1030\
    6342563667 -51 27023243019845632;6692136748515 -50 27023243019816960;964818347573 -51 27023243\
    015651328;-264114608363 -47 27023243015622656;3162672496067 -50 27023242956931072;-94540795070\
    21 -50 27023242956902400;-2976405876311 -50 27023242948542464;-1907580609693 -50 2702324294851\
    3792;3426097163595 -51 27023242946445312;6229061329197 -51 27023242946416640;5941218775969 -5\
    1 27023242822713344;3620875565639 -50 27023242822684672;-1248092809873 -51 27023242818519040;-\
    21733789349951 -51 27023242818490368;2632881595177 -50 27023242816421888;-33299743589423 -51 2\
    7023242816393216;-2701455777897 -50 27023242814324736;2899703927687 -49 27023242814296064;-374\
    9269341343 -51 27023242812227584;1045311401403 -50 27023242812198912;3001466825735 -51 2702324\
    2810130432;-8478752316993 -49 27023242810101760;8254960915245 -51 27023242808033280;-405160157\
    2355 -50 27023242808004608;-1283954810787 -51 27023242805936128;12561356802209 -51 27023242805\
    907456;858611757109 -48 27023236917133312;12109654435083 -50 27023236917100608;-3502744117971 \
    -51 27023236782915584;11442010688811 -51 27023236782883328;-529183210865 -48 27023236782882880;\
    -9981461758121 -51 27023236782882824;23422304351919 -51 27023236778689024;-3924240253021 -50 \
    27023236778688520;-10792922809045 -51 27023236715806720;6957432164059 -51 27023236715774016;-1\
    0541267615191 -51 27023236711612416;-6026840568093 -51 27023236711580160;42536761919 -50 27023\
    236711579712;-21109631220067 -51 27023236711579656;19463505583793 -51 27023236709515264;-68195\
    69483835 -51 27023236709482560;-24113246471093 -51 27023236648697856;9792129369131 -51 2702323\
    6648665600;6395124126495 -51 27023236648665152;3739685047511 -51 27023236648665096;-7180795055\
    857 -51 27023236644503552;-10572863077391 -51 27023236644471296;-4809757619191 -50 27023236644\
    470848;-4695287424391 -51 27023236644470792;-26597590445223 -51 27023236642406400;-13465789884\
    485 -50 27023236642374144;-3342659236527 -50 27023236642373696;2472767403405 -49 2702323664237\
    3640;-1054424330761 -49 27023236640309248;-271106773237 -51 27023236640276992;-749086084427 -4\
    9 27023236640276544;-9424454099971 -51 27023236640276488;-855897649241 -51 27023236581588992;1\
    4666444006485 -50 27023236581556736;8178229287521 -51 27023236581556288;-24397384386035 -50 27\
    023236581556232;-2646039229151 -50 27023236577394688;-44745514229225 -51 27023236577362432;-25\
    6001080509 -48 27023236577361984;-12316965478225 -50 27023236577361928;-4978406575293 -51 2702\
    3236575297536;-15458690496615 -51 27023236575265280;31134493464839 -51 27023236575264832;-2934\
    7112055643 -50 27023236575264776;304800602681 -47 27023236573200384;-21251957078869 -51 270232\
    36573168128;53605704187 -48 27023236573167680;-25522722679837 -51 27023236573167624;7574057013\
    081 -50 27023236514480128;13517362864835 -51 27023236514447872;-4857805576429 -51 270232365144\
    47424;3044909984521 -50 27023236514447368;-4896106282965 -51 27023236510253568;-1204151411528\
    9 -50 27023236510253064;1602765867457 -49 27023236508188672;-3222923642699 -50 270232365081564\
    16;-7675235084661 -51 27023236508155968;7334558454217 -51 27023236508155912;5039024712383 -51 \
    27023236506091520;1559012194645 -47 27023236506059264;-9281677991507 -51 27023236506058816;-16\
    72942825071 -50 27023236506058760;3239942978243 -51 27023236503994368;16350121165943 -51 27023\
    236503962112;7590596811 -42 27023236503961664;26227121583239 -51 27023236503961608;-2566353189\
    063 -51 27023236501864960;-6849977975129 -51 27023236501864456;-7345064292631 -51 270232363802\
    62400;-4108478800783 -49 27023236380230144;-136368217185 -44 27023236380229696;-8187830181959 \
    -50 27023236380229640;6597844227713 -51 27023236376068096;-5484473114249 -49 27023236376035840;\
    -52443629851259 -51 27023236376035392;-156541188877 -46 27023236376035336;-346756030205 -45 2\
    7023236373970944;-946545386519 -51 27023236373938688;-9380996909669 -48 27023236373938240;-141\
    13359194209 -51 27023236373938184;6367931362941 -48 27023236371873792;-3715093480967 -49 27023\
    236371841536;2223477472299 -50 27023236371841088;-2535097358793 -51 27023236371841032;26194641\
    24811 -48 27023236369776640;7301168891865 -48 27023236369744384;-12060421782971 -50 2702323636\
    9743936;26944655240277 -51 27023236369743880;-8099099991297 -51 27023236367679488;-86483003389\
    81 -50 27023236367647232;-26518634932185 -50 27023236367646784;-13380653881045 -51 27023236367\
    646728;1123404919801 -51 27023236363485184;-21975779170181 -51 27023236363452928;2729856077757\
    3 -51 27023236363452480;1607640075201 -50 27023236363452424;-1005058769611 -48 270232363131535\
    36;8829845787073 -51 27023236313121280;-38967909586307 -51 27023236313120832;-7500494755253 -5\
    1 27023236313120776;6111662846595 -50 27023236308959232;527425164203 -51 27023236308926976;410\
    33573235543 -51 27023236308926528;-38421022058291 -51 27023236308926472;-5530716418045 -50 270\
    23236306862080;-9142443741787 -51 27023236306829824;-1676442232865 -50 27023236306829376;-1428\
    305770793 -50 27023236306829320;5788167839247 -51 27023236304764928;-1740555325567 -51 2702323\
    6304732672;311893753425 -50 27023236304732224;-1831210352373 -51 27023236304732168;41832645438\
    57 -51 27023236302667776;22428053874345 -51 27023236302635520;-6804994354779 -51 2702323630263\
    5072;2006920833361 -51 27023236302635016;-1326507038083 -48 27023236300570624;-90937542001 -4\
    7 27023236300538368;92895550459 -45 27023236300537920;2283612104189 -49 27023236300537864;9075\
    470849639 -49 27023236296376320;-3515080881055 -49 27023236296344064;-27430052038481 -50 27023\
    236296343616;35595698069 -46 27023236296343560;-7740214775015 -50 27023236294279168;3634829834\
    57 -47 27023236294246912;43631322620541 -51 27023236294246464;-848928329317 -46 27023236294246\
    408;-4194833913759 -51 27023234769649664;579450391425 -48 27023234769620992;5150963551767 -51 \
    27023234769617408;39515229401347 -51 27023234769616960;-5950121580711 -50 27023234769616897;17\
    6398188528521 -51 27023234769616896;-24462343023685 -51 27023234635431936;20114966918245 -49 2\
    7023234635403264;-27917831947071 -51 27023234635399680;-108251444981045 -51 27023234635399232;\
    -6144707645541 -47 27023234635399169;-69718857933891 -49 27023234635399168;-11128767352703 -5\
    0 27023234568323072;-42573202432533 -51 27023234568294400;-11313905562233 -50 2702323456829081\
    6;-18837219460283 -51 27023234568290368;1266914490637 -48 27023234568290305;-397911211671047 -\
    51 27023234568290304;-326583841771 -50 27023234564128768;-4090692217967 -49 27023234564100096;\
    -19660178943495 -51 27023234564096512;10022440312067 -49 27023234564096064;7010224505489 -49 2\
    7023234564096001;19893956758447 -50 27023234564096000;634244073459 -51 27023234562031616;42244\
    361631479 -51 27023234562002944;-10243548654369 -51 27023234561999360;27789459173565 -51 27023\
    234561998912;46014787980411 -51 27023234561998849;7127804269777 -47 27023234561998848;79640112\
    12691 -51 27023234501214208;-26234111623559 -51 27023234501185536;-7638394854645 -50 270232345\
    01181952;-3688351908785 -49 27023234501181504;-67446504738119 -51 27023234501181441;2980121107\
    26639 -51 27023234501181440;31294357235723 -51 27023234497019904;126424684436889 -51 270232344\
    96991232;43496222306455 -51 27023234496987648;-91389850307533 -51 27023234496987200;9906713071\
    0339 -51 27023234496987137;79460056154039 -51 27023234496987136;-48767085395 -47 2702323449492\
    2752;10770696851597 -50 27023234494894080;47197591614013 -51 27023234494890496;-8824562345639 \
    -48 27023234494890048;832289082149 -48 27023234494889985;-269282071689971 -51 2702323449488998\
    4;-11123021598503 -51 27023234492825600;6661674899113 -49 27023234492796928;-1882740561969 -4\
    9 27023234492793344;1595195016669 -47 27023234492792896;-9095111211169 -50 27023234492792833;2\
    19604566542879 -51 27023234492792832;-62008792367757 -51 27023234434105344;-19191295104079 -5\
    0 27023234434076672;-345874753741 -51 27023234434073088;19953915961407 -50 27023234434072640;-\
    12513839944589 -50 27023234434072577;-378057315633345 -51 27023234434072576;71431842019 -47 27\
    023234429911040;114047412359051 -51 27023234429882368;-2594420633781 -51 27023234429878784;-13\
    9564358242033 -51 27023234429878336;643721905683 -48 27023234429878273;52585147285471 -50 2702\
    3234429878272;22268386100715 -49 27023234427813888;25040976143585 -50 27023234427785216;763788\
    5686451 -50 27023234427781632;-11146270517885 -49 27023234427781184;71827125862857 -51 2702323\
    4427781121;91323822827929 -49 27023234427781120;-39272327288957 -51 27023234425716736;74081302\
    216979 -51 27023234425688064;-3146802028559 -49 27023234425684480;-5516832344511 -50 270232344\
    25684032;73801074107139 -51 27023234425683969;-267523083214269 -51 27023234425683968"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "590603836\
    4293 -48 27023234423619584;-2667211613979 -47 27023234423590912;-23491626383681 -51 2702323442\
    3587328;-24771284532755 -50 27023234423586880;33738322879011 -51 27023234423586817;20904161482\
    6097 -51 27023234423586816;-109019967369 -50 27023234366996480;4703579259993 -49 2702323436696\
    7808;836360769557 -51 27023234366964224;-9580818992941 -50 27023234366963776;5147300934517 -5\
    1 27023234366963713;-90732298029601 -50 27023234366963712;-6553276881645 -51 27023234360705024;\
    -1010559647529 -51 27023234360676352;-565298447921 -49 27023234360672768;3501316162621 -51 27\
    023234360672320;6300724071475 -50 27023234360672257;21420110248757 -50 27023234360672256;17386\
    38721317 -50 27023234358607872;10669955257631 -50 27023234358579200;15187770977253 -51 2702323\
    4358575616;-23242768451819 -51 27023234358575168;4327960679829 -49 27023234358575105;711037123\
    1139 -51 27023234358575104;11354957564767 -50 27023234356510720;25626668689409 -51 27023234356\
    482048;-229427296193 -48 27023234356478464"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength31 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows.length = 512
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15596).take 277) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows).drop
        236).take 277 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 236 277 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.leftWindowLength31 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3185).take 235) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows).drop
        113).take 235 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 113 235
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rightWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "364162494894345108088414305797256959161399067842746130999774293293139\
    9536813469461993571505969318183317738788505427007048848070876703055915887912988183782486\
    9284714235422839805803042769474468862866987666251648472309712880239973433967361084358656")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15596).take 277)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3185).take 235) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-13496718966383 -50 27023234356478016;585\
    9932215451 -49 27023234356477953;1906230061065 -46 27023234356477952;13135494004381 -51 270232\
    34232778752;33899584499923 -51 27023234232750080;-17426770732325 -50 27023234232746496;-280413\
    42327377 -50 27023234232746048;6012228034125 -51 27023234232745985;-273776381735313 -51 270232\
    34232745984;27448193123 -43 27023234228584448;71874588880727 -51 27023234228555776;40006933858\
    683 -51 27023234228552192;-51482459243433 -51 27023234228551744;-8645820975995 -50 27023234228\
    551681;-16993603581487 -50 27023234228551680;-7132960703267 -51 27023234226487296;231429654695\
    73 -50 27023234226458624;47758083713117 -51 27023234226455040;22579130226975 -50 2702323422645\
    4592;4990642926389 -50 27023234226454529;-15090122797971 -51 27023234226454528;46557944789535 \
    -51 27023234224390144;9489003311151 -51 27023234224361472;-8510708072895 -51 27023234224357888;\
    -34125736570445 -50 27023234224357440;50240125654377 -51 27023234224357377;-19840160592959 -4\
    8 27023234224357376;34136342497951 -51 27023234222292992;16326686043633 -49 27023234222264320;\
    58416900814363 -51 27023234222260736;-9866732498973 -51 27023234222260288;24044041623291 -50 2\
    7023234222260225;-15608641932189 -50 27023234222260224;-4124481245643 -51 27023234220195840;47\
    141209727161 -51 27023234220167168;21994020140867 -51 27023234220163584;-24752482875825 -51 27\
    023234220163136;-16940812582441 -50 27023234220163073;317847240591 -46 27023234220163072;30819\
    990993 -48 27023234216001536;35607647187957 -51 27023234215972864;18312568162539 -51 270232342\
    15969280;14812344217831 -51 27023234215968832;-27858736992129 -51 27023234215968769;9197991203\
    9951 -51 27023234215968768;-492480392413 -50 27023232622166016;8405694065415 -51 2702323262213\
    7344;-337570436707 -45 27023232622133312;-14041195065509 -51 27023232622133249;-175090654113 -\
    51 27023232622133248;4169153451543 -50 27023232487948288;7181192028645 -51 27023232487919616;3\
    81225113495 -47 27023232487915584;-6445130732179 -51 27023232487915521;-216340693187 -51 27023\
    232487915520;780790059523 -47 27023232353730560;6738317555853 -49 27023232353701888;-116342534\
    91305 -50 27023232353698304;5004612955081 -51 27023232353697856;-17715224507395 -51 2702323235\
    3697793;20149423673389 -49 27023232353697792;-2052291427417 -49 27023232349536256;-22841914731\
    35 -48 27023232349507584;-7876057254379 -51 27023232349504000;437284059853 -50 270232323495035\
    52;-1841416792893 -50 27023232349503489;-17508792126529 -51 27023232349503488;7514720045577 -5\
    1 27023232347439104;-2483268965509 -49 27023232347410432;-3657419343225 -48 27023232347406400;\
    15605489027487 -50 27023232347406337;7875908847255 -49 27023232347406336;12376320411949 -51 27\
    023232345341952;-6011337304069 -51 27023232345313280;-8549506883441 -49 27023232345309696;-260\
    2815985371 -48 27023232345309248;-2899781316211 -51 27023232345309185;17995873569499 -50 27023\
    232345309184;-632981631885 -48 27023232286621696;4921160741751 -51 27023232286593024;998267396\
    7331 -50 27023232286588992;2313732538509 -50 27023232286588929;-71781076909805 -51 27023232286\
    588928;15774212447141 -51 27023232282427392;968359047785 -48 27023232282398720;31416381377 -4\
    5 27023232282394688;-74920226945 -48 27023232282394625;4754701609111 -49 27023232282394624;711\
    2261414189 -50 27023232278233088;632142568827 -51 27023232278204416;15081121913215 -51 2702323\
    2278200832;-28386818246383 -51 27023232278200384;31288081028985 -51 27023232278200321;-6606618\
    4791945 -49 27023232278200320;-13706939192789 -51 27023232276135936;37772949607 -49 2702323227\
    6107264;11695778816817 -51 27023232276103232;-5690337515413 -50 27023232276103169;-10625927850\
    227 -48 27023232276103168;6160007630433 -51 27023232219512832;-5158063983287 -50 2702323221948\
    4160;9728901282745 -50 27023232219480128;1361466640189 -48 27023232219480065;8607288836145 -5\
    1 27023232219480064;-126835136455 -47 27023232211124224;1085041400561 -50 27023232211095552;45\
    51143497371 -50 27023232211091968;-1882647678955 -48 27023232211091520;10611616678297 -50 2702\
    3232211091457;-38312370018267 -51 27023232211091456;-955243657405 -50 27023232209027072;330648\
    300083 -50 27023232208998400;-3358730226869 -51 27023232208994368;-10726234275845 -51 27023232\
    208994305;-7625675809525 -51 27023232208994304;244750092317 -46 27023232018186240;-45713572694\
    11 -50 27023232018157568;-5345220620137 -48 27023232018153536;-15060751247725 -51 270232320181\
    53473;38239720208127 -51 27023232018153472;-551575046737 -48 27023232013991936;-2356865621156\
    7 -51 27023232013963264;-209999038551 -50 27023232013959232;1752872391263 -48 2702323201395916\
    9;444776501533 -51 27023232013959168;-19053067990999 -51 27023232009797632;-19968407250601 -5\
    1 27023232009768960;-14537419658123 -50 27023232009765376;-9220136929929 -49 27023232009764928;\
    3577501067127 -49 27023232009764865;144165433472293 -51 27023232009764864;-772636925375 -47 2\
    7023232007700480;104617914507 -44 27023232007671808;4028672279987 -51 27023232007667776;-24143\
    01265879 -48 27023232007667713;67557208610867 -51 27023232007667712;859095178923 -51 270232320\
    05603328;2702756929591 -49 27023232005574656;10734411349181 -51 27023232005570624;700833311768\
    3 -51 27023232005570561;3000961855307 -51 27023232005570560;3234348729571 -50 2702323199931187\
    2;7768079037885 -51 27023231999283200;-220251700423 -48 27023231999279168;617089859425 -51 270\
    23231999279105;-13129382065693 -51 27023231999279104;1343208845 -47 27023230474682368;11431425\
    820685 -51 27023230474653696;-3838458779881 -51 27023230474649664;-2361747380881 -51 270232304\
    74649608;824620202895 -48 27023230474649600;35180052504983 -51 27023230340464640;-308759340178\
    7 -50 27023230340435968;1165470924671 -47 27023230340431936;-2876384559923 -51 270232303404318\
    80;23842982596171 -51 27023230340431872;-31673828708823 -51 27023230336270336;131569060741 -4\
    4 27023230336241664;7322620294861 -49 27023230336237632;8415566888853 -51 27023230336237576;99\
    435625378349 -51 27023230336237568;1360597125727 -47 27023230206246912;885342431187 -49 270232\
    30206218240;-32770632627117 -51 27023230206214656;-92489936751 -43 27023230206214208;-15586570\
    597627 -51 27023230206214152;-3487943416649 -46 27023230206214144;22668659890223 -51 270232302\
    02052608;-12731160726781 -50 27023230202023936;32503682882365 -51 27023230202020352;-922987608\
    10051 -51 27023230202019904;10708399287533 -51 27023230202019848;-3144402518811 -49 2702323020\
    2019840;-10856412143255 -49 27023230199955456;-5252556558377 -48 27023230199926784;-2016474639\
    3921 -50 27023230199922752;9984954350855 -51 27023230199922696;-99379608599729 -51 27023230199\
    922688;60556713608863 -51 27023230197858304;9252119931253 -50 27023230197829632;5843237644731\
    3 -51 27023230197826048;-12739678737477 -49 27023230197825600;18956571889633 -50 2702323019782\
    5544;197734440821143 -51 27023230197825536;45289461592275 -50 27023230139138048;-3209045284394\
    7 -51 27023230139109376;139338628370213 -51 27023230139105344;13313736144287 -50 2702323013910\
    5288;7427475946961 -46 27023230139105280;15048798310485 -50 27023230134943744;64407681218941 -\
    50 27023230134915072;56622855440561 -50 27023230134911040;12729672447393 -50 27023230134910984;\
    -84047330052225 -50 27023230134910976;80447137944317 -50 27023230130749440;31049118760569 -5\
    0 27023230130720768;22440747019107 -49 27023230130717184;-18755824271161 -48 27023230130716736;\
    -1805102548489 -51 27023230130716680;-59217849281547 -47 27023230130716672;1084414955221 -51 \
    27023230072029184;-18421809784307 -51 27023230072000512;31259592011597 -51 27023230071996480;-\
    11312783877763 -51 27023230071996424;-64557264962095 -51 27023230071996416;-8168765750261 -51 \
    27023230067834880;12374076974669 -51 27023230067806208;15221591411965 -51 27023230067802176;-1\
    9170227139215 -51 27023230067802120;-25866520186263 -51 27023230067802112;-36534584854903 -51 \
    27023230063640576;-12948967905983 -51 27023230063611904;26045954739353 -49 27023230063608320;4\
    391814578309 -51 27023230063607872;-12537071474759 -51 27023230063607816;-127857482291837 -50 \
    27023230063607808;14866112196245 -51 27023230061543424;32888735956483 -51 27023230061514752;-7\
    5694432889413 -50 27023230061510720;9287223691063 -51 27023230061510664;83307371912839 -49 270\
    23230061510656;1110083935085 -50 27023230059446272;-32771533788951 -51 27023230059417600;19998\
    524075841 -50 27023230059413568;1497454833025 -47 27023230059413512;48427997936589 -50 2702323\
    0059413504;-10012423964245 -51 27023226179686400;523820785767 -51 27023225844170752;3938863708\
    985 -50 27023225844142080;4092396385389 -50 27023225839947776;7560991431419 -51 27023225642844\
    160;3392346532631 -48 27023225642815488;5922438015881 -51 27023225638649856;-1250779837241 -5\
    1 27023225638621184;-3663768452257 -48 27023225636524032;-6146693730417 -49 27023225634426880;\
    16568139453425 -51 27023225632358400;10364678963365 -51 27023225632329728;689142915483 -47 270\
    23225628164096;-353516691457 -47 27023225628135424;3765458084709 -50 27023225626066944;9722927\
    398879 -49 27023225626038272;35411591248515 -51 27023107933864448;14508462491079 -51 270231079\
    33863944;23160285830413 -51 27023107929670144;-6779236207313 -51 27023107929669640;-1580324558\
    7579 -51 27023107795456000;-6020559340545 -50 27023107795452416;-6322278515509 -50 27023107795\
    451968;-1877717556929 -48 27023107795451912;-14902902245257 -50 27023107791258112;917814192156\
    5 -50 27023107791257608;-2192446324761 -48 27023107728347136;-12965119495079 -50 2702310772834\
    3552;8180204586281 -50 27023107728343104;-37090542001859 -51 27023107728343048;-5631106014469 \
    -48 27023107724149248;-12035919406305 -49 27023107724148744;4292112257569 -49 2702310759832371\
    2;20408978887673 -51 27023107598319680;9353982282675 -51 27023107594129408;-9910292267869 -51 \
    27023107594125824;-2128369781697 -51 27023107594125376;-2569526409069 -50 27023107594125320;-5\
    628038758135 -49 27023107589935104;11768784109185 -51 27023107589931520;13321824362319 -51 270\
    23107589931072;-26304498685241 -51 27023107589931016;42589775480459 -51 27023107587837952;6446\
    47660163 -50 27023107587834368;4051408270143 -51 27023107587833920;57702850098649 -51 27023107\
    587833864;-4096772167365 -51 27023107585737216;-1134601667743 -48 27023107585736712;9300844760\
    27 -51 27023107583643648;-27361535287111 -51 27023107583639616;9162079672159 -51 2702310746410\
    5984;-4672837783597 -51 27023107464102400;-6933829289639 -51 27023107464101952;8222061725387 -\
    51 27023107464101896;8893251506147 -51 27023107459911680;1768054954239 -49 27023107459908096;-\
    2593392399345 -50 27023107459907648;-3531172872989 -51 27023107459907592;18135732973609 -50 27\
    023107455717376;-10466694322919 -50 27023107455713792;3283204939165 -51 27023107455713344;7588\
    998548077 -50 27023107455713288;-561902032613 -48 27023107453620224;2932436884849 -51 27023107\
    453616640;13549726676747 -50 27023107453616192;3509067164153 -51 27023107453616136;-5762914673\
    477 -51 27023107451523072;11762364103607 -51 27023107451519488;-612426726441 -48 2702310745151\
    9040;-672663145727 -46 27023107451518984;-7347943643645 -51 27023107449425920;-9903490481119 -\
    50 27023107449422336;-488080656427 -50 27023107449421888;-482164218749 -50 27023107449421832;1\
    218220750423 -50 27023107447325184;27373409405895 -51 27023107447324680;5280795259859 -51 2702\
    3107445231616;2265515276319 -50 27023107445228032;-4119347463087 -51 27023107445227584;-239014\
    1530421 -51 27023107445227528;1690616853697 -51 27023090888216576;-2842626298181 -51 270230908\
    88212544;-3908340503597 -50 27023090753998848;4055254417139 -51 27023090753994816;853090923518\
    1 -50 27023090619781120;7352526143023 -51 27023090619777088;-6500328029799 -51 270230906155868\
    16;-7925011996269 -51 27023090615582784;-243596394181 -45 27023090611392512;15734320715419 -5\
    1 27023090611388480;-55368409387021 -51 27023090552672256;-9327935259085 -49 27023090552668224;\
    779940388379 -48 27023090548477952;-19157067807571 -51 27023090548473920;39236274930697 -51 2\
    7023090544283648;-17069739347257 -49 27023090544279616;16996464237 -41 27023090418454528;27870\
    876622377 -51 27023090418450496;83224216787 -49 27023090414260224;-10805823430341 -51 27023090\
    414256192;10122801980405 -51 27023090410065920;24898048558939 -50 27023090410061888;7041266308\
    207 -49 27023090407968768;5804016144695 -49 27023090407964736;1496084545467 -48 27023090403774\
    464;-7966640702969 -51 27023090403770432;-84312583417 -46 27023090351345664;26408849975671 -5\
    1 27023090351341632;12141196748875 -51 27023090347151360;-1941439957453 -49 27023090347147328;\
    2571645822779 -50 27023090342957056;9478325779509 -51 27023090342953024;424581893031 -51 27023\
    090340859904;4228164362687 -51 27023090340855872;94535516907 -44 27023090336665600;28796690342\
    95 -50 27023090336661568;-2188174867339 -49 27023090334568448;14246999379823 -51 2702309033456\
    4416;18564008227955 -51 27023090284236800;27191767141393 -50 27023090284232768;586249714199 -4\
    8 27023090280042496;179670560155 -47 27023090280038464;-1193392128627 -51 27023090275848192;-1\
    93896590183 -51 27023090275844160;-4978848993351 -49 27023090273751040;13475894098655 -48 2702\
    3090273747008;-5116347347729 -50 27023090269556736;3098606386269 -49 27023090269552704;-145831\
    53673961 -51 27023090267459584;38388683299343 -51 27023090267455552;-788675798655 -47 27023090\
    265362432;57757424579359 -51 27023090265358400;929622625169 -49 27023088740761600;104693878629\
    7 -51 27023088740732928;3146594496033 -51 27023088740729344;-5046948281707 -51 270230887407288\
    96;8041462202415 -50 27023088740728840;-7952461622745 -50 27023088740728832;-3875204493479 -4\
    8 27023088606543872;4275619871151 -49 27023088606515200;10967717301095 -49 27023088606511616;9\
    985016718673 -48 27023088606511168;85300642919973 -51 27023088606511112;13544563350753 -49 270\
    23088606511104;-91450787642727 -51 27023088602349568;1602673982293 -51 27023088602320896;-5354\
    521236347 -51 27023088602317312;99156106560489 -51 27023088602316864;-4301270709373 -50 270230\
    88602316808;17050849369127 -51 27023088602316800;-27851794629027 -51 27023088472326144;3324847\
    567277 -49 27023088472297472;-901876261389 -48 27023088472293888;20182713858135 -51 2702308847\
    2293440;-14625267261903 -51 27023088472293384;66993398324191 -51 27023088472293376;37854029511\
    89 -50 27023088468131840;-12417567329387 -50 27023088468103168;11863517621047 -49 270230884680\
    99584;20244577125229 -51 27023088468099136;-18260105142739 -51 27023088468099080;-794166510921\
    29 -51 27023088468099072;-12157675244901 -51 27023088463937536;-15907054533383 -51 27023088463\
    908864;-6607512275107 -51 27023088463905280;8757504789027 -50 27023088463904832;-210647719598\
    7 -48 27023088463904776;94011414135959 -51 27023088463904768;489700455259 -50 2702308840521728\
    0;7699883753921 -49 27023088405188608;7663725046067 -51 27023088405185024;-7181918321019 -50 2\
    7023088405184576;-74069592843207 -51 27023088405184520;-8909759363277 -47 27023088405184512;20\
    065706086693 -51 27023088401022976;9427504613497 -51 27023088400994304;-35810462195 -51 270230\
    88400990720;-30243050222045 -51 27023088400990272;6375735689059 -51 27023088400990216;96235675\
    200421 -51 27023088400990208;-6634100517399 -50 27023088396828672;-14997756301633 -51 27023088\
    396800000;2899449634901 -50 27023088396796416;-7387412823121 -51 27023088396795968;-1351109260\
    2597 -51 27023088396795912;25036309622377 -50 27023088396795904;1446427891549 -49 270230882709\
    99552;-7674265594009 -51 27023088270970880;-4606248516971 -49 27023088270967296;1070556563989\
    3 -50 27023088270966848;13118792405183 -51 27023088270966792;20353416378351 -51 27023088270966\
    784;22183785117001 -51 27023088266805248;-23457433999519 -51 27023088266776576;-5262735621591 \
    -50 27023088266772992;-945261269173 -50 27023088266772544;8950457475867 -51 27023088266772488;\
    -93608172650277 -51 27023088266772480;-6143669942869 -51 27023088262610944;3611387318617 -50 2\
    7023088262582272;-1273727906107 -47 27023088262578688;-1037046979483 -48 27023088262578240;-53\
    09626590545 -51 27023088262578184;11001721938779 -49 27023088262578176;4399755455903 -49 27023\
    088260513792;10872381334729 -51 27023088260485120;-379675808455 -49 27023088260481536;17484682\
    438153 -50 27023088260481088;413148167099 -47 27023088260481032;-10458357909625 -50 2702308826\
    0481024;-8001342274335 -50 27023088256319488;-3241884359869 -49 27023088256290816;-71063175753\
    1 -51 27023088256287232;-4472569293787 -51 27023088256286784;5817774652635 -51 270230882562867\
    28;-32806734173873 -51 27023088256286720;15823157800131 -51 27023088203890688;1882381393465 -4\
    9 27023088203862016;977005431845 -48 27023088203858432;-18313974786491 -50 27023088203857984;-\
    22821926629031 -51 27023088203857928;14179115737217 -51 27023088203857920;-12021548421741 -49 \
    27023088199696384;-9396778712421 -51 27023088199667712;-23974375189965 -51 27023088199664128;1\
    3847488592761 -49 27023088199663680;-38170178472689 -50 27023088199663624;-97067809360581 -50 \
    27023088199663616;-32052620463609 -51 27023088195502080;7446359013569 -50 27023088195473408;56\
    04048842443 -51 27023088195469824;-9737128202129 -51 27023088195469376;784068425021 -48 270230\
    88195469320;21694564796301 -51 27023088195469312;10887770139079 -50 27023088193404928;30103384\
    904731 -51 27023088193376256;-11944191416031 -51 27023088193372672;-513722266853 -47 270230881\
    93372224;53012584096947 -51 27023088193372168;-156452329792413 -51 27023088193372160;-70379708\
    46941 -49 27023088189210624;14829656595255 -51 27023088189181952;18228933598921 -51 2702308818\
    9178368;-23666132487071 -51 27023088189177920;2067097053449 -51 27023088189177864;-31124424375\
    229 -50 27023088189177856;15804937663267 -51 27023088187113472;-254753708179 -49 2702308818708\
    4800;-4825266979095 -51 27023088187081216;-1689450244883 -49 27023088187080768;-2999610090261\
    7 -51 27023088187080712;109089823476917 -51 27023088187080704;2288345317697 -50 27023022168768\
    512;11175284687 -47 27023022168739840;2315598897887 -50 27023022168735808;-4801817344981 -50 2\
    7023022168735752;18142443668421 -51 27023022168735744;5826445134521 -51 27023022034550784;4587\
    8238559667 -51 27023022034522112;25570026747025 -50 27023022034518080"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "27173884053727 -51 27023\
    022034518024;83748170410537 -51 27023022034518016;-4329989187055 -49 27023022030356480;3022875\
    5174693 -51 27023022030327808;-54719987310285 -51 27023022030323776;27693048724741 -51 2702302\
    2030323720;4933827970055 -47 27023022030323712;13207715080213 -51 27023021833224192;-724621149\
    0841 -51 27023021833195520;-2620848428495 -47 27023021833191488;-2886914804345 -48 27023021833\
    191432;-56269718417463 -51 27023021833191424;14287567573413 -51 27023021829029888;-78022502569\
    67 -50 27023021829001216;1051634151407 -49 27023021828997184;-15699504955955 -51 2702302182899\
    7128;-21444995831301 -49 27023021828997120;373723500227 -47 27023021631897600;-13116931138569 \
    -50 27023021631868928;-5527362522983 -50 27023021631865344;-4423322417691 -51 2702302163186489\
    6;-8479064960967 -50 27023021631864840;2736641126735 -51 27023021631864832;-19874194344559 -5\
    0 27023021627703296;-38561657227683 -51 27023021627674624;26035747633415 -50 27023021627671040"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15873).take 380) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows).drop
        1).take 380 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 1 380 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.leftWindowLength31 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3420).take 132) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows).drop
        348).take 132 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 348 132
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rightWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "114909422147958068723515170988144037408502356439273174018693112421170\
    8101546711590428738871305925959834768765462953153392595568382863604220435858595269439496\
    71964106484754108323346634612120424446748179330710036807680")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 15873).take 380)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3420).take 132) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-11756788358243 -51 27023021627670592;908\
    5677203259 -49 27023021627670536;-26571197356423 -49 27023021627670528;-4013162790599 -49 2702\
    3021621411840;10902744613635 -51 27023021621383168;-5190280864053 -50 27023021621379584;742309\
    8428205 -50 27023021621379136;-25287981532525 -51 27023021621379080;48252361316207 -49 2702302\
    1621379072;-6108488014349 -51 27023021617217536;-4264759371455 -51 27023021617188864;-44798140\
    18419 -51 27023021617184832;-7748863073397 -49 27023021617184776;2649873519609 -50 27023021617\
    184768;5405606790767 -51 27023021615120384;-4011550265165 -51 27023021615091712;1695849742239\
    9 -50 27023021615088128;230188994441 -47 27023021615087680;1501826712119 -50 27023021615087624;\
    3928733633143 -48 27023021615087616;20809598837011 -51 27023021564788736;-713391517275 -47 27\
    023021564760064;-24119284463865 -51 27023021564756032;-7490193797327 -51 27023021564755976;-16\
    03212528391 -46 27023021564755968;6882226147411 -50 27023021560594432;-1259006064941 -51 27023\
    021560565760;1324945295837 -49 27023021560561728;20685943374527 -50 27023021560561672;-1515143\
    01791061 -51 27023021560561664;-42905904958549 -51 27023021554302976;-242734283809 -48 2702302\
    1554274304;-4584265845227 -49 27023021554270272;11920022718011 -51 27023021554270216;472713966\
    70425 -51 27023021554270208;-5359507990787 -50 27023021548011520;5998912843287 -48 27023021547\
    982848;-4426252049613 -49 27023021547979264;-8667179932381 -50 27023021547978816;1096006333140\
    7 -50 27023021547978760;-114023669579109 -51 27023021547978752;-20927613111299 -51 27023021545\
    914368;-794416620423 -49 27023021545885696;8834700078651 -51 27023021545881664;-7149143635207 \
    -51 27023021545881608;105718872364211 -51 27023021545881600;4938346198269 -51 2702296183789977\
    6;-799727289653 -48 27022961837867072;75677363198909 -52 27022961831608320;110926437286649 -5\
    2 27022961831575616;9274508661695 -50 27022961764499456;6700603949029 -51 27022961764466752;25\
    324916822703 -52 27022961762402304;19526413846289 -51 27022961762369600;2781088685013 -50 2702\
    2961630281728;8281202393765 -49 27022961630249024;360165724235 -47 27022961628184576;-33514448\
    4057 -47 27022961628151872;18216885656287 -52 27022961626087424;44427462353371 -52 27022961626\
    054720;-5272452909497 -51 27022961435246592;1109264627143 -51 27022961435213888;-1399254230740\
    7 -50 27022961428955136;58999990624347 -51 27022961428922432;-1337139988057 -49 27022961426857\
    984;24191124275055 -50 27022961426825280;1587349073735 -49 27022961422663680;-2016076573589 -4\
    9 27022961422630976;5066988861329 -51 27022961418469376;28778510036761 -51 27022961418436672;7\
    0192808876123 -52 27022961416372224;264820541519701 -52 27022961416339520;-70946174125 -50 270\
    22957744259072;849006724765 -51 27022957744230400;1336219335829 -47 27022957744226368;55949592\
    24569 -51 27022957744226305;1506135476761 -50 27022957744226304;43697341264981 -51 27022957475\
    823616;16387625510599 -51 27022957475794944;16819425630345 -51 27022957475791360;-379277989149\
    9 -50 27022957475790912;26732008393363 -51 27022957475790849;-56153993404307 -50 2702295747579\
    0848;-14721915703961 -50 27022957469532160;-10244464405401 -49 27022957469503488;582370787716\
    9 -49 27022957469499456;-9449338695269 -51 27022957469499393;-190239479306813 -51 270229574694\
    99392;-99519538563 -51 27022957467435008;281123885443 -45 27022957467406336;24560579389577 -5\
    0 27022957467402752;-39080127189617 -51 27022957467402304;754513045503 -49 27022957467402241;-\
    23577025756455 -51 27022957467402240;17319939059121 -51 27022957341605888;-4764811096583 -50 2\
    7022957341577216;8996568582001 -50 27022957341573184;-2654130418099 -49 27022957341573128;-157\
    48354915891 -51 27022957341573121;127079815418839 -51 27022957341573120;-53907571173065 -51 27\
    022957333217280;-8866725730145 -50 27022957333188608;34699933966883 -51 27022957333185024;-123\
    10934760533 -49 27022957333184576;15278149884791 -51 27022957333184520;-307855459295 -46 27022\
    957333184513;296273447626227 -51 27022957333184512;37750446688317 -51 27022957331120128;-42178\
    12920297 -48 27022957331091456;-5647192833617 -49 27022957331087424;24117176909677 -51 2702295\
    7331087361;93755635147227 -51 27022957331087360;-547832034031 -51 27022957329022976;5251532910\
    13 -48 27022957328994304;-3271715231129 -51 27022957328990272;-5394557083343 -51 2702295732899\
    0216;319996643927 -49 27022957328990208;1421979149073 -48 27022957140279296;2820983602415 -48 \
    27022957140250624;-33740303226177 -51 27022957140246592;-182995312931 -47 27022957140246529;-2\
    976488904527 -50 27022957140246528;-2837924563017 -51 27022957131890688;-18756148556425 -51 27\
    022957131862016;17943271967759 -51 27022957131858432;-2274998598999 -50 27022957131857984;2315\
    2340548543 -51 27022957131857921;79474790922901 -51 27022957131857920;-2537924617909 -51 27022\
    957127696384;13590048731143 -51 27022957127667712;-9964928589367 -50 27022957127663680;1033033\
    477521 -50 27022957127663624;35804127161599 -51 27022957127663617;-157227718094237 -50 2702295\
    7127663616;-10074758619193 -51 27022957121404928;-9080225206977 -50 27022957121376256;-6413736\
    094853 -50 27022957121372224;2092212291595 -51 27022957121372161;32848170728045 -51 2702295712\
    1372160;38997697614497 -51 27022695208058944;-28904311452643 -50 27022695208058881;-3146657564\
    623 -51 27022695205962240;-639204785103 -47 27022695205961729;-2680590603741 -48 2702269519967\
    0336;43466178934699 -50 27022695199670273;56950644952569 -52 27022695197573632;87091684810743 \
    -52 27022695197573121;5289853079947 -50 27022695130464768;2880961297017 -51 27022695130464257;\
    29661766753873 -52 27022695128367105;5009639747093 -51 27022145720680512;23157289571361 -51 27\
    022145720680456;559010254937 -51 27022145718583808;15912857851787 -50 27022145718583304;438056\
    91127143 -51 27022145651474944;-7606023752505 -48 27022145651474440;4153014174103 -48 27022145\
    452245504;-611439412543 -51 27022145452245056;-2108808636429 -48 27022145452245000;-4461732316\
    583 -49 27022145450148352;-12596031399225 -50 27022145450147848;-12160446252021 -50 2702214544\
    8051200;47008730467371 -50 27022145448050696;-9962845600049 -51 27022145443856448;278316935856\
    21 -51 27022145443856392;1314449142601 -48 27022145441759744;6359488196591 -50 270221454417592\
    40;-2227957399999 -49 27022145383039488;2408930607327 -49 27022145383038984;2829053996603 -51 \
    27022145380941832;-2245834632575 -51 27022145374650880;-16080909201233 -51 27022145374650376;2\
    319867994727 -51 27022145372553224;-52235087510127 -51 27022128475799616;23595001060833 -50 27\
    022128274473472;-21490697615207 -51 27022128274473024;3109791929351 -49 27022128272375872;-810\
    393598035 -50 27022128270279168;-6680453313865 -51 27022128270278720;-8969284027253 -51 270221\
    28268182016;16397497880173 -50 27022128268181568;-261705017973 -48 27022128263987264;642467619\
    3283 -51 27022128261890560;6239604990553 -49 27022128261890112;-414071337903 -47 2702212820107\
    2704;19941613700631 -50 27022128194781696;-3970304230405 -51 27022128194781248;645005610475 -5\
    1 27022128192684096;-1401883519607 -49 27021870842773568;35927524469729 -51 27021870840676864;\
    72963356494161 -52 27021870840676416;6930535856589 -51 27021870706459136;-30343501072583 -51 2\
    7021870706458688;94980719695603 -51 27021870704361536;2376898354575 -49 27021870574338560;1461\
    3728358067 -51 27021870574338112;-2782326676883 -51 27021870572241408;-2198471312027 -49 27021\
    870572240960;-27981510002729 -51 27021870568047104;11309251837347 -50 27021870568046656;-22107\
    16928265 -51 27021870565949504;18487086248085 -50 27021870563852800;3972587859097 -48 27021870\
    563852352;408258223229 -47 27021870505132544;-3345363023189 -50 27021870505132096;201956288437\
    25 -51 27021870500937792;1675931248673 -51 27021870496743936;4993302538045 -49 270218704967434\
    88;27867025350453 -51 27021870494646336;-21414138432779 -51 22519095647797768;-21561489325741\
    7 -51 22519095647797761;-99346740745 -49 22519095647797313;-184164062151 -49 22519095647797257;\
    -165919441698721 -51 22519095647797250;-51936656344619 -51 22519095647797249;-2592092351277 -\
    47 22519095645700616;14331857566167 -51 22519095645700609;2913372292591 -49 22519095645700168;\
    -20941503642879 -51 22519095645700161;-30150806898557 -51 22519095645700112;5294832221483 -50 \
    22519095645700105;13723280508125 -49 22519095645700104;-19941534848245 -50 22519095645700098;-\
    11259000292525 -49 22519095645700097;19271743491625 -51 22519095641509889;5409346073381 -50 22\
    519095641505857;30236730616707 -51 22519095641505801;8422773257155 -50 22519095641505794;16301\
    7058058787 -51 22519095641505793;14687191082855 -49 22519095639412744;-5738278497259 -49 22519\
    095639412737;32966634251439 -51 22519095639408712;-2251173364205 -51 22519095639408705;1425850\
    3413659 -50 22519095639408656;25855525710263 -51 22519095639408649;163544912636195 -51 2251909\
    5639408648;-11845486092441 -50 22519095639408642;125837923071337 -51 22519095639408641;-433804\
    93299815 -51 22519095515677192;3050393791641 -49 22519095515677185;-60498784666169 -51 2251909\
    5515676744;9693895630243 -51 22519095515676737;-20384230203683 -51 22519095515676688;-79946181\
    53415 -49 22519095515676681;-22999289701437 -51 22519095515676680;-62067115608551 -51 22519095\
    515676674;-106843766535427 -50 22519095515676673;659911265707 -44 22519095505195016;6489971535\
    713 -51 22519095505195009;28835623763047 -51 22519095505191432;-10501623367671 -49 22519095505\
    191425;1375065397229 -47 22519095505190984;-4525038819275 -49 22519095505190977;2064092525909\
    5 -50 22519095505190928;-645070136035 -51 22519095505190921;82662921439605 -51 225190955051909\
    20;460947696433 -46 22519095505190914;119339014993913 -51 22519095505190913;19199853780319 -5\
    1 22519095503097857;1923592938065 -51 22519095503093825;-16325089756691 -51 22519095503093769;\
    -13603748125553 -51 22519095503093762;18925582431443 -50 22519095503093761;13669988266703 -50 \
    22519095500997121;3327188951831 -51 22519095500996617;1056480944317 -49 22519095500996610;5693\
    92130221 -47 22519095500996609;-42113676758207 -51 22519061493583873;13249405222001 -51 225190\
    61493579848;-26170245468365 -51 22519061493579841;16786357622355 -51 22519061493579785;-273219\
    01032509 -50 22519061493579778;11929547727823 -50 22519061493579777;12693264921101 -51 2251906\
    1489390080;-6443969721531 -50 22519061489389632;-168583353091 -46 22519061489389569;2894745542\
    5439 -51 22519061489386496;14615521207445 -50 22519061489386048;16149086292427 -49 22519061489\
    385985;-31890424494355 -51 22519061489385984;-44504285935 -44 22519061489385600;-1120002245918\
    1 -50 22519061489385537;10572765181535 -49 22519061489385536;-15021506691045 -51 2251906148938\
    5481;7366003723377 -51 22519061489385474;6573108823801 -48 22519061489385473;3556725196781 -4\
    9 22519061487292424;-20221854259901 -51 22519061487292417;30892802079049 -51 22519061487288840;\
    -8851733672509 -51 22519061487288392;26714536353835 -51 22519061487288336;-1212848125415 -51 \
    22519061487288329;117500846169133 -51 22519061487288328;-2152295753347 -51 22519061487288322;2\
    7139485695517 -49 22519061487288321;-9124246048275 -47 22519061155942912;24801604561695 -51 22\
    519061155942464;-3226928936809 -48 22519061155942408;-10723395373423 -50 22519061155942401;-18\
    951311961683 -49 22519061155939328;-43728296430475 -51 22519061155938880;23842901563099 -51 22\
    519061155938824;-17849752868803 -51 22519061155938817;69842799786849 -50 22519061155938816;-57\
    805733142639 -51 22519061155938432;-208467200241895 -51 22519061155938376;965620131539 -51 225\
    19061155938369;-197718816124817 -51 22519061155938368;-3008867808195 -48 22519061155938320;-94\
    21515109361 -50 22519061155938313;62684753713961 -51 22519061155938312;-49673128137573 -51 225\
    19061155938306;-147174215634421 -50 22519061155938305;-1532891140711 -50 22519061151748608;157\
    25498799907 -50 22519061151748160;-2796682770277 -48 22519061151748104;7603310643593 -49 22519\
    061151748097;2287140491873 -49 22519061151745024;10830340907357 -51 22519061151744576;16698592\
    899823 -51 22519061151744520;-8697549684863 -51 22519061151744513;214233955439171 -51 22519061\
    151744512;-28391922557985 -51 22519061151744128;-9538594162333 -51 22519061151744072;644042986\
    263 -50 22519061151744065;-482877081907 -46 22519061151744064;-3869276754647 -51 2251906115174\
    4016;-3679835885085 -49 22519061151744009;-152900143951 -47 22519061151744008;18273319772999 -\
    50 22519061151744002;-845165789883 -45 22519061151744001;132541354178401 -51 22519061145456648;\
    222969693265 -50 22519061145456641;-2121068568309 -49 22519061145453064;8599762072459 -51 225\
    19061145452616;-39148320562397 -51 22519061145452609;18592477636601 -50 22519061145452560;-147\
    07410407721 -51 22519061145452553;-2536548365249 -48 22519061145452552;-40260437155481 -51 225\
    19061145452546;77340787714685 -51 22519061145452545;-11439630834149 -51 22519061143359552;5740\
    132986499 -50 22519061143359489;1702666237317 -50 22519061143355968;5133112135317 -51 22519061\
    143355520;-5668147181309 -50 22519061143355457;67931080173505 -51 22519061143355456;5975425796\
    69 -50 22519061143355401;414731437559 -47 22519061143355394;10080127895983 -51 225190611433553\
    93;-22846774981467 -51 22519061141262848;10328926775811 -51 22519061141262400;30545763761487 -\
    51 22519061141262337;-13392176837857 -51 22519061141259264;18914927843695 -50 2251906114125881\
    6;7970002843783 -51 22519061141258753;36612679471995 -51 22519061141258752;-8466378567011 -50 \
    22519061141258368;638968438561 -46 22519061141258305;63471962939651 -51 22519061141258304;5926\
    372371475 -51 22519061141258249;342191799199 -45 22519061141258242;32411600270877 -50 22519061\
    141258241;645055247753 -50 22518545961193480;-15890483214883 -50 22518545961193473;52135196101\
    5 -46 22518545961189896;18480670485565 -51 22518545961189889;-1790609664199 -48 22518545961189\
    392;12902813224397 -51 22518545961189385;28334971334701 -51 22518545961189384;-3843133450659 -\
    49 22518545961189378;39962125933607 -50 22518545961189377;-7391756331473 -50 22518545959092744;\
    8832552958659 -50 22518545959092737;-2113597232103 -48 22518545959092240;-661246583037 -51 22\
    518545959092233;-18453780818775 -51 22518545959092232;-4493118092371 -50 22518545959092226;-31\
    360970002825 -50 22518545959092225;8437383294323 -50 22518545952804872;766634359563 -49 225185\
    45952804865;-13108866634063 -50 22518545952801288;-1944389908833 -51 22518545952801281;-402089\
    6336187 -50 22518545952800784;2204606097681 -50 22518545952800777;21304888431773 -49 225185459\
    52800776;4790613572323 -49 22518545952800770;68381121912039 -50 22518545952800769;175527635763\
    05 -51 22518545826975808;17317154692447 -51 22518545826975745;-4991653908889 -50 2251854582697\
    2224;-46957491656915 -51 22518545826972161;13956519063489 -51 22518545826971776;-434145662367 \
    -48 22518545826971713;12735197217511 -50 22518545826971712;-2417385725751 -50 2251854582697165\
    0;29778412611339 -51 22518545826971649;-110377479280769 -51 22518545824878656;18009236029719 -\
    50 22518545824878600;-1362635527231 -50 22518545824878593;444807035057 -45 22518545824875072;5\
    211791299979 -51 22518545824875016;-238794999041165 -51 22518545824875009;-21973092654053 -51 \
    22518545824874624;-10437321772747 -51 22518545824874561;16240364298959 -51 22518545824874560;-\
    31288669075503 -51 22518545824874512;-3375490718709 -49 22518545824874505;-67492022092631 -51 \
    22518545824874504;-32198286671271 -49 22518545824874498;-52857899846843 -51 22518545824874497;\
    -4506743500367 -50 22518545822777920;-62104359933607 -51 22518545822777864;-14300837400543 -5\
    1 22518545822777857;-1126048027001 -50 22518545822777360;-26281761799305 -51 22518545822777353;\
    13404523971059 -49 22518545822777352;-1242679690591 -46 22518545822777346;-194568374327821 -5\
    1 22518545822777345;-645868705823 -51 22518545820680768;-2090209769663 -48 22518545820680705;-\
    732112688531 -47 22518545820680320;-12276158836803 -51 22518545820680257;21430222962273 -51 22\
    518545820680256;-26755468808965 -51 22518545820680194;-14201515135995 -51 22518545820680193;63\
    49392772749 -50 22518545818587200;-9323647210367 -51 22518545818587144;120127260410999 -51 225\
    18545818587137;-1967027224917 -51 22518545818583616;-41371924142157 -51 22518545818583560;1291\
    634517113 -46 22518545818583553;-16141804229289 -51 22518545818583168;-5729447221933 -50 22518\
    545818583105;63848747051089 -51 22518545818583104;19762566469759 -51 22518545818583056;2550888\
    0018357 -51 22518545818583049;57459075715773 -51 22518545818583048;470880118943 -45 2251854581\
    8583042;11823649121999 -47 22518545818583041;51263958912243 -51 22518545816489992;333687290635\
    1 -49 22518545816489985;-2423097956651 -51 22518545816486408;-13688867036401 -49 2251854581648\
    6401;-711770349795 -48 22518545816485904;5590455063201 -51 22518545816485897;-6037657090655 -4\
    8 22518545816485896;4033462903715 -48 22518545816485890;148315953779603 -51 22518545816485889;\
    12408344168895 -51 22518545814392896;7098841613877 -50 22518545814392833;16167257352297 -51 22\
    518545814389312;-21150330697 -51 22518545814389249;7800404977201 -49 22518545814388864;2474029\
    7355865 -50 22518545814388801;4870642035535 -47 22518545814388800;-11231783068803 -51 22518545\
    814388738;141704128040285 -51 22518545814388737;32837623729019 -51 22518545759863304;-98600058\
    97073 -51 22518545759863297;2840517437237 -49 22518545759862800;-5099348037787 -50 22518545759\
    862793;-1664183062595 -50 22518545759862792;-7632944547273 -51 22518545759862786;-139254466826\
    33 -50 22518545759862785;4658983727357 -51 22518545751478280;-20303374015323 -51 2251854575147\
    8273;-14664848223361 -51 22518545751474696;16357576498929 -51 22518545751474689;-710502299883\
    5 -49 22518545751474192;-21190014533319 -51 22518545751474185;-85853511744747 -51 225185457514\
    74184;-48701220577 -43 22518545751474178;30698017103369 -51 22518545751474177;32345561180119 -\
    50 22518545747284032;-4786549365411 -51 22518545747283976;1092101846691 -51 22518545747283969;\
    11346193181465 -50 22518545747280448;-344568990029 -47 22518545747280392;-30649474358037 -50 2\
    2518545747280385;33408932431613 -51 22518545747280000;-19501722051577 -51 22518545747279937;28\
    96611233497 -48 22518545747279936;7114525017463 -51 22518545747279888"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "802660708217 -50 2251854\
    5747279881;-198881287369 -51 22518545747279880;-3886398974799 -48 22518545747279874;-563535435\
    31055 -51 22518545747279873;25967503112993 -51 22518545745183240;-11260716224213 -50 225185457\
    45183233;3243492311191 -50 22518545745182736;-7499633280479 -50 22518545745182729;197922022480\
    61 -50 22518545745182728;-6748004190665 -50 22518545745182722;-17421286271499 -51 225185457451\
    82721;3065958772997 -50 22518544082145792;5056247090825 -50 22518544082142208;16428188160295 -\
    51 22518544082141704;1812889134087 -49 22518544082141696;-15214451819017 -51 22518543813713920;\
    9326674097851 -50 22518543813710336;2145893755853 -50 22518543813709832;-1515676632463 -50 22\
    518543813709824;-7076820150625 -51 22518543813706752;-17188875219155 -51 22518543813706248;-18\
    611645087733 -50 22518543813706240;-1688547877461 -50 22518543679496192;-13122014668165 -51 22\
    518543679492608;448486650779 -51 22518543679492160;-12060162260927 -51 22518543679492104;-4932\
    8330577659 -51 22518543679492096;1883535690585 -47 22518543679489024"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16253).take 113) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows).drop
        381).take 113 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 381 113 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.leftWindowLength31 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3552).take 399) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows).drop
        480).take 399 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 480 399 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rightWindowLength6
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rightWindowLength7 (by decide))
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 7433581732843539396591853710375753969827840
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16253).take 113)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3552).take 399) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-199175081955 -49 22518543679488576;-1698\
    737099969 -48 22518543679488520;-25514914080691 -51 22518543679488512;-26742846672945 -51 2251\
    8543677399040;5209396402383 -50 22518543677395456;-20814552626265 -50 22518543677395008;108913\
    73110525 -51 22518543677394952;60741322567011 -51 22518543677394944;-21323679487353 -50 225185\
    43677391872;4523847421465 -51 22518543677391424;-25640572206183 -50 22518543677391368;28898276\
    17149 -51 22518543677391360;-7101993680563 -51 22518543675298304;-54042875357249 -51 225185436\
    75294720;-3817045902859 -50 22518543675294272;-98200256911257 -51 22518543675294216;-115387841\
    5217 -50 22518543675294208;12818582216223 -51 22518543673201152;2455729090415 -48 225185436731\
    97568;96687852303377 -51 22518543673197120;-26306125793213 -51 22518543673197064;2730024371451\
    1 -50 22518543673197056;521944327125 -50 22518543671107584;-396043259255 -50 22518543671104000;\
    -1595221441935 -49 22518543671103552;7696635382639 -51 22518543671103496;47413250640123 -50 2\
    2518543671103488;-11405974049981 -51 22518543671100416;-1226871341187 -51 22518543671099968;-2\
    9912811471081 -51 22518543671099912;4630740922371 -48 22518543671099904;-935859209823 -47 2251\
    8543669010432;17324711208927 -50 22518543669006848;10073050508509 -51 22518543669006344;284331\
    942859 -45 22518543669006336;-14501502565997 -51 22518543669003264;10382868758885 -50 22518543\
    669002760;-92568778292883 -51 22518543669002752;-1612642945411 -47 22518543666913280;175262464\
    62249 -51 22518543666909696;-936709811579 -47 22518543666909248;1475704101087 -51 225185436669\
    09192;74874755214753 -51 22518543666909184;22199675479133 -51 22518543666906112;-641581132983\
    9 -50 22518543666905664;-22275861743247 -51 22518543666905608;12480136899553 -48 2251854366690\
    5600;29207838322087 -51 22518477443043392;918554637587 -47 22518477443043329;2030308759613 -4\
    8 22518477443039808;-2377270275371 -50 22518477443039360;-43195263946881 -50 22518477443039304;\
    19264143610449 -51 22518477443039297;68440798019195 -51 22518477443039296;-35555679773543 -5\
    1 22518477443039234;9635103324239 -51 22518477443039233;256891832263 -50 22518477440946240;894\
    872887677 -49 22518477440946177;19583695182517 -50 22518477440942656;35098347207933 -51 225184\
    77440942593;9670636029795 -51 22518477440942208;12832389392751 -51 22518477440942145;351438259\
    79643 -50 22518477440942144;-1522128443241 -50 22518477440942082;31276461369221 -50 2251847744\
    0942081;16546833246631 -51 22518477306728960;-38714664390633 -51 22518477306728512;8252802921 \
    -47 22518477306728456;-21876678881855 -51 22518477306728449;23982851245721 -51 225184773067253\
    76;45344537842519 -51 22518477306724928;-32642137836025 -51 22518477306724872;6722187980969 -4\
    9 22518477306724865;-4583607519377 -51 22518477306724864;2197544788135 -47 22518477306724480;1\
    828248084245 -50 22518477306724424;-12287266516993 -50 22518477306724417;15232336587965 -48 22\
    518477306724416;-45950154748105 -51 22518477306724368;-30127038630583 -50 22518477306724360;27\
    22667354183 -51 22518477306724354;16050515652445 -49 22518477306724353;17300555507623 -50 2251\
    8477302534208;682534923549 -49 22518477302534145;95117647221111 -51 22518477302530624;50541908\
    11727 -48 22518477302530176;-1126570754925 -49 22518477302530120;14884368052901 -51 2251847730\
    2530113;69116336583425 -50 22518477302530112;32077996690677 -51 22518477302530050;556338670748\
    77 -50 22518477302530049;15453213156597 -50 22518477174608384;-12199016969687 -51 225184771746\
    07880;-3228196137549 -49 22518477174604800;4872719559391 -49 22518477174604352;2859190908311 -\
    50 22518477174604296;-124452795066727 -51 22518477174604288;14593714825405 -50 225184771746038\
    48;-11581337946047 -50 22518477174603792;12129129005063 -51 22518477174603784;-26262121234985 \
    -51 22518477172511232;-446051854045 -50 22518477172510784;1598655958841 -50 22518477172510728;\
    -3172608711261 -51 22518477172510721;-29563488686707 -51 22518477172507648;6774155990469 -49 2\
    2518477172507200;11615921201313 -50 22518477172507144;-6293581189891 -47 22518477172507137;-58\
    449103420433 -51 22518477172507136;-2575481298407 -51 22518477172506752;-1384285306547 -49 225\
    18477172506696;-11577545283097 -49 22518477172506689;-72531587174427 -51 22518477172506688;-38\
    43692112413 -50 22518477172506640;28564205433063 -50 22518477172506632;-18093408713839 -51 225\
    18477172506626;7576748624107 -49 22518477172506625;-28933795682261 -51 22518477168316928;-7424\
    564249447 -51 22518477168316480;-124462587545919 -51 22518477168316424;6248015645917 -51 22518\
    477168316417;-68053546732537 -51 22518477168313344;-166907105298081 -51 22518477168312896;-440\
    45614295667 -51 22518477168312840;-2774883181355 -51 22518477168312833;-200267549944583 -51 22\
    518477168312832;-4717349011041 -49 22518477168312448;5699280520279 -51 22518477168312392;-1514\
    412364279 -50 22518477168312385;26923485693701 -50 22518477168312384;-10341049540259 -49 22518\
    477168312336;-32070116865595 -50 22518477168312328;-10740576742651 -49 22518477168312322;-2015\
    66375451471 -51 22518477168312321;462438777947 -49 22518477166219328;13603600053151 -48 225184\
    77166219265;-43319767404949 -51 22518477166215744;3659995412903 -51 22518477166215296;87853311\
    97953 -51 22518477166215240;13134256770725 -50 22518477166215233;84705448680875 -51 2251847716\
    6215232;30547928571587 -51 22518477166215170;33225907204109 -51 22518477166215169;166741849105\
    75 -51 22518477164122624;38893135733225 -51 22518477164122120;16914709658529 -50 2251847716411\
    9040;1131592614591 -51 22518477164118592;12563197082011 -51 22518477164118536;113681741134355 \
    -51 22518477164118528;-3891998229583 -50 22518477164118088;37547163234595 -51 2251847716411803\
    2;74698432722839 -50 22518477164118024;-10833131412113 -48 22518477040390656;-1653705646079 -4\
    9 22518477040390208;-9861796499679 -50 22518477040390152;-1903773638139 -50 22518477040390145;\
    -3097782343509 -49 22518477040387072;-6645720082965 -51 22518477040386624;-381248897669 -48 22\
    518477040386568;-2600977264803 -50 22518477040386561;-63744986225627 -51 22518477040386560;-41\
    89255052489 -49 22518477040386176;-51968994345547 -50 22518477040386120;-5901831312539 -50 225\
    18477040386113;-2217906843923 -50 22518477040386112;-57398318426465 -51 22518477040386064;-736\
    30404320591 -50 22518477040386056;-9286923185287 -50 22518477040386050;-23587403410139 -50 225\
    18477040386049;-16911830141071 -51 22518477038293504;-3730861820633 -51 22518477038293056;1460\
    2799018897 -51 22518477038293000;10382245811977 -51 22518477038292993;-248292404377 -49 225184\
    77038289920;-2543572681495 -48 22518477038289472;-10731691464621 -51 22518477038289416;7015933\
    182551 -49 22518477038289409;-46999524413875 -51 22518477038289408;3647475422437 -51 225184770\
    38289024;-41456727752327 -51 22518477038288968;-15187180563967 -51 22518477038288961;-37768627\
    35289 -49 22518477038288960;1041271425497 -47 22518477038288912;120767129191507 -51 2251847703\
    8288904;14589964206803 -51 22518477038288898;-11437577731095 -50 22518477038288897;-9813983762\
    801 -51 22518477034099200;29016749070381 -51 22518477034098752;-10860868138381 -51 22518477034\
    098696;-209643684485 -45 22518477034098689;-8866224028723 -50 22518477034095616;2389630545715 \
    -51 22518477034095168;4877275409145 -51 22518477034095112;-16658611050847 -51 2251847703409510\
    5;7851743787 -49 22518477034095104;12664066331175 -50 22518477034094720;31496172151623 -51 225\
    18477034094664;-41540344129 -41 22518477034094657;29375488412141 -51 22518477034094656;-508758\
    18740637 -51 22518477034094608;-138542221534053 -51 22518477034094600;336786775599 -48 2251847\
    7034094594;-38497201144761 -50 22518477034094593;36701090304729 -50 22518477032002048;70738496\
    41113 -50 22518477032001600;-2782957197817 -50 22518477032001544;1710237394701 -49 22518477032\
    001537;23064419427423 -51 22518477031998464;-6635838683295 -50 22518477031998016;481473098921\
    1 -51 22518477031997960;24219435451093 -51 22518477031997953;55080876385859 -51 22518477031997\
    952;-1105258496597 -49 22518477031997568;-9482885686807 -49 22518477031997512;-5663194544455 -\
    51 22518477031997505;-31086985929375 -50 22518477031997504;14767348115839 -50 2251847703199745\
    6;201555095398893 -51 22518477031997448;941360976819 -47 22518477031997442;88567050306803 -51 \
    22518477031997441;2729251005175 -47 22518477029904896;8908845402389 -51 22518477029904448;1831\
    6151253409 -49 22518477029904392;291501471991 -48 22518477029904385;-2683957110599 -51 2251847\
    7029901312;1129898965953 -50 22518477029900864;-12272265154861 -51 22518477029900808;178987908\
    05965 -51 22518477029900801;-28594312991539 -51 22518477029900800;2231600148201 -48 2251847702\
    9900416;-13906498537719 -50 22518477029900360;4600727869513 -51 22518477029900353;-64377193054\
    9 -49 22518477029900352;12999081571277 -50 22518477029900304;19283065348615 -49 22518477029900\
    296;4659331584405 -50 22518477029900290;-4615350223141 -51 22518477029900289;24443027813971 -5\
    1 22518477027807296;11132347373365 -51 22518477027807233;-17841330781375 -51 22518477027803712;\
    -6131820374939 -51 22518477027803264;-13097160562211 -51 22518477027803208;-9784427953801 -5\
    0 22518477027803201;8894133443829 -51 22518477027803200;-3704142203783 -50 22518477027803138;-\
    3549924495635 -48 22518477027803137;8923607121179 -51 22518477025710592;13987162513535 -51 225\
    18477025710144;-2571047729341 -51 22518477025710088;-2646338787383 -51 22518477025710081;78969\
    84567157 -50 22518477025707008;30003693798511 -51 22518477025706560;14851406416891 -50 2251847\
    7025706504;-5283835985771 -50 22518477025706497;113632234114835 -51 22518477025706496;11047176\
    604309 -50 22518477025706112;-6504986280423 -51 22518477025706056;743892446557 -47 22518477025\
    706049;36349424171739 -51 22518477025706048;1204465385879 -48 22518477025706000;2694489429743\
    9 -49 22518477025705992;-995641589127 -48 22518477025705986;21183770869557 -51 225184770257059\
    85;-8402563711911 -49 22518400066527232;7867200644109 -51 22518400066523200;-2418815311787 -5\
    0 22518400066523144;-40027616703135 -50 22518400066523136;-35542433556133 -50 2251840006651911\
    2;-38038340656407 -51 22518400066519056;-35780352051947 -49 22518400066519048;4494669845877 -5\
    0 22518400062332928;6608925828647 -51 22518400062329344;31602331679185 -51 22518400062328896;-\
    1767034926421 -47 22518400062328840;40211214752719 -51 22518400062328832;23871479922775 -50 22\
    518400062325256;23314885237041 -51 22518400062324808;24723500791617 -51 22518400062324752;5088\
    6360239423 -51 22518400062324744;-37077181172891 -51 22518399995224064;-311936492227 -48 22518\
    399995220480;-14334986708563 -50 22518399995220032;-33117830643303 -51 22518399995219976;95426\
    069029 -48 22518399995219968;4323824297859 -49 22518399995216392;-18164947584153 -49 225183999\
    95215944;2621224677619 -48 22518399995215888;-8532635504107 -48 22518399995215880;77028278322\
    7 -51 22518399993126912;9279635246135 -51 22518399993122880;-6946281049643 -51 225183999931228\
    24;11827354892311 -50 22518399993122816;598658370061 -48 22518399993118792;16043090070213 -51 \
    22518399993118736;35256774785605 -51 22518399993118728;8891019290703 -51 22518399928115200;864\
    576540043 -48 22518399928111616;-200693605975 -47 22518399928111168;-12604415537523 -50 225183\
    99928111112;-1134028740925 -46 22518399928111104;1448564340299 -48 22518399928107528;626080325\
    2905 -50 22518399928107080;2892872882225 -49 22518399928107024;56914680639413 -51 225183999281\
    07016;2572141968147 -51 22518399926018048;7151131551489 -51 22518399926014016;-6905085021733 -\
    51 22518399926013960;14125894570117 -50 22518399926013952;-6879624560895 -51 22518399926009928;\
    -570750106515 -51 22518399926009872;37153206057963 -51 22518399926009864;1061440149397 -49 22\
    518399730982912;-29293992721095 -50 22518399730979328;5453489276357 -50 22518399730978880;-497\
    39226329437 -51 22518399730978824;-19027137564717 -50 22518399730978816;-71309047214567 -51 22\
    518399730975240;-137447628458117 -51 22518399730974792;-51890256416521 -51 22518399730974736;-\
    238132813978107 -50 22518399730974728;-516015412721 -50 22518399726788608;20728640032967 -51 2\
    2518399726785024;2169622446393 -51 22518399726784576;12723181193837 -50 22518399726784520;-224\
    25015729105 -50 22518399726784512;54813745933979 -50 22518399726780936;3778312319573 -50 22518\
    399726780488;17098820401129 -49 22518399726780432;-48595583950277 -51 22518399726780424;187882\
    7175875 -49 22518399724691456;16146737745475 -51 22518399724687872;10331239933533 -50 22518399\
    724687424;9721706234403 -50 22518399724687368;18656359549249 -50 22518399724687360;-1229855749\
    065 -50 22518399724683784;38030344190437 -51 22518399724683336;54003513181833 -51 225183997246\
    83280;18023202692837 -49 22518399724683272;18926589323267 -51 22518399722594304;2089353122745\
    5 -51 22518399722590720;5315055783611 -50 22518399722590272;-35854271810665 -51 22518399722590\
    216;-11161920946807 -51 22518399722590208;-1336814019641 -51 22518399722586632;-4738602521466\
    1 -51 22518399722586184;-2294828317965 -50 22518399722586128;-56922435544085 -51 2251839972258\
    6120;18969345659865 -51 22518399718400000;32119344047647 -50 22518399718395968;-5606751641765 \
    -49 22518399718395912;34364012670701 -50 22518399718395904;485817650203 -45 22518399718391880;\
    -25685925965083 -51 22518399718391824;-90638211086673 -49 22518399718391816;3455287669185 -50 \
    22518399716302848;8228867956549 -51 22518399716299264;-2422618028317 -51 22518399716298816;320\
    92626877403 -51 22518399716298760;16913870087611 -51 22518399716298752;-4205821968007 -49 2251\
    8399716295176;73673228360619 -51 22518399716294728;51966404501093 -50 22518399716294672;165705\
    905970533 -51 22518399716294664;21159171266897 -51 22518395905777664;14199007194509 -51 225183\
    95905774080;5406464662059 -51 22518395905773576;3015017520743 -51 22518395905773569;9541324317\
    633 -51 22518395905773568;25994102468419 -51 22518395905770496;-20808732296521 -51 22518395905\
    769992;-933182644463 -47 22518395905769985;-13733055990467 -51 22518395905769984;733737395687\
    7 -51 22518395905769544;63624091372965 -52 22518395905769488;4874809499637 -49 225183959057694\
    81;31923175870023 -50 22518395905769480;28119968625357 -52 22518395905769474;22609937851799 -5\
    1 22518395905769473;86964550422551 -51 22518395905769472;-17432143689653 -51 22518395704451072;\
    -35262828025273 -51 22518395704447488;-7926428774119 -50 22518395704447040;-3898234704083 -5\
    1 22518395704446984;13178792868131 -51 22518395704446977;-58898065956197 -51 22518395704446976;\
    -27123179397919 -51 22518395704443904;-255010801283 -51 22518395704443456;10804205181297 -51 \
    22518395704443400;1343066845393 -48 22518395704443393;12331854023523 -49 22518395704443392;712\
    7079586625 -50 22518395704443008;-9356386493107 -51 22518395704442952;29467842521583 -51 22518\
    395704442945;-92933798149225 -51 22518395704442944;-1394046792135 -47 22518395704442896;309946\
    0499687 -50 22518395704442889;-82447349407341 -50 22518395704442888;5353878451279 -49 22518395\
    704442882;-18595017843849 -49 22518395704442881;-83090394655529 -49 22518395704442880;52435978\
    98573 -51 22518395700256768;-3730866448775 -51 22518395700253184;26201702121533 -50 2251839570\
    0252680;-10353762807051 -51 22518395700252673;-7234487319119 -50 22518395700252672;-9236030452\
    935 -50 22518395700249600;-14315253367925 -51 22518395700249096;-563483647023 -50 225183957002\
    49089;-20813635871757 -50 22518395700249088;-39869071691941 -49 22518395700248648;231073660774\
    87 -50 22518395700248592;-11968313367739 -49 22518395700248585;-3496191505349 -51 225183957002\
    48584;-17195550253939 -51 22518395700248578;-78984943137427 -50 22518395700248577;345075189331\
    049 -51 22518395700248576;61806679741325 -52 22518395698159616;7532960904395 -50 2251839569815\
    6032;-2179396750899 -48 22518395698155584;-36446070406925 -51 22518395698155528;698797389959 -\
    51 22518395698155521;-14792752193823 -51 22518395698155520;86376692640245 -52 2251839569815244\
    8;17895100155863 -51 22518395698152000;-6453290616099 -51 22518395698151944;-6167068476331 -5\
    1 22518395698151937;-7263817222959 -51 22518395698151936;67785813745923 -50 22518395698151552;\
    -45346964045229 -51 22518395698151496;3315099303709 -47 22518395698151489;49259458446661 -51 2\
    2518395698151488;39463053869553 -50 22518395698151440;-41907952346203 -51 22518395698151433;18\
    071185159205 -51 22518395698151432;136116821062013 -52 22518395698151426;-44195851585799 -50 2\
    2518395698151425;1077286769808429 -52 22518395698151424;1057776515383 -48 22518395637342208;92\
    84438176793 -51 22518395637338624;-508544340069 -49 22518395637338120;5892979027631 -50 225183\
    95637338113;35049607552287 -51 22518395637338112;-12561547466637 -51 22518395637335040;-590487\
    0142675 -50 22518395637334536;3091199075377 -48 22518395637334529;-46818628619133 -51 22518395\
    637334528;-1454530546329 -50 22518395637334088;-1077994579601 -48 22518395637334032;-223995355\
    56147 -51 22518395637334025;8527588703527 -48 22518395637334024;-3862091197739 -51 22518395637\
    334018;4992475496871 -47 22518395637334017;177217899425153 -51 22518395637334016;-245029823997\
    89 -51 22518395631050752;6825157639133 -50 22518395631047168;2625607244997 -50 225183956310467\
    20;-1776040462645 -48 22518395631046664;-19737869889143 -51 22518395631046657;-14028505143789\
    5 -51 22518395631046656;11050239097053 -51 22518395631043584;26363016504643 -51 22518395631043\
    136;-1645379539943 -47 22518395631043080;-6113562609239 -51 22518395631043073;16734665598451 -\
    50 22518395631043072;36619039285207 -50 22518395631042688;-232520785558001 -51 225183956310426\
    32;13236918986809 -51 22518395631042625;290011037864507 -51 22518395631042624;107652663570247 \
    -51 22518395631042576;-14009477472213 -50 22518395631042569;-22732597669325 -50 22518395631042\
    568;3393326569705 -50 22518395631042562;-40713146842379 -51 22518395631042561;-60567508016260\
    7 -51 22518395631042560;39222575591295 -52 22518395628953600;-17257472733343 -51 2251839562895\
    0016;115102219799 -49 22518395628949512;21240159970289 -51 22518395628949505;7010291414949 -4\
    8 22518395628949504;17421313829039 -51 22518395628946432;-5184142535943 -50 22518395628945928;\
    -5499178525995 -50 22518395628945921;-2206851941555 -49 22518395628945920"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-66544322939361 -51 \
    22518395628945480;927926639351 -44 22518395628945424;-2847090734339 -49 22518395628945417;-994\
    1121563057 -48 22518395628945416;10298536548281 -50 22518395628945410;16176031855185 -50 22518\
    395628945409;15114857939559 -47 22518395628945408;-11024675749643 -51 22518395436015616;-26005\
    35150703 -50 22518395436012032;587300948003 -51 22518395436011528;11090725544779 -50 225183954\
    36011521;3642291185777 -51 22518395436011520;-17031392080543 -50 22518395436008448;16279584510\
    665 -50 22518395436007944;26108503492071 -51 22518395436007937;107436859224801 -51 22518395436\
    007936;13227156237461 -51 22518395436007496;-1566588559417 -51 22518395436007440;453180701608\
    3 -48 22518395436007433;-30145699572053 -51 22518395436007432;885127262187 -51 225183954360074\
    26;-1589690945071 -48 22518395436007425;-73391615293507 -50 22518395436007424;1008554382745 -4\
    9 22518395429724160;5500403808859 -51 22518395429720576;3646608449215 -49 22518395429720128;-6\
    834143527079 -51 22518395429720072;-1386236302199 -48 22518395429720065;45514740495811 -51 225\
    18395429720064"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength32 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows.length = 178
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16366).take 149) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows).drop
        494).take 149 := by
  have h := PrefixCheckMain.two 494 149 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.leftWindowLength31
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.leftWindowLength32 (by decide)
  exact PrefixCheckMain.finish h

private theorem rightWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows.length = 464
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3951).take 363) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows).drop
        367).take 363 := by
  have h := PrefixCheckMain.two 367 363 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rightWindowLength7
      EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rightWindowLength8 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "117667248279509062372879535091859494306306412993815730195141747119278\
    9095983832708294114133748012498737874110624284998574218040360782662894844397120202894211\
    01283170478446505023859669687195980321823223311618105431905621")
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16366).take 149)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 3951).take 363) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38032729168463 -51 22518395429716992;1986\
    3516399169 -51 22518395429716544;-18489303333589 -50 22518395429716488;2426807970439 -50 22518\
    395429716481;-178272178300543 -51 22518395429716480;17315577411269 -51 22518395429716096;41564\
    83119459 -50 22518395429716040;25606183730581 -51 22518395429716033;-85731429843059 -51 225183\
    95429716032;519026426489 -51 22518395429715984;4694263542885 -49 22518395429715977;-1332989359\
    35485 -51 22518395429715976;14458695039043 -51 22518395429715970;-5049351422231 -50 2251839542\
    9715969;96104732504525 -51 22518395429715968;310748956513 -49 22518395427627008;-476025713065 \
    -47 22518395427623424;-21581542525663 -51 22518395427622920;1592385671697 -51 2251839542762291\
    3;15718875193603 -51 22518395427622912;-4335067857919 -51 22518395427619840;7675143523537 -50 \
    22518395427619336;-11771147361627 -51 22518395427619329;82181246983231 -51 22518395427619328;-\
    2480650888157 -47 22518395427618888;-858749945221 -50 22518395427618832;-8228426779679 -51 225\
    18395427618825;135839997659641 -51 22518395427618824;-2485098655429 -50 22518395427618818;-617\
    9163733225 -51 22518395427618817;-241243695581685 -51 22518395427618816;4407865069939 -49 2251\
    8395421335552;5461168517085 -51 22518395421331968;5366504451725 -50 22518395421331464;-3214767\
    789233 -51 22518395421331457;-6816355700739 -50 22518395421331456;69354325744613 -52 225183954\
    21328384;11944120924073 -51 22518395421327880;-3078334820147 -49 22518395421327873;-7913591497\
    303 -48 22518395421327872;-2842522886051 -50 22518395421327432;39774755709095 -51 225183954213\
    27376;1106245158251 -50 22518395421327369;-31324929717943 -51 22518395421327368;64937146553 -4\
    3 22518395421327362;-13935873460935 -50 22518395421327361;139862446934813 -51 2251839542132736\
    0;-37554245262729 -51 22518270944870976;-51816412092669 -50 22518270944870920;393848063599 -4\
    4 22518270944870913;-1147828627713 -48 22518270944870472;23033270633673 -50 22518270944870416;\
    -7167614050929 -50 22518270944870409;73966723486519 -51 22518270944870408;-19070803065891 -51 \
    22518270944870402;-156893927662281 -51 22518270944870401;1003168958993 -45 22518270942773824;6\
    108311329247 -48 22518270942773761;7900804882081 -51 22518270942773376;7619210738875 -50 22518\
    270942773313;2656433720791 -49 22518270942773312;-29890310039215 -51 22518270942773250;-114383\
    367854747 -51 22518270942773249;11149056746023 -48 22518270938583048;-4165693076353 -51 225182\
    70938583041;17632505021563 -51 22518270938579464;-28768891077013 -51 22518270938579457;-543384\
    582465 -50 22518270938579016;-17808388654401 -50 22518270938578960;-4519253817079 -50 22518270\
    938578953;-5488769188683 -45 22518270938578952;10961180809221 -49 22518270938578946;7787264094\
    3111 -51 22518270938578945;-2010495207883 -47 22518270936485952;1347018345671 -51 225182709364\
    85889;-14166526530925 -50 22518270936482368;16299146611077 -50 22518270936482305;-298751376011\
    3 -49 22518270936481920;1358363080681 -50 22518270936481857;-49749175395659 -51 22518270936481\
    856;7943344318807 -49 22518270936481794;29847875052913 -49 22518270936481793;-1636749417217 -4\
    9 22518270869377088;-3165751976247 -50 22518270869377025;-4374463176679 -50 22518270869373504;\
    -9992689455207 -51 22518270869373441;-443909330777 -51 22518270869373056;11978946324405 -51 22\
    518270869372993;26289820380331 -51 22518270869372992;3037169597569 -49 22518270869372937;-3983\
    790105899 -51 22518270869372930;22381542987853 -50 22518270869372929;5391100109429 -50 2251827\
    0867276289;78617617929 -50 22518270867275785;-742333911695 -50 22518270867275778;319219239638\
    9 -50 22518270867275777;18246484871473 -50 22518133707247624;-2380368299215 -49 22518133707244\
    040;-764701069395 -46 22518133707243592;-1916327891191 -51 22518133707243536;-178437062506715 \
    -51 22518133707243528;-16291716255677 -51 22518133705150528;2362159821483 -49 2251813370515047\
    2;-36011644088763 -51 22518133705146944;496850456269 -48 22518133705146888;-1263949521477 -48 \
    22518133705146496;1541283623779 -47 22518133705146440;-8871353636297 -48 22518133705146432;312\
    33999557239 -51 22518133705146384;100364668830745 -51 22518133705146376;-38142011207971 -51 22\
    518133638041664;33969044240365 -51 22518133638041608;-112204674865711 -51 22518133638038080;-1\
    9608845058191 -51 22518133638038024;-15543623247677 -50 22518133638037632;-66024209872887 -51 \
    22518133638037576;-35738353393027 -49 22518133638037568;-34758574912021 -50 22518133638037520;\
    -389877055048711 -51 22518133638037512;-12269400913607 -51 22518133505921088;9161156769759 -5\
    0 22518133505921032;-354654660667 -50 22518133505917504;5085803738879 -50 22518133505917448;33\
    334215511995 -50 22518133505917056;-2586898463899 -50 22518133505917000;48827298271221 -50 225\
    18133505916992;3171197747989 -48 22518133505916944;21986039671585 -51 22518133505916936;224910\
    78771161 -51 22518133503823936;10329620605759 -50 22518133503823880;9762583830577 -49 22518133\
    503820352;36075303587257 -51 22518133503820296;22642238583491 -51 22518133503819904;1678546535\
    265 -51 22518133503819848;-47717184599201 -51 22518133503819840;-30208177941921 -51 2251813350\
    3819792;-77259297307887 -50 22518133503819784;177999539053709 -51 22518133501726784;2619866736\
    9171 -51 22518133501726728;13278159451987 -50 22518133501723200;2655332622943 -49 225181335017\
    23144;19438598751669 -49 22518133501722752;11103814164903 -50 22518133501722696;1569285223386\
    3 -50 22518133501722688;28447395443619 -49 22518133501722640;164804825352143 -50 2251813350172\
    2632;-17347858459469 -51 22518133499629576;-331713482613 -50 22518133499625992;-7281811869685 \
    -51 22518133499625544;-552501693099 -49 22518133499625488;-96844333876775 -50 2251813349962548\
    0;-28187403813329 -51 22518133497532480;2211421448667 -51 22518133497532424;-1310898002755 -4\
    9 22518133497528896;4864161545285 -51 22518133497528840;-28821562849003 -51 22518133497528448;\
    14284838302705 -50 22518133497528392;-7048353467861 -47 22518133497528384;10483761105793 -50 2\
    2518133497528336;4431985821255 -49 22518133497528328;1447256129353 -50 22518133436715072;12460\
    220429787 -51 22518133436715016;-9582372725357 -51 22518133436711488;-7604383850355 -50 225181\
    33436711432;-19536229054341 -51 22518133436711040;-17502329880439 -51 22518133436710984;-71639\
    205076217 -51 22518133436710976;-239501840331 -49 22518133436710928;-69189132291189 -51 225181\
    33436710920;13290009599191 -51 22518133434617864;1488663134835 -51 22518133434614280;672450797\
    091 -50 22518133434613832;2235211598945 -48 22518133434613776;12912237604433 -49 2251813343461\
    3768;-3254447985771 -48 22518133430423616;-1361998416365 -51 22518133430423560;-2464029658203\
    3 -51 22518133430420032;851102679451 -48 22518133430419976;7814219213965 -50 22518133430419584;\
    -1489516122475 -50 22518133430419528;-32837125683157 -51 22518133430419520;24543657919121 -5\
    1 22518133430419472;44213218576437 -51 22518133430419464;-2314587981803 -50 22518133428326408;\
    -1040915249415 -50 22518133428322824;-14797834392289 -51 22518133428322376;589833844327 -51 22\
    518133428322320;7362031438719 -50 22518133428322312;-19685385994299 -51 18014465156973121;-286\
    1647683105 -51 18014465156972680;8130377903947 -49 18014465156972673;-19115588380207 -50 18014\
    465156972624;-37866852236859 -50 18014465156972617;-148457089070029 -51 18014465156972616;-402\
    20416570577 -50 18014465156972610;-884964157842335 -51 18014465156972609;-22836211554205 -50 1\
    8014465156972554;-93469282051309 -51 18014465156972553;3041583567981 -49 18014465156972547;-38\
    8305036536877 -51 18014465156972546;-46480877368107 -50 18014465156972545;-88719217829227 -51 \
    18014465154875976;1338614074985 -51 18014465154875969;-42868165653751 -51 18014465154875528;-1\
    2601947280201 -51 18014465154875521;-23611567136989 -50 18014465154875472;-37844156007481 -51 \
    18014465154875465;-2498295268431 -50 18014465154875464;1853905258703 -47 18014465154875458;-90\
    12161518747 -50 18014465154875457;-5940332676653 -50 18014465154875416;-45693271204219 -51 180\
    14465154875409;-52733850673811 -50 18014465154875408;2739659967489 -50 18014465154875402;97276\
    01157267 -51 18014465154875401;-11552660035311 -50 18014465154875400;-13819549062183 -50 18014\
    465154875395;-272598773615975 -51 18014465154875394;-250496194206291 -50 18014465154875393;998\
    2859567463 -50 18014465152779265;-58026442133501 -51 18014465152778817;-20891398452027 -51 180\
    14465152778761;108266278957905 -51 18014465152778754;468765419409391 -51 18014465152778753;-21\
    847956032645 -51 18014465152778369;-30127844847399 -51 18014465152778313;15176943788363 -51 18\
    014465152778306;71423486410669 -51 18014465152778305;11023357468491 -51 18014465152778250;3841\
    2508155033 -50 18014465152778249;8604578692217 -51 18014465152778243;71920265579579 -51 180144\
    65152778242;312141684590397 -51 18014465152778241;193162351143709 -51 18014465150682120;859163\
    96337605 -52 18014465150682113;37149442820057 -51 18014465150681672;-411300244261 -47 18014465\
    150681665;141345750592725 -51 18014465150681616;4197076355603 -50 18014465150681609;5061273569\
    5379 -50 18014465150681608;12626050078269 -51 18014465150681602;69552062798035 -51 18014465150\
    681601;42566196043645 -51 18014465150681224;200832495971563 -52 18014465150681217;981022074166\
    1 -51 18014465150681168;1322135077685 -49 18014465150681161;54039537815137 -51 180144651506811\
    60;21076022913543 -51 18014465150681154;-54939782308411 -51 18014465150681153;135561054478601 \
    -52 18014465150681112;82599928189473 -52 18014465150681105;113251473693773 -51 180144651506811\
    04;11105456981217 -50 18014465150681098;122277510551415 -51 18014465150681097;255168823277299 \
    -50 18014465150681096;197064987362263 -52 18014465150681091;202698210986935 -51 18014465150681\
    090;83364127806133 -48 18014465150681089;5087862524189 -48 18014465083573256;10644286623157 -5\
    0 18014465083573249;26542075014297 -51 18014465083572808;-30330156688343 -51 18014465083572801;\
    66629680073939 -51 18014465083572752;-14477473263053 -49 18014465083572745;11248110253659 -4\
    7 18014465083572744;-38467027372309 -51 18014465083572738;5388118088735 -50 18014465083572737;\
    -3918605435787 -51 18014465083572360;1079765453225 -49 18014465083572353;-11427074885401 -51 1\
    8014465083572304;-42382192209733 -51 18014465083572297;19648137932785 -50 18014465083572296;48\
    90685146935 -49 18014465083572290;4636256170955 -51 18014465083572289;6669112051397 -51 180144\
    65083572248;-236098184617 -48 18014465083572241;25955036574021 -50 18014465083572240;981887089\
    97 -49 18014465083572234;-38681859584677 -49 18014465083572233;-14595459283197 -48 18014465083\
    572232;10156423248141 -50 18014465083572227;1696683935007 -50 18014465083572226;-2264777788350\
    37 -51 18014465083572225;4734165072461 -51 18014465081475649;5162261761429 -48 180144650814752\
    01;-2825820246465 -51 18014465081475145;8536445116647 -50 18014465081475138;19890749735685 -5\
    0 18014465081475137;60249701365925 -52 18014465081475082;-4859784107083 -49 18014465081475081;\
    34557796862827 -52 18014465081475075;26694047520667 -51 18014465081475074;47465006658389 -50 1\
    8014465081475073"
theorem prefixPageLength : rows.length = 293 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16515).take 47) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice032.rows).drop
        131).take 47 := by
  have h := PrefixCheckMain.one 131 47 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.leftWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.leftWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.leftWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.leftWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.leftWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.leftWindowLength32 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 4314).take 246) =
      ((EN.Certificate.ReplayResidualRows.Block338UpperMerge07Part0000Slice008.rows).drop
        218).take 246 := by
  have h := PrefixCheckMain.one 218 246 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rightWindowLength8 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 293 0
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16515).take 47)
      ((EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 4314).take 246) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.windowLength

theorem checked : ReplayPlan000325.merge 512 0
    (EN.Certificate.ReplayResidualRows.BlockSource339.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.leftWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002.leftWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002
end
end
