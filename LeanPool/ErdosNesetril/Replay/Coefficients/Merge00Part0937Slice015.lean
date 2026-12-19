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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource316
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource317
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0932
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0949
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow

public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice015.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice015.windowLength

private theorem blockPageLength0 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice000.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength1 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice001.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength2 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice002.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength3 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice003.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength4 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice004.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength5 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice005.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength6 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice006.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength7 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice007.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength8 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice008.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength9 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice009.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength10 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice010.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength11 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice011.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength12 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice012.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength13 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice013.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength14 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice014.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength15 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice015.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 7680).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice015.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15 (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 7680).take 512) [] = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.windowLength

private theorem blockPageLength16 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 8192).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016.blockPageLength16 (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 8192).take 512) [] = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.windowLength

private theorem blockPageLength17 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 8704).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017.blockPageLength17 (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 8704).take 512) [] = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice018.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength18 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice018.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 9216).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice018.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice018.blockPageLength18 (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 9216).take 512) [] = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength19 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 9728).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice019.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice019.blockPageLength19 (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 9728).take 512) [] = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength20 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 10240).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice020.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice020.blockPageLength20 (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 10240).take 512) [] = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0937Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "29711544546421 -51 27022970215989312;\
    8219394033107 -49 27022970215989249;-63365651476255 -51 27022970215989248;-8353292526925 -\
    50 27022970213924864;297780175689 -50 27022970213892160;28981111936221 -51 270229702138921\
    04;-4492019351389 -51 27022970213892097;-9328041562781 -49 27022970213892096;839483065769\
    5 -51 27022970025181184;13184556469921 -51 27022970025152512;2489694726765 -51 27022970025\
    148480;-22009599571475 -51 27022970025148417;-10897025528259 -51 27022970025148416;-122223\
    05275305 -51 27022970016792576;3222902427075 -51 27022970016763904;6813452562459 -51 27022\
    970016760320;493429867517 -50 27022970016759872;3012241433039 -49 27022970016759809;106330\
    64816781 -48 27022970016759808;-189021206759 -46 27022970012598272;-5034040910195 -50 2702\
    2970012569600;21692526229315 -51 27022970012565568;-8299638260649 -51 27022970012565512;-2\
    8717216472119 -51 27022970012565505;20493229875061 -51 27022970012565504;31289726725 -43 2\
    7022970008403968;-9123214290507 -50 27022970008371712;-1264637457195 -49 27022970008371264\
    \x3b11198300975021 -51 27022970008371201;22649116466737 -51 27022970008371200;101469038006\
    29 -51 27022970006306816;-16591755780903 -51 27022970006278144;9335608892125 -51 270229700\
    06274112;-646763154923 -48 27022970006274049;-11354126580257 -49 27022970006274048;-164651\
    69795283 -50 27022961764499456;-3892152877543 -49 27022961764470784;-8302540118763 -51 270\
    22961764467200;-7181756981855 -51 27022961764466689;32196964613733 -50 27022961764466688;-\
    5504189408833 -51 27022961762402304;-584083108401 -48 27022961762370048;-4769784630071 -5\
    1 27022961762369537;-24128476309559 -51 27022961762369536;-12881967109063 -51 270229616302\
    81728;16351413093463 -51 27022961630253056;742609573517 -49 27022961630249472;-37075774360\
    49 -49 27022961630248968;-688689525409 -48 27022961630248961;40098879986477 -50 2702296163\
    0248960;-13038627656387 -51 27022961628184576;-12243421459331 -50 27022961628152320;193522\
    30024593 -51 27022961628151816;-11285048750783 -50 27022961628151809;27398952455585 -50 27\
    022961628151808;2405605113445 -51 27022961626087424;-1581718745931 -47 27022961626055168;1\
    2472432014285 -51 27022961626054657;78983104969827 -50 27022961626054656;585503397763 -50 \
    27022961623990272;842787524775 -50 27022961623958016;-4544633152979 -48 27022961623957512;\
    -2522630843803 -50 27022961623957505;-38820883675077 -50 27022961623957504;-1273884298259\
    9 -51 27022961435246592;-12218792030357 -51 27022961435217920;626727634371 -47 27022961435\
    214336;10273875675839 -50 27022961435213825;-47948199406245 -50 27022961435213824;63872152\
    40345 -50 27022961428955136;-3973473677921 -49 27022961428926464;-17759923182277 -51 27022\
    961428922880;23283947311243 -51 27022961428922369;-20349265812019 -50 27022961428922368;53\
    8936776465 -49 27022961426857984;3835435194347 -48 27022961426829312;-30549265184513 -51 2\
    7022961426825728;-29645829062897 -51 27022961426825217;59047767906063 -51 2702296142682521\
    6;46407819233 -47 27022961422663680;26888258123071 -51 27022961422635008;-26967690519317 -\
    51 27022961422631424;13523717229211 -51 27022961422630920;15080900157317 -50 2702296142263\
    0913;-37733601882041 -50 27022961422630912;-4160680645209 -50 27022961418469376;1135709750\
    7411 -51 27022961418437120;-13494809523451 -49 27022961418436609;-56603415038701 -51 27022\
    961418436608;7251960999389 -51 27022961416372224;-5001271065275 -49 27022961416343552;-948\
    179097507 -50 27022961416339968;25545097171229 -50 27022961416339457;4540692101497 -49 270\
    22961416339456;-227193429281 -49 27021870842806272;4079573720013 -51 27021870842777600;-75\
    87677480513 -50 27021870842773568;-15087936177227 -50 27021870842773505;-8507038878797 -5\
    0 27021870842773504;-155904208129 -47 27021870840709120;10374465012045 -51 270218708406804\
    48;8333728012015 -51 27021870840676864;974207904033 -49 27021870840676353;-8117920805467 -\
    51 27021870840676352;3325072813913 -48 27021870706491392;-54874252021615 -51 2702187070646\
    2720;-36418640555995 -51 27021870706459136;7956676505397 -51 27021870706458688;-3507454316\
    5791 -51 27021870706458632;3456666202003 -50 27021870706458625;-26162769380247 -50 2702187\
    0706458624;-331037526659 -45 27021870704394240;43233755916833 -51 27021870704365568;-25547\
    13723083 -48 27021870704361536;17507283615735 -51 27021870704361473;9420669511803 -51 2702\
    1870704361472;-988709955385 -51 27021870702297088;-19001383283545 -51 27021870702268416;73\
    53348732647 -50 27021870702264384;-10258353978317 -51 27021870702264328;-9591249116017 -5\
    0 27021870702264321;114891420772293 -51 27021870702264320;-1383013202481 -51 2702187057437\
    0816;-3131834398551 -49 27021870574342144;3411140545703 -51 27021870574338560;424760854759\
    1 -50 27021870574338112;-9818905335207 -51 27021870574338049;35418547877771 -51 2702187057\
    4338048;17429740247967 -51 27021870572273664;9063196367275 -51 27021870572244992;192342127\
    16517 -51 27021870572241408;-15839057612191 -51 27021870572240897;-42544323211949 -51 2702\
    1870572240896;-25270155610521 -51 27021870568079360;29431118692429 -51 27021870568050688;3\
    3211070286121 -51 27021870568047104;11354812023659 -51 27021870568046656;-29465093405547 -\
    51 27021870568046600;-23102666916703 -51 27021870568046593;-44327725229095 -49 27021870568\
    046592;2370424572477 -51 27021870565982208;-2273831542173 -50 27021870565953536;-139656715\
    27835 -51 27021870565949504;13599314916229 -51 27021870565949441;-17156144720237 -51 27021\
    870565949440;13683570905025 -51 27021870563885056;3397325061649 -50 27021870563856384;2559\
    2560837499 -51 27021870563852800;-30026497103865 -51 27021870563852289;19257383764543 -50 \
    27021870563852288;-1548129518849 -51 27021870505164800;-2947157567609 -49 2702187050513612\
    8;-5287450851569 -50 27021870505132544;2477555189459 -50 27021870505132096;-784058933525 -\
    51 27021870505132033;1397012644751 -48 27021870505132032;80965951777 -44 27021870500970496\
    \x3b2701987589397 -50 27021870500941824;-13549024610825 -49 27021870500937792;163091113271\
    5 -46 27021870500937736;17614706877365 -51 27021870500937729;2336599416745 -48 27021870500\
    937728;-2061278049947 -50 27021870496776192;800143645977 -47 27021870496747520;14369974890\
    783 -51 27021870496743936;-210492293843 -50 27021870496743488;-34019884531475 -51 27021870\
    496743425;6484599683695 -51 27021870496743424;-21534486503425 -51 27021870494679040;-86487\
    31279225 -50 27021870494650368;-1022919754769 -50 27021870494646336;3328934014951 -49 2702\
    1870494646273;492005394559 -48 27021870494646272;7267200258817 -51 27021862252871680;22023\
    214254413 -51 27021862252843008;96601057123 -50 27021862252839424;-396866359113 -50 270218\
    62252838913;18566971915 -49 27021862252838912;11838793496785 -51 27021862250774528;1979599\
    035907 -48 27021862250745856;1161652562181 -51 27021862250742272;-229234869371 -48 2702186\
    2250741761;-9779343458443 -50 27021862250741760;1682315265113 -50 27021862118653952;112212\
    98792933 -50 27021862118625280;-38268657827705 -51 27021862118621696;-13898772702723 -51 2\
    7021862118621192;4540993357639 -51 27021862118621185;-20159867865937 -49 27021862118621184\
    \x3b4332390662025 -50 27021862116556800;3943984110165 -51 27021862116528128;-985353003359 \
    -48 27021862116524544;14121456608871 -51 27021862116524040;2781835893271 -51 2702186211652\
    4033;-111474874685201 -51 27021862116524032;-1986261252639 -49 27021862114459648;789900795\
    3265 -49 27021862114430976;12260376685449 -49 27021862114427392;-29183883203961 -50 270218\
    62114426881;-163505668314109 -50 27021862114426880;15899514644215 -51 27021862112362496;13\
    90830477199 -51 27021862112333824;-84441659451755 -51 27021862112330240;5774316325391 -50 \
    27021862112329736;10031884720667 -50 27021862112329729;368599572446877 -51 270218621123297\
    28;-8494499791399 -50 27021861984436224;5690159407337 -50 27021861984407552;4062091590198\
    5 -51 27021861984403968;-38238279075319 -50 27021861984403457;-10317178669919 -51 27021861\
    984403456;-433796101027 -47 27021861982339072;1485745841217 -48 27021861982310400;-3491801\
    974003 -49 27021861982306816;-14825912563651 -50 27021861982306305;83037172841163 -51 2702\
    1861982306304;6229147853089 -50 27021861978144768;2843195213355 -47 27021861978116096;3005\
    107318079 -48 27021861978112512;-13229497398173 -49 27021861978112008;-42002503776913 -51 \
    27021861978112001;36208137583211 -51 27021861978112000;-5130464996631 -51 2702186197395046\
    4;9706214167021 -50 27021861973921792;-3234084640911 -50 27021861973918208;-563235293277 -\
    45 27021861973917697;-44322107512329 -51 27021861973917696;7116609858975 -51 2702186191732\
    7360;300941823929 -51 27021861917298688;-5437862766387 -50 27021861917295104;2057475635743\
    7 -50 27021861917294593;38161392932091 -51 27021861917294592;-1371944849553 -50 2702186191\
    5230208;33884578754993 -51 27021861915201536;-6535015163757 -51 27021861915197952;86861824\
    09947 -51 27021861915197441;20603258572451 -51 27021861915197440;26160481150385 -51 270218\
    61911035904;5189000593175 -51 27021861911007232;-8974404924543 -49 27021861911003648;19786\
    874591977 -49 27021861911003144;24703927884533 -51 27021861911003137;-2007722578541 -49 27\
    021861911003136;3450573757453 -49 27021861906841600;2080653014497 -49 27021861906812928;-1\
    609896802585 -51 27021861906809344;-2292928857003 -50 27021861906808833;-62160245266779 -5\
    1 27021861906808832;868337622731 -49 27021861904744448;-30106049305349 -51 270218619047157\
    76;-24964635024211 -51 27021861904712192;73915785891949 -51 27021861904711681;250904278228\
    07 -50 27021861904711680;1526198308179 -51 27021733401755648;-4669359306467 -51 2702173340\
    1723392;-1042826327387 -50 27021733401722881;-1467845308243 -49 27021733401722880;-6534406\
    313945 -51 27021733200429056;-22414086544201 -51 27021733200396800;-7506532780585 -50 2702\
    1733200396352;17390383695685 -51 27021733200396289;-16355214177587 -50 27021733200396288;-\
    14145860362137 -51 27021733196234752;-524398048211 -49 27021733196202496;592921960309 -47 \
    27021733196201992;-20350622723339 -51 27021733196201985;-121742476225923 -50 2702173319620\
    1984;437832155459 -46 27021733194137600;-38555604031623 -51 27021733194105344;-33489187827\
    683 -51 27021733194104896;-26033417017915 -51 27021733194104833;89655584855121 -49 2702173\
    3194104832;7644534125691 -50 27021733066211328;2190724183281 -49 27021733066182656;6459112\
    33905 -49 27021733066179072;11202610023 -47 27021733066178561;-7631586018493 -51 270217330\
    66178560;-15255691524537 -50 27021733059919872;5400859572573 -48 27021733059891200;-420833\
    1871 -48 27021733059887616;9082767797797 -51 27021733059887168;-22540774080893 -51 2702173\
    3059887105;-166423378696835 -51 27021733059887104;-799153626167 -49 27021733057822720;3896\
    9343608887 -51 27021733057790464;-20018874373945 -51 27021733057789953;-6443963734843 -49 \
    27021733057789952;21002152569131 -51 27021733055725568;14871170637655 -51 2702173305569689\
    6;-7220976684223 -49 27021733055693312;-7164655650081 -50 27021733055692801;2376917906869\
    3 -49 27021733055692800;10058618543913 -51 22518064985677824;8212380440589 -51 22518064985\
    673792;646863092365 -49 22518064985673729;-7300907884773 -51 22518064985673728;51715419078\
    27 -51 22518064985670208;59609145711155 -52 22518064985669760;24781384632841 -51 225180649\
    85669697;29934969392619 -51 22518064985669696;-21562883254655 -51 22518064985669641;230394\
    40010115 -50 22518064985669634;-8536496654719 -49 22518064985669633;220450463697575 -52 22\
    518064985669632;-280765653647 -48 22518064851460096;12193511988259 -51 22518064851456064;-\
    14221977872293 -51 22518064851456008;36277398318161 -51 22518064851456001;-50328302442913 \
    -51 22518064851456000;-9116935115783 -51 22518064851452480;-4008055164893 -50 225180648514\
    52032;-2049327416019 -47 22518064851451976;-15506055775077 -51 22518064851451969;-36266983\
    35103 -48 22518064851451968;-28163174666187 -50 22518064851451920;30849796652903 -51 22518\
    064851451913;-6888648412505 -50 22518064851451912;-25210264841007 -51 22518064851451906;30\
    014834045601 -50 22518064851451905;-33245731534217 -49 22518064851451904;811123324759 -51 \
    22518064849362944;-802442605069 -48 22518064849358912;-15452316333211 -51 2251806484935884\
    9;-15868512943413 -51 22518064849358848;-4167723924627 -50 22518064849355328;-271690422646\
    55 -51 22518064849354880;-5995557379779 -51 22518064849354817;16305370067121 -50 225180648\
    49354816;-40263871131061 -51 22518064849354761;-1007889172795 -49 22518064849354754;-77740\
    798004335 -51 22518064849354753;-221222178488989 -51 22518064849354752;60603898203025 -52 \
    22518064847265792;-1316531377041 -51 22518064847261760;-713263707253 -48 22518064847261704\
    \x3b-20354878788651 -51 22518064847261697;30409166809567 -51 22518064847261696;-1967364106\
    8659 -51 22518064847258176;155656608733109 -52 22518064847257728;15859184105525 -50 225180\
    64847257672;15464951232477 -51 22518064847257665;-10601260539521 -48 22518064847257664;118\
    816107553067 -52 22518064847257616;2974968450637 -50 22518064847257609;13147397190795 -51 \
    22518064847257608;41960783081607 -51 22518064847257602;-7143495732281 -51 2251806484725760\
    1;773099436566045 -52 22518064847257600;-3878525137431 -50 22518064717242368;521583345897 \
    -46 22518064717238784;-185411260227 -50 22518064717238336;-5303555923175 -49 2251806471723\
    8273;54949956657007 -51 22518064717238272;-3460542050243 -51 22518064717235200;44205077481\
    7 -49 22518064717234752;7835680398519 -51 22518064717234689;-20131755311351 -50 2251806471\
    7234688;156093013179 -51 22518064717234304;-176078740145 -51 22518064717234241;18349825254\
    957 -51 22518064717234240;-2631351148937 -51 22518064717234185;5341926755257 -50 225180647\
    17234178;33493123640911 -51 22518064717234177;-57696872534767 -51 22518064717234176;-81320\
    13122249 -51 22518064713048064;-11778483192121 -51 22518064713044480;18135842476307 -50 22\
    518064713044032;-588663875649 -50 22518064713043976;153423693039 -44 22518064713043969;-43\
    570562844327 -51 22518064713043968;-16073647857563 -50 22518064713040896;23714975777793 -5\
    1 22518064713040448;7615650776943 -51 22518064713040392;36804260107015 -51 225180647130403\
    85;32658875108815 -51 22518064713040384;-10431601434705 -51 22518064713040000;-37249868215\
    161 -51 22518064713039944;-3832096016677 -48 22518064713039937;-53170441828237 -51 2251806\
    4713039936;-8096667909753 -51 22518064713039888;-194053334587 -50 22518064713039881;833753\
    06378395 -51 22518064713039880;-8233609980363 -50 22518064713039874;-9596416132913 -51 225\
    18064713039873;-138194525006541 -51 22518064713039872;2669237107755 -50 22518064710950912;\
    147671037111 -47 22518064710946880;-2160260849915 -51 22518064710946817;-105946185627 -49 \
    22518064710946816;-13685242616031 -51 22518064710943296;-4620883581619 -49 225180647109428\
    48;14718257472195 -49 22518064710942785;23806459782427 -49 22518064710942784;788611751623\
    9 -50 22518064710942729;-64381763107457 -51 22518064710942722;-30176473012799 -50 22518064\
    710942721;-471848534921 -46 22518064710942720;55206756173147 -52 22518064708853760;-403525\
    0299695 -51 22518064708850176;-5694382188559 -51 22518064708849728;170693779513 -45 225180\
    64708849665;744692381385 -47 22518064708849664;19926120261467 -50 22518064708846592;429467\
    7387987 -50 22518064708846144;-11799116848437 -49 22518064708846081;-14807691122981 -51 22\
    518064708846080;66645242809965 -52 22518064708845696;-1784551135443 -47 22518064708845633;\
    -5675558579035 -48 22518064708845632;-3344351577003 -50 22518064708845577;182056560382509 \
    -52 22518064708845570;28056547799299 -51 22518064708845569;210509732573259 -52 22518064708\
    845568;549784898337 -52 13510813916594304;549784898337 -52 13510805326659712"
theorem prefixPageLength : rows.length = 415 := by decide +kernel

private theorem blockPageLength21 :
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows.length = 413 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 10752).take 413) =
      (EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice021.rows.drop 0).take 413 := by
  have h := PrefixCheckMain.one 0 413 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0937Slice021.blockPageLength21 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 415 0
    ((EN.Certificate.ReplayResidualRows.BlockSource316.rows.drop 10752).take 413)
      (EN.Certificate.ReplayResidualRows.BlockSource317.rows.take 2) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0937Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    (EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0952.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0476Slice009
end
