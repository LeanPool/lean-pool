/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.BlockSource327Rows000Count008
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource328
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource329
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource330

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.windowLength

private theorem blockPageLength0 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice000.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength1 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice001.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength2 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice002.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength3 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice003.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength4 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice004.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength5 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice005.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength6 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice006.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength7 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice007.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength8 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice008.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength9 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice009.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength10 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice010.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength11 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice011.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength12 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice012.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength13 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice013.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength14 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice014.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength15 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice015.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength16 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice016.rows.length = 512 := by
    decide +kernel
private theorem blockPageLength17 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 8704).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 8704).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.windowLength

private theorem blockPageLength18 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 9216).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 9216).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.windowLength

private theorem blockPageLength19 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 9728).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 9728).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.windowLength

private theorem blockPageLength20 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 10240).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 10240).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.windowLength

private theorem blockPageLength21 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 10752).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 10752).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.windowLength

private theorem blockPageLength22 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 11264).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 11264).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.windowLength

private theorem blockPageLength23 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 11776).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 11776).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.windowLength

private theorem blockPageLength24 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 12288).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 12288).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.windowLength

private theorem blockPageLength25 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 12800).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 12800).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.windowLength

private theorem blockPageLength26 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 13312).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 13312).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength27 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 13824).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice027.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.blockPageLength27 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 13824).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength28 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 14336).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice028.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.blockPageLength28 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 14336).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength29 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 14848).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice029.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.blockPageLength29 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 14848).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength30 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 15360).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice030.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.blockPageLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.blockPageLength30 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 15360).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength31 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows.length = 512 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 15872).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice031.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.blockPageLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.blockPageLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.blockPageLength31 (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 15872).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "8631771107691 -51 27021862250745856;14270\
    10900945 -49 27021862250742272;-12295457618937 -51 27021862250741824;-6172171897551 -49 270218\
    62250741761;6802904324077 -51 27021862250741760;4288349712823 -49 27021862118653952;-106766770\
    15127 -51 27021862118625280;78408510980335 -51 27021862118621696;-31318589738817 -51 270218621\
    18621248;85817280710811 -51 27021862118621192;-21417703995271 -50 27021862118621185;1269205306\
    45 -50 27021862118621184;-4929642509457 -49 27021862116556800;12265526179067 -51 2702186211652\
    8128;6365882599365 -49 27021862116524544;3259271956909 -50 27021862116524096;-6045167974895 -4\
    9 27021862116524040;-20668991387135 -51 27021862116524033;-97103054310869 -51 2702186211652403\
    2;-26891281490387 -51 27021862114459648;-30702287631875 -51 27021862114430976;-16308855248759 \
    -51 27021862114427392;-22279011793241 -51 27021862114426944;11984012644179 -51 270218621144268\
    81;-2450135059975 -47 27021862114426880;64942394437 -46 27021862112362496;43997645287771 -51 2\
    7021862112333824;-6952072818065 -51 27021862112330240;56456269374435 -51 27021862112329792;-61\
    706329021055 -51 27021862112329736;17784557978765 -49 27021862112329728;3392567188783 -48 2702\
    1861984436224;-18935138870085 -50 27021861984407552;4682540909601 -48 27021861984403968;-10025\
    160495201 -50 27021861984403520;-10773294121023 -50 27021861984403457;-23958277190729 -49 2702\
    1861984403456;114093560185 -50 27021861982339072;-8507399936257 -51 27021861982310400;-2637611\
    527465 -49 27021861982306816;3127696907785 -51 27021861982306368;-5677798839299 -50 2702186198\
    2306305;7377844573535 -50 27021861982306304;-4648468294837 -50 27021861978144768;718821739385\
    3 -50 27021861978116096;28709247160391 -51 27021861978112512;-41022564255553 -51 2702186197811\
    2064;14144923847057 -50 27021861978112008;8482513326677 -51 27021861978112001;-87982505461421 \
    -51 27021861978112000;5157361837655 -51 27021861973950464;-122724355247 -45 27021861973921792;\
    -17824181192549 -51 27021861973918208;13176291108375 -51 27021861973917760;-213278045149 -50 2\
    7021861973917697;101557545187 -43 27021861973917696;-2539363811635 -51 27021861917327360;-1040\
    6470632649 -51 27021861917298688;-15858382892601 -51 27021861917295104;9928739650759 -51 27021\
    861917294656;49907107982099 -51 27021861917294593;-111841299307091 -51 27021861917294592;30607\
    39821327 -50 27021861915230208;3960355867679 -51 27021861915201536;14951446164275 -50 27021861\
    915197952;-3085242144415 -51 27021861915197504;3907736605131 -51 27021861915197441;27463302524\
    85 -47 27021861915197440;1275387052315 -48 27021861911035904;5696581109147 -51 270218619110072\
    32;6178725115643 -49 27021861911003648;33112833893489 -51 27021861911003200;-32602997594945 -5\
    1 27021861911003144;6601022383903 -50 27021861911003137;-28338418128143 -50 27021861911003136;\
    -4599225842809 -51 27021861906841600;5275725545489 -50 27021861906812928;2174754143027 -51 270\
    21861906809344;-13038153325657 -50 27021861906808896;194141027079 -50 27021861906808833;-17698\
    024149761 -51 27021861906808832;13842997756407 -51 27021861904744448;974102751393 -47 27021861\
    904715776;-740396510755 -47 27021861904712192;-4077611033735 -49 27021861904711744;31342124692\
    9 -51 27021861904711681;7017371769067 -48 27021861904711680;49071029295507 -52 225185462296248\
    40;-30939348246287 -51 22518545961189384;62056589000299 -52 22518545959092232;66331116037859 -\
    52 22518545952800776;922861381639 -48 22518545826971712;2638424685121 -47 22518545826971656;18\
    06986449411 -49 22518545824874560;-70133734215597 -52 22518545824874504;-27780471869261 -52 22\
    518545822777352;-7448880337449 -52 22518545820680256;9708390478939 -51 22518545820680200;-1820\
    6562096251 -52 22518545818583104;-16826938499845 -51 22518545818583048;-30407264679257 -52 225\
    18545816485896;6253267183893 -52 22518545814388800;32364894187 -43 22518545814388744;-15893747\
    47665 -52 22518545759862792;249856241507 -46 22518545751474184;5758176222201 -52 2251854574727\
    9936;-7457043802907 -50 22518545747279880;12390760196801 -50 22518544082141192;2115214088397 -\
    52 22518543813705736;6283722853397 -50 22518543811608584;-3837815246239 -50 22518543805317128;\
    -4350514209139 -50 22518543679488064;-1612577843383 -52 22518543679488008;28113285242251 -52 2\
    2518543677390912;-15811869675697 -52 22518543677390856;-4687573171115 -50 22518543675293704;-5\
    650797527677 -51 22518543673196608;1329610692623 -51 22518543673196552;3841295756417 -48 22518\
    543671099456;-50711952082807 -52 22518543671099400;-10534259003207 -51 22518543669002248;67862\
    06432293 -51 22518543666905152;13976102201381 -52 22518543666905096;4511167620069 -52 22518477\
    443039296;-6703439750341 -52 22518477443039233;52015428066445 -52 22518477440942592;1881970319\
    0801 -51 22518477440942081;-16877107141369 -52 22518477306724864;8238930323739 -50 22518477306\
    724353;32492116258015 -51 22518477174604288;9717706015935 -52 22518477174603840;-218993151760\
    3 -49 22518477174603784;36511946042149 -52 22518477174603777;-18156591129245 -52 2251847717250\
    7136;-25943583346731 -52 22518477172506688;-895235323961 -51 22518477172506632;-1438509599265\
    9 -51 22518477172506625;-33772123895531 -52 22518477168312832;17401682333669 -52 2251847716831\
    2384;-15500408672245 -52 22518477168312328;-104910788695537 -52 22518477168312321;-16193063579\
    419 -51 22518477166215232;-49726709792197 -52 22518477166215169;52852760468401 -52 22518477164\
    118528;24638924788267 -52 22518477164118080;14625892002691 -52 22518477164118024;2682227034316\
    5 -51 22518477164118017;-5884472561745 -50 22518477040386560;8861861672051 -52 225184770403861\
    12;2418250169301 -49 22518477040386056;-10535287046229 -51 22518477040386049;-8124167466119 -5\
    1 22518477038289408;12892161683441 -51 22518477038288897;915485240871 -47 22518477034095104;36\
    613747171421 -52 22518477034094593;-41625580998039 -52 22518477031997952;3092476649301 -50 225\
    18477031997504;-16487263780229 -52 22518477031997448;-1307541442597 -49 22518477031997441;2547\
    9317577639 -51 22518477029900800;-1667617840023 -50 22518477029900352;3853689638497 -52 225184\
    77029900296;-3520727804847 -49 22518477029900289;-4178295616803 -50 22518477027803200;42125399\
    6929 -52 22518477027803137;-381518767019 -50 22518477025706496;109244515105 -50 22518477025705\
    985;10015288401373 -52 22518472946749440;-9377622239945 -50 22518472946745856;-24438771532715 \
    -52 22518472946745345;-6582018219351 -51 22518472944648704;24847951437393 -51 2251847294464819\
    3;-12511843207095 -52 22518472938360832;-6524738720017 -52 22518472938357248;-14502803620315 -\
    52 22518472938356737;64775858666209 -52 22518472879636992;-2854453079009 -51 22518472879636481;\
    -41366920058043 -52 22518472877543424;-43307497891989 -52 22518472877539840;22361576730511 -5\
    1 22518472877539329;77319691772803 -52 22518472873345536;32784038246097 -51 22518472873345025;\
    -37919592501145 -52 22518472871251968;-3601989091695 -51 22518472871248384;-43620738386839 -5\
    0 22518472871247873;86425935597353 -52 22518472869151232;63633509866153 -52 22518472869150721;\
    6611916584539 -52 22518472745419264;4310100627791 -51 22518472745418753;-14829518457845 -52 22\
    518472737034240;-29167028172849 -52 22518472737030656;-18936235547667 -51 22518472737030145;23\
    642635294915 -52 22518472734937088;40677621593131 -52 22518472734933504;-11485213117585 -50 22\
    518472734932993;1845415116739 -48 22518472730739200;-5454830882969 -52 22518472730738689;-9762\
    229587351 -52 22518443083300865;20495327055945 -52 22518443081203713;10261126333051 -52 225184\
    42680648192;18390751984579 -52 22518442680647688;-12658483392599 -51 22518442680647681;5237028\
    3996257 -52 22518442678551040;25743581762855 -52 22518442678550536;19042123624835 -51 22518442\
    678550529;-8193180886911 -50 22518442672259080;-14908931007795 -52 22518442672259073;103200574\
    96317 -52 22518442668064832;9753601969483 -51 22518442668064769;-12783086654061 -51 2251844266\
    5968128;19462710970593 -52 22518442665967624;-17483753049727 -52 22518442665967617;-9205682883\
    527 -51 22518408585150976;31540490223799 -52 22518408585150472;18008049962145 -51 225184085830\
    53376;62503048734109 -52 22518408515944512;-14105873710631 -51 22518408515944456;1132328577448\
    1 -52 22518408513847304;-4617878765595 -52 22518408320909824;-33604563989895 -52 2251840832090\
    9320;9374582455097 -50 22518408314618368;8225968209419 -51 22518408314617920;8786531190473 -5\
    2 22518408314617864;2198200911511 -52 22518408312521216;3812488986345 -49 22518408312520712;13\
    646250065421 -52 22518408308326464;-24332091981611 -52 22518408308326408;-7498160214593 -51 22\
    518408306229760;14429579663 -44 22518408306229256;-2006558319529 -48 22518399995216384;-873733\
    0472755 -51 22518399995215936;10706327503185 -51 22518399993118784;35535896844585 -52 22518399\
    928107520;-57416818124901 -52 22518399928107072;-3257003308941 -51 22518399926009920;669687708\
    7067 -49 22518399923912768;21803371947887 -52 22518399730975232;-2146434324241 -50 22518399730\
    974784;-8712742113963 -52 22518399726780928;25457119365711 -52 22518399726780480;2910676764346\
    7 -52 22518399724683776;-16982829704583 -52 22518399724683328;3027389545339 -51 22518399722586\
    624;-55699658647741 -52 22518399722586176;7517616229231 -51 22518399718391872;-19338074979701 \
    -52 22518399716295168;4874468600627 -52 22518399716294720;26848418477825 -52 22518395905769480;\
    -9005571025463 -50 22518395704442944;9920604967119 -52 22518395704442888;-11265324004413 -50 \
    22518395700248584;10316192726489 -50 22518395698151488;10146804833851 -51 22518395698151432;10\
    5365133279209 -52 22518395637334024;-3534610658439 -50 22518395631042624;-20451677376121 -51 2\
    2518395631042568;-119940297254809 -52 22518395436007432;14599264324135 -51 22518395429716032;-\
    5658538409929 -51 22518395429715976;4584756622669 -52 22518395427618824;5608701036463 -50 2251\
    8395421327368;21867283547915 -52 22518133707244032;11477027115813 -51 22518133707243528;126043\
    78937019 -51 22518133705146880;36895871668157 -51 22518133705146432;-10191935602059 -49 225181\
    33638038016;-66340986355161 -51 22518133638037568;-111448857901777 -52 22518133638037512;36900\
    645276285 -52 22518133635940864;38046400567073 -51 22518133635940360;5217453480097 -50 2251813\
    3505917440;15033015038807 -52 22518133505916992;21608521995471 -52 22518133505916936;-41210939\
    94227 -51 22518133503820288;907286239045 -51 22518133503819840;-52806948749697 -52 22518133501\
    723136;-52504622754943 -52 22518133501722688;1606041389181 -52 22518133501722632;-708266158979\
    1 -51 22518133499625984;998948747467 -49 22518133499625480;19572861539057 -52 2251813349752883\
    2;20979897084187 -52 22518133497528384;-36570049080317 -52 22518133436711424;39170941806931 -5\
    2 22518133436710976;6946444619415 -49 22518133436710920;10051904138121 -51 22518133434614272;-\
    38635577068247 -51 22518133434613768;-12587790802635 -52 22518133430419968;19564475521707 -52 \
    22518133430419520;-4013821483467 -51 22518133430419464;29125355561975 -52 22518133428322816;21\
    382075118605 -52 22518133428322312;459821090807 -47 22518125050204672;-7872893075399 -51 22518\
    125050201088;4115058992781 -51 22518125050200640;-9377017988275 -50 22518125050200584;54417198\
    526435 -51 22518125050200577;64405004722177 -51 22518125050200576;-4116498294771 -51 225181250\
    50200192;25076125387477 -51 22518125050200129;-174530710663139 -52 22518125050200128;126110867\
    58349 -51 22518125050200073;-67889359526019 -51 22518125050200066;15821111124879 -50 225181250\
    50200065;-53845097703301 -50 22518125050200064;84364459435325 -52 22518125046013952;6584856534\
    243 -51 22518125046010368;4033659392991 -50 22518125046009920;-151231856617 -45 22518125046009\
    864;1017113426227 -48 22518125046009857;9331304481515 -51 22518125046009856;22992152669907 -5\
    0 22518125046006784;-4268556936523 -51 22518125046006336;43099287831513 -51 22518125046006280;\
    -45675747421795 -51 22518125046006273;16013256009339 -52 22518125046006272;113160686210509 -5\
    2 22518125046005888;-11396624410547 -51 22518125046005832;-13552568793027 -50 2251812504600582\
    5;105860303600739 -52 22518125046005824;299343911304451 -52 22518125046005776;-78681873845269 \
    -51 22518125046005769;51685612088469 -51 22518125046005768;168919066860767 -52 225181250460057\
    62;-103839832946703 -51 22518125046005761;27047041220571 -48 22518125046005760;-64948493315 -4\
    4 22518124915990528;4989130299105 -50 22518124915986944;105806473469 -49 22518124915986496;-37\
    26685247765 -49 22518124915986440;48169219645 -43 22518124915986433;-3452019074933 -49 2251812\
    4915986432;3093427026289 -50 22518124915983360;-13138533851451 -51 22518124915982912;337489658\
    05861 -51 22518124915982856;2830188716787 -51 22518124915982849;-55813765600289 -50 2251812491\
    5982848;-96692643669 -50 22518124915982464;2058500108183 -51 22518124915982408;-1768328901971 \
    -49 22518124915982401;120459617258209 -51 22518124915982400;-21820768686389 -50 22518124915982\
    352;5265920877433 -49 22518124915982345;10196075135781 -49 22518124915982344;5812480268073 -5\
    1 22518124915982338;26752797249707 -51 22518124915982337;-11486055448659 -50 22518124915982336;\
    -12732355542657 -51 22518124913889792;3419542188261 -50 22518124913886208;1742112967485 -49 2\
    2518124913885760;-4189111120869 -48 22518124913885704;1283165604259 -51 22518124913885697;2037\
    7373466203 -52 22518124913885696;533405814973 -49 22518124913885312;9481893306759 -50 22518124\
    913885249;-34558191989649 -50 22518124913885248;-85355972207 -47 22518124913885193;-8135733264\
    021 -51 22518124913885186;-10688382454439 -51 22518124913885185;12905105869279 -50 22518124913\
    885184;1696308376205 -51 22518124911796224;-8373417382199 -50 22518124911792640;-530377535127\
    7 -50 22518124911792192;-2050513095013 -51 22518124911792136;1135135683109 -47 225181249117921\
    29;-7957337670361 -48 22518124911792128;-29431698114389 -51 22518124911789056;1317374624315 -4\
    8 22518124911788608;-600928431329 -46 22518124911788552;-7460882959439 -50 22518124911788545;-\
    12000928954103 -51 22518124911788544;-1104602584609 -49 22518124911788160;8183950636235 -51 22\
    518124911788104;-119440250117 -42 22518124911788097;10952246112593 -50 22518124911788096;-5237\
    5797856013 -51 22518124911788048;15674376908573 -50 22518124911788041;-144739632014165 -51 225\
    18124911788040;-46276960191 -47 22518124911788034;1567398490119 -46 22518124911788033;-1344823\
    73504979 -51 22518124911788032;72632814555655 -52 22518124907601920;1410267343123 -51 22518124\
    907598336;-10504122716989 -51 22518124907597888;2695496233509 -49 22518124907597832;-129965473\
    029 -45 22518124907597825;71881083723417 -52 22518124907597824;76573828192517 -52 225181249075\
    94752;6022484066363 -50 22518124907594304;-5742438414537 -50 22518124907594248;-3291161557881 \
    -50 22518124907594241;25480689273005 -52 22518124907594240;13752584448295 -50 2251812490759385\
    6;-6184116205953 -51 22518124907593800;-2671222349199 -51 22518124907593793;-19849578746167 -5\
    1 22518124907593792;84462557900857 -52 22518124907593744;-743354981853 -49 22518124907593737;2\
    1850099172921 -51 22518124907593736;20568844616075 -51 22518124907593730;-3163504953547 -51 22\
    518124907593729;221223028831917 -52 22518124907593728;-11319105166587 -51 22518124844687360;-3\
    1303971013547 -51 22518124844683776;-21860766048153 -50 22518124844683328;-1265354109605 -46 2\
    2518124844683272;4048103239113 -51 22518124844683265;-96896051892331 -51 22518124844683264;-41\
    44131430521 -50 22518124844680192;-34904830669505 -51 22518124844679744;5522917291859 -50 2251\
    8124844679688;-1265436811901 -49 22518124844679681;-12310497414981 -52 22518124844679680;15498\
    49167809 -51 22518124844679296;-35998442721509 -51 22518124844679240;-1006304730565 -48 225181\
    24844679233;-219814612061813 -52 22518124844679232;-1049646207417 -49 22518124844679184;-22680\
    607605011 -51 22518124844679177;59159680663279 -51 22518124844679176;10987945543827 -50 225181\
    24844679170;-35449130517563 -50 22518124844679169;-14237404565591 -48 22518124844679168;230665\
    3705997 -48 22518124840493056;-6576776717169 -50 22518124840489472;-644326437587 -50 225181248\
    40489024;-12570031733153 -50 22518124840488968;7784883867561 -50 22518124840488961;11632247382\
    6025 -52 22518124840488960;-3821015694777 -50 22518124840485888;5884857631425 -51 225181248404\
    85440;-19180144903457 -51 22518124840485384;-1066654502651 -50 22518124840485377;2720906216362\
    7 -51 22518124840485376;-7154768553337 -50 22518124840484992;228472439233 -51 2251812484048493\
    6;-9434207939121 -50 22518124840484929;139417639540053 -52 22518124840484928;-29546162016997 -\
    51 22518124840484880;2178968058109 -50 22518124840484873;7942913201195 -51 22518124840484872;6\
    978770780481 -51 22518124840484866;-34784386047665 -51 22518124840484865;91563191197485 -51 22\
    518124840484864;-2514006078129 -50 22518124838392320;21204266922269 -50 22518124838388736;9343\
    982984351 -51 22518124838388288;4598153310585 -49 22518124838388232;8703677426821 -50 22518124\
    838388225;14579759152239 -50 22518124838388224;24133833135049 -52 22518124838387840;1797789828\
    09 -45 22518124838387777;6228331466467 -52 22518124838387776;324453116803 -49 2251812483838772\
    1;14789530214973 -50 22518124838387714;-14933946658449 -51 22518124838387713;152208564928971 -\
    52 22518124838387712;3136394837347 -51 22518064985669696;42928214584233 -52 22518064851451968;\
    -51635114076405 -52 22518064849354816;-3124311927211 -51 22518064847257664;-20097863012027 -5\
    2 22518064717234688;-30543498029223 -51 22518064717234240;-9855479706741 -50 22518064713040384;\
    -33236177118819 -52 22518064713039936;6058491255021 -48 22518064710942784;-11185063536277 -5\
    2 22518064708846080;1105561654723 -51 22518064708845632;-5410902351975 -52 18014430929355272;3\
    2489726939799 -51 18014430929354824;7612092862669 -49 18014430929354768;58223236847823 -52 180\
    14430929354761;385692414108679 -52 18014430929354760;14795833604297 -52 18014430862246408;-266\
    313885532645 -52 18014430862245960;-341276483549071 -52 18014430862245904;-9877556174627 -49 1\
    8014430862245897;-93633247562387 -50 18014430862245896;29398446908121 -52 18014430860149256;-1\
    9472745442499 -50 18014430860148808;122387309602815 -52 18014430860148752;34372660226313 -51 1\
    8014430860148745;80759755294303 -49 18014430860148744;-17398583384691 -52 18014430728028736"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "62\
    87028667413 -50 18014430728028680;6942719002783 -52 18014430728028288;68398048613257 -51 18014\
    430728028232;-54766192263487 -52 18014430728028225;-306673950515695 -52 18014430728028224;2395\
    7841716051 -51 18014430728028176;15191762231415 -52 18014430728028169;9842024886693 -50 180144\
    30728028168;-9690297022311 -51 18014430725931584;-18062588778355 -51 18014430725931528;-113499\
    00911973 -50 18014430725931136;37905963511295 -52 18014430725931080;89261460647815 -52 1801443\
    0725931073;8088834351411 -52 18014430725931072;-35285560684235 -51 18014430725931024;-41269886\
    29117 -52 18014430725931017;-445911708410735 -52 18014430725931016;-49783144916155 -52 1801443\
    0723834376;-97778575982715 -52 18014430723833928;13883059507535 -50 18014430723833872;-1020372\
    4901171 -50 18014430723833865;-137036184497997 -52 18014430723833864;11034277615123 -51 180144\
    30721737280;8960835497933 -50 18014430721737224;-106475967285 -47 18014430721736832;7476504708\
    5231 -52 18014430721736776;2947871757885 -51 18014430721736769;12469584161171 -48 180144307217\
    36768"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength32 :
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows.length = 252 := by
    decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 16384).take 252) =
      (EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice032.rows.drop 0).take 252 := by
  have h := PrefixCheckMain.one 0 252 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.blockPageLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.blockPageLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.blockPageLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.blockPageLength32 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 535
    (certificateNumeral% "463004371015643308018786850199225183066691038538146665895492611231813\
    3556747000724080835435542699384010364370007486932307967855463113650142416121455286073089\
    5200632733459033874579758792972287189473050228004812136155533440682886561935951250003326\
    336036606788310018343442928981")
    (EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows.take 283)
      ((EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 16384).take 252) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "10967392603241 -51 18014430721736720;-229\
    4473145229 -51 18014430721736713;83748554787581 -51 18014430721736712"
theorem prefixPageLength : rows.length = 3 := by decide +kernel

theorem checked : ReplayPlan000325.merge 3 0
    ((EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows.drop 283).take 3) []
      = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge08Part0000Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.BlockSource330.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000
end
