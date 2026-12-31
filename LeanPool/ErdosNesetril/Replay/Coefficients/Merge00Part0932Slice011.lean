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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource312
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource313
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource325
public import LeanPool.ErdosNesetril.Replay.Coefficients.BlockSource326Rows000Count008
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge00Part0932Slice011 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.windowLength

private theorem blockPageLength0 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem blockPageLength1 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice001.rows.length = 512
    := by decide +kernel
private theorem blockPageLength2 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice002.rows.length = 512
    := by decide +kernel
private theorem blockPageLength3 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice003.rows.length = 512
    := by decide +kernel
private theorem blockPageLength4 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice004.rows.length = 512
    := by decide +kernel
private theorem blockPageLength5 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice005.rows.length = 512
    := by decide +kernel
private theorem blockPageLength6 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice006.rows.length = 512
    := by decide +kernel
private theorem blockPageLength7 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice007.rows.length = 512
    := by decide +kernel
private theorem blockPageLength8 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice008.rows.length = 512
    := by decide +kernel
private theorem blockPageLength9 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice009.rows.length = 512
    := by decide +kernel
private theorem blockPageLength10 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice010.rows.length = 512
    := by decide +kernel
private theorem blockPageLength11 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 5632).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 5632).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.windowLength

private theorem blockPageLength12 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 6144).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 6144).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.windowLength

private theorem blockPageLength13 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 6656).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 6656).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.windowLength

private theorem blockPageLength14 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 7168).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 7168).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.windowLength

private theorem blockPageLength15 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 7680).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 7680).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.windowLength

private theorem blockPageLength16 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 8192).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 8192).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.windowLength

private theorem blockPageLength17 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 8704).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 8704).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.windowLength

private theorem blockPageLength18 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 9216).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 9216).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.windowLength

private theorem blockPageLength19 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 9728).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 9728).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.windowLength

private theorem blockPageLength20 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 10240).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 10240).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.windowLength

private theorem blockPageLength21 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 10752).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.blockPageLength21 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 10752).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.windowLength

private theorem blockPageLength22 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 11264).take 512) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows.drop 0).take
        512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.blockPageLength22 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 11264).take 512) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-2199623793395 -48 2614283;3053384375\
    4401 -51 2614280;-8424276684745 -47 2614278;4270184811803 -49 2614276;3556431826043 -50 26\
    14275;8231642298699 -51 2614272;127060600143301 -52 2613512;-28092031640401 -50 2613448;15\
    8362654869125 -52 2613447;-28126292583835 -50 2613384;-43604488809525 -50 2613382;-1995303\
    885375 -51 2613381;190865228927689 -52 2613380;-8386824415799 -48 2613352;-303593944333 -4\
    4 2613350;6887112248083 -47 2613348;78940617226015 -51 2613347;90028306425563 -51 2612488;\
    -7198542239239 -51 2612424;32062985263809 -52 2612423;11834352831971 -51 2612360;-32829286\
    88531 -49 2612358;11366497094467 -50 2612357;82753958093179 -51 2612356;-1829589463291 -4\
    9 2612264;6776916709615 -51 2612263;816889595271 -49 2612260;43375855002285 -52 2612258;29\
    683649009051 -51 2612232;-799011506565 -51 2612230;23395673058511 -51 2612228;-12000794784\
    759 -51 2612225;40185593110679 -52 2612224;-26076998859935 -51 2611467;2021879097123 -49 2\
    611403;-1571278120021 -49 2611400;-52218528185743 -51 2611399;-9568505059141 -51 2611398;1\
    0357153211781 -50 2611339;-58748649907617 -51 2611336;34067010788259 -49 2611334;407151499\
    7205 -48 2611333;-15512272321317 -51 2611332;1844056708519 -49 2611243;-15720970520671 -5\
    1 2611240;91985101523005 -51 2611239;1926955400071 -49 2611238;37319177988783 -51 2611236;\
    856368531849 -50 2611234;10259543838119 -50 2611233;3907297302868343188297 -77 2608395;179\
    7974062191636281587 -77 2608392;-13016872972160618013683 -77 2608363;-5244283923689525241\
    7 -74 2608360;-5012353156999893135 -70 2608359;-1094790893227826930437 -77 2608328;9164183\
    9138923003305 -75 2608327;-14887919838250794467335 -77 2608267;2243600738007825308239 -77 \
    2608264;-13470093857505147840155 -77 2608263;-1091842874413776307633 -76 2608262;-74949697\
    2236575183423 -75 2608261;-17576781603635618367 -70 2608260;235139229850546157371 -76 2608\
    168;-952813464658416798313 -76 2608167;-2144769690991134959559 -76 2608164;-54362289668670\
    82074295 -77 2608139;-234165958057227657305 -72 2608136;-112368819503023148603 -75 2608135\
    \x3b972780055895280812159 -77 2608134;-8855851946447278424553 -76 2608132;3132356322502684\
    517697 -77 2608129;-99126214923336297885 -73 2608128;-59611649042493 -50 2607371;-41270219\
    22331 -50 2607336;65072122160377 -50 2607307;-106778253406137 -51 2607304;6733039378735 -4\
    9 2607303;7558420930971 -47 2607302;32411069963223 -51 2607243;-11653772212731 -48 2607240\
    \x3b-9817775453339 -51 2607239;-14799951141221 -51 2607238;2451614024327 -46 2607237;-4507\
    26672303 -49 2607236;245107069373 -51 2607147;-10201596126255 -50 2607144;-3659594102039 -\
    49 2607143;-12654455652679 -49 2607142;82487155531395 -51 2607140;10311624795589 -49 26071\
    37;699257940791322955251 -75 2606347;395560695064066631159142760333 -103 2606344;-85397256\
    8499552960911 -77 2606283;275393474127250089271296953371 -101 2606280;74309542788470646449\
    8017804237 -104 2606279;-343419520189040357035 -74 2606278;-3597911237173429430257 -77 260\
    6219;5036390866128239759789093739 -97 2606216;91111243681341941243283851281 -101 2606214;1\
    14988597997374860046192574343 -102 2606213;62526111267780606090721002459 -102 2606212;1351\
    182293875646395847 -77 2606091;1768371133960218349756048675 -100 2606088;27868147057849224\
    4074792669093 -102 2606086;-363705131116515144022260886091 -103 2606084;116163756190632822\
    8549593466919 -104 2606080;-1041898474838975481306799512907 -103 2487659;56738308201068253\
    24575 -77 2487563;391236705259112649033181344721 -103 2487499;176461884910449233183 -76 24\
    87496;1000204804176031638951 -76 2487494;1338818579238217891052009159389 -103 2487435;1415\
    147732451629925627 -76 2487432;158175213327057160801896400173 -102 2487430;205887831522890\
    4102172328262775 -103 2487429;-155030550651777087960797865327 -100 2487428;-60789252469958\
    042113108050401 -103 2487403;2535118683971950325699 -77 2487400;-6373145827856563393915321\
    89493 -103 2487398;363743453320831723476023179229 -103 2487396;6530460757469015795 -70 248\
    7395;149674604684930754702106700263 -101 2487371;786579074017336717503 -77 2487368;1034472\
    82780993686405272405897 -101 2487366;-571419787012233585921538836427 -103 2487364;86702718\
    102046195449730226421 -101 2487363;-66890099055055942537498409403 -101 2487362;17002753199\
    3961118543033787301 -102 2487307;-271440468365917590651 -77 2487304;-174908137022774103566\
    7 -77 2487302;827518844390640223922840816057 -103 2487300;59708999114801930538940449439 -1\
    02 2487299;-310624617978836821721571980441 -102 2487298;-911391553171891260119 -76 2487296\
    \x3b4671971345599373065053 -76 2486539;82719822773798599625 -76 2486536;267225588052252271\
    2003 -76 2486472;-14222573552996773941353 -76 2486408;1102859942951468059363 -73 2486406;3\
    01694006740999017387 -74 2486405;2672168282271484038865 -76 2486404;1307609023346084702653\
    5 -76 2486347;-433236606701454062509 -74 2486344;-841476826670291688145 -74 2486342;-37011\
    832870399625561241 -77 2486340;907149693510941070619 -75 2486339;12810661727017554330525 -\
    77 2486338;-918303127669014595301 -77 2481419;-405012984648530496799 -75 2481416;259951485\
    0494812268419 -77 2481352;3582024930354455459969 -77 2481291;-901704678102855935163 -75 24\
    81288;2859630190640246397485 -77 2481286;-6115206108027605024737 -77 2481285;5815304396283\
    438275001 -77 2481284;-858478174032323658331 -75 2481227;-6633691586410354817693 -77 24812\
    24;1188752051317076506935 -77 2481222;-205921849425937477025 -73 2481220;-4810726415497187\
    11341 -77 2481218;3182180011239179417963 -77 2481192;1614393364500873776493 -76 2481188;32\
    4966308847290579 -65 2481186;1525303980156430748715 -77 2481163;5853690962665183441233 -7\
    7 2481160;301575059238728214939 -75 2481158;-1725840962347140696425 -76 2481156;-126745514\
    1734576955529 -77 2481154;-39749793249006988995 -76 2481153;137383562507332580479 -74 2481\
    152;-367077074577 -46 2480395;-9995296437299 -51 2480331;40752313981393 -51 2480328;-62103\
    799147877 -50 2480326;42083153165539 -51 2480267;58793778147151 -51 2480264;3242811096424\
    7 -51 2480262;19788848051013 -51 2480261;-28651245485837 -51 2480260;30601419727713 -51 24\
    80200;1796682646967 -50 2480198;-10004255406103 -51 2480196;30629975191835 -51 2480171;184\
    602126597 -45 2480168;17780979376791 -50 2480166;9875253197457 -50 2480164;-3146626508543 \
    -51 2480162;1284494865641 -47 2480161;-1879782303291041509381127739029 -103 2479371;-16634\
    88543171244768207824334937 -103 2479368;-2693970684257644299331686113417 -103 2479307;2455\
    1939577360088024628013555 -103 2479304;-78931475827791149931507078663 -100 2479302;-191912\
    0460080052315931413422543 -102 2479243;-409926904133055137373666679599 -102 2479240;886357\
    448671716145429908230587 -103 2479238;-1224694247854891956042931361489 -103 2479237;791749\
    042931416908591538782377 -103 2479236;-5452254492396284850105 -77 2479179;-258804511440889\
    2564199256673173 -103 2479176;-481945252410097126440969211211 -102 2479174;-20667948018841\
    39116826295570071 -103 2479172;-7382622057128065466521 -77 2479170;-5377707683416218623141\
    47404841 -101 2479115;-10989518099871912908650323231 -98 2479112;-138292583712280907959104\
    2512971 -103 2479110;-15864025570755267186773220943 -101 2479108;-107088687464200042741585\
    8813997 -103 2479106;-410208668402372488356609484951 -102 2479104;92335645777675 -51 24753\
    71;-1332827389037601394895 -77 2475275;2306183101813013243863 -75 2475272;-179068292798025\
    7104973 -75 2475211;-2031411496917819455835 -75 2475208;1880638598687797088491 -76 2475206\
    \x3b-23331583614739307153117 -77 2475147;494149926986272151453 -75 2475144;-35792791253394\
    43130825 -75 2475142;8829699485245080764969 -76 2475141;-8263709360086142108173 -77 247514\
    0;-6324049227298225007527 -76 2475019;-675823927340669783715 -74 2475016;-8932407805831102\
    21031 -74 2475014;-1876590252375279550661 -74 2475012;6090258015735611821305 -77 2475008;1\
    099922323518694420379 -77 2415883;153231251555952740777838636771 -101 2415880;-11465446617\
    2448064281 -74 2415755;-257314182871945200394646186699 -103 2415752;-670063812219525769088\
    4791529 -100 2415749;593934903069397475637107966503 -103 2415748;1090479280677048141199 -7\
    7 2415659;-106123300807422622720005460525 -103 2415656;-456036495610365925404080066545 -10\
    3 2415652;361204284552439751787287378889 -103 2415650;2031026975724521507227 -76 2415649;1\
    417530699703017567897 -77 2415627;-106948375601971534775302446899 -103 2415624;-6110595319\
    59673598993933575297 -103 2415620;194933183183999486991717808823 -102 2415617;509906991793\
    918021917417132373 -104 2415616;3832689639437293144427 -77 2411787;-332329830090044630127 \
    -75 2411784;-3459577070199821437301 -74 2411656;3546196417713000432023 -77 2411653;-123656\
    9602228677473057 -74 2411652;11676954782662671633935 -77 2411531;1620580305792322755497 -7\
    7 2411528;13313102405219410294173 -77 2411524;1661288538460299796533 -77 2411521;-58342254\
    28814566834839 -77 2411520;16933037174265274487 -70 2354411;236990120833510535229 -75 2354\
    407;-172442806134091865735 -77 2354375;98654472706410698441 -73 2354279;616672394716155034\
    7 -71 2354278;-547832569552210170053 -76 2354276;1046016969713911080049 -77 2354275;758484\
    910414316631189 -77 2354187;-21322191732165816353 -73 2354183;554375781483402855557 -77 23\
    54182;-484916175714131041097 -77 2354179;-532173630469861526985 -75 2354177;-3784810850409\
    67868937 -77 2354176;269514930054862666603 -76 2352331;160018351069264904201 -77 2352327;-\
    2983287788754240212307 -77 2352326;4891838012451747619955 -77 2352235;59260652111604994789\
    57 -76 2352230;-801276051085471241701 -76 2352228;-1263703069859270082667 -76 2352227;-252\
    442009810468328267 -77 2352139;-1000832069128447931965 -77 2352134;2435172721470870864775 \
    -77 2352131;25064941019775393693 -76 2352128;3789619791212587703251914228487 -104 522439;9\
    82000167435440179826535436645 -104 522438;-345326024231410365248920206075 -103 522374;-383\
    173071502132116399666589721 -103 522373;2939026403234859729105362531781 -104 522372;-22190\
    44045567812517868094341909 -103 522279;28758228340712408019699466539 -102 522278;-19108383\
    5721978425632657838971 -101 522276;978718452349877179436897899871 -103 522274;279051274021\
    68381748128463595 -100 522273;90028306425563 -51 515336;-7198542239239 -51 515272;32062985\
    263809 -52 515271;11834352831971 -51 515208;-3282928688531 -49 515206;11366497094467 -50 5\
    15205;82753958093179 -51 515204;-1829589463291 -49 515112;6776916709615 -51 515111;8168895\
    95271 -49 515108;43375855002285 -52 515106;29683649009051 -51 515080;-799011506565 -51 515\
    078;23395673058511 -51 515076;-12000794784759 -51 515073;40185593110679 -52 515072;-256292\
    3570352469291033 -77 514248;-5558488425691358698187 -77 514247;-33787941336830383319 -73 5\
    14246;5921803320691284690963 -76 514184;2062120526946830352621 -75 514182;-895051821356489\
    0051417 -77 514181;5381918825478472787049 -77 514180;-505885618129528662151 -75 514088;886\
    571687562774468129 -73 514087;982624651681791861955 -77 514086;-1105037965485597945171 -7\
    7 514084;618145890262518168549 -75 514082;-1006662257244392325805 -76 514081;-127367550911\
    64254651923 -77 511111;-261426227294281011479 -73 511109;762181695449814913093 -77 511108;\
    -2578928493659399866669 -77 511015;-1305172305106294354385 -76 511012;-1233520831950738024\
    4219 -77 510980;951341734315226838413 -76 510977;264145264523053090145 -76 510976;-4360448\
    8809525 -50 510087;154372047098375 -52 510085;190865228927689 -52 510084;-47556305021147 -\
    50 509991;-8386824415799 -48 509990;27004866344263 -50 509988;284941834595331 -52 509985;4\
    01913302524792989478178042833 -103 260295;-481694857658565740298139966795 -103 260294;1587\
    20184140371188733345807393 -103 260198;162360376409259128016360176917 -101 260196;-9854288\
    4917435676679322396015 -100 260195;428378076905312010048899183287 -102 260135;204302096424\
    63398099300133351 -101 260134;2449690926794113536781978987 -95 260131;-2265417702183372388\
    95536174233 -102 260130;-4372866066791244962342713787 -101 260129;144058986035206185313 -7\
    5 257255;491000996379927074759 -76 257223;-204958258472678157079 -74 257127;14928527369687\
    50384121 -77 257126;-4096948021915790230959 -76 257124;2782455999143279195457 -77 257123;1\
    198445803501376350487 -76 257063;611028912002765858791 -75 257059;578591271806520712897 -7\
    5 257031;28256114271846730091 -72 257030;-140252103527161874209 -77 257027;348909887390582\
    676875 -77 257025;144272585838425113371 -75 257024;2069920075234936955653 -76 256199;-1249\
    686418594660469315 -77 256198;331638377405083832553 -77 256103;1699939301166802090849 -77 \
    256102;6877287308922685736045 -77 256100;-8206873650703958753811 -77 256099;55583375994870\
    41839 -75 256039;2610923056217644957 -74 256038;114155214607189725927 -75 256035;425443615\
    970717180925 -76 256033;-42252689973080739012371518849 -101 255175;56780298376448200429831\
    9484765 -103 255174;562634946680148418461691457007 -103 255078;436128668313529053598245740\
    683 -104 255076;107509805354793867239564501857 -103 255075;-38734097235197734507480412865 \
    -103 254982;111159935217864858429599945039 -100 254979;581754824341037413666830551261 -10\
    4 254976;64142166831472526842774548195 -101 128198;17851447608447899159800633441 -100 1280\
    70;-12037275895049555733723444151 -99 128067;631461000844966181956814717479 -103 128066;-1\
    09148110786354729998725373747 -103 128006;-146136417173714340226681220883 -103 128002;2993\
    33675552967557371084656981 -104 128000;-58066620669671 -51 27030391858659336;1457559585719\
    3 -50 27030391858659329;38716262125915 -52 27030391856562240;93668470315391 -52 2703039185\
    6562177;767165906625 -51 27030391850270728;5928504433895 -50 27030391850270721;56694909561\
    469 -52 27030391848173632;136996125516497 -52 27030391848173569;-6078679902343 -51 2703039\
    1728635968;-2013532999989 -49 27030391728635905;170832280967 -48 27030391713955904;-111013\
    11704003 -50 27030391713955841;17138264840185 -51 27030391711858689;-27024247053137 -50 27\
    030323413909512;2157772688985 -50 27030323413909505;68264870121451 -52 27030323411812416;1\
    30466912159075 -52 27030323411812353;-22056337542715 -50 27030323407618056;-6188024612461 \
    -51 27030323407618049;320846408519 -47 27030323405520960;28319859863849 -51 27030323405520\
    897;-300893784849 -43 27030323139182656;-9381716687221 -50 27030323139182600;115718743308\
    7 -46 27030323139182593;-5479887519503 -51 27030323137085504;15536510526793 -49 2703032313\
    7085441;767165906625 -51 27030323130793992;5928504433895 -50 27030323130793985;56694909561\
    469 -52 27030323128696896;136996125516497 -52 27030323128696833;-1303301509333 -48 2703032\
    3009159232;-3364991657621 -51 27030323009159169;8375568269485 -51 27030323002867776;-13719\
    712824515 -51 27030323002867713;170832280967 -48 27030322994479168;-11101311704003 -50 270\
    30322994479105;17138264840185 -51 27030322992381953;-15326350841931 -50 27030319320268808;\
    13240341253789 -51 27030319320268801;31086553088641 -51 27030319318171712;129332748016749 \
    -52 27030319318171649;-121990072991185 -51 27030318850506816;-18051081702459 -51 270303188\
    50506760;27954236678987 -51 27030318850506753;36738821668357 -50 27030318848409664;5657843\
    8753953 -50 27030318848409601;-31490755390579 -51 27030318844215304;31973337650585 -51 270\
    30318844215297;101986032639645 -52 27030318842118208;6188243557511 -47 27030318842118145;-\
    22056337542715 -50 27030318835826696;-6188024612461 -51 27030318835826689;320846408519 -4\
    7 27030318833729600;28319859863849 -51 27030318833729537;-4347732172321 -51 27030318714191\
    936;4689140342335 -51 27030318714191873;8375568269485 -51 27030318699511872;-1371971282451\
    5 -51 27030318699511809;-39878897175917 -50 27030316696731656;11933305701801 -49 270303166\
    96731649;230352486356543 -52 27030316688375808;32905877849767 -49 27030316688343552;-15326\
    350841931 -50 27030316688343048;13240341253789 -51 27030316688343041;31086553088641 -51 27\
    030316686245952;129332748016749 -52 27030316686245889;-13901496608747 -51 2702599395056032\
    0;344950296557 -47 27025993950560264;4049436537481 -50 27025993950560257;12264268366725 -5\
    0 27025993948463112;-1290828742491 -51 27025993948463105;18365553035659 -50 27025993940074\
    504;10048046220449 -50 27025993940074497;4421290802205 -50 27025993818439744;-248452205777\
    9 -49 27025993818439688;-19425174614101 -51 27025993818439681;-312657801935 -47 2702599381\
    6342592;33100493494349 -51 27025993816342536;2399359694213 -51 27025993816342529;-81607998\
    2631 -48 27025993814245440;-1331884765847 -49 27025993814245384;-14052568840661 -51 270259\
    93814245377;-1496635277485 -51 27025993812148232;-7042028776935 -51 27025993812148225;-138\
    449758523 -45 27025993810051136;-9027974598071 -50 27025993810051080;-2353318469517 -51 27\
    025993810051073;-4942051450557 -51 27025993805856832;22607799295585 -51 27025993805856776;\
    -11524593044511 -50 27025993805856769;8485766562343 -49 27025993803759624;887035632551 -4\
    7 27025993803759617;19817437880027 -51 27025993801662528;32770020597485 -51 27025993801662\
    472;-3892629037805 -51 27025993801662465;-3198971388761 -51 27025993747136520;-26900322183\
    57 -49 27025993747136513;-51343972753 -47 27025993742942272;944946177313 -51 2702599374294\
    2216;-10335386718363 -50 27025993742942209;-8357944769375 -50 27025993738747912;6645418240\
    953 -50 27025993738747905;-3005718703673 -50 27025993734553664;-11419062258389 -51 2702599\
    3734553608;10419612834935 -51 27025993734553601;-397175397907 -50 27025993682124864;228926\
    8519611 -51 27025993682124808;2676830913049 -51 27025993682124801"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-1821965723737 -51 27025\
    993671639048;3383394364011 -51 27025993671639041;5742808548507 -50 27025993667444800;-5049\
    144980383 -49 27025993667444744;-1575517121657 -48 27025993667444737;4554261269711 -51 270\
    25993665347592;7750731489233 -51 27025993665347585;-8354616730369 -51 27025991803076672;-2\
    2114758380409 -49 27025991803076616;20159006071383 -50 27025991803076609;1430058027763 -4\
    9 27025991800979464;-2087120163249 -50 27025991800979457;-918646508749 -47 270259917925908\
    56;391760357515 -50 27025991792590849;55626125800045 -51 27025991670956096;-871563351563 -\
    46 27025991670956040;-40312756029043 -51 27025991670956033;16054287400855 -50 270259916688\
    58944;-40779218276733 -51 27025991668858888;-410738356741 -50 27025991668858881;5215078374\
    877 -48 27025991666761792;303814408719 -46 27025991666761736;-1910185723485 -49 2702599166\
    6761729;2313099134057 -51 27025991664664584;2152022522567 -49 27025991664664577;-177493410\
    12591 -50 27025991662567488"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength23 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 11776).take 378) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows.drop 0).take
        378 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 378 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023.blockPageLength23 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "126344245792700922456785440141805220968171062590877002859623375490401\
    2819568991606714582038434770896769602645424097553064918278030692394524287343160027002880\
    21195880210030102990744245249967321356222574804176144917878649646306645")
    (EN.Certificate.ReplayResidualRows.BlockSource312.rows.take 134)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 11776).take 378) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice024



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-3933044590851 -50 27025991662567432;\
    11708924094415 -51 27025991662567425;24516123893393 -50 27025991658373184;7889451173727 -5\
    1 27025991658373128;7314463303755 -50 27025991658373121;11056367102285 -51 270259916562759\
    76;730383027989 -49 27025991656275969;-6856763325319 -50 27025991654178880;557508016177 -5\
    1 27025991654178824;-12420773491 -42 27025991654178817;-7061225252905 -50 2702599159965287\
    2;1428970486181 -50 27025991599652865;1773612402743 -47 27025991595458624;-4713780243669 -\
    49 27025991595458568;-16254200732655 -51 27025991595458561;-24781980627455 -51 27025991591\
    264264;360040483181 -51 27025991591264257;11364410649361 -50 27025991587070016;32218158663\
    27 -51 27025991587069960;-8196442802343 -50 27025991587069953;-87237970733611 -51 27025925\
    499519040;-31475337961853 -50 27025925499518984;13351608205335 -51 27025925499518977;-1895\
    1870342079 -51 27025925497421832;-21124265514169 -51 27025925497421825;-648135745185 -51 2\
    7025925367398464;-7038225629073 -48 27025925367398408;-26894134361949 -50 2702592536739840\
    1;6124196384295 -50 27025925365301312;4185307275903 -51 27025925365301256;18415996434105 -\
    51 27025925365301249;-36604848701707 -50 27025925363204160;-14827546786719 -48 27025925363\
    204104;-3790736589149 -48 27025925363204097;-20550328681759 -51 27025925361106952;44677549\
    539 -45 27025925361106945;27657165098637 -51 27025925359009856;-5234920671835 -49 27025925\
    359009800;2943068130329 -51 27025925359009793;-61721649801805 -51 27025925231083584;-22374\
    439687989 -50 27025925231083528;11279452698645 -51 27025925231083521;-15620397082125 -51 2\
    7025925228986376;-539029866881 -51 27025925228986369;-36523913195067 -51 27025925224792128\
    \x3b-55353551517089 -51 27025925224792072;-7905312304593 -50 27025925224792065;18365553035\
    659 -50 27025925220597768;10048046220449 -50 27025925220597761;6225204513915 -47 270259250\
    98963008;-45253069881151 -51 27025925098962952;981403910411 -49 27025925098962945;67831734\
    631577 -51 27025925096865856;-2633591452475 -50 27025925096865800;-15914134207149 -50 2702\
    5925096865793;20606008769495 -49 27025925094768704;351532591853 -48 27025925094768648;2436\
    6633367 -50 27025925094768641;9361468875685 -50 27025925092671552;1642759950353 -50 270259\
    25092671496;-17930176912151 -51 27025925092671489;-8006129600699 -51 27025925090574400;-44\
    51019721803 -50 27025925090574344;21869508372489 -51 27025925090574337;-4942051450557 -51 \
    27025925086380096;22607799295585 -51 27025925086380040;-11524593044511 -50 270259250863800\
    33;8485766562343 -49 27025925084282888;887035632551 -47 27025925084282881;19817437880027 -\
    51 27025925082185792;32770020597485 -51 27025925082185736;-3892629037805 -51 2702592508218\
    5729;-3198971388761 -51 27025925027659784;-2690032218357 -49 27025925027659777;-5134397275\
    3 -47 27025925023465536;944946177313 -51 27025925023465480;-10335386718363 -50 27025925023\
    465473;-8357944769375 -50 27025925019271176;6645418240953 -50 27025925019271169;-300571870\
    3673 -50 27025925015076928;-11419062258389 -51 27025925015076872;10419612834935 -51 270259\
    25015076865;-30903422792365 -51 27025924962648128;-30065988078655 -51 27025924962648072;61\
    3669735723 -51 27025924962648065;-11427492185319 -51 27025924960550920;-13298949206789 -5\
    1 27025924960550913;459469640509 -47 27025924956356672;-3126808813643 -48 2702592495635661\
    6;183169639591 -48 27025924956356609;-1821965723737 -51 27025924952162312;3383394364011 -5\
    1 27025924952162305;5742808548507 -50 27025924947968064;-5049144980383 -49 270259249479680\
    08;-1575517121657 -48 27025924947968001;4554261269711 -51 27025924945870856;7750731489233 \
    -51 27025924945870849;-119017906662797 -51 27025923352035392;-166514643498341 -51 27025923\
    352035336;315470717687 -51 27025923352035329;855610180891 -51 27025923349938184;9781689793\
    645 -50 27025923349938177;14453401081035 -48 27025923219914816;-95738541169857 -51 2702592\
    3219914760;-2527255004653 -49 27025923219914753;22651989732429 -49 27025923217817664;-6936\
    0670109139 -50 27025923217817608;25197542645221 -51 27025923217817601;-124441113052241 -5\
    1 27025923215720512;-108746146450137 -51 27025923215720456;4371358346293 -48 2702592321572\
    0449;-42284419559595 -51 27025923213623304;-50057964824675 -51 27025923213623297;-15960746\
    139419 -51 27025923211526208;-46571404503943 -51 27025923211526152;-19654966588125 -50 270\
    25923211526145;-62637335722875 -51 27025923083599936;-151203019476747 -51 2702592308359988\
    0;-13811082386233 -50 27025923083599873;52485298142751 -51 27025923081502728;407005635194\
    1 -49 27025923081502721;-23553248729 -46 27025923077308480;-50020085562517 -51 27025923077\
    308424;40138750843125 -50 27025923077308417;-918646508749 -47 27025923073114120;3917603575\
    15 -50 27025923073114113;55327043045875 -50 27025922951479360;-103909004950909 -51 2702592\
    2951479304;-31561427812203 -51 27025922951479297;97348840710955 -50 27025922949382208;-147\
    553673533497 -51 27025922949382152;34203763618377 -51 27025922949382145;-40202808918951 -5\
    0 27025922947285056;-117564279714095 -51 27025922947285000;-466109698239 -47 2702592294728\
    4993;23498031956243 -51 27025922945187904;-53775088025907 -51 27025922945187848;-183947138\
    99157 -51 27025922945187841;-2947840613619 -50 27025922943090752;-17697919556955 -49 27025\
    922943090696;-5928621135063 -50 27025922943090689;24516123893393 -50 27025922938896448;788\
    9451173727 -51 27025922938896392;7314463303755 -50 27025922938896385;11056367102285 -51 27\
    025922936799240;730383027989 -49 27025922936799233;-6856763325319 -50 27025922934702144;55\
    7508016177 -51 27025922934702088;-12420773491 -42 27025922934702081;-7061225252905 -50 270\
    25922880176136;1428970486181 -50 27025922880176129;1773612402743 -47 27025922875981888;-47\
    13780243669 -49 27025922875981832;-16254200732655 -51 27025922875981825;-24781980627455 -5\
    1 27025922871787528;360040483181 -51 27025922871787521;11364410649361 -50 2702592286759328\
    0;3221815866327 -51 27025922867593224;-8196442802343 -50 27025922867593217;-13505812392666\
    9 -51 27025920936116288;-28304690011149 -49 27025920936116232;8266093914509 -50 2702592093\
    6116225;-40148933815575 -51 27025920934019080;375899437805 -50 27025920934019073;-18951870\
    342079 -51 27025920925630472;-21124265514169 -51 27025920925630465;90112554873045 -51 2702\
    5920803995712;-91620786682619 -51 27025920803995656;-30437478468153 -51 27025920803995649;\
    85082652231127 -51 27025920801898560;-8545592280849 -49 27025920801898504;-7905815837203 -\
    50 27025920801898497;52428761743961 -51 27025920799801408;-47213751718877 -51 270259207998\
    01352;-1709322501791 -51 27025920799801345;23505092929561 -51 27025920797704200;-680509258\
    451 -47 27025920797704193;854654944773 -51 27025920795607104;1144238719067 -48 27025920795\
    607048;12111413421003 -50 27025920795607041;-36604848701707 -50 27025920791412800;-1482754\
    6786719 -48 27025920791412744;-3790736589149 -48 27025920791412737;-20550328681759 -51 270\
    25920789315592;44677549539 -45 27025920789315585;27657165098637 -51 27025920787218496;-523\
    4920671835 -49 27025920787218440;2943068130329 -51 27025920787218433;-30109071996551 -51 2\
    7025920667680832;-16177628299133 -50 27025920667680776;-1031580588663 -50 2702592066768076\
    9;-11427492185319 -51 27025920657195016;-13298949206789 -51 27025920657195009;45946964050\
    9 -47 27025920653000768;-3126808813643 -48 27025920653000712;183169639591 -48 270259206530\
    00705;-173300625655303 -51 27025918788632640;-57314657363363 -49 27025918788632584;-676247\
    06197545 -51 27025918788632577;46765066031699 -51 27025918786535432;10227232867131 -50 270\
    25918786535425;855610180891 -51 27025918778146824;9781689793645 -50 27025918778146817;1706\
    55168939985 -51 27025918652350464;-85878759435375 -50 27025918652321792;-339422950443 -49 \
    27025918652318208;-61439974398123 -50 27025918652317760;-44326606588905 -49 27025918652317\
    704;40230244704183 -50 27025918652317697;-32590155203721 -51 27025918650220552;-2700280398\
    9425 -51 27025918650220545;63299266387479 -49 27025918643961856;-122747897737521 -50 27025\
    918643933184;7527847872135 -48 27025918643929600;-124441113052241 -51 27025918643929152;-1\
    08746146450137 -51 27025918643929096;4371358346293 -48 27025918643929089;3700375099743 -4\
    8 27025918641864704;-31462794523059 -50 27025918641836032;-23566166364541 -51 270259186418\
    32448;-42284419559595 -51 27025918641831944;-50057964824675 -51 27025918641831937;-1596074\
    6139419 -51 27025918639734848;-46571404503943 -51 27025918639734792;-19654966588125 -50 27\
    025918639734785;-644219195563 -48 27025719343185984;21123838804137 -51 27025719343185921;-\
    2128852545013 -51 27025719208968256;228425140947 -47 27025719208968200;-13410627932659 -5\
    1 27025719208968193;-309663933167 -49 27025719206871104;28429825602633 -51 270257192068710\
    41;35848993787857 -51 27025719007641664;-164132164715 -45 27025719007641608;1580377425038\
    1 -51 27025719007641601;9772186524681 -51 27025719005544512;-1768869669627 -48 27025719005\
    544456;-3108295202201 -48 27025719005544449;-9723929033773 -51 27025719003447360;136592991\
    7605 -50 27025719003447304;5410276823647 -49 27025719003447297;6260156669395 -50 270257189\
    99253056;-2854126967057 -48 27025718999253000;-15231606889593 -51 27025718999252993;161801\
    0241895 -51 27025718995058752;-39155674324071 -51 27025718995058689;13440390517179 -51 270\
    25718992961600;3630718699913 -50 27025718992961544;4496721696801 -51 27025718992961537;313\
    1324162141 -49 27025718936338496;14036474417611 -51 27025718936338440;2251563978103 -51 27\
    025718936338433;10268500062513 -51 27025718932144192;-6790963954123 -51 27025718932144136;\
    -7852831468201 -50 27025718932144129;-9457462004455 -49 27025718925852736;-6711367555225 -\
    51 27025718925852680;16433981578653 -51 27025718925852673;-1268274756617 -49 2702571892375\
    5584;12327580181471 -50 27025718923755521;10426795700653 -51 27025718806315072;-4554402975\
    063 -50 27025718806315016;12887563715395 -51 27025718806315009;2396138469189 -50 270257188\
    04217920;909807544457 -49 27025718804217864;-6830619094051 -51 27025718804217857;-86193655\
    7205 -51 27025718793732160;2163812010151 -50 27025718793732104;1045345033499 -50 270257187\
    93732097;-5604205738061 -51 27025718791635008;7127729048599 -51 27025718791634952;-7215705\
    305101 -51 27025718791634945;-12452797986391 -51 27025718789537856;410251007685 -51 270257\
    18789537800;646596245959 -50 27025718789537793;-418294427143 -51 27025718787440704;-103460\
    5662159 -50 27025718787440641;27365307576075 -51 27025715048218688;54090355068089 -50 2702\
    5715048218632;11772441399047 -49 27025715048218625;1083465611239 -50 27025715046121536;564\
    42362750769 -50 27025715046121480;-19121601965981 -51 27025715046121473;68996505265349 -5\
    1 27025714914000960;20088121296167 -50 27025714914000904;-652995280981 -49 270257149140008\
    97;47395548596399 -51 27025714911903808;55488330730403 -51 27025714911903752;-229902602252\
    11 -51 27025714911903745;-6894053711311 -49 27025714779783232;-1634303727347 -51 270257147\
    79783176;37240713282403 -51 27025714779783169;-13404250928739 -51 27025714777686080;-25807\
    24452835 -50 27025714777686024;-12621336207161 -50 27025714777686017;-16089362612993 -50 2\
    7025714775588928;56805238272855 -51 27025714775588872;65471235695177 -51 27025714775588865\
    \x3b-5787805670689 -51 27025714771394624;2065827874471 -47 27025714771394568;228962859501 \
    -48 27025714771394561;-54507598335899 -51 27025714767200320;-33317327233169 -51 2702571476\
    7200264;-916420569941 -48 27025714767200257;-5444307308339 -50 27025714712674368;-17862436\
    0191 -48 27025714712674312;-23256978237497 -51 27025714712674305;-1333360173785 -47 270257\
    14710577216;-24440818509127 -51 27025714710577160;-20810679322945 -50 27025714710577153;-1\
    4516194811905 -51 27025714708480064;26881873182859 -51 27025714708480008;-13582227692689 -\
    51 27025714708480001;-26104240640703 -51 27025714704285760;-2832891388931 -48 270257147042\
    85704;26335897505487 -51 27025714704285697;-23353359796777 -50 27025714700091456;-55613028\
    6133 -45 27025714700091400;-4681062604943 -47 27025714700091393;13826839168039 -50 2702571\
    4697994304;7659303601735 -49 27025714697994248;11639046910065 -50 27025714697994241;-24381\
    315639883 -50 27025714645565504;-4369746303351 -50 27025714645565448;1188176408133 -50 270\
    25714645565441;-16729908554969 -49 27025714643468352;-1320428186509 -51 27025714643468296;\
    -2185175107389 -50 27025714643468289;-6356263511131 -50 27025714641371200;14006831999963 -\
    50 27025714641371144;26033973264877 -51 27025714641371137;-15354600212519 -50 270257146371\
    76896;9521707070347 -51 27025714637176840;33076563461555 -51 27025714637176833;-5303607933\
    9429 -51 27025714632982592;-16077954521495 -51 27025714632982536;-3729707374443 -49 270257\
    14632982529;-45560807036765 -51 27025714630885440;-5399899730489 -51 27025714630885384;764\
    0992182387 -49 27025714630885377;-17438515065249 -51 27025714628788288;243023604643 -50 27\
    025714628788232;15413814818535 -51 27025714628788225;21192292073569 -51 27025714511347776;\
    -1265542465453 -51 27025714511347720;-1345037169535 -49 27025714511347713;27699592366327 -\
    51 27025714509250624;1308326947199 -50 27025714509250568;-7127430709333 -51 27025714509250\
    561;-9174253267367 -50 27025714498764864;-19860805500193 -51 27025714498764808;21923807820\
    521 -51 27025714498764801;-5484579557739 -51 27025714496667712;975803480381 -47 2702571449\
    6667656;297188779273 -50 27025714496667649;-5293685080357 -51 27025714494570560;1837890482\
    711 -51 27025714494570504;22435769819323 -51 27025714494570497;22666804893865 -47 27025712\
    900735040;200292844182669 -51 27025712900734977;561584192768771 -51 27025712766517312;-148\
    61849969491 -50 27025712766517256;87837049475415 -50 27025712766517249;7670276050945 -46 2\
    7025712764420160;1638120798043 -47 27025712764420097;236586700622165 -51 27025712565190720\
    \x3b20189971289459 -47 27025712565190664;62928762762201 -49 27025712565190657;159980679773\
    677 -51 27025712563093568;180187949542147 -50 27025712563093512;3371983665923 -51 27025712\
    563093505;52750281292907 -50 27025712560996416;80934373505223 -51 27025712560996360;-73949\
    93813127 -49 27025712560996353;39738301517567 -50 27025712556802112;-22950430760863 -49 27\
    025712556802056;-23943033967087 -51 27025712556802049;-83326182810429 -51 2702571255260780\
    8;66735812776005 -51 27025712552607745;-5783214626597 -47 27025712550510656;1924298687814\
    5 -49 27025712550510600;-115872349858109 -51 27025712550510593;-971562164171 -47 270257124\
    93887552;34377804183169 -50 27025712493887496;127041498943141 -51 27025712493887489;-80744\
    24545379 -50 27025712489693248;-33986329048093 -51 27025712489693192;13319489207759 -48 27\
    025712489693185;-77742916396395 -50 27025712483401792;113878622061927 -50 2702571248340173\
    6;-556495408081 -45 27025712483401729;-10507195026807 -51 27025712481304640;9836498244606\
    5 -51 27025712481304577;-644219195563 -48 27025650623709248;21123838804137 -51 27025650623\
    709185;-2128852545013 -51 27025650489491520;228425140947 -47 27025650489491464;-1341062793\
    2659 -51 27025650489491457;-309663933167 -49 27025650487394368;28429825602633 -51 27025650\
    487394305;35848993787857 -51 27025650288164928;-164132164715 -45 27025650288164872;1580377\
    4250381 -51 27025650288164865;9772186524681 -51 27025650286067776;-1768869669627 -48 27025\
    650286067720;-3108295202201 -48 27025650286067713;-9723929033773 -51 27025650283970624;136\
    5929917605 -50 27025650283970568;5410276823647 -49 27025650283970561;6260156669395 -50 270\
    25650279776320;-2854126967057 -48 27025650279776264;-15231606889593 -51 27025650279776257;\
    1618010241895 -51 27025650275582016;-39155674324071 -51 27025650275581953;13440390517179 -\
    51 27025650273484864;3630718699913 -50 27025650273484808;4496721696801 -51 270256502734848\
    01;3131324162141 -49 27025650216861760;14036474417611 -51 27025650216861704;2251563978103 \
    -51 27025650216861697;10268500062513 -51 27025650212667456;-6790963954123 -51 270256502126\
    67400;-7852831468201 -50 27025650212667393;-9457462004455 -49 27025650206376000;-671136755\
    5225 -51 27025650206375944;16433981578653 -51 27025650206375937;-1268274756617 -49 2702565\
    0204278848;12327580181471 -50 27025650204278785;10426795700653 -51 27025650086838336;-4554\
    402975063 -50 27025650086838280;12887563715395 -51 27025650086838273;2396138469189 -50 270\
    25650084741184;909807544457 -49 27025650084741128;-6830619094051 -51 27025650084741121;-86\
    1936557205 -51 27025650074255424;2163812010151 -50 27025650074255368;1045345033499 -50 270\
    25650074255361;-5604205738061 -51 27025650072158272;7127729048599 -51 27025650072158216;-7\
    215705305101 -51 27025650072158209;-12452797986391 -51 27025650070061120;410251007685 -51 \
    27025650070061064;646596245959 -50 27025650070061057;-418294427143 -51 27025650067963968;-\
    1034605662159 -50 27025650067963905;27365307576075 -51 27025646328741952;54090355068089 -5\
    0 27025646328741896;11772441399047 -49 27025646328741889;1083465611239 -50 270256463266448\
    00;56442362750769 -50 27025646326644744;-19121601965981 -51 27025646326644737;689965052653\
    49 -51 27025646194524224;20088121296167 -50 27025646194524168;-652995280981 -49 2702564619\
    4524161;47395548596399 -51 27025646192427072;55488330730403 -51 27025646192427016;-2299026\
    0225211 -51 27025646192427009;-6894053711311 -49 27025646060306496;-1634303727347 -51 2702\
    5646060306440;37240713282403 -51 27025646060306433;-13404250928739 -51 27025646058209344;-\
    2580724452835 -50 27025646058209288;-12621336207161 -50 27025646058209281"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-16089362612993 \
    -50 27025646056112192;56805238272855 -51 27025646056112136;65471235695177 -51 270256460561\
    12129;-5787805670689 -51 27025646051917888;2065827874471 -47 27025646051917832;22896285950\
    1 -48 27025646051917825;-54507598335899 -51 27025646047723584;-33317327233169 -51 27025646\
    047723528;-916420569941 -48 27025646047723521;-5444307308339 -50 27025645993197632;-178624\
    360191 -48 27025645993197576;-23256978237497 -51 27025645993197569;-1333360173785 -47 2702\
    5645991100480;-24440818509127 -51 27025645991100424;-20810679322945 -50 27025645991100417;\
    -14516194811905 -51 27025645989003328;26881873182859 -51 27025645989003272;-1358222769268\
    9 -51 27025645989003265;-26104240640703 -51 27025645984809024;-2832891388931 -48 270256459\
    84808968;26335897505487 -51 27025645984808961;-23353359796777 -50 27025645980614720;-55613\
    0286133 -45 27025645980614664;-4681062604943 -47 27025645980614657;13826839168039 -50 2702\
    5645978517568;7659303601735 -49 27025645978517512;11639046910065 -50 27025645978517505;-24\
    381315639883 -50 27025645926088768;-4369746303351 -50 27025645926088712;1188176408133 -50 \
    27025645926088705;-16729908554969 -49 27025645923991616;-1320428186509 -51 270256459239915\
    60;-2185175107389 -50 27025645923991553;-6356263511131 -50 27025645921894464;1400683199996\
    3 -50 27025645921894408;26033973264877 -51 27025645921894401;-15354600212519 -50 270256459\
    17700160;9521707070347 -51 27025645917700104;33076563461555 -51 27025645917700097;-5303607\
    9339429 -51 27025645913505856;-16077954521495 -51 27025645913505800;-3729707374443 -49 270\
    25645913505793;-45560807036765 -51 27025645911408704;-5399899730489 -51 27025645911408648;\
    7640992182387 -49 27025645911408641;-17438515065249 -51 27025645909311552;243023604643 -5\
    0 27025645909311496;15413814818535 -51 27025645909311489;21192292073569 -51 27025645791871\
    040"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 134).take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1265542465453 -51 27025645791870984;\
    -1345037169535 -49 27025645791870977;27699592366327 -51 27025645789773888;1308326947199 -5\
    0 27025645789773832;-7127430709333 -51 27025645789773825;-9174253267367 -50 27025645779288\
    128;-19860805500193 -51 27025645779288072;21923807820521 -51 27025645779288065;-5484579557\
    739 -51 27025645777190976;975803480381 -47 27025645777190920;297188779273 -50 270256457771\
    90913;-5293685080357 -51 27025645775093824;1837890482711 -51 27025645775093768;22435769819\
    323 -51 27025645775093761;22666804893865 -47 27025644181258304;200292844182669 -51 2702564\
    4181258241;236586700622165 -51 27025643845713984;20189971289459 -47 27025643845713928;6292\
    8762762201 -49 27025643845713921;159980679773677 -51 27025643843616832;180187949542147 -5\
    0 27025643843616776;3371983665923 -51 27025643843616769;561584192768771 -51 27025643841552\
    384;-14861849969491 -50 27025643841523712;87837049475415 -50 27025643841520128;52750281292\
    907 -50 27025643841519680;80934373505223 -51 27025643841519624;-7394993813127 -49 27025643\
    841519617;39738301517567 -50 27025643837325376;-22950430760863 -49 27025643837325320;-2394\
    3033967087 -51 27025643837325313;7670276050945 -46 27025643833163776;1638120798043 -47 270\
    25643833131520;-83326182810429 -51 27025643833131072;66735812776005 -51 27025643833131009;\
    -5783214626597 -47 27025643831033920;19242986878145 -49 27025643831033864;-11587234985810\
    9 -51 27025643831033857;-971562164171 -47 27025643774410816;34377804183169 -50 27025643774\
    410760;127041498943141 -51 27025643774410753;-8074424545379 -50 27025643763957760;-3398632\
    9048093 -51 27025643763929088;13319489207759 -48 27025643763925504;-77742916396395 -50 270\
    25643763925056;113878622061927 -50 27025643763925000;-556495408081 -45 27025643763924993;-\
    10507195026807 -51 27025643761827904;98364982446065 -51 27025643761827841;11439168302843 -\
    51 27025444331061256;-11510188626189 -50 27025444331061249;106617652129801 -52 27025444328\
    964160;47372440881161 -51 27025444328964104;53788467155665 -51 27025444328964097;-10010221\
    918993 -51 27025444188454976;-2689724028161 -50 27025444188454920;-3554445125651 -49 27025\
    444188454913;125599647506893 -52 27025444184260616;32690342789135 -52 27025444184260609;-7\
    201732449559 -51 27025444056334400;-2786564236779 -51 27025444056334344;10817250311021 -5\
    1 27025444056334337;-2786563729001 -51 27025444054237248;-3101668769559 -50 27025444054237\
    192;4197393752333 -51 27025444054237185;-166407982771 -50 27025444050042944;5889971535215 \
    -50 27025444050042888;-25677523796999 -51 27025444050042881;2858085093975 -49 270254440479\
    45736;575602088709 -48 27025444047945729;76583688063919 -52 27025444045848640;661477639369\
    25 -52 27025444045848584;72602480895093 -52 27025444045848577;1521134069731 -51 2702544392\
    6310976;968280284755 -48 27025443926310920;-5069136547127 -51 27025443926310913;-586346419\
    119 -50 27025443915825160;-2072351926059 -51 27025443915825153;13594803971 -48 27025443911\
    630912;-2594885829499 -49 27025443911630856;2922972824107 -50 27025443911630849;4567350884\
    0307 -52 27025443909533704;23984461190497 -52 27025443909533697;168888960099413 -51 270254\
    40036094016;23320867867555 -49 27025440036093960;-20737458420071 -51 27025440036093953;206\
    90746808203 -48 27025440033996864;115587158311677 -51 27025440033996808;13237852633145 -4\
    9 27025440033996801;-83031798542771 -51 27025439899779136;-94975137296095 -51 270254398997\
    79080;-1348243307407 -48 27025439899779073;7265556588501 -47 27025439893487680;82387035338\
    11 -48 27025439893487624;146372325775 -45 27025439893487617;-150682005237515 -51 270254398\
    89293320;501996513691 -50 27025439889293313;2181854450885 -51 27025439767658560;2327073209\
    5083 -51 27025439767658504;35428217777 -46 27025439767658497;8139733546265 -50 27025439765\
    561408;5687634795707 -50 27025439765561352;7132556140879 -50 27025439765561345;50586007957\
    053 -51 27025439761367104;83993337165993 -51 27025439761367048;24986502966105 -51 27025439\
    761367041;1831802577967 -46 27025439759269952;61421866459793 -51 27025439759269896;-129576\
    8677541 -51 27025439759269889;-43013009249577 -51 27025439755075648;-82592467082301 -51 27\
    025439755075592;-14444519204911 -51 27025439755075585;1985373644355 -48 27025439752978440;\
    -1623791517575 -51 27025439752978433;10739061453763 -49 27025439750881344;11475439768283 -\
    50 27025439750881288;6317709088913 -51 27025439750881281;16107057587283 -49 27025439631343\
    680;73749950832847 -51 27025439631343624;-4746968649227 -50 27025439631343617;855299882431\
    7 -50 27025439620857864;-6054939680529 -51 27025439620857857;30753835067673 -51 2702543961\
    6663616;6427321157059 -48 27025439616663560;10565291782447 -51 27025439616663553;914113483\
    365951 -51 27025437888610312;-15772769317501 -50 27025437888610305;235350941586739 -50 270\
    25437886513216;1092102686572195 -52 27025437886513160;184517729816927 -52 2702543788651315\
    3;532397192841481 -51 27025437746004032;40151413026037 -47 27025437746003976;2384747242254\
    7 -51 27025437746003969;217994343839421 -50 27025437741809672;159561480113809 -52 27025437\
    741809665;34301731121119 -48 27025437613883456;429698188070193 -51 27025437613883400;61635\
    63262019 -49 27025437613883393;36844543707767 -48 27025437611786304;465670755864453 -51 27\
    025437611786248;-94084980660527 -51 27025437611786241;124283091116627 -50 2702543760759200\
    0;10878540335301 -46 27025437607591944;-2422447387561 -49 27025437607591937;24648945423837\
    7 -51 27025437605494792;-14074197329 -45 27025437605494785;287374292655715 -52 27025437603\
    397696;198285391589389 -51 27025437603397640;123337577742475 -52 27025437603397633;1143916\
    8302843 -51 27025375611584520;-11510188626189 -50 27025375611584513;106617652129801 -52 27\
    025375605297152;47372440881161 -51 27025375605293568;53788467155665 -51 27025375605293057;\
    -10010221918993 -51 27025375468978240;-2689724028161 -50 27025375468978184;-3554445125651 \
    -49 27025375468978177;125599647506893 -52 27025375464783880;32690342789135 -52 27025375464\
    783873;-7201732449559 -51 27025375206838272;-2786564236779 -51 27025375206834688;152113406\
    9731 -51 27025375206834240;968280284755 -48 27025375206834184;2874056881947 -50 2702537520\
    6834177;-2786563729001 -51 27025375200546816;-3101668769559 -50 27025375200543232;41973937\
    52333 -51 27025375200542721;-166407982771 -50 27025375196352512;5889971535215 -50 27025375\
    196348928;-586346419119 -50 27025375196348424;-13874937861529 -50 27025375196348417;135948\
    03971 -48 27025375192154176;-2594885829499 -49 27025375192154120;2922972824107 -50 2702537\
    5192154113;2858085093975 -49 27025375190057472;45673508840307 -52 27025375190056968;331940\
    94609841 -52 27025375190056961;76583688063919 -52 27025375187963904;66147763936925 -52 270\
    25375187960320;72602480895093 -52 27025375187959809;168888960099413 -51 27025358431719424;\
    23320867867555 -49 27025358431715840;-20737458420071 -51 27025358431715329;20690746808203 \
    -48 27025358425427968;115587158311677 -51 27025358425424384;13237852633145 -49 27025358425\
    423873;-83031798542771 -51 27025358291210240;-94975137296095 -51 27025358291206656;-134824\
    3307407 -48 27025358291206145;7265556588501 -47 27025358289113088;8238703533811 -48 270253\
    58289109504;146372325775 -45 27025358289108993;-150682005237515 -51 27025358284915200;5019\
    96513691 -50 27025358284914689;16107057587283 -49 27025358156992512;73749950832847 -51 270\
    25358156988928;-4746968649227 -50 27025358156988417;8552998824317 -50 27025358150697472;-6\
    054939680529 -51 27025358150696961;2181854450885 -51 27025358029066240;23270732095083 -51 \
    27025358029062656;35428217777 -46 27025358029062145;50586007957053 -51 27025358026969088;8\
    3993337165993 -51 27025358026965504;24986502966105 -51 27025358026964993;8139733546265 -5\
    0 27025358022774784;5687634795707 -50 27025358022771200;7132556140879 -50 2702535802277068\
    9;1831802577967 -46 27025358020677632;61421866459793 -51 27025358020674048;-1295768677541 \
    -51 27025358020673537;-43013009249577 -51 27025358016483328;-82592467082301 -51 2702535801\
    6479744;-14444519204911 -51 27025358016479233;30753835067673 -51 27025358012289024;6427321\
    157059 -48 27025358012285440;10565291782447 -51 27025358012284929;1985373644355 -48 270253\
    58010188288;-1623791517575 -51 27025358010187777;10739061453763 -49 27025358008094720;1147\
    5439768283 -50 27025358008091136;6317709088913 -51 27025358008090625;29646869391073 -51 27\
    023794860195904;-6311072500933 -50 27023794860195848;9549180567331 -50 27023794860195841;-\
    28589954744199 -51 27023794858098752;6277059110959 -51 27023794858098689;1727990397921 -5\
    1 27023794856001600;13853544846191 -51 27023794856001544;-5028674959101 -51 27023794856001\
    537;1935659449755 -51 27023794849710144;38176922246039 -51 27023794849710081;527385556471 \
    -47 27023794847612992;-2220168762785 -50 27023794847612936;39233692636239 -51 270237948476\
    12929;-6813648298167 -51 27023794725978624;-12743211271459 -50 27023794725978113;723971275\
    0707 -50 27023794721784320;-1015988526727 -48 27023794721783872;8475920409209 -50 27023794\
    721783816;11049547177583 -51 27023794721783809;-2721272253785 -51 27023794719686720;-17519\
    665247041 -51 27023794719686657;7050265054939 -51 27023794717590016;11846062156615 -51 270\
    23794717589505;35511304288631 -51 27023794713395712;-30745592722085 -51 27023794713395264;\
    3590242805179 -51 27023794713395208;49767729326069 -50 27023794713395201;12421326442247 -5\
    1 27023794711298112;-12309955351463 -51 27023794711298049;-9232992303263 -51 2702379470920\
    1408;24564563048701 -51 27023794709200897;-7641832606999 -51 27023794658869312;73287000337\
    63 -50 27023794658869249;-10371957340801 -50 27023794646286400;-4444453701587 -50 27023794\
    646286344;-8351788563117 -51 27023794646286337;-11670720698789 -51 27023794642092544;43843\
    2988023 -46 27023794642092096;3189827945485 -49 27023794642092033;41891450797561 -51 27023\
    792712712256;-15060470327189 -51 27023792712712200;-12922449964945 -50 27023792712712193;9\
    49668680349 -49 27023792710615104;-808671988497 -48 27023792710615041;-2993190018315 -51 2\
    7023792708517952;-268801385947 -46 27023792708517896;-12528433551481 -50 27023792708517889\
    \x3b-14656355804709 -51 27023792702226496;25791645013711 -51 27023792702226433;-1814002614\
    3377 -51 27023792700129344;-12661561432629 -51 27023792700129288;-13380020489133 -51 27023\
    792700129281;16640863935129 -50 27023792578494976;-6128433239687 -48 27023792578494465;923\
    3232789961 -49 27023792574300672;-36517785104857 -51 27023792574300224;-17094516957239 -5\
    0 27023792574300168;-2985558518001 -48 27023792574300161;1876220439007 -49 270237925722030\
    72;-30959454138927 -50 27023792572203009;790887673269 -46 27023792570106368;4779353101837\
    1 -51 27023792570105857;5813035518815 -49 27023792565912064;-7597638415709 -49 27023792565\
    911616;1268491031817 -50 27023792565911560;-1811259273849 -49 27023792565911553;3055180664\
    911 -51 27023792563814464;-32572186277031 -51 27023792563814401;3414091832533 -50 27023792\
    561717760;21907165650163 -51 27023792561717249;-629905124469 -49 27023657823899648;-138163\
    89858079 -51 27023657823896064;18648724168029 -51 27023657823895616;-12090640532067 -49 27\
    023657823895553;1496325863211685591995 -76 27023657823895552;-90614344491835 -51 270236576\
    89681920;8363119821861 -50 27023657689678336;-13904002267379 -51 27023657689677888;1088934\
    5227653 -49 27023657689677832;473000324883 -46 27023657689677825;-580111059916021131771 -7\
    4 27023657689677824;3550684962959 -51 27023657687584768;-12344262624233 -51 27023657687581\
    184;-31907202282741 -51 27023657687580736;68531744371647 -51 27023657687580673;45965663719\
    85813461509 -76 27023657687580672;-22184382850619 -51 27023657685487616;1651064318077 -46 \
    27023657685484032;-18820089071023 -50 27023657685483584;45980897726027 -51 270236576854835\
    28;15484584048307 -49 27023657685483521;1952747535496409540343 -75 27023657685483520;-3207\
    3383410355 -51 27023657555464192;-4203819925389 -49 27023657555460608;14547904605199 -51 2\
    7023657555460160;-12181257111415 -49 27023657555460097;1271191487994763936655 -78 27023657\
    555460096;-38249355591695 -50 27023657551269888;35526446919571 -50 27023657551266304;-9291\
    033898401 -50 27023657551265856;33761866714707 -51 27023657551265800;2433770560851 -51 270\
    23657551265793;2371533104030154269013 -75 27023657551265792;-4689744007757 -49 27023657547\
    075584;56464810079833 -51 27023657547072000;9556267208525 -51 27023657547071552;-153627478\
    74421 -51 27023657547071489;1675838642985477750367 -78 27023657547071488;5516352987397 -4\
    9 27023657421246464;-9379536509275 -49 27023657421242880;1319962333909 -48 270236574212424\
    32;-25000127752929 -51 27023657421242376;5666714321713 -48 27023657421242369;2570977180440\
    002170473 -76 27023657421242368;-8944006584881 -50 27023657419149312;-7485042436547 -51 27\
    023657419145728;37483427844771 -51 27023657419145280;37039711757071 -51 27023657419145224;\
    -9457647408471 -50 27023657419145217;-11333876880418690412451 -77 27023657419145216;178127\
    84552359 -51 27023657417052160;805387302589 -50 27023657417048576;47647693384749 -51 27023\
    657417048128;-53605290967849 -51 27023657417048072;-238617225075 -44 27023657417048065;-63\
    45357894678338361735 -77 27023657417048064;21338106592311 -51 27023657412857856;-700099627\
    83955 -51 27023657412854272;-16513321685231 -50 27023657412853824;26267453955327 -51 27023\
    657412853768;-1112663412389 -48 27023657412853761;2592734180057996355083 -78 2702365741285\
    3760;1935659449755 -51 27023657410757120;6813667552707 -51 27023657410756672;1531715963280\
    1 -50 27023657410756609;527385556471 -47 27023657408659968;12261225955145 -51 270236574086\
    59520;-4175722662897 -51 27023657408659464;65305283379183 -51 27023657408659457;-400441573\
    9921 -51 27023657354137600;10006554586973 -51 27023657354134016;353591053155 -50 270236573\
    54133568;-44991470307493 -51 27023657354133505;1657791371583920487369 -77 2702365735413350\
    4;-4851962684281 -51 27023657349943296;-9264452810571 -50 27023657349939712;4568990742791 \
    -49 27023657349939264;-18216842397847 -50 27023657349939208;7990430375915 -50 270236573499\
    39201;-1615469017708349134695 -77 27023657349939200;-3051292411045 -49 27023657345748992;-\
    2243929003899 -50 27023657345745408;-6462876897265 -51 27023657345744960;841683269435 -48 \
    27023657345744897;339873698144700344763 -76 27023657345744896;-30745592722085 -51 27023657\
    341551104;2470607211699 -49 27023657341550656;13260345687413 -51 27023657341550600;5020043\
    5571727 -51 27023657341550593;-8502595905 -40 27023657339453504;1519278250399 -49 27023657\
    339453441;-4959804348825 -50 27023657287028736;-20851381281481 -51 27023657287025152;-4899\
    603260019 -50 27023657287024704;-4890711049709 -48 27023657287024641;77496863551397566266\
    9 -76 27023657287024640;-24008648711617 -51 27023657282834432;-19021399170253 -50 27023657\
    282830848;11971772072467 -51 27023657282830400;10639785885485 -49 27023657282830344;622806\
    00174831 -51 27023657282830337;318074300807867538753 -77 27023657282830336;-2103382804381 \
    -49 27023657278640128;-11934403637939 -51 27023657278636544;-415987357075 -51 270236572786\
    36096;-5509838054095 -49 27023657278636033;351365738656404638741 -76 27023657278636032;355\
    11304288631 -51 27023657274442240;-5927750559701 -49 27023657274441792;10023301154125 -51 \
    27023657274441736;80930167193691 -51 27023657274441729;12421326442247 -51 2702365727234508\
    8;2433405364393 -51 27023657272344640;-82895048155 -48 27023657272344577;-9232992303263 -5\
    1 27023657270247936;24564563048701 -51 27023657270247425;-1195312358343 -50 27023657219919\
    872;4648494988157 -51 27023657219916288;53062007769 -43 27023657219915840;-4845522803027 -\
    51 27023657219915777;5207092758315242067 -76 27023657219915776;-28180974889121 -51 2702365\
    7215725568;-599767329489 -50 27023657215721984;-859483178445 -47 27023657215721536;1923136\
    5457285 -50 27023657215721480;24856050750191 -51 27023657215721473;2462211555635282308221 \
    -77 27023657215721472;-2485872020381 -51 27023657211531264;39117315886583 -51 270236572115\
    27680;7923722728525 -50 27023657211527232;-365144989843 -46 27023657211527169;-18055737732\
    6298461521 -78 27023657211527168;-10371957340801 -50 27023657207333376;-2772888083745 -50 \
    27023657207332928;148134955537 -51 27023657207332872;-3158723299335 -51 27023657207332865;\
    438432988023 -46 27023657205236224;1939952427635 -50 27023657205235776;1468805782331 -50 2\
    7023657205235713;-11670720698789 -51 27023657203139072;313730522735 -50 27023657203138624;\
    31079379277017 -51 27023657203138561;23937734211189 -51 27023655676416000;-23975692777303 \
    -51 27023655676412416;-1934373392489 -47 27023655676411968;56115271858991 -51 270236556764\
    11905;251246953637006554227 -76 27023655676411904;-12644750717147 -49 27023655542198272;19\
    1649470762133 -51 27023655542194688;116329857942673 -51 27023655542194240;21312852017903 -\
    50 27023655542194184;-42915164886433 -51 27023655542194177;-14831520110772241171113 -76 27\
    023655542194176;36034494765079 -50 27023655540101120;16279221604705 -49 27023655540097536;\
    -29156431882633 -49 27023655540097088;248249429730303 -51 27023655540097025;62685214193106\
    8843517 -72 27023655540097024;126114137601749 -51 27023655538003968;11707396526993 -48 270\
    23655538000384;-98415298827211 -51 27023655537999936;20776180743955 -49 27023655537999880;\
    90749678210679 -51 27023655537999873;25034649486186216413901 -77 27023655537999872;9687159\
    753763 -48 27023655407980544;-64415510672313 -51 27023655407976960"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-32552403461205 -51 270\
    23655407976512;18690817991825 -50 27023655407976449;-1978084479619480687689 -78 2702365540\
    7976448;-81276102284897 -51 27023655403786240;28212310044989 -49 27023655403782656;4995252\
    5472795 -50 27023655403782208;-21874329418535 -50 27023655403782152;-26507868427595 -51 27\
    023655403782145;-28758593105458990661753 -78 27023655403782144;49228867994845 -51 27023655\
    399591936;-19543978560115 -49 27023655399588352;-10421568291021 -51 27023655399587904;1963\
    433653039 -50 27023655399587841;-2679440148753449824197 -78 27023655399587840;463501022876\
    23 -51 27023655273762816;60275631139263 -50 27023655273759232;-6539142549403 -50 270236552\
    73758784;58884323702357 -50 27023655273758728;-36233312141271 -51 27023655273758721;170680\
    7628645825217239 -75 27023655273758720;108465846876031 -51 27023655271665664;-69040056661 \
    -51 27023655271662080;120019108958865 -51 27023655271661632;-47424354594287 -50 2702365527\
    1661576;-7126162165929 -51 27023655271661569;-5376743276763156303915 -75 27023655271661568\
    \x3b80796898656271 -51 27023655269568512;-57499099954893 -51 27023655269564928;87704386460\
    981 -51 27023655269564480;-241365889340185 -51 27023655269564424;-15329063387313 -50 27023\
    655269564417;-13276776337535288885853 -76 27023655269564416;92789228992767 -50 27023655265\
    374208;-29273899689669 -50 27023655265370624;-65605815244573 -51 27023655265370176;4301767\
    5614859 -51 27023655265370120;166384527096231 -51 27023655265370113;-309033332516296255396\
    29 -78 27023655265370112;-14656355804709 -51 27023655263273472;-11822116092363 -51 2702365\
    5263273024;1385927723697 -46 27023655263272961;-18140026143377 -51 27023655261176320;72105\
    10710765 -49 27023655261175872;-2912236910071 -50 27023655261175816;7185886002109 -50 2702\
    3655261175809;2237315304893 -47 27023655206653952;3279992594223 -51 27023655206650368;1279\
    4331655703 -51 27023655206649920;-16735680290929 -51 27023655206649857;2924561689037203969\
    299 -77 27023655206649856;6097348185313 -50 27023655202459648;-6589676788193 -47 270236552\
    02456064;42322988410087 -51 27023655202455616;-902164584939 -51 27023655202455560"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength24 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 12154).take 181) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows).drop
        378).take 181 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 378 181 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023.blockPageLength23
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025.blockPageLength24 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 603
    (certificateNumeral% "118964543152528984464504278499512624820049212374085491497355550032693\
    7719127851881881004233205251100290732029965997835936815454534484912154077874966917773409\
    7085509272729457134908225894621050150102646535205313929166193496786168654478257011051132\
    4784053018750407796147121624065849374846532624339968686502707200")
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 646).take 422)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 12154).take 181) = rows := by
  rw [blockWindow0]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "33646908684531 -51 27023655202455553;\
    -13364349155639372989371 -77 27023655202455552;30683708098661 -51 27023655198265344;-22851\
    46691787 -50 27023655198261760;-7623991152689 -51 27023655198261312;-31379672391145 -51 27\
    023655198261249;-3051733873140773070273 -77 27023655198261248;-7597638415709 -49 270236551\
    94067456;69343692339879 -51 27023655194067008;2997518504549 -51 27023655194066952;42458838\
    347641 -51 27023655194066945;6591888019905 -51 27023655191969856;17301662571989 -48 270236\
    55191969793;36320712014757 -51 27023655139545088;-11081188453457 -50 27023655139541504;-76\
    31131092767 -50 27023655139541056;24986791040645 -51 27023655139540993;7932985621065879576\
    93 -76 27023655139540992;20636409616445 -51 27023655135350784;-56030507372959 -51 27023655\
    135347200;14492001365741 -49 27023655135346752;21957229456955 -50 27023655135346696;285914\
    68721139 -51 27023655135346689;-12583742735364495561321 -77 27023655135346688;444513594616\
    57 -51 27023655131156480;-35851264252335 -51 27023655131152896;3628800882915 -51 270236551\
    31152448;70993436421933 -51 27023655131152385;-1540184302969664721183 -75 2702365513115238\
    4;5813035518815 -49 27023655126958592;4186626939463 -50 27023655126958144;-6033593932873 -\
    50 27023655126958088;35235747348441 -51 27023655126958081;3055180664911 -51 27023655124861\
    440;3519388844843 -50 27023655124860992;-49791823860509 -51 27023655124860929;341409183253\
    3 -50 27023655122764288;21907165650163 -51 27023655122763777;-3909764746069 -50 2702365352\
    8932352;6094066834319 -51 27023653528928320;-1055580100201 -51 27023653528928257;-24105986\
    8497938612031 -76 27023653528928256;-1035088472001 -50 27023653126307840;29426289402107 -5\
    1 27023653126279168;-57785280203679 -50 27023653126275584;-3822476212901 -48 2702365312627\
    5136;-131235340061323 -51 27023653126275080;-6297406064487 -50 27023653126275073;381953026\
    1837181123687 -76 27023653126275072;-17966919331961 -51 27023653124182016;-7693527137945 -\
    50 27023653124177984;-145196768051657 -51 27023653124177921;-4888845029890762818423 -76 27\
    023653124177920;-779224791019 -45 27023653122084864;-47533093186279 -51 27023653122080832;\
    -97840281500211 -51 27023653122080776;-18396129820807 -50 27023653122080769;-3051088414098\
    950896125 -75 27023653122080768;-6139090176653 -49 27023653115822080;-15717692832051 -51 2\
    7023653115789824;-11470083743477 -51 27023653115789376;30166639187911 -51 2702365311578931\
    3;4226634833470925749419 -77 27023653115789312;-14286400960261 -51 27023653113724928;-5520\
    161878337 -49 27023653113692672;10463708049417 -51 27023653113692224;15027308191473 -51 27\
    023653113692168;7701481283111 -50 27023653113692161;4424396516490552836871 -77 27023653113\
    692160;11385698342807 -51 27023653059198976;-5552681738573 -51 27023653059170304;688313252\
    2687 -51 27023653059166720;3423648257537 -48 27023653059166272;-975008622383 -51 270236530\
    59166209;158432084232085859083 -74 27023653059166208;43523974535907 -51 27023653055004672;\
    19315036129721 -51 27023653054976000;4923677458173 -50 27023653054972416;-89787203506943 -\
    51 27023653054971968;-32631082149407 -51 27023653054971912;30932776678581 -51 270236530549\
    71905;262735726147339509411 -76 27023653054971904;-1859040872869 -50 27023653050781696;-14\
    202507028389 -51 27023653050777664;-5892672747755 -49 27023653050777601;232105615523965298\
    389 -75 27023653050777600;32593971170887 -51 27023653046616064;13732695750461 -50 27023653\
    046583808;10637305581239 -50 27023653046583360;35782658451873 -50 27023653046583304;-41530\
    30220171 -48 27023653046583297;-16964628342858065686237 -78 27023653046583296;215653487102\
    99 -50 27023653044518912;-11308008034867 -51 27023653044486656;-795593292515 -50 270236530\
    44486208;11619180695369 -51 27023653044486145;-4191163961758600615935 -78 2702365304448614\
    4;5651894073 -40 27023652924952576;-11253202052685 -50 27023652924948544;16197329123299 -5\
    1 27023652924948481;1626356622184640149713 -77 27023652924948480;-10298061278575 -50 27023\
    652912398336;19623987446555 -50 27023652912366080;-7751999047545 -50 27023652912365632;-20\
    338391146079 -49 27023652912365576;-14685723690465 -50 27023652912365569;-6180662603720870\
    432895 -77 27023652912365568;14820435805513 -50 27023652910301184;-12937184915 -47 2702365\
    2910268928;-8701469756401 -50 27023652910268480;-17644771483081 -50 27023652910268417;-216\
    81388007034701923 -77 27023652910268416;1070082045671313641571 -75 27023651381448704;81904\
    11204880730948785 -77 27023651381444672;-14707160655214838480177 -77 27023651381444609;535\
    197846746983122422160232155 -103 27023651381444608;-4667572989316406860661 -77 27023650978\
    824192;7080798393671971715431 -76 27023650978795520;795649264986127816871 -75 270236509787\
    91936;-28631421465717531149815 -77 27023650978791488;23287768553806471990393 -77 270236509\
    78791432;2284239867227623919191 -74 27023650978791425;1302335658151522596055520788449 -10\
    3 27023650978791424;-3045356240459170076185 -77 27023650976698368;12128709172575143521103 \
    -77 27023650976694336;-96012765004550033117517 -77 27023650976694273;-51107302014633994907\
    26854759381 -103 27023650976694272;5732723641495240306409 -76 27023650974601216;-772704766\
    122216909499 -75 27023650974597184;-14084181715664223561845 -75 27023650974597128;-6562551\
    850500990532817 -75 27023650974597121;-2344294342420461138264904807551 -102 27023650974597\
    120;-10108834742701223104903 -77 27023650968338432;-2515251280019533871541 -77 27023650968\
    306176;-84510461941810463955 -77 27023650968305728;-12758807689127280317435 -77 2702365096\
    8305665;-78772707161820556401632169873 -102 27023650968305664;-8210390738899969110933 -77 \
    27023650966241280;-2017723160723471369823 -76 27023650966209024;-2859029848886361252721 -7\
    7 27023650966208576;2758289240778636132871 -77 27023650966208520;-1867818923978233005797 -\
    77 27023650966208513;246052439312793653989322342469 -102 27023650966208512;-10691699401764\
    41461807 -77 27023650911715328;-499998530867018792619 -75 27023650911686656;10571174841426\
    076580781 -77 27023650911683072;-22620462714119363503265 -77 27023650911682624;29321207559\
    107090483497 -77 27023650911682561;601584037238278908735898046187 -104 27023650911682560;1\
    8319462574787048056853 -76 27023650907521024;11813847756433982216635 -76 27023650907492352\
    \x3b-7678692345293425437617 -77 27023650907488768;-2434252640729126301025 -75 270236509074\
    88320;-2086211827347102035547 -73 27023650907488264;-25092936684743104796391 -77 270236509\
    07488257;-191625957008463051690336981467 -99 27023650907488256;15468707670147481671657 -7\
    7 27023650903298048;-6546206501488156771539 -76 27023650903294016;7563230825065173107359 -\
    77 27023650903293953;-1328969426038576702816871965161 -103 27023650903293952;-408714132812\
    1675881587 -76 27023650899132416;7222199737845276172413 -77 27023650899100160;-82313194288\
    53624661617 -77 27023650899099712;-33579204616397156398121 -77 27023650899099656;-11659350\
    73217784130613 -74 27023650899099649;-1887719147015338379307578916383 -104 270236508990996\
    48;5152937466066492820483 -77 27023650897035264;-332855310063173714709 -77 270236508970030\
    08;-12365255958021089587641 -77 27023650897002560;-2129446908241932135463 -77 270236508970\
    02497;6365531633543586826605818687 -99 27023650897002496;1632976811885 -49 270236492339650\
    56;-33338930318221 -51 27023649233961472;2143016866413 -49 27023649233961024;-562192970111\
    91 -51 27023649233960961;2585131625915651300397 -76 27023649233960960;-154473532954233 -5\
    1 27023648831340544;52212404203103 -51 27023648831311872;17796762422375 -51 27023648831308\
    288;-20842097908263 -49 27023648831307840;67474370058539 -51 27023648831307784;36783161340\
    469 -50 27023648831307777;-938079835348638204495 -75 27023648831307776;13804314516851 -50 \
    27023648829214720;3910618054887 -49 27023648829211136;9199837878097 -51 27023648829210688;\
    -172976047120279 -51 27023648829210625;-17525712979218623521251 -77 27023648829210624;7428\
    2300075217 -51 27023648827117568;-11138436055361 -50 27023648827113984;92341748570909 -51 \
    27023648827113536;-86671387823981 -51 27023648827113480;-27171834023359 -49 27023648827113\
    473;-2194015789486670366217 -76 27023648827113472;1802177168447 -48 27023648820854784;1699\
    55615891 -46 27023648820822528;-33837000475405 -50 27023648820822080;14228256574175 -49 27\
    023648820822017;12511129292500181536011 -77 27023648820822016;-4263693325461 -50 270236488\
    18757632;39692514462877 -51 27023648818725376;-10851951071483 -50 27023648818724928;187067\
    541161 -48 27023648818724872;3118280110015 -47 27023648818724865;3640135105031552222277 -7\
    5 27023648818724864;-27897549762525 -50 27023648697122816;1469468571867 -49 27023648697094\
    144;1949292090699 -50 27023648697090560;-62153214765787 -51 27023648697090112;-39898561563\
    3 -51 27023648697090049;1729220940262981208041 -76 27023648697090048;101832782018091 -51 2\
    7023648692928512;35784845259865 -51 27023648692899840;-16297411030325 -48 2702364869289625\
    6;-1092738565451 -50 27023648692895808;-5146396497503 -49 27023648692895752;-2943984217520\
    1 -51 27023648692895745;-7014057875770453644297 -78 27023648692895744;19002552338557 -51 2\
    7023648688705536;-23481454961549 -51 27023648688701952;-3218434807903 -49 2702364868870150\
    4;-29930251989993 -51 27023648688701441;-1344870702649111315951 -78 27023648688701440;-356\
    62332151241 -50 27023648684539904;111757188947353 -51 27023648684507648;35367515402509 -5\
    1 27023648684507200;62638685494953 -51 27023648684507144;-58774667016829 -51 2702364868450\
    7137;5569471648524187430015 -77 27023648684507136;-6555502447035 -49 27023648680345600;780\
    2345766877 -49 27023648680313344;-2910512325727 -50 27023648680312896;3446425915017 -48 27\
    023648680312833;-633635251497141599405 -77 27023648680312832;204548799635 -49 270236486299\
    85280;1401859458929 -47 27023648629981696;-3374326908805 -50 27023648629981248;32978904906\
    15 -48 27023648629981185;-1142457859680711527499 -77 27023648629981184;5879405894425 -49 2\
    7023648617431040;-2782321371115 -49 27023648617398784;-2628020175853 -51 27023648617398336\
    \x3b9625389618679 -51 27023648617398280;-9257794716829 -51 27023648617398273;1216237796289\
    76995825 -74 27023648617398272;9364466573437 -50 27023648613236736;7591247856555 -49 27023\
    648613204480;1603686770067 -49 27023648613204032;2037451006985 -51 27023648613203969;-2243\
    152819683137584571 -77 27023648613203968;31230106735792013067699 -77 27023647086481408;-66\
    483300187355603437 -73 27023647086477824;64723331267137728733 -75 27023647086477376;565617\
    4736980648308325 -77 27023647086477313;368210248533397479971919510717 -103 270236470864773\
    12;34444078624952810359937 -77 27023646683856896;10891743861932832089963 -75 2702364668382\
    8224;9373198434540520577327 -77 27023646683824640;3089306822500093013071 -75 2702364668382\
    4192;-5177438908026236118547 -75 27023646683824136;-813036056983924093993 -76 270236466838\
    24129;-3455307532471981163630942841279 -103 27023646683824128;31981134693490920791859 -76 \
    27023646681731072;5589667245809434943741 -77 27023646681727488;-875391672602191601027 -74 \
    27023646681727040;4985685481607347108587 -75 27023646681726977;790252476800877623489950505\
    421 -103 27023646681726976;825556171706677447593 -75 27023646679633920;7630668436658671899\
    17 -75 27023646679630336;-2284585953632916795881 -76 27023646679629888;6845974379452422679\
    25 -76 27023646679629832;2854209037961438978819 -76 27023646679629825;31116958512519905544\
    5603329917 -102 27023646679629824;510794463526923790387 -71 27023646673371136;109210268657\
    2195 -52 27023646673342464;7428365453260084708297 -77 27023646673338880;184538866213487631\
    9507 -77 27023646673338432;1793338601798969405653 -77 27023646673338369;212612321736592206\
    924116526177 -103 27023646673338368;5760469752743878397519 -76 27023646671273984;799772816\
    4847023282707 -77 27023646671241728;-1413035095209257092985 -77 27023646671241280;71523543\
    93588624837217 -76 27023646671241224;-872453968598628868413 -77 27023646671241217;75362429\
    8837259718637948071711 -102 27023646671241216;28403470001833669199565 -77 2702364654963916\
    8;1298427448162199542915 -73 27023646549610496;-6541101378400945880315 -76 270236465496069\
    12;-687643270850170356955 -77 27023646549606464;-6073308861083735764185 -76 27023646549606\
    401;2021395001703446178578610094545 -104 27023646549606400;4404083583942102906203 -75 2702\
    3646545444864;31880736693610414827121 -77 27023646545416192;9824253854735578241497 -77 270\
    23646545412608;758721245933191890753 -73 27023646545412160;-13442807786732498582719 -77 27\
    023646545412104;-45291518007300625111 -74 27023646545412097;-20390374222476692479086789679\
    19 -104 27023646545412096;5085753454394586514495 -75 27023646541221888;-391525544000462407\
    5775 -76 27023646541218304;-801252417197488379875 -75 27023646541217856;949196889541828331\
    8237 -77 27023646541217793;-75379597999821425024186922333 -100 27023646541217792;-20965578\
    93432433800109 -77 27023646537056256;465670755864453 -51 27023646537027584;-36644296035977\
    1461603 -77 27023646537024000;-5035224968475043152011 -76 27023646537023552;21923109427123\
    835385767 -77 27023646537023496;11999759935174784962801 -77 27023646537023489;-52746852307\
    6459085232190731077 -103 27023646537023488;832580942399458943061 -77 27023646532861952;198\
    285391589389 -51 27023646532833280;-504758025631014242685 -76 27023646532829696;4180583707\
    5033170451 -70 27023646532829248;979610894318897526565 -76 27023646532829185;1162155111203\
    794290014893301551 -104 27023646532829184;-1595910481211 -50 27023588970201152;40775470280\
    35 -48 27023588970201096;380632632931 -50 27023588970201089;2053860670311 -50 270235887017\
    65696;3276276539521 -48 27023588701765640;-4028049729159 -51 27023588701765633;43097202669\
    81 -50 27023588699668544;7424164949379 -50 27023588699668488;7265710021711 -51 27023588699\
    668481;3578440165331 -49 27023588697571392;-11521789351481 -51 27023588697571336;611927517\
    5579 -50 27023588697571329;6813667552707 -51 27023588691279936;-7542602980437 -51 27023588\
    691279873;12261225955145 -51 27023588689182784;264614862673 -51 27023588689182728;81473721\
    0717 -46 27023588689182721;-2906150440233 -50 27023588567548416;-13338386166559 -51 270235\
    88567547905;17399534390239 -51 27023588563354112;-316113296199 -51 27023588563353664;-9807\
    892725457 -51 27023588563353608;31928597327195 -51 27023588563353601;2470607211699 -49 270\
    23588554965504;-5927750559701 -49 27023588554965056;19693404036359 -51 27023588554965000;2\
    46837063385 -44 27023588554964993;2433405364393 -51 27023588552867904;11646794966223 -51 2\
    7023588552867841;-8502595905 -40 27023588550771200;1519278250399 -49 27023588550770689;638\
    3812176403 -51 27023588500439104;120364735517 -51 27023588500439041;-2772888083745 -50 270\
    23588487856192;9037042358711 -51 27023588487856136;2596532631891 -50 27023588487856129;193\
    9952427635 -50 27023588483662336;313730522735 -50 27023588483661888;21257679059739 -51 270\
    23588483661825;-8830167084573 -51 27023586822717504;39049423995295 -50 27023586822717448;8\
    2168945713037 -51 27023586822717441;6102175051053 -50 27023586554282048;66488130143817 -5\
    1 27023586554281992;37219634864063 -51 27023586554281985;25819948544147 -51 27023586552184\
    896;-15480706755373 -51 27023586552184840;-6504254364833 -50 27023586552184833;-1004785506\
    971 -48 27023586550087744;-1711062502781 -46 27023586550087688;-66700097535 -44 2702358655\
    0087681;-11822116092363 -51 27023586543796288;18558042144593 -51 27023586543796225;7210510\
    710765 -49 27023586541699136;6837087612487 -51 27023586541699080;27751792493351 -51 270235\
    86541699073;-1379029363819 -48 27023586420064768;10165621255493 -51 27023586420064257;8868\
    09668831 -50 27023586415870464;-933285682605 -48 27023586415870016;12125399395 -47 2702358\
    6415869960;65484315356777 -51 27023586415869953;69343692339879 -51 27023586407481856;41866\
    26939463 -50 27023586407481408;-11606651424831 -51 27023586407481352;42469811395739 -50 27\
    023586407481345;3519388844843 -50 27023586405384256;-8609818791739 -50 27023586405384193;6\
    591888019905 -51 27023586403287552;17301662571989 -48 27023586403287041;-4107168257777 -4\
    9 27023580514516992;-1640671464261 -48 27023580514484736;-3663841810229 -48 27023580514484\
    288;-22574714275193 -51 27023580514484225;90974597196738720465 -76 27023580514484224;19325\
    294408295 -51 27023580380299264;-23133251115853 -51 27023580380267008;-601558371645 -46 27\
    023580380266560;5229141112761 -49 27023580380266504;-622129698765 -50 27023580380266497;-1\
    539912525226765795833 -77 27023580380266496;-110574668462395 -51 27023580111863808;5216281\
    0594841 -51 27023580111831552;-48454700785909 -51 27023580111831104;40074711656807 -51 270\
    23580111831048;3566632736889 -50 27023580111831041;2777986901267496033297 -75 270235801118\
    31040;22760956978009 -50 27023580109766656;-17322188101149 -51 27023580109734400;195551041\
    27229 -50 27023580109733952;-71915975019891 -51 27023580109733896;-13097568939437 -50 2702\
    3580109733889;-77135730533802512481 -75 27023580109733888;15476130940465 -51 2702358010766\
    9504;-77420739183913 -51 27023580107637248;-1147013730749 -51 27023580107636800;-148662957\
    26791 -48 27023580107636744;-13585798446931 -49 27023580107636737;-5547718298246513039469 \
    -77 27023580107636736;-2286201886557 -51 27023580101378048;9007201819497 -50 2702358010134\
    5792;-6539133875349 -51 27023580101345344;34050638916219 -51 27023580101345281;99848466865\
    8664943301 -76 27023580101345280;1496611667451 -51 27023580099280896"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-8049181619637 -51 27\
    023580099248640;-2765628504129 -49 27023580099248192;-11413240188519 -50 27023580099248136\
    \x3b1357484851131 -49 27023580099248129;2786121634801956836931 -76 27023580099248128;-3416\
    9897838615 -50 27023579977646080;39575948956537 -50 27023579977613824;-62890088998903 -51 \
    27023579977613376;-19419712619427 -51 27023579977613313;-1877282292022110981557 -78 270235\
    79977613312;35005664252525 -51 27023579973451776;-57449539954209 -51 27023579973419520;263\
    222966765 -51 27023579973419072;-9311225036851 -50 27023579973419016;608157412183 -48 2702\
    3579973419009;-8927239359861949636293 -78 27023579973419008;12668845510941 -51 27023579965\
    063168;16137353829869 -49 27023579965030912;6404906690047 -50 27023579965030464;3312158311\
    2643 -50 27023579965030408;-5974412185027 -48 27023579965030401;8177149080313470575749 -7\
    8 27023579965030400;6680530326235 -51 27023579960868864;1042173929809 -51 2702357996083660\
    8;-1545804585671 -49 27023579960836160;17079560895 -49 27023579960836097;-1413044723712844\
    573495 -76 27023579960836096;-15120390621845 -51 27023579910537216;2821607109599 -51 27023\
    579910504960;-52215743418997 -51 27023579910504512;31593310893213 -51 27023579910504449;50\
    1181042666478577039 -77 27023579910504448;8674485373515 -49 27023579897954304;127011963416\
    7 -49 27023579897922048;1808966916715 -47 27023579897921600;-50120464374651 -50 2702357989\
    7921544;-40675988621585 -51 27023579897921537;-531026475243366165609 -76 27023579897921536\
    \x3b13305429764489 -51 27023579893760000;10041495897225 -51 27023579893727744;-11092094844\
    153 -51 27023579893727296;-6065277691231 -51 27023579893727233;-1311043500739728609419 -7\
    6 27023579893727232;-3468654210393 -49 27023578367033344;53217298320605 -51 27023578367001\
    088;-24934840303905 -51 27023578367000640;540939518237 -51 27023578367000577;1721432223782\
    351840487 -76 27023578367000576;34297950939185 -49 27023578232815616;-103470057243167 -51 \
    27023578232783360;32867732313517 -50 27023578232782912;97927251183901 -51 2702357823278285\
    6;-885067995789 -46 27023578232782849;10036563866942955827667 -77 27023578232782848;115239\
    596413915 -51 27023577964380160;-118895668981447 -51 27023577964347904;862054688443 -46 27\
    023577964347456;13361831687535 -50 27023577964347400;-18052880880723 -49 27023577964347393\
    \x3b251752285579223242905 -72 27023577964347392;11116596292067 -49 27023577962283008;-4424\
    0813220351 -50 27023577962250752;-28621558650217 -51 27023577962250304;-292744879307467 -5\
    0 27023577962250248;-163590562638901 -51 27023577962250241;-24067658355965902414737 -77 27\
    023577962250240;-88799144987353 -51 27023577960185856;-190971794310807 -51 270235779601536\
    00;48203575973741 -49 27023577960153152;-123128846359727 -49 27023577960153096;-7432933894\
    1121 -51 27023577960153089;-29179407137431369544271 -77 27023577960153088;47948106166877 -\
    51 27023577953894400;-163588908070851 -51 27023577953862144;53002203257831 -50 27023577953\
    861696;-191752413278097 -50 27023577953861633;-12233323206416048462817 -76 270235779538616\
    32;-60882066648331 -51 27023577951797248;-5445532661133 -48 27023577951764992;182002971840\
    13 -48 27023577951764544;-223206547620741 -50 27023577951764488;-52739775034017 -50 270235\
    77951764481;-32769635841703728796647 -77 27023577951764480;117852364465835 -51 27023577830\
    162432;-8186844626135 -47 27023577830130176;-14654788714461 -49 27023577830129728;19728352\
    9253121 -51 27023577830129665;1375471065584309033577 -78 27023577830129664;14937560124616\
    3 -51 27023577825968128;-133443185341107 -51 27023577825935872;-26867708546511 -51 2702357\
    7825935424"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength25 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem blockPageLength26 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice001.rows.length = 512
    := by decide +kernel
private theorem blockPageLength27 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice002.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1068).take 286) =
      (EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice002.rows.drop 44).take
        286 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 44 286 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.blockPageLength25
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.blockPageLength27 (by decide))
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows
  exact PrefixCheckMain.finish h

private theorem blockWindow1 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 12335).take 424) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows.drop 47).take
        424 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 47 424 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025.blockPageLength24 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 710
    (certificateNumeral% "264031034600975852146434728728320788804487615458315744071338057610615\
    9273867458049600526535177266889138290803131638233693769868919718014212565899485067999288\
    3998383283047964287755741897269560780917097893909371486093533255044154722049451885014533\
    127206329839740423634712834506010225438232407592531771074288022")
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1068).take 286)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 12335).take 424) = rows := by
  rw [blockWindow0, blockWindow1]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-119192462712405 -51 2702357782593536\
    8;-128579045256029 -51 27023577825935361;-461267511128031513281 -77 27023577825935360;1647\
    5399018503 -48 27023577817579520;-355610136198213 -51 27023577817547264;68788158403025 -5\
    1 27023577817546816;-454228660470247 -51 27023577817546760;-82198354614463 -50 27023577817\
    546753;-75852607317409034872339 -78 27023577817546752;130500936708537 -51 2702357781338521\
    6;-158246847643467 -51 27023577813352960;-981804110357 -50 27023577813352512;687959054851\
    1 -49 27023577813352449;-8548630729614254521287 -78 27023577813352448;1817736610657 -51 27\
    023245372817472;-1790862641445 -51 27023245372817416;-1899008679129 -47 27023245372817409;\
    -1099151669713 -49 27023245238600192;7689420095397 -50 27023245238599688;3035272014505 -4\
    7 27023245238599681;26024681770733 -51 27023245171490880;-21227314363331 -51 2702324517149\
    0824;2097089582329 -51 27023245171490817;2258733054583 -50 27023245167296576;-140048349796\
    17 -50 27023245167296520;-550270608235 -49 27023245167296513;243272988801 -47 270232451631\
    02720;-4913667489597 -50 27023245163102216;-2263698476229 -48 27023245163102209;1288981196\
    6635 -51 27023245161005120;69490730298621 -51 27023245161005064;1876717259711 -50 27023245\
    161005057;10192924887609 -50 27023245104382016;-17555434720311 -51 27023245104381960;-7877\
    386702527 -51 27023245104381953;-2295939004163 -51 27023245100187712;-19934364841781 -51 2\
    7023245100187656;-31615469679881 -51 27023245100187649;9108328483791 -49 27023245095993856\
    \x3b8654790306593 -51 27023245095993352;14554421854745 -51 27023245095993345;810643036059\
    3 -51 27023245093896256;14625013720389 -51 27023245093896200;-6049417173281 -50 2702324509\
    3896193;5759202225335 -49 27023245091799104;-5202506868695 -50 27023245091799048;266076659\
    9897 -48 27023245091799041;-872170648609 -51 27023244970164736;-17841969176085 -51 2702324\
    4970164232;6112646971859 -51 27023244970164225;28441361945127 -51 27023244965970432;118767\
    82564363 -50 27023244965969984;-2605299861825 -48 27023244965969928;3426595538435 -51 2702\
    3244965969921;5975294438551 -50 27023244963872832;8196044350457 -51 27023244963872776;-143\
    786134435 -46 27023244963872769;8206553609489 -51 27023244961776128;5024549307351 -51 2702\
    3244961775624;12458022298687 -50 27023244961775617;2608998395517 -51 27023244959678976;-92\
    47945466695 -51 27023244959678528;65876181488377 -51 27023244959678472;-30757785841569 -5\
    1 27023244959678465;4331653162997 -51 27023244957581824;-6623040940387 -51 270232449575813\
    76;-8617617276701 -49 27023244957581320;19988402114731 -50 27023244957581313;502173554081\
    5 -49 27023244955484224;-5145645105677 -51 27023244955484168;7378571583213 -51 27023244955\
    484161;-191818306233 -49 27023244953387520;-4159968864879 -49 27023244953387016;-168245501\
    19259 -51 27023244953387009;-2007580523421 -50 27023244903055424;2654832735523 -51 2702324\
    4903055368;4039238491833 -51 27023244903055361;-733434328919 -49 27023244892569664;-405942\
    6067869 -49 27023244892569608;-15034178839061 -51 27023244892569601;3460274461855 -51 2702\
    3244890472512;1351781138715 -51 27023244890472456;1939917585439 -48 27023244890472449;3793\
    943989569 -50 27023244886278656;9040434718991 -51 27023244886278208;-11335168061397 -51 27\
    023244886278152;1636801116251 -48 27023244886278145;-10436043852185 -49 27023243225333824;\
    -38451049135225 -51 27023243225333768;-3505554030741 -48 27023243225333761;-1160479666185\
    1 -51 27023243091116544;4409793987755 -50 27023243091116040;6960676677245 -49 270232430911\
    16033;-8374795907791 -48 27023243024007232;56374594484459 -51 27023243024007176;-206043249\
    5565 -51 27023243024007169;67286541185051 -51 27023243019812928;-34946921776337 -49 270232\
    43019812872;-5936138070005 -49 27023243019812865;74025079362469 -51 27023243015619072;-141\
    515936869435 -51 27023243015618568;-31272946728947 -51 27023243015618561;-16958725321591 -\
    50 27023243013521472;-181926973548021 -51 27023243013521416;-5343267362311 -51 27023243013\
    521409;-4859947433365 -49 27023242956898368;-2958260951083 -51 27023242956898312;286506097\
    66993 -51 27023242956898305;64256695871925 -50 27023242952704064;-37141424195021 -50 27023\
    242952704008;-1744101297533 -46 27023242952704001;128935261579481 -51 27023242948510208;-5\
    0754038736421 -51 27023242948509704;9396614755349 -50 27023242948509697;74591418445719 -5\
    1 27023242946412608;-147912034941065 -51 27023242946412552;-28113134181165 -50 27023242946\
    412545;3984936383555 -47 27023242944315456;-13434589907221 -51 27023242944315400;318120706\
    97001 -51 27023242944315393;-48613534737907 -51 27023242822681088;-11342308351561 -51 2702\
    3242822680584;-3737324767255 -50 27023242822680577;8813870457075 -48 27023242818486784;431\
    87234861583 -51 27023242818486336;-90925327562193 -51 27023242818486280;-40804607170209 -5\
    1 27023242818486273;44282382310749 -51 27023242816389184;-2859710599863 -48 27023242816389\
    128;-22791844943873 -51 27023242816389121;35514302761135 -50 27023242814292480;-5093452983\
    4385 -51 27023242814291976;10291066404663 -49 27023242814291969;10090861087967 -51 2702324\
    2812195328;22888385187095 -51 27023242812194880;-127492804799971 -50 27023242812194824;-50\
    934412277943 -50 27023242812194817;47433630674995 -51 27023242810098176;3357873126693 -48 \
    27023242810097728;-14729556420677 -48 27023242810097672;3581732381469 -47 2702324281009766\
    5;23560907129979 -50 27023242808000576;-56211485621041 -51 27023242808000520;139565013286\
    7 -51 27023242808000513;687399070869 -47 27023242805903872;-34008282949705 -50 27023242805\
    903368;-17016113587513 -51 27023242805903361;-3538094327071 -49 27023236917133312;-1174745\
    3008291 -50 27023236917101056;-15142188047545 -51 27023236917100608;-25264350623097 -50 27\
    023236917100552;8869580153029 -49 27023236917100545;-48989252398858287243 -76 270232369171\
    00544;24243662419 -47 27023236782915584;-16646583224751 -51 27023236782883328;-97332510409\
    9 -51 27023236782882880;21761104548043 -50 27023236782882824;-58463956998945 -50 270232367\
    82882817;-53651011055074371393 -71 27023236782882816;5571127500357 -49 27023236715806720;-\
    423315005751 -51 27023236715774464;-10136014180919 -50 27023236715774016;-3115813863399 -4\
    9 27023236715773960;28512949140091 -51 27023236715773953;3022744327073585803143 -77 270232\
    36715773952;-9158794618405 -50 27023236648697856;-47726197872943 -51 27023236648665600;-53\
    664034178723 -51 27023236648665152;-11153395172317 -51 27023236648665096;8725796278471 -5\
    0 27023236648665089;2027157286192854202023 -77 27023236648665088;-67352546829681 -51 27023\
    236581588992;18750768016803 -51 27023236581556736;-6989746147533 -48 27023236581556288;-29\
    18253930217 -47 27023236581556232;23474690941 -39 27023236581556225;-244490404369935467261\
    7 -77 27023236581556224;15099158683101 -51 27023236577394688;-27085162178701 -50 270232365\
    77362432;8828657260517 -51 27023236577361984;9043972017919 -49 27023236577361928;-70929682\
    062399 -51 27023236577361921;482234840143101929247 -77 27023236577361920;6458812029903 -4\
    9 27023236575297536;-13355243566435 -50 27023236575265280;50989224055067 -51 2702323657526\
    4832;-5835706792699 -49 27023236575264776;-2031701147711 -46 27023236575264769;-2840101289\
    975636166753 -75 27023236575264768;7010245551215 -51 27023236573200384;-77809386618901 -5\
    1 27023236573168128;1446432571383 -49 27023236573167680;-4236774026147 -51 270232365731676\
    24;-54191169746619 -51 27023236573167617;-249678124491911800503 -76 27023236573167616;4619\
    4803640183 -51 27023236571103232;36936794784625 -51 27023236571070976;-53102830237267 -51 \
    27023236571070528;-1554887854005 -48 27023236571070472;5403305748467 -49 27023236571070465\
    \x3b7578575039420704948083 -77 27023236571070464;-13951716055475 -49 27023236514480128;159\
    92050604127 -50 27023236514447872;-26332565740305 -50 27023236514447424;2581166756795 -51 \
    27023236514447368;-37417407693695 -51 27023236514447361;4953544016407755121899 -77 2702323\
    6514447360;23808218146249 -50 27023236510285824;-16254674630941 -50 27023236510253568;-212\
    3739734301 -49 27023236510253120;-114508248657 -42 27023236510253064;-3862605582589 -49 27\
    023236510253057;546410760009130195725 -77 27023236510253056;5898466060563 -49 270232365081\
    88672;-21267741314703 -51 27023236508156416;1266779939325 -46 27023236508155968;-598116740\
    9949 -50 27023236508155912;-23830399105899 -51 27023236508155905;-7978813522752096050481 -\
    77 27023236508155904;9578746859509 -51 27023236506091520;-316574933653 -51 270232365060592\
    64;511953462467 -46 27023236506058816;-45073560516193 -51 27023236506058760;294819114461 -\
    47 27023236506058753;460958491643960638965 -75 27023236506058752;-5132668160753 -51 270232\
    36503994368;-12417685984615 -50 27023236503962112;-5693560720245 -49 27023236503961664;-19\
    305617774439 -50 27023236503961608;-40529550165509 -50 27023236503961601;10893358488803230\
    817013 -77 27023236503961600;2350171707783 -51 27023236501897216;1384403359893 -46 2702323\
    6501864960;3365434988655 -51 27023236501864512;10130632239875 -49 27023236501864456;262738\
    9285 -49 27023236501864449;4290068929936997942553 -77 27023236501864448;2254490559169 -50 \
    27023236380262400;4366403737903 -51 27023236380230144;173132455623 -44 27023236380229696;-\
    60398840149947 -51 27023236380229640;-2725145514921 -49 27023236380229633;6635765179992770\
    306853 -78 27023236380229632;316122839211 -49 27023236376068096;-2313123582385 -49 2702323\
    6376035840;20736024771725 -51 27023236376035392;-53504098592393 -50 27023236376035336;2998\
    469305519 -47 27023236376035329;-2648844439148662411227 -78 27023236376035328;111766667627\
    75 -49 27023236373970944;-27132358970657 -50 27023236373938688;-9596558693103 -51 27023236\
    373938240;10909485193325 -50 27023236373938184;3035044073029 -49 27023236373938177;-359280\
    9871182227250289 -77 27023236373938176;71906309627 -45 27023236371873792;-63218319674715 -\
    51 27023236371841536;-6837312344797 -50 27023236371841088;-11799800340267 -51 270232363718\
    41032;-1095867183299 -49 27023236371841025;-9273784458661538378467 -78 27023236371841024;2\
    484370772063 -50 27023236369776640;15271153781389 -51 27023236369744384;7512978389657 -49 \
    27023236369743936;-8742997740345 -50 27023236369743880;5432161178401 -48 27023236369743873\
    \x3b-13818074042766739807345 -78 27023236369743872;-15926689127011 -49 27023236367679488;1\
    1148983684525 -49 27023236367647232;9470831262881 -49 27023236367646784;9888028006825 -48 \
    27023236367646728;-17691431571537 -51 27023236367646721;-2922154108568515422411 -78 270232\
    36367646720;9784744446861 -51 27023236363485184;-2938600208109 -49 27023236363452928;29000\
    42075441 -51 27023236363452480;30965539298801 -51 27023236363452424;-62366265929299 -51 27\
    023236363452417;2386699796991039578205 -76 27023236363452416;-160940987097 -48 27023236313\
    153536;-12003582354561 -51 27023236313121280;-3117467824137 -47 27023236313120832;27617027\
    18009 -49 27023236313120776;10972755448427 -51 27023236313120769;483592511599836314949 -7\
    7 27023236313120768;5680460451751 -51 27023236302667776;-12698857892389 -51 27023236302635\
    520;35438572987161 -51 27023236302635072;-45484671446239 -51 27023236302635016;-3313725119\
    9041 -51 27023236302635009;-935898995584731550827 -76 27023236302635008;7197026291995 -49 \
    27023236300570624;-156883760065 -45 27023236300538368;7052638518797 -51 27023236300537920;\
    -42952615719695 -51 27023236300537864;-1548675506897 -47 27023236300537857;-16694639906176\
    44904137 -77 27023236300537856;18820670080393 -51 27023236296376320;-30588011542099 -50 27\
    023236296344064;-690360317859 -48 27023236296343616;-18686179861813 -51 27023236296343560;\
    -10690244428775 -51 27023236296343553;1923484467097377226117 -78 27023236296343552;8651185\
    643395 -49 27023234769649664;-32712721969635 -50 27023234769617408;-38445771327693 -50 270\
    23234769616960;-51420082896537 -50 27023234769616904;66941747897631 -51 27023234769616897;\
    3344182441022135971713 -76 27023234769616896;-97838327064081 -51 27023234635431936;-546348\
    32137669 -50 27023234635399680;-27178254517927 -51 27023234635399232;10785594418423 -48 27\
    023234635399176;-151291086069167 -51 27023234635399169;-6978918639446469930123 -76 2702323\
    4635399168;-16694685546343 -50 27023234568323072;2829619749967 -51 27023234568290816;-1652\
    690741221 -51 27023234568290368;55702040584611 -51 27023234568290312;-1620471556619 -50 27\
    023234568290305;-10227744138025637863185 -77 27023234568290304;-15262320939269 -51 2702323\
    4501214208;-180959720354741 -51 27023234501181952;-132741147402731 -51 27023234501181504;-\
    126392171713383 -51 27023234501181448;147577571669099 -51 27023234501181441;10606773050377\
    8347577 -72 27023234501181440;-171753741938887 -51 27023234434105344;32180120829779 -51 27\
    023234434073088;-35392113274767 -51 27023234434072640;-143896916652151 -51 270232344340725\
    84;43106985549325 -49 27023234434072577;-8302349940892554572025 -77 27023234434072576;1113\
    45089030743 -51 27023234429911040;-248597782019109 -50 27023234429878784;-23787535951347 -\
    51 27023234429878336;-8088386039233 -49 27023234429878280;-134025933493831 -51 27023234429\
    878273;14161883297785086079671 -77 27023234429878272;43498760227225 -51 27023234427813888;\
    33750465449135 -51 27023234427781632;-5113720202979 -50 27023234427781184;-24894464557183 \
    -51 27023234427781128;69265417088493 -51 27023234427781121;8730150356931461972241 -76 2702\
    3234427781120;32261775348151 -51 27023234425716736;-94427534851657 -49 27023234425684480;9\
    659957504191 -48 27023234425684032;-37344177693189 -49 27023234425683976;-53546993665303 -\
    51 27023234425683969;-185432815305189181821 -75 27023234425683968;28679925206141 -50 27023\
    234423619584;-303090913360595 -51 27023234423587328;-15006327607217 -51 27023234423586880;\
    263966595629 -49 27023234423586824;-30554418777531 -48 27023234423586817;11042908611027520\
    05501 -73 27023234423586816;-39650217338843 -49 27023234366996480;19198375074321 -49 27023\
    234366964224;-57510402637501 -51 27023234366963776;43061099640731 -51 27023234366963720;12\
    615405640329 -49 27023234366963713;-643677273299081946561 -73 27023234366963712;1160584864\
    48045 -51 27023234362802176;-67602365739553 -49 27023234362769920;-58226717672231 -51 2702\
    3234362769472;-419647191525155 -51 27023234362769416;5402403700985 -51 27023234362769409;5\
    190953996789402438415 -76 27023234362769408;13876543978283 -50 27023234360705024;373699928\
    92943 -51 27023234360672768;-47050100385693 -50 27023234360672320;3592961619097 -50 270232\
    34360672264;8286058973599 -49 27023234360672257;4381730894643200862855 -76 270232343606722\
    56;6024739884697 -51 27023234358607872;-51943179144529 -50 27023234358575616;1676051976927\
    3 -50 27023234358575168;-256770478397779 -50 27023234358575112;-12713179267345 -49 2702323\
    4358575105;-7947034513541653442367 -77 27023234358575104;161462613638557 -51 2702323435651\
    0720;-10161054168385 -47 27023234356478464;-48769058385755 -50 27023234356478016;-70319331\
    551235 -50 27023234356477960;-68036495038897 -50 27023234356477953;4733622789868278291531 \
    -75 27023234356477952;11876110889259 -49 27023234354413568;17023915738203 -50 270232343543\
    81312;24066868868369 -50 27023234354380864;-24845560876073 -50 27023234354380808;-14746217\
    472235 -49 27023234354380801;4034173925992861905891 -77 27023234354380800;-4113568560951 -\
    51 27023234232778752;27768329316773 -51 27023234232746496;-53532133155145 -51 270232342327\
    46048;25677282567831 -50 27023234232745992;-10505432445003 -48 27023234232745985;131225574\
    63243147995959 -78 27023234232745984;2762187352645 -48 27023234228584448;-294800853853751 \
    -51 27023234228552192;611202429045 -51 27023234228551744;-23790042474617 -49 2702323422855\
    1688;96966743816621 -51 27023234228551681;35532180303481819265 -77 27023234228551680;-2569\
    3183082851 -50 27023234226487296;22061922075679 -49 27023234226455040;16742563875759 -51 2\
    7023234226454592;-7199851884619 -48 27023234226454536;-3228393446811 -49 27023234226454529\
    \x3b3920920127444539672537 -77 27023234226454528;46988552220221 -51 27023234224390144;-368\
    340989478593 -51 27023234224357888;-4697610266909 -49 27023234224357440;-56987829910179 -5\
    0 27023234224357384;-33858580492925 -50 27023234224357377;-11711402869757921402605 -78 270\
    23234224357376;-2495731925309 -47 27023234222292992;-146944700674487 -51 27023234222260736\
    \x3b46964204021937 -50 27023234222260288;-113350024435993 -50 27023234222260232;-139623428\
    818927 -51 27023234222260225;-1024339174199979163035 -77 27023234222260224;8306234817165 -\
    50 27023234220195840;-96467610675629 -51 27023234220163584;-22496504393123 -51 27023234220\
    163136;-73871037363277 -50 27023234220163080;-1493384214761 -48 27023234220163073;-2629643\
    3838521536312965 -78 27023234220163072;72123016825335 -51 27023234216001536;-8247565637488\
    5 -51 27023234215969280;-13842416339463 -51 27023234215968832;-62534017360177 -51 27023234\
    215968776;9395827983785 -51 27023234215968769;-4748125371647566455683 -78 2702323421596876\
    8;1817736610657 -51 27023107933864448;-18835414862705 -51 27023107933863944;-4891493724261\
    3 -51 27023107933863937;-1099151669713 -49 27023107795456000;7689420095397 -50 27023107795\
    451968;3035272014505 -47 27023107795451905;26024681770733 -51 27023107728347136;2258733054\
    583 -50 27023107728343552;-12390037805357 -50 27023107728343104;1353675555925 -50 27023107\
    728343048;-5009679198431 -51 27023107728343041;243272988801 -47 27023107724149248;-4913667\
    489597 -50 27023107724148744;-2263698476229 -48 27023107724148737"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "12889811966635 -51 27023\
    107722052096;85385414621947 -51 27023107722051592;2400617873783 -48 27023107722051585;-229\
    5939004163 -51 27023107598323712;-20349403972695 -50 27023107598319680;-4399674511545 -50 \
    27023107598319624;-25385604911895 -50 27023107598319617;10192924887609 -50 270231075941294\
    08;11876782564363 -50 27023107594125824;-22399259881749 -51 27023107594125376;351460273345\
    5 -50 27023107594125320;12294924342089 -50 27023107594125313;9108328483791 -49 27023107589\
    935104;5975294438551 -50 27023107589931520;8654790306593 -51 27023107589931072;81960443504\
    57 -51 27023107589931016;9953265552825 -51 27023107589931009;8106430360593 -51 27023107587\
    837952;-9247945466695 -51 27023107587834368;15885169062679 -51 27023107587833920;355640284\
    28267 -51 27023107587833864;-3107273995385 -48 27023107587833857;-6623040940387 -51 270231\
    07585737216;-40250149976787 -51 27023107585736712;12392522270071 -51 27023107585736705;575\
    9202225335 -49 27023107583643648;-2413408749573 -48 27023107583639616;-16201996136499 -50 \
    27023107583639560;494071801977 -49 27023107583639553;28441361945127 -51 27023107464105984;\
    -2007580523421 -50 27023107464102400;-16183315410919 -51 27023107464101952;4400019300835 -\
    49 27023107464101896;-2744568234855 -49 27023107464101889;-872170648609 -51 27023107459911\
    680;-17841969176085 -51 27023107459907648;6112646971859 -51 27023107459907585;820655360948\
    9 -51 27023107455717376;5024549307351 -51 27023107455713344;12458022298687 -50 27023107455\
    713281;2608998395517 -51 27023107453620224;-733434328919 -49 27023107453616640;26891917763\
    693 -50 27023107453616192;-4060326065837 -48 27023107453616136;-11412705668389 -50 2702310\
    7453616129;5021735540815 -49 27023107451523072;3460274461855 -51 27023107451519488;-110072\
    93362793 -51 27023107451519040;381027521501 -47 27023107451518984;47084976607449 -51 27023\
    107451518977;4331653162997 -51 27023107449425920;9040434718991 -51 27023107449422336;-6720\
    698909381 -51 27023107449421888;-15369198833633 -51 27023107449421832;37621600899903 -51 2\
    7023107449421825;3793943989569 -50 27023107447325184;-1527921087331 -49 27023107447324680;\
    1714693380961 -50 27023107447324673;-191818306233 -49 27023107445231616;-4159968864879 -4\
    9 27023107445227584;-16824550119259 -51 27023107445227521;-1401636346843 -51 2702310377314\
    7136;-32169916857993 -50 27023103773114880"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength28 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice003.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1354).take 329) =
      ((EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice003.rows).drop
        330).take 329 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 330 329
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.blockPageLength25
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.blockPageLength27
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice027.blockPageLength28 (by decide))
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows
  exact PrefixCheckMain.finish h

private theorem blockPageLength29 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows.length = 512
    := by decide +kernel
private theorem blockWindow1 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 12759).take 304) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows).drop
        471).take 304 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 471 304
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025.blockPageLength24
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice027.blockPageLength29 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 633
    (certificateNumeral% "324692286228281380757854259005633655012718687702649145730676806113187\
    1933650727463791414193310355188603249285922516661806954020907400761992886414020313612935\
    8904829752162008884330142299503349384331817773562544709889323780831071128825821969423896\
    54514955096270426")
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1354).take 329)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 12759).take 304) = rows := by
  rw [blockWindow0, blockWindow1]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice027
end
end

/- ENReplay.Coefficients.Merge00Part0932Slice028 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "16452082630383 -51 27023103773114432;\
    -95364064466129 -51 27023103773114376;13545787821163 -49 27023103773114369;141598871282169\
    78367947 -77 27023103773114368;-18326456455045 -51 27023103638929408;-10436043852185 -49 2\
    7023103638900736;-51321065109655 -51 27023103638897152;-5387961678305 -50 2702310363889670\
    4;47016976577369 -51 27023103638896648;-33679077518871 -50 27023103638896641;-526851417300\
    8632689507 -77 27023103638896640;-8777373568301 -51 27023103504711680;4200355928857 -49 27\
    023103504679424;-26552748162463 -51 27023103504678976;-52042660026397 -50 2702310350467892\
    0;49108884247105 -51 27023103504678913;-3044400321180232338051 -77 27023103504678912;-1160\
    4796661851 -51 27023103500488704;4409793987755 -50 27023103500484672;6960676677245 -49 270\
    23103500484609;-3220095059693 -47 27023103437602816;67286541185051 -51 27023103437574144;-\
    1397352442137 -46 27023103437570560;-153045610443809 -51 27023103437570112;48098213085533 \
    -51 27023103437570056;-40504505599035 -50 27023103437570049;-18926760384099011756403 -77 2\
    7023103437570048;41098622885651 -51 27023103433408512;-8374795907791 -48 27023103433379840\
    \x3b-28193510377483 -51 27023103433376256;40720613613391 -50 27023103433375808;10558237938\
    209 -50 27023103433375752;-36837068423893 -51 27023103433375745;-955480151861080615497 -7\
    7 27023103433375744;-46593007598053 -51 27023103429214208;74025079362469 -51 2702310342918\
    5536;-8560306407607 -50 27023103429181952;-108372472910565 -51 27023103429181504;-18141827\
    76277 -49 27023103429181448;17275258834027 -48 27023103429181441;15435818560377020423709 -\
    77 27023103429181440;16928120341577 -49 27023103427117056;-16958725321591 -50 270231034270\
    88384;-2284933884995 -51 27023103427084800;-30183356065809 -50 27023103427084352;-37356508\
    62729 -47 27023103427084296;299748919263209 -51 27023103427084289;6783286758073582550703 -\
    75 27023103427084288;-115351387073195 -51 27023103370493952;43187234861583 -51 27023103370\
    465280;17867770085029 -51 27023103370461696;30705631528351 -51 27023103370461248;-12284530\
    4259051 -51 27023103370461192;8947257014377 -49 27023103370461185;-584836456929679903221 -\
    72 27023103370461184;46833679987527 -50 27023103366299648;43263732482323 -51 2702310336626\
    7392;-42817577132117 -51 27023103366266944;23557952451531 -51 27023103366266888;-508064050\
    94777 -51 27023103366266881;3145815603747087224499 -77 27023103366266880;-5758334301817 -4\
    8 27023103362105344;44282382310749 -51 27023103362076672;-31270008398995 -50 2702310336207\
    3088;15698339018429 -49 27023103362072640;23621798204869 -49 27023103362072584;10822203216\
    7433 -51 27023103362072577;2785182415398197817093 -76 27023103362072576;-385994025095 -46 \
    27023103360008192;22888385187095 -51 27023103359979520;-153150516924011 -51 27023103359975\
    936;1080361842021 -48 27023103359975488;-89948945149297 -50 27023103359975432;657564356375\
    53 -51 27023103359975425;12015035292819881041629 -77 27023103359975424;31829912223875 -51 \
    27023103357911040;4648847655581 -50 27023103357878784;-20686299553191 -51 2702310335787833\
    6;7773357048185 -51 27023103357878280;1044595343105 -50 27023103357878273;8198329095182718\
    91515 -73 27023103357878272;4561234393483 -51 27023103303385088;64256695871925 -50 2702310\
    3303356416;-1331185807927 -51 27023103303352832;-42694060835783 -50 27023103303352384;1378\
    7060658885 -50 27023103303352328;-82496615479449 -51 27023103303352321;-312501099710841326\
    30741 -78 27023103303352320;866112342465 -49 27023103299190784;-4859947433365 -49 27023103\
    299162112;-1200199154323 -48 27023103299158528;439131737969 -51 27023103299158080;13981935\
    34121 -48 27023103299158024;71499280655519 -51 27023103299158017;-9496876718934247741773 -\
    78 27023103299158016;-31291004565697 -49 27023103294996480;128935261579481 -51 27023103294\
    967808;29153982983649 -51 27023103294964224;2541041817457 -51 27023103294963776;-210956558\
    30229 -51 27023103294963720;-9678709612717 -50 27023103294963713;6534784403412368754823 -7\
    8 27023103294963712;-1038696526757 -48 27023103292899328;74591418445719 -51 27023103292870\
    656;-68254543267937 -51 27023103292867072;-9916088303023 -48 27023103292866624;72747251399\
    761 -51 27023103292866568;16001971039017 -50 27023103292866561;22406611916349018380249 -7\
    8 27023103292866560;18833657692397 -51 27023103290802176;3357873126693 -48 270231032907735\
    04;-68630049183747 -51 27023103290769920;26623913719877 -51 27023103290769472;473333219437\
    75 -51 27023103290769416;88110110343135 -50 27023103290769409;7426392688915252947719 -78 2\
    7023103290769408;-68384525756843 -51 27023103288705024;3984936383555 -47 27023103288676352\
    \x3b1953438842991 -48 27023103288672768;13085143418719 -49 27023103288672320;600562592812\
    5 -51 27023103288672264;29988499356069 -51 27023103288672257;-814024446312957771185 -76 27\
    023103288672256;-22306873329093 -50 27023103169167360;8813870457075 -48 27023103169138688;\
    -4739356500713 -50 27023103169135104;-6725132100711 -50 27023103169134656;-23403792580553 \
    -50 27023103169134600;8087175802585 -50 27023103169134593;-726875841556744920495 -74 27023\
    103169134592;-48613534737907 -51 27023103164944384;-11342308351561 -51 27023103164940352;-\
    3737324767255 -50 27023103164940289;35514302761135 -50 27023103160750080;-50934529834385 -\
    51 27023103160746048;10291066404663 -49 27023103160745985;21650629841583 -50 2702310315868\
    1600;10090861087967 -51 27023103158652928;-70613352416107 -51 27023103158649344;-512902210\
    44459 -49 27023103158648896;5507512331245 -51 27023103158648840;-10440932311785 -50 270231\
    03158648833;12684062185953144084735 -77 27023103158648832;2958986980137 -48 27023103156584\
    448;23560907129979 -50 27023103156555776;-36597095785087 -51 27023103156552192;-6719050089\
    565 -48 27023103156551744;-1712263220805 -47 27023103156551688;66611734475865 -51 27023103\
    156551681;2769995580629075804733 -75 27023103156551680;-26651677898059 -50 270231031544872\
    96;47433630674995 -51 27023103154458624;-1123250867279 -51 27023103154455040;-589541170755\
    49 -51 27023103154454592;4785576288759 -48 27023103154454536;-33040555926553 -51 270231031\
    54454529;-336570346699943967125 -78 27023103154454528;687399070869 -47 27023103150264320;-\
    34008282949705 -50 27023103150260288;-17016113587513 -51 27023103150260225;-15640357503993\
    9 -51 27023101491445760;362420070304995 -51 27023101491413504;28581069312051 -48 270231014\
    91413000;-173113549696983 -51 27023101491412993;-36691162702283959307529 -77 2702310149141\
    2992;35976582633207 -51 27023101487251456;74536953422723 -51 27023101487222784;-2879141387\
    5949 -49 27023101487218752;-64156450932199 -51 27023101487218696;1546208305939 -48 2702310\
    1487218689;2199734105343854706081 -76 27023101487218688;-101184190160397 -49 2702310135303\
    3728;132771659518871 -51 27023101353005056;50729079917075 -50 27023101353001024;1951373398\
    62301 -50 27023101353000968;-88548709058385 -50 27023101353000961;-2950753860262453232087\
    1 -76 27023101353000960;-54534275249495 -51 27023101285924864;-87334561384669 -51 27023101\
    285896192;-233534155552561 -50 27023101285892608;106335880581907 -50 27023101285892160;440\
    759120913399 -51 27023101285892104;113592895825115 -49 27023101285892097;57086587647180209\
    628237 -77 27023101285892096;242160075610629 -51 27023101281730560;-379874501976233 -51 27\
    023101281698304;461720187921089 -51 27023101281697800;932319265677857 -51 2702310128169779\
    3;7956612818936751856887 -73 27023101281697792;-30859498669851 -49 27023101279633408;41613\
    542034391 -50 27023101279601152;26522468651747 -51 27023101279600648;30020194142861 -49 27\
    023101279600641;-5557164018061442165379 -77 27023101279600640;-42630307518737 -50 27023101\
    155901440;-132083501826861 -50 27023101155872768;233014734519381 -51 27023101155869184;809\
    606855698275 -51 27023101155868736;84129356669035 -50 27023101155868680;-48161865768325 -5\
    1 27023101155868673;32210995677415387647931 -76 27023101155868672;-680628105305237 -51 270\
    23101151707136;91707263838653 -50 27023101151678464;104310163151575 -51 27023101151674880;\
    121221575352525 -49 27023101151674432;-9139019750607 -51 27023101151674376;60792911121623 \
    -51 27023101151674369;-28008033418655803201601 -77 27023101151674368;-605116212331335 -51 \
    27023101147512832;-264716089060417 -50 27023101147484160;6295685254749 -48 270231011474805\
    76;617179835661929 -51 27023101147480128;371034676878025 -51 27023101147480072;56620533702\
    5361 -51 27023101147480065;90683370979727456491073 -77 27023101147480064;15497171814923 -5\
    0 27023101145415680;-322287820945879 -51 27023101145387008;-85809458382511 -50 27023101145\
    383424;493261972945729 -51 27023101145382976;132075528939569 -49 27023101145382920;5641601\
    1154007 -48 27023101145382913;34326353714253254698933 -76 27023101145382912;-3325514170500\
    45 -51 27023101143318528;-44789404857735 -50 27023101143286272;16827008667873 -45 27023101\
    143285768;189022806440995 -51 27023101143285761;40311454067317907539833 -77 27023101143285\
    760;-210145506447643 -51 27023101141221376;-43232697456541 -49 27023101141192704;564880268\
    51575 -51 27023101141189120;770249290283615 -51 27023101141188672;-4523866524981 -49 27023\
    101141188616;56063446957341 -50 27023101141188609;36208777202677137357615 -76 270231011411\
    88608;19291266668091 -51 27023090754027520;-33769098702281 -51 27023090753998848;471849993\
    76805 -51 27023090753994816;-35314153247865 -51 27023090753994760;-88415778061961 -51 2702\
    3090753994753;748464466180083403569 -74 27023090753994752;6272106977863 -48 27023090749833\
    216;-63427318822265 -51 27023090749804544;-14235106049043 -51 27023090749800512;7200816938\
    953 -51 27023090749800456;-56266136430309 -51 27023090749800449;6160127056537669624227 -7\
    6 27023090749800448;7128446373879 -51 27023090615615488;-59688026843711 -51 27023090615586\
    816;46257777890745 -51 27023090615582784;-29205707945713 -51 27023090615582728;24490639149\
    235 -51 27023090615582721;-15021966053689709751 -73 27023090615582720;-25855458084037 -50 \
    27023090552700928;-46087909824775 -50 27023090552672256;11221720597689 -50 270230905526682\
    24;16327265292995 -51 27023090552668168;-213364566376041 -51 27023090552668161;-5753428190\
    20863547017 -72 27023090552668160;-77853342628961 -51 27023090548506624;-97168529676293 -5\
    1 27023090548477952;-1708543285801 -47 27023090548473920;51012340129913 -51 27023090548473\
    864;14306989447627 -51 27023090548473857;-19583061317174006365077 -77 27023090548473856;17\
    969993216771 -50 27023090544312320;-9908420385655 -48 27023090544283648;-7381902784379 -5\
    1 27023090544279616;3179462715625 -47 27023090544279560;-68920334912237 -51 27023090544279\
    553;-2425618175164343054805 -76 27023090544279552;29242464616763 -51 27023090542215168;441\
    58376613977 -51 27023090542186496;-42055129763729 -51 27023090542182464;17165167048609 -5\
    0 27023090542182408;20044436993673 -49 27023090542182401;12391555231751744287785 -77 27023\
    090542182400;19456119132367 -49 27023090418483200;-13530724307125 -49 27023090418454528;-1\
    2517133774701 -49 27023090418450496;41013493839905 -50 27023090418450440;-53654052293765 -\
    50 27023090418450433;-1253915023823652709701 -75 27023090418450432;-68490839256953 -51 270\
    23090414288896;-12781584741281 -50 27023090414260224;-7322306827247 -47 27023090414256192;\
    17670848588679 -50 27023090414256136;10943508167617 -51 27023090414256129;-117306412528722\
    09748899 -77 27023090414256128;20492134168997 -50 27023090410094592;-37638605764225 -51 27\
    023090410065920;-24202964970899 -50 27023090410061888;1812088514303 -49 27023090410061832;\
    -5083124795489 -48 27023090410061825;-1254624634312956061155 -75 27023090410061824;-347545\
    3195281 -51 27023090407997440;-15877514085049 -50 27023090407968768;-53511937043391 -51 27\
    023090407964736;-131197063740511 -51 27023090407964680;-54616996954957 -51 270230904079646\
    73;600520569521450062485 -75 27023090407964672;-33153425865631 -51 27023090403803136;25588\
    429982961 -51 27023090403774464;258316044139 -45 27023090403770432;5254399022735 -49 27023\
    090403770376;34042237812009 -51 27023090403770369;122425046184529185825 -74 27023090403770\
    368;9735421899249 -51 27023090347180032;-2798874606271 -51 27023090347151360;427320615984\
    7 -50 27023090347147328;-7514571812663 -49 27023090347147272;-2574933854969 -50 2702309034\
    7147265;-625609201221092302851 -76 27023090347147264;13557930909743 -51 27023090340888576;\
    -1565433375527 -48 27023090340859904;-11452816348025 -51 27023090340855872;5253449448353 -\
    51 27023090340855816;4687431618387 -50 27023090340855809;-1213323710886195474111 -77 27023\
    090340855808;18992167786915 -51 27023090336694272;-316057150303 -46 27023090336665600;-218\
    615913459 -44 27023090336661568;10009810158801 -50 27023090336661512;-8011123563813 -49 27\
    023090336661505;-686847706717594131255 -77 27023090336661504;103360202020165 -51 270230902\
    84265472;-1934303479781 -45 27023090284236800;-54482363766127 -51 27023090284232768;-30902\
    197214097 -51 27023090284232712;67234932098735 -51 27023090284232705;-10270495929944863384\
    43 -76 27023090284232704;3435838072573 -47 27023090280071168;-8184739323821 -48 2702309028\
    0042496;-2431402910949 -46 27023090280038464;-16814388542581 -51 27023090280038408;2642337\
    0156347 -50 27023090280038401;1873269832465387337121 -78 27023090280038400;28763291746459 \
    -50 27023090275876864;-107916213983585 -51 27023090275848192;-40023578220351 -51 270230902\
    75844160;-10352560249197 -50 27023090275844104;-4629795824789 -51 27023090275844097;-60212\
    73669151245555821 -78 27023090275844096;-3779329087939 -49 27023090273779712;1800022290937\
    5 -50 27023090273751040;-20476634593255 -50 27023090273747008;26304768933581 -50 270230902\
    73746952;10640729326049 -51 27023090273746945;3413980829491301216417 -77 27023090273746944\
    \x3b-1611194354593 -47 27023090269585408;873984963451 -46 27023090269556736;3356542488920\
    7 -51 27023090269552704;-10158286430671 -50 27023090269552648;-4084778135443 -50 270230902\
    69552641;-2793723173388174593559 -77 27023090269552640;890146205445 -47 27023090267488256;\
    -4860169763141 -49 27023090267459584;-653487239821 -50 27023090267455552;4509092917353 -5\
    0 27023090267455496;104674279847 -49 27023090267455489;-2952724668141632277219 -77 2702309\
    0267455488;18075579929765 -51 27023090265391104;18620840483797 -51 27023090265362432;-4450\
    115755681 -51 27023090265358400;9654902384743 -51 27023090265358344;-44058265391029 -51 27\
    023090265358337;4525894326679464056843 -78 27023090265358336;-76937629830013 -49 270230862\
    57733632;-245577656232245 -50 27023086257704960;75899523880831 -50 27023086257701376;-7260\
    2718416101 -50 27023086257700928;29560792205559 -49 27023086257700872;-372290073643693 -5\
    0 27023086257700865;-29361943063818047227545 -76 27023086257700864;-4357586792359 -50 2702\
    3086253510656;31951199035205 -51 27023086253506624;-46726654000599 -51 27023086253506561;-\
    18229942105809663500271 -77 27023086253506560;41778534525561 -50 27023086247247872;-277285\
    644317191 -50 27023086247219200;-101593323686041 -50 27023086247215616;-135097738120749 -5\
    1 27023086247215168;61241596554893 -49 27023086247215112;-328866151342701 -51 270230862472\
    15105;-96449726503879342503 -70 27023086247215104;119634903834805 -51 27023086123515904;-5\
    90710909446383 -51 27023086123487232;-344271171118639 -50 27023086123483200;38986064671662\
    3 -51 27023086123483144;-179632226119851 -50 27023086123483137;-35029501178418412481907 -7\
    6 27023086123483136;-33313666666513 -47 27023086119321600;58650597215103 -50 2702308611929\
    2928;-455263856434329 -51 27023086119289344;153127267554927 -50 27023086119288896;-5651380\
    5248371 -48 27023086119288840;39631095996399 -51 27023086119288833;-190335309307084740080\
    1 -77 27023086119288832;-63580862706499 -51 27023086115098624;-415556323179043 -50 2702308\
    6115094592;-8678571013987 -50 27023086115094529;-31185681995598909591267 -76 2702308611509\
    4528;-124855633446789 -50 27023086113030144;-266949404259687 -51 27023086113001472;1416384\
    40428821 -50 27023086112997888;-468190616435499 -51 27023086112997440;7230338865901 -46 27\
    023086112997384;-445408132107519 -51 27023086112997377;-43751313640373207895663 -77 270230\
    86112997376;-77096491293507 -50 27023086108835840;-1297846267313 -51 27023086108807168;-42\
    472530438629 -48 27023086108803136;64767788974421 -50 27023086108803080;-5773213798327 -4\
    9 27023086108803073;-16845279682392067080447 -77 27023086108803072;-256278530645001 -51 27\
    023085989269504;-8465728287429 -49 27023085989265472;4306839662671 -47 27023085989265409;-\
    276420791573380124829 -71 27023085989265408;5126699346443 -46 27023085978812416;-974672479\
    78273 -51 27023085978783744;-9888936561053 -50 27023085978780160;-281404188345889 -51 2702\
    3085978779712;48287215928949 -48 27023085978779656;-696269264508091 -51 27023085978779649;\
    -1597806821295873883877 -73 27023085978779648;-645021256297163 -51 27023085974618112;22803\
    2746954097 -51 27023085974589440;-100396357854365 -50 27023085974585856;-71748815873257 -5\
    1 27023085974585408;135225238859819 -51 27023085974585352;-128427482028673 -50 27023085974\
    585345;-28318928605949194770049 -76 27023085974585344;2614162820739 -46 27023085970395136;\
    -47727679572451 -50 27023085970391104;-31118735644923 -51 27023085970391041;-7898695099684\
    989623417 -77 27023085970391040;-4261138055315 -49 27023039214387208;-18530798376549 -51 2\
    7023039214387201;-3552761247383 -51 27023039008866368;7679255267771 -49 27023039008866312;\
    -1226421586955 -49 27023039008866305;7947342161663 -50 27023039002574856"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "7725754235421 -5\
    0 27023039002574849;-2421912580719 -50 27023038744629248;11688288950591 -51 27023038744625\
    216;14945244467817 -51 27023038744625160;14023128417017 -51 27023038744625153;-20764443103\
    609 -51 27023038740434944;-4399674511545 -50 27023038740430912;-19155740143909 -51 2702303\
    8740430849;630077671145 -50 27023038734143488;5867920616819 -49 27023038734139456;-4061226\
    063805 -49 27023038734139400;5103597863667 -50 27023038734139393;-1465412064279 -49 270230\
    38732042304;4744659205301 -51 27023038732042248;6046766085181 -49 27023038732042241;-31250\
    94944841 -49 27023038727848448;-1268214390195 -48 27023038727847944;186148386213 -50 27023\
    038727847937;-4451128129597 -50 27023038725754880;-16201996136499 -50 27023038725750848;-4\
    827461397817 -49 27023038725750785;37227976571709 -51 27023022034550784;-22087676326885 -5\
    1 27023022034522112;-5998738639467 -50 27023022034518080;6354640192121 -51 270230220345180\
    24;-27288953487295 -50 27023022034518017;409299152859628994781 -77 27023022034518016;10087\
    235616225 -49 27023022030356480;-12253577202921 -49 27023022030327808;14422998354031 -51 2\
    7023022030323776;-78540946538121 -51 27023022030323720;42927784695595 -50 2702302203032371\
    3;-5471537408317101818697 -77 27023022030323712;7413081073329 -51 27023021833224192;574486\
    1337501 -51 27023021833195520;16866682446237 -51 27023021833191488;39477320507155 -51 2702\
    3021833191432;2953544188377 -51 27023021833191425;-928903446907940015421 -77 2702302183319\
    1424;5330964166647 -50 27023021829029888;-22317488785541 -50 27023021829001216;-1060252241\
    4103 -48 27023021828997184;-27013827290899 -50 27023021828997128;-172370881563793 -51 2702\
    3021828997121;3613587538219939445529 -76 27023021828997120;-43607703523197 -50 27023021822\
    738432;14039629471237 -51 27023021822709760;-25229222110477 -50 27023021822705728;17999596\
    97789 -47 27023021822705672;690650353365 -51 27023021822705665;5378326720779260440647 -77 \
    27023021822705664;12394175471817 -51 27023021631897600;-90783321489217 -51 270230216318689\
    28;-18116315780075 -51 27023021631865344;-5998200295689 -50 27023021631864840;-25996873007\
    77 -49 27023021631864833;-1757826440421265457607 -75 27023021631864832;2377000623561 -49 2\
    7023021627703296;-49254327103005 -51 27023021627674624;24297346060677 -50 2702302162767104\
    0;112325270683619 -51 27023021627670592;-202670628415049 -51 27023021627670536;-1520468211\
    19251 -51 27023021627670529;447453413508346031241 -75 27023021627670528;19732249380581 -5\
    1 27023021621411840;65515991599501 -51 27023021621383168;-240271278507041 -51 270230216213\
    79584;-142065958562873 -51 27023021621379136;79786727136417 -50 27023021621379080;-1268183\
    50837705 -51 27023021621379073"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength0 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem blockPageLength1 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice001.rows.length = 512
    := by decide +kernel
private theorem blockPageLength2 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice002.rows.length = 512
    := by decide +kernel
private theorem blockPageLength3 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice003.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1683).take 272) =
      (EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice003.rows.drop
        147).take 272 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 147 272
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows
  exact PrefixCheckMain.finish h

private theorem blockPageLength4 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem blockPageLength5 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice001.rows.length = 512
    := by decide +kernel
private theorem blockPageLength6 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice002.rows.length = 512
    := by decide +kernel
private theorem blockPageLength7 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice003.rows.length = 512
    := by decide +kernel
private theorem blockPageLength8 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice004.rows.length = 512
    := by decide +kernel
private theorem blockPageLength9 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice005.rows.length = 512
    := by decide +kernel
private theorem blockPageLength10 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice006.rows.length = 512
    := by decide +kernel
private theorem blockPageLength11 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice007.rows.length = 512
    := by decide +kernel
private theorem blockPageLength12 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice008.rows.length = 512
    := by decide +kernel
private theorem blockPageLength13 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice009.rows.length = 512
    := by decide +kernel
private theorem blockPageLength14 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice010.rows.length = 512
    := by decide +kernel
private theorem blockPageLength15 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.rows.length = 512
    := by decide +kernel
private theorem blockPageLength16 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.rows.length = 512
    := by decide +kernel
private theorem blockPageLength17 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows.length = 512
    := by decide +kernel
private theorem blockPageLength18 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows.length = 512
    := by decide +kernel
private theorem blockPageLength19 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows.length = 512
    := by decide +kernel
private theorem blockPageLength20 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows.length = 512
    := by decide +kernel
private theorem blockPageLength21 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows.length = 512
    := by decide +kernel
private theorem blockPageLength22 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows.length = 512
    := by decide +kernel
private theorem blockPageLength23 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows.length = 512
    := by decide +kernel
private theorem blockPageLength24 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows.length = 512
    := by decide +kernel
private theorem blockPageLength25 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows.length = 512
    := by decide +kernel
private theorem blockPageLength26 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows.length = 512
    := by decide +kernel
private theorem blockPageLength27 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice023.rows.length = 512
    := by decide +kernel
private theorem blockPageLength28 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice024.rows.length = 512
    := by decide +kernel
private theorem blockPageLength29 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows.length = 512
    := by decide +kernel
private theorem blockPageLength30 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows.length = 512
    := by decide +kernel
private theorem blockWindow1 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 13063).take 455) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows).drop
        263).take 455 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 263 455 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength4
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength29
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength30 (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 727
    (certificateNumeral% "108555076500586930547412023105954058171895156817461665415555550738209\
    5631868938857195178713317337434079491152839159343869981034558371719613884174394743853292\
    7840083552536279040572819502125725566220412582384728270486704182805755908682794387248758\
    5810728153816304122851504535815463309718285707447540419216970069")
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1683).take 272)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 13063).take 455) = rows := by
  rw [blockWindow0, blockWindow1]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-2680068878216817637641 -76 270230216\
    21379072;27054984776917 -51 27023021617217536;-6307635182877 -49 27023021617188864;-176992\
    138715007 -51 27023021617184832;4540989502751 -50 27023021617184776;-19556547727905 -49 27\
    023021617184769;-4994709542375008904175 -76 27023021617184768;6899006800189 -51 2702302161\
    5120384;-95425557002121 -51 27023021615091712;-42428977054621 -51 27023021615088128;896712\
    3298901 -48 27023021615087624;-9844230532343 -49 27023021615087617;-743294471480380687440\
    3 -77 27023021615087616;11447223297591 -50 27023021564788736;-302214882299 -51 27023021564\
    760064;9417770567247 -51 27023021564756032;2096671747867 -50 27023021564755976;16915099408\
    463 -51 27023021564755969;-1167139842602558391033 -76 27023021564755968;58602319572611 -5\
    0 27023021560594432;801193136543 -46 27023021560565760;-4599782955741 -50 2702302156056172\
    8;27920309267783 -50 27023021560561672;-230331482371647 -51 27023021560561665;-14048298776\
    75930419027 -78 27023021560561664;-16229931744637 -49 27023021554302976;25317491946401 -5\
    0 27023021554274304;-31206133753893 -51 27023021554270272;39916047638411 -51 2702302155427\
    0216;9750931722771 -51 27023021554270209;4998180408363477969275 -78 27023021554270208;6127\
    0477038235 -50 27023021548011520;-50932746932123 -51 27023021547982848;-32025466354051 -5\
    0 27023021547979264;-35176690806613 -51 27023021547978816;-40756355625055 -51 270230215479\
    78760;42622700910873 -50 27023021547978753;-6959487702774149711679 -76 27023021547978752;2\
    3957643042183 -51 27023021545914368;-7598840221223 -51 27023021545885696;-120499892080747 \
    -51 27023021545881664;8455414261291 -51 27023021545881608;22123004060041 -51 2702302154588\
    1601;2705285466928899680131 -78 27023021545881600;137517004151051 -51 27023013444616192;-1\
    23194806968725 -51 27023013444583936;43392988937755 -48 27023013444583432;-30848167527665 \
    -49 27023013444583425;1550516052686662382139 -74 27023013444583424;3234227782385 -48 27023\
    013440421888;7452360351961 -49 27023013440393216;21677068314925 -49 27023013440389632;-193\
    2067511479 -50 27023013440389128;-12591074204803 -50 27023013440389121;6174948606500384957\
    61 -75 27023013440389120;-83663320629875 -51 27023013239095296;3594009775421 -47 270230132\
    39066624;67521685129773 -50 27023013239063040;7916765298861 -51 27023013239062592;59986385\
    984371 -51 27023013239062536;-7390599228863 -49 27023013239062529;-1791193932669037856969\
    1 -77 27023013239062528;-97336935545069 -51 27023013232803840;71089757412437 -50 270230132\
    32771584;17583343095095 -51 27023013232771080;-96699610426933 -51 27023013232771073;-13751\
    576511636549080859 -77 27023013232771072;-17341200695299 -51 27023012974854144;24321612495\
    941 -49 27023012974825472;89911685630003 -51 27023012974821888;-7962857728699 -48 27023012\
    974821440;-14510225603343 -51 27023012974821384;-25127637538453 -51 27023012974821377;3786\
    366092642557329501 -76 27023012974821376;-35503101340337 -50 27023012970659840;89725736384\
    97 -46 27023012970631168;-100972864682947 -50 27023012970627584;-29251470609833 -51 270230\
    12970627136;-47990691337593 -50 27023012970627080;102917062253525 -50 27023012970627073;-2\
    7126229088101614159913 -77 27023012970627072;3451335943205 -50 27023012964368384;472802312\
    93311 -51 27023012964339712;-51227374054999 -50 27023012964336128;150489510592343 -51 2702\
    3012964335680;-36290431868421 -49 27023012964335624;235753472201921 -51 27023012964335617;\
    -6863001842309534840341 -77 27023012964335616;11026343860575 -47 27023012958076928;4597249\
    686011 -45 27023012958044672;44314227167805 -51 27023012958044168;-17497557705659 -50 2702\
    3012958044161;2167367381224752634427 -76 27023012958044160;17731017358613 -49 270230129559\
    79776;13878737620047 -49 27023012955951104;34779477179711 -49 27023012955947520;5303476157\
    4387 -51 27023012955947072;14275951303847 -51 27023012955947016;-34750492293237 -51 270230\
    12955947009;-52480724523736085444231 -78 27023012955947008;33941098691141 -52 270229703544\
    05376;54729980949031 -51 27022970354401281;8502965163855 -51 27022970218086912;-7132889342\
    251 -51 27022970218086408;-12175829149891 -51 27022970218086401;3321640369589 -50 27022970\
    215989312;-1316636712515 -51 27022970215989249;38802836347633 -51 27022970213892160;363911\
    34872973 -51 27022970213892104;29251111905699 -50 27022970213892097;-8051430547013 -51 270\
    22970025148480;12542084031269 -51 27022970025148417;6175086573503 -51 27022970016763904;-1\
    0457884435971 -51 27022970016759809;8832759770177 -50 27022970012569600;-1292712163023 -4\
    9 27022970012565568;5209209086815 -49 27022970012565512;64754444203401 -51 270229700125655\
    05;-869344730163 -50 27022970008371712;30350119784743 -52 27022970008371264;9818540714404\
    9 -52 27022970008371201;32494265547327 -52 27022970006278144;97595832400739 -52 2702297000\
    6274049;6299782593749 -50 27022961837899776;29662767424217 -51 27022961837867520;-27987303\
    09267 -49 27022961837867072;40784596547869 -51 27022961837867009;106771906868040355305 -7\
    5 27022961837867008;-225981092921 -50 27022961831608320;9666915250147 -51 2702296183157964\
    8;-8280561149733 -50 27022961831575616;15509823971989 -51 27022961831575553;81069183681966\
    313197 -77 27022961831575552;-416414099563 -49 27022961764499456;-4229585853907 -51 270229\
    61764470784;-3121433631837 -48 27022961764466752;66312158284623 -51 27022961764466689;-166\
    818269865300737229 -77 27022961764466688;109980625627051 -51 27022961630281728;-8568463120\
    7265 -51 27022961630253056;-20900700562205 -49 27022961630249472;58427932808681 -51 270229\
    61630249024;-189430111094197 -51 27022961630248968;-43578448666771 -50 27022961630248961;-\
    17377567302631142784177 -77 27022961630248960;10802563655475 -51 27022961628184576;2096499\
    4441267 -51 27022961628152320;16901984432507 -51 27022961628151872;-10456776873525 -49 270\
    22961628151816;-24602485573211 -51 27022961628151809;-18896752490648511297 -75 27022961628\
    151808;-17757482921427 -51 27022961626087424;-19397668015693 -50 27022961626055168;-308456\
    4527529 -49 27022961626054720;-28021397164209 -50 27022961626054657;561775680524610594861 \
    -76 27022961626054656;-37982858957077 -51 27022961623990272;2923054844977 -51 270229616239\
    58016;13475145082723 -50 27022961623957568;3317513844853 -50 27022961623957512;-4546798153\
    11 -46 27022961623957505;2710046513404598419779 -77 27022961623957504;49408261816945 -51 2\
    7022961435246592;-33253923187685 -51 27022961435217920;20989484546545 -51 2702296143521433\
    6;1349346944229 -51 27022961435213888;56323655069383 -51 27022961435213825;-43938999138225\
    39171665 -76 27022961435213824;4948208197727 -51 27022961428955136;-51448586918153 -51 270\
    22961428926464;-10330014108161 -51 27022961428922432;-1522946465669 -51 27022961428922369;\
    15256845908308702125 -71 27022961428922368;1754997061761 -48 27022961426857984;-3384566295\
    09 -46 27022961426829312;-1407297874265 -50 27022961426825280;-19193567719305 -50 27022961\
    426825217;-3725339859738982028281 -78 27022961426825216;-6793306165459 -50 270229614226636\
    80;-60279813274273 -51 27022961422635008;-1113290825371 -48 27022961422631424;209095094189\
    63 -50 27022961422630976;-128015282913275 -51 27022961422630920;-5571999122489 -47 2702296\
    1422630913;1307261350833847963447 -77 27022961422630912;22623478087227 -51 270229614184693\
    76;-1808480549239 -51 27022961418437120;1440586247995 -50 27022961418436672;7748745716309 \
    -51 27022961418436609;-1006708965780048023319 -78 27022961418436608;7096838228101 -50 2702\
    2961416372224;-55618394931163 -51 27022961416343552;-4346289636207 -49 27022961416339520;6\
    481076465159 -50 27022961416339457;228361961139529235697 -74 27022961416339456;-8415190340\
    633 -51 27022957475823616;30197511673243 -51 27022957475794944;-46097085169189 -51 2702295\
    7475791360;6907065482571 -48 27022957475790849;-1792654733248147436031 -76 270229574757908\
    48;-50063402418081 -51 27022957469532160;12304054959917 -48 27022957469503488;-16297817155\
    6629 -51 27022957469499456;539285732326347 -52 27022957469499393;-1912099576723882687323 -\
    75 27022957469499392;-57108624098687 -51 27022957467435008;34118859201903 -51 270229574674\
    06336;-61150993430569 -50 27022957467402752;474722944399 -44 27022957467402241;-4666650902\
    423889045303 -77 27022957467402240;102365992609629 -51 27022957341605888;3378149715957 -5\
    0 27022957341577216;-1789830235759 -50 27022957341573184;-62042605027345 -51 2702295734157\
    3128;-17871033800835 -51 27022957341573121;4414686244937259154227 -77 27022957341573120;45\
    584401496979 -49 27022957333217280;268488106713397 -51 27022957333188608;-39727730354279 -\
    51 27022957333185024;42675126546155 -51 27022957333184576;-182350918156479 -50 27022957333\
    184520;-164493764401217 -50 27022957333184513;21320080164660692201787 -76 2702295733318451\
    2;-80786106699287 -51 27022957331120128;69365267795987 -51 27022957331091456;-189600685422\
    13 -51 27022957331087424;2770385058109 -50 27022957331087361;-1081257339138504077277 -75 2\
    7022957331087360;-15224271347523 -49 27022957329022976;190834957136743 -51 270229573289943\
    04;76383494298863 -51 27022957328990272;195861591352455 -51 27022957328990216;991959085157\
    5 -50 27022957328990209;226058625121751875089 -77 27022957328990208;102232683965 -44 27022\
    957140279296;4579837089199 -49 27022957140250624;-3393111381601 -51 27022957140246592;-158\
    5067120899 -51 27022957140246529;-2017758593226288527789 -76 27022957140246528;36041005451\
    755 -50 27022957131890688;63680300558037 -50 27022957131862016;-18427962834993 -50 2702295\
    7131858432;7807721915785 -51 27022957131857984;-21008487409365 -51 27022957131857921;-1183\
    8849198263536460021 -77 27022957131857920;754830683937 -45 27022957127696384;8301884068239\
    9 -51 27022957127667712;20934075055831 -50 27022957127663680;-109026844941191 -51 27022957\
    127663624;-44913114948299 -50 27022957127663617;-5965911298139693689735 -77 27022957127663\
    616;90235013065491 -51 27022957121404928;98285733165073 -52 27022957121376256;453397238217\
    5 -51 27022957121372224;35160736128269 -50 27022957121372161;-960838626616803331489 -75 27\
    022957121372160;23139478086669 -50 27022695208058944;-59325052455987 -51 27022695208058881\
    \x3b-6882601396657 -51 27022695205962240;4483888609839 -51 27022695205961729;6194942005946\
    7 -51 27022695199670336;-1518613289843 -46 27022695199670273;-8006914977943 -50 2702269519\
    7573632;11947526517767 -50 27022695197573121;-2028149378289 -49 27022695130464768;-2887245\
    535727 -51 27022695130464257;9421102880587 -51 27022693060575296;-60198092321139 -50 27022\
    693060575233;-25533094753091 -50 27022693058478592;8087020793195 -50 27022693058478081;182\
    13922721801 -51 27022693052186688;-81078685793847 -51 27022693052186625;-6193061380559 -4\
    9 27022693050089984;36722603680089 -51 27022693050089473;-16131810022389 -50 2702214565147\
    4944;-81553705960005 -51 27022145651474440;-19674425226935 -51 27022145651474433;363748430\
    5001 -51 27022145649377288;-75622924215 -51 27022145649377281;13780497423613 -51 270221454\
    52245504;14836469746995 -50 27022145452245056;20347533481489 -50 27022145452245000;7533501\
    652545 -49 27022145452244993;-18251308611075 -51 27022145450148352;4658937141427 -51 27022\
    145450147848;-32110137963357 -51 27022145450147841;41980529028051 -51 27022145448051200;-6\
    0902476661557 -51 27022145448050696;2386643289965 -50 27022145448050689;6229401515053 -49 \
    27022145443856448;6893814247625 -51 27022145443856392;8552286178557 -50 27022145443856385;\
    -408032722991 -49 27022145441759744;621074726921 -47 27022145441759240;-8469490682837 -50 \
    27022145441759233;-29854968439861 -51 27022145380941832;-10245386226057 -50 27022145380941\
    825;-3507630473163 -48 27022145374650880;14105374392433 -50 27022145374650376;264890279318\
    75 -51 27022145374650369;-4928688074847 -46 27022143503991296;-179526060416455 -50 2702214\
    3503990792;-8006691540347 -51 27022143503990785;-25268308621177 -50 27022143501893640;-283\
    96001766567 -51 27022143501893633;-75262205616705 -50 27022143304761856;187339238506735 -5\
    1 27022143304761408;112715333096707 -49 27022143304761352;-1097638678419 -49 2702214330476\
    1345;-255567068026903 -51 27022143302664704;-35661853021337 -49 27022143302664200;42045366\
    30185 -51 27022143302664193;23951747329651 -51 27022143300567552;-89977136585627 -51 27022\
    143300567048;-70456801168861 -51 27022143300567041;-36942712435481 -51 27022143296372800;1\
    8187816440127 -48 27022143296372744;40481746949287 -51 27022143296372737;-30681470542847 -\
    50 27022143294276096;41710526813549 -50 27022143294275592;-33360025429151 -51 270221432942\
    75585;33941098691141 -52 27021870842777600;54729980949031 -51 27021870842773505;8502965163\
    855 -51 27021870706462720;-6267459855321 -50 27021870706459136;1154150841185 -47 270218707\
    06458688;-14476508205243 -51 27021870706458632;18347324161669 -49 27021870706458625;332164\
    0369589 -50 27021870704365568;-10738080261827 -51 27021870704361536;1117695335127 -47 2702\
    1870704361473;38802836347633 -51 27021870702268416;-9431117259731 -49 27021870702264384;17\
    507033103727 -49 27021870702264328;65060803839781 -51 27021870702264321;-8051430547013 -5\
    1 27021870574342144;-21211194841321 -51 27021870574338560;-13355013008359 -51 270218705743\
    38112;-5875512761771 -50 27021870574338049;-21634614026025 -51 27021870572241408;437621328\
    97 -49 27021870572240960;-26382340327321 -50 27021870572240897;-1292712163023 -49 27021870\
    568050688;-50111255183773 -51 27021870568047104;34515830681273 -51 27021870568046656;13361\
    62795135 -48 27021870568046600;23553387471229 -50 27021870568046593;30350119784743 -52 270\
    21870565953536;47255179376045 -51 27021870565949504;102054898193049 -52 27021870565949441;\
    -43279738755 -49 27021870563852800;-6978928702399 -50 27021870563852352;-25304989379519 -5\
    1 27021870563852289;6175086573503 -51 27021870505136128;-10457884435971 -51 27021870505132\
    033;8832759770177 -50 27021870500941824;13916244235329 -51 27021870500937792;-192478940419\
    85 -51 27021870500937736;69394914840725 -51 27021870500937729;-869344730163 -50 2702187049\
    6747520;-13641303720011 -50 27021870496743936;261154679351 -47 27021870496743488;379128367\
    0345 -48 27021870496743425;32494265547327 -52 27021870494650368;97595832400739 -52 2702187\
    0494646273;2632369254438197164677 -75 27021868695322624;340002398294669030591 -76 27021868\
    695293952;-1415767292356477709537 -75 27021868695289920;5606273420987355357251 -76 2702186\
    8695289857;163202329094953936066700160285 -103 27021868695289856;118030181995560056091 -7\
    5 27021868693225472;-3302415225980545452105 -77 27021868693196800;-796518167455138792157 -\
    77 27021868693193216;-1094175318261372630883 -76 27021868693192705;67460557054751950194606\
    7585209 -103 27021868693192704;-239718899086478807339 -77 27021868559007744;82847602823217\
    37869967 -75 27021868558979072;19694642484637676661865 -77 27021868558975488;2325334537665\
    15802791 -73 27021868558975040;-5906139803613396854905 -75 27021868558974984;2244143116904\
    581529807 -77 27021868558974977;-4552318307763829719134543511441 -103 27021868558974976;-1\
    292462569290129675275 -77 27021868556910592;4507266077601693516241 -77 27021868556881920;2\
    010632061932160734239 -75 27021868556877888;19982415639317328931955 -77 27021868556877825;\
    28513706194755264305612278125 -100 27021868556877824;4649613029414984539743 -77 2702186855\
    4813440;-11383556280123428192931 -77 27021868554784768;3033471487770708903035 -76 27021868\
    554780736;3146133600142078643247 -76 27021868554780680;4138683219680961718393 -76 27021868\
    554780673;-163318657856106036058848361197 -102 27021868554780672;3126361134626019825275 -7\
    5 27021868426887168;-93109481100770902369 -76 27021868426858496;-4346719550238454926615 -7\
    5 27021868426854912;-46026127322473540745 -69 27021868426854464;-18227999243618922772199 -\
    77 27021868426854401;-1798986946244258355178038929709 -104 27021868426854400;-156096932692\
    5133578005 -77 27021868424790016;-3481590615107311712045 -76 27021868424761344;-1867183410\
    1020010896501 -77 27021868424757760;-79410726835869 -50 27021868424757312;1963125913088463\
    390665 -76 27021868424757249;215305312890674472845455538257 -103 27021868424757248;1455802\
    170899913698299 -75 27021868420595712;133470343437946794589 -74 27021868420567040;87162834\
    21363317697901 -76 27021868420563456;-5495874884965379150467 -75 27021868420563008;-207774\
    50181778691545005 -77 27021868420562952;-3287999897181019242025 -77 27021868420562945;2606\
    403940376265509922139244845 -104 27021868420562944;1628514535866823132255 -76 270218684184\
    98560;335784083227686125783 -77 27021868418469888;-4663354095449664161407 -77 270218684184\
    65856;1263476087547486679 -69 27021868418465793;-888772781230778811146226511337 -104 27021\
    868418465792;-2630359625287738389033 -77 27021868416401408;-174435192384638500923 -75 2702\
    1868416372736;175657366751223329761 -75 27021868416369152;46698449947009 -51 2702186841636\
    8704;353156849385531432579 -75 27021868416368641;-4529740206661626808609383529 -98 2702186\
    8416368640;38375416061641 -51 27021862319980544;-34743706872069 -51 27021862319951872;1015\
    2856900799 -48 27021862319947840;-112552317618525 -51 27021862319947777;100282846826734767\
    1677 -74 27021862319947776;3627924957685 -50 27021862252871680;5861225282307 -51 270218622\
    52843008;-1195061871763 -47 27021862252838976;88369062520421 -51 27021862252838913;-235440\
    925771143829191 -77 27021862252838912;-2074015679459 -51 27021862118653952;-18786557437382\
    5 -51 27021862118625280;112379734002261 -51 27021862118621248"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "70625526942389 -51 270218621\
    18621192;44897219170719 -50 27021862118621185;-2692057707455566514883 -74 2702186211862118\
    4;60113774779773 -51 27021862116556800;-14355451072777 -51 27021862116528128;1002515132321\
    3 -49 27021862116524096;-338728925947 -43 27021862116524040;-35863980963355 -51 2702186211\
    6524033;-6816311073876432244935 -77 27021862116524032;-4998934468611 -50 27021862114459648\
    \x3b-24498302074565 -50 27021862114430976;-60586861733 -41 27021862114426944;2198996213595\
    9 -49 27021862114426881;-5178161265874223685513 -77 27021862114426880;-54405644389363 -51 \
    27021862112362496;-8903793550397 -49 27021862112333824;47741829919379 -51 2702186211232979\
    2;16503188857767 -49 27021862112329736;-2282359756231 -50 27021862112329729;-6315660875982\
    34031061 -76 27021862112329728;1502135909809 -48 27021861984436224;5134802734261 -51 27021\
    861984407552;-1874972933389 -51 27021861984403520;4555618549107 -50 27021861984403457;-398\
    8504504840218861771 -77 27021861984403456;58779284053065 -51 27021861978144768;-6385041770\
    797 -49 27021861978116096;4190597142543 -50 27021861978112064;6000685047 -49 2702186197811\
    2008;-6139945163591 -50 27021861978112001;508033448108863717677 -77 27021861978112000;-722\
    1553687639 -49 27021861917327360;-81977411498417 -51 27021861917298688;7473303054415 -51 2\
    7021861917294656;10154892338593 -50 27021861917294593;4942539637804547847635 -78 270218619\
    17294592;20386069550311 -50 27021861915230208;-15040950598671 -50 27021861915201536;-92635\
    92085301 -51 27021861915197504;-39451485656089 -51 27021861915197441;-67870271561210037184\
    19 -78 27021861915197440;-7694786454747 -50 27021861911035904;-21283130569073 -49 27021861\
    911007232;12906936330031 -50 27021861911003200;-34283471420501 -51 27021861911003144;-1335\
    4121060171 -50 27021861911003137;435719964016450554959 -76 27021861911003136;945510858553\
    3 -50 27021861906841600;4443578247857 -51 27021861906812928;6546865702213 -51 270218619068\
    08896;-620851553269 -45 27021861906808833;-2637092805512829873717 -78 27021861906808832;55\
    67721538995 -51 27021861904744448;-15862840036433 -50 27021861904715776;-1166089439833 -5\
    1 27021861904711744;10351147331351 -51 27021861904711681;-175900229397727743345 -77 270218\
    61904711680;5715782637963 -49 27021860105388032;59431239657361 -50 27021860105359360;33106\
    641814499 -51 27021860105355776;-1011248832123 -49 27021860105355265;-52378028660017019627\
    85 -77 27021860105355264;-8127608233289 -49 27021860103290880;-3841983837431 -47 270218601\
    03262208;235726635535 -46 27021860103258624;20257963790003 -50 27021860103258113;-27144140\
    60587472939787 -76 27021860103258112;8735949449599 -48 27021859971170304;-78267909102223 -\
    51 27021859971141632;-81495231049365 -51 27021859971138048;132231110832517 -51 27021859971\
    137544;108232774812479 -51 27021859971137537;326952697990251877089 -76 27021859971137536;3\
    110238559769 -49 27021859969073152;-106866912806189 -51 27021859969044480;58905805008745 -\
    51 27021859969040896"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength31 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice004.rows.length = 512
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1955).take 272) =
      ((EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice004.rows).drop
        419).take 272 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 419 272 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength3
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.blockPageLength31 (by decide))
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows
  exact PrefixCheckMain.finish h

private theorem blockPageLength32 :
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows.length = 297
    := by decide +kernel
private theorem blockWindow1 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 13518).take 378) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows).drop
        206).take 378 := by
  have h := PrefixCheckMain.two 206 378 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength4
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength30
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.blockPageLength32 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 650
    (certificateNumeral% "979716921401883154556145575658970929213096949211237590756025035864114\
    4658564737924044089305708518006224110084913232804675556390083696880737388778661447637768\
    4108034851367758873353924075409980789722607063426757672387658590322110492336286959338021\
    499039202690152269941212122000508076319418701470117")
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 1955).take 272)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 13518).take 378) = rows := by
  rw [blockWindow0, blockWindow1]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "19146431517949 -50 27021859969040392;\
    -15133147474657 -49 27021859969040385;28658754958379190666021 -77 27021859969040384;-17001\
    949015397 -50 27021859966976000;27700157179355 -49 27021859966947328;-32842014880383 -51 2\
    7021859966943744;-97740171993985 -51 27021859966943233;-14232206828821682745135 -77 270218\
    59966943232;5200506267339 -49 27021859964878848;6446434405495 -48 27021859964850176;509796\
    7553793 -51 27021859964846592;-117913978495943 -51 27021859964846088;-4982321852043 -47 27\
    021859964846081;-10649258059419696174003 -77 27021859964846080;-2269213929083 -49 27021859\
    836952576;-2450654295085 -51 27021859836923904;6608436015217 -50 27021859836920320;3193082\
    302037 -48 27021859836919809;1286009500419835355515 -77 27021859836919808;16636218320915 -\
    50 27021859834855424;4787266651989 -49 27021859834826752;32685052100253 -51 27021859834823\
    168;-13473310762315 -49 27021859834822657;13984126773889479032885 -78 27021859834822656;26\
    331077971289 -50 27021859830661120;107650903244591 -51 27021859830632448;-185926578112867 \
    -51 27021859830628864;-34316053362865 -49 27021859830628360;-11544228927111 -48 2702185983\
    0628353;-61823652893256161322463 -78 27021859830628352;47774402213115 -50 2702185982646681\
    6;-598201255983 -51 27021859826438144;-41762615747989 -51 27021859826434560;270378108495 -\
    46 27021859826434049;-3206811534370700734381 -77 27021859826434048;4204830930692863856151 \
    -75 27021857821560832;-916452989132753781975 -74 27021857821556744;388607726330895185323 -\
    75 27021857821556737;511150117059395984389613958291 -101 27021857821556736;721141532885239\
    6440283 -77 27021857819492352;3734778571582039532467 -77 27021857819463680;204171778515184\
    6166009 -74 27021857819459648;2587415445096112078157 -77 27021857819459585;171561141817616\
    958976609873287 -101 27021857819459584;-2176779684170861930315 -75 27021857817395200;14666\
    191553980032002803 -77 27021857817366528;-4265651802111962854193 -75 27021857817362496;114\
    37491886869007734025 -76 27021857817362440;2518788351590441787855 -76 27021857817362433;43\
    8459821215188538399950576897 -103 27021857817362432;8702752732189728635091 -76 27021857616\
    068608;1614457514545211684959 -75 27021857616039936;-2435939737017272381301 -76 2702185761\
    6035904;3042246338140987775663 -77 27021857616035848;614206731012205422583 -76 27021857616\
    035841;1217875939601464065409257232427 -103 27021857616035840;3535662498264380621481 -76 2\
    7021857609748480;1267984135173019228857 -75 27021857609744385;-233368273466202045467411305\
    957 -103 27021857609744384;-12011988259809 -51 27021733200396800;12330806363943 -51 270217\
    33200396352;3892251203947 -48 27021733200396289;14595393779201 -50 27021733196202496;28184\
    459369877 -50 27021733196201992;67456511326939 -51 27021733196201985;-41361953343925 -51 2\
    7021733194105344;141217371047189 -52 27021733194104896;226479929054387 -52 270217331941048\
    33;-10265906811607 -51 27021733066182656;-20654542691285 -51 27021733066178561;-1951197709\
    131 -49 27021733059891200;16851693224213 -51 27021733059887616;-79798091624291 -51 2702173\
    3059887168;-167297736314039 -51 27021733059887105;-3667080583937 -50 27021733057790464;180\
    318482704397 -52 27021733057789953;-7277409009471 -50 27021733055696896;-8366008013845 -5\
    1 27021733055692801;411041056471921158293 -75 27021729106788352;-17039120197381564909 -75 \
    27021729106759680;3035004897680662548943 -77 27021729106756096;3509473856613815140059 -77 \
    27021729106755585;-13779627055420366092984343767 -98 27021729106755584;4453427968899917473\
    829 -77 27021728905461760;1240118312080153670349 -76 27021728905433088;-298637854141476216\
    9331 -76 27021728905429504;17241804553266418518105 -77 27021728905429056;-5363813573178027\
    242107 -76 27021728905428993;-779917715345930478803916269931 -103 27021728905428992;133864\
    47697442274605065 -77 27021728901267456;-8062514150105782758253 -77 27021728901238784;1028\
    995034588546487487 -77 27021728901235200;-18204689120250641789245 -77 27021728901234696;-6\
    74683117456722836075 -74 27021728901234689;174648596979495105491166220533 -103 27021728901\
    234688;831754483740599298243 -76 27021728899170304;2476063904274568407097 -76 270217288991\
    41632;-1325496210509864314583 -77 27021728899138048;994086885465809772905 -75 270217288991\
    37600;-1339896568877934478827 -77 27021728899137537;473686448611323885451880526615 -103 27\
    021728899137536;3831882619787061594071 -77 27021728771244032;435808385243183826563 -75 270\
    21728771215360;167919378953910057411 -75 27021728771211776;1090934605678496146509 -75 2702\
    1728771211265;88897400260949854610209987469 -102 27021728771211264;2214027639531555358553 \
    -77 27021728764952576;4642351847869620276877 -77 27021728764923904;137792166586741463557 -\
    73 27021728764920320;2005146230347606736535 -76 27021728764919872;973903865560390608321 -7\
    5 27021728764919809;-1034183085077445882611451338443 -103 27021728764919808;88171982217296\
    5070407 -76 27021728760758272;-162213128281360937983 -77 27021728760729600;-48613277859127\
    9734317 -76 27021728760726016;-135010292648370205655 -76 27021728760725505;-76592352062664\
    317203824408133 -102 27021728760725504;-28950992803103 -51 27021664338313728;-100201287625\
    909 -52 27021664338313217;73792130114889 -52 27021664336220160;213362768997621 -52 2702166\
    4336216065;28693134091097 -51 22518270944870976;-25670230515877 -51 22518270944870920;1281\
    261674089 -50 22518270944870913;-8245435502309 -51 22518270944870472;378603272519 -51 2251\
    8270944870416;-48137054112507 -51 22518270944870409;-71079701606817 -51 22518270944870408;\
    -13121174133121 -51 22518270944870402;592169538325 -47 22518270944870401;6587985112065 -5\
    0 22518270942773824;915175503321 -50 22518270942773761;973875109129 -49 22518270942773376;\
    44850839431193 -50 22518270942773313;-5996906808201 -51 22518270942773312;-1116216740979 -\
    49 22518270942773257;22836506981831 -51 22518270942773250;15624779611865 -49 2251827094277\
    3249;-5162262092751 -51 22518270938583048;-20939644961675 -51 22518270938583041;-541994148\
    91785 -51 22518270938579016;13085493534791 -50 22518270938578960;45699069738581 -51 225182\
    70938578953;-56399193713605 -49 22518270938578952;40914939120003 -50 22518270938578946;608\
    50038277603 -51 22518270938578945;4721047715671 -51 22518270936485952;-20284619453257 -51 \
    22518270936485889;-7775979935809 -51 22518270936481920;24761807903219 -51 2251827093648185\
    7;15164152150161 -50 22518270936481856;-37519995657493 -51 22518270936481801;137222723442\
    5 -47 22518270936481794;65803770571945 -51 22518270936481793;-8233798864543 -51 2251827086\
    9377088;-1486870278119 -47 22518270869377025;-15161527509831 -51 22518270869373056;-617793\
    4096935 -51 22518270869372993;9529248975395 -51 22518270869372992;-2815855712905 -51 22518\
    270869372937;33036275185337 -51 22518270869372930;-2233190978027 -49 22518270869372929;-17\
    222548460519 -51 22518268797387328;-979393183249 -48 22518268797387272;-437223877707 -48 2\
    2518268797387265;34705477643959 -50 22518268797386824;105873000997525 -51 2251826879738676\
    8;80865838264405 -51 22518268797386761;-96663772120925 -51 22518268797386760;4707625334047\
    3 -51 22518268797386754;24602802825439 -49 22518268797386753;5405650704933 -49 22518268795\
    290176;-7003009987155 -51 22518268795290113;-1591850154131 -50 22518268795289728;-31190768\
    89243 -49 22518268795289665;873209970177 -50 22518268795289664;-1316502098401 -46 22518268\
    795289609;-5100161099037 -48 22518268795289602;-54366939724127 -51 22518268795289601;-3592\
    712300107 -47 22518268791099400;7350627975459 -51 22518268791099393;45973535676173 -51 225\
    18268791095368;123363905055785 -51 22518268791095312;15299519004175 -51 22518268791095305;\
    11932134666541 -50 22518268791095304;-7968518350837 -50 22518268791095298;36440898807341 -\
    51 22518268791095297;10437411094733 -51 22518268789002304;8311658679375 -51 22518268789002\
    241;-711385677489 -50 22518268788998272;-6898392744939 -50 22518268788998209;-519822957456\
    75 -50 22518268788998208;-37634531023095 -51 22518268788998153;-12208561911103 -50 2251826\
    8788998146;11485512456605 -50 22518268788998145;12752345261069 -51 22518133638041664;-1272\
    397749067 -50 22518133638041608;19645411855869 -50 22518133638041601;-48211048514893 -51 2\
    2518133638037632;-27216382682307 -51 22518133638037576;7065361314853 -47 22518133638037569\
    \x3b-90886454849719 -51 22518133638037568;-6174319256101 -50 22518133638037520;-3357089360\
    7763 -51 22518133638037513;-9784783621735 -48 22518133638037512;-4550147104811 -50 2251813\
    3638037506;-1631589999207 -47 22518133638037505;-4154065557971 -49 22518133635944456;-1083\
    5987974459 -51 22518133635944449;-4306220338411 -50 22518133635940424;17620630521261 -49 2\
    2518133635940368;12859104551483 -49 22518133635940361;170827857665935 -51 2251813363594036\
    0;-2735343277061 -49 22518133635940354;69541473171233 -51 22518133635940353;1172398547145\
    5 -51 22518133505921088;7519530898155 -49 22518133505921032;20135672029821 -51 22518133505\
    921025;-3302203562183 -49 22518133505917056;3372100685465 -47 22518133505917000;6473778510\
    265 -50 22518133505916993;-14434689850237 -51 22518133505916992;27354922364225 -51 2251813\
    3505916944;-3041946422199 -51 22518133505916937;166873619676669 -51 22518133505916936;1362\
    6981857789 -51 22518133505916930;11279660644929 -48 22518133505916929;30750405210411 -51 2\
    2518133503823936;-4363055276007 -51 22518133503823880;755048202571 -51 22518133503823873;-\
    7514468504957 -51 22518133503819904;167843238775 -46 22518133503819848;71621231375295 -51 \
    22518133503819841;-63055696138893 -51 22518133503819840;43377410421255 -51 225181335038197\
    92;-2301869599467 -49 22518133503819785;41311235147613 -50 22518133503819784;590870596209\
    5 -51 22518133503819778;-37405267694827 -50 22518133503819777;-7888981608611 -50 225181335\
    01726784;-39329757082841 -51 22518133501726728;2177707380567 -48 22518133501726721;-100788\
    01589937 -51 22518133501722752;-14054120391885 -51 22518133501722696;-41539783812467 -50 2\
    2518133501722689;-164959098737773 -50 22518133501722688;75836165685893 -51 225181335017226\
    40;-3317126158681 -51 22518133501722633;-21225509733375 -50 22518133501722632;508503137263\
    9 -50 22518133501722626;-190737421147415 -51 22518133501722625;193544225777 -48 2251813349\
    9629576;2948940293563 -51 22518133499629569;-14473128412079 -50 22518133499625544;65654397\
    0525 -48 22518133499625488;6747586828441 -51 22518133499625481;-14247722908577 -51 2251813\
    3499625480;557189793785 -47 22518133499625474;723399608373 -45 22518133499625473;267854850\
    4961 -51 22518133497532480;-6425890365001 -51 22518133497532424;-13422348768785 -51 225181\
    33497532417;-1512719080907 -50 22518133497528448;-11591544715469 -50 22518133497528392;257\
    16807190461 -49 22518133497528385;13557209241321 -49 22518133497528384;28727580544793 -51 \
    22518133497528336;5600649733023 -49 22518133497528329;70994613443669 -51 22518133497528328\
    \x3b22124268814793 -51 22518133497528322;47006337103079 -51 22518133497528321;-18084234553\
    73 -50 22518133434617864;2488040496071 -50 22518133434617857;4208223734721 -51 22518133434\
    613832;7100092355793 -51 22518133434613776;5025923056727 -50 22518133434613769;-1388882076\
    0049 -49 22518133434613768;-9544009735047 -51 22518133434613762;6031286272883 -50 22518133\
    434613761;-1190599556799 -49 22518133430423616;6332761934775 -51 22518133430423560;-546280\
    2833993 -49 22518133430423553;-6406566701151 -50 22518133430419584;-6113969788325 -50 2251\
    8133430419528;-1829918266659 -48 22518133430419521;21266207704455 -51 22518133430419520;31\
    31615869807 -50 22518133430419472;4896808018789 -48 22518133430419465;44169270853653 -51 2\
    2518133430419464;21247938084783 -51 22518133430419458;-21072446847513 -51 2251813343041945\
    7;110668747956957 -51 22518131490558016;118672068391643 -51 22518131490557960;137795067868\
    9 -46 22518131490557953;-88962734470955 -50 22518131490553984;14033266769409 -50 225181314\
    90553928;87587695589003 -50 22518131490553921;-532204270493869 -51 22518131490553920;-8084\
    7769302243 -50 22518131490553872;11957321318659 -50 22518131490553865;-97559471848139 -49 \
    22518131490553864;6932710172061 -50 22518131490553858;1057497917719 -46 22518131490553857;\
    51202014877409 -50 22518131488460808;24220130082193 -50 22518131488460801;-19813077316559\
    7 -51 22518131488456776;-342677964775563 -51 22518131488456720;-56288596786641 -49 2251813\
    1488456713;-279513719342805 -50 22518131488456712;-8759000176135 -51 22518131488456706;932\
    44454481055 -51 22518131488456705;130969574244021 -50 22518131358437440;142298385433235 -5\
    1 22518131358437384;41028007793521 -51 22518131358437377;-10440305827213 -48 2251813135843\
    3408;36641851844983 -51 22518131358433352;198446286620847 -51 22518131358433345;9519307049\
    9289 -51 22518131358433344;2615312678167 -50 22518131358433296;38976753383101 -50 22518131\
    358433289;96281872106757 -49 22518131358433288;53892736576549 -51 22518131358433282;228941\
    947064105 -51 22518131358433281;223007916342273 -51 22518131356340288;72249962444293 -50 2\
    2518131356340232;8369598484333 -49 22518131356340225;-47167097509743 -51 22518131356336256\
    \x3b55575386823033 -51 22518131356336200;107772127867625 -50 22518131356336193;32708912546\
    505 -48 22518131356336192;-273123737651 -51 22518131356336144;67608082956111 -51 225181313\
    56336137;213240185191927 -50 22518131356336136;-17306874536431 -48 22518131356336130;-2220\
    64758058385 -51 22518131356336129;147912729699963 -51 22518131354243136;170067723735999 -5\
    1 22518131354243080;33299730148511 -50 22518131354243073;-81579563635895 -50 2251813135423\
    9104;109957526137649 -51 22518131354239048;111070367668501 -51 22518131354239041;-28939304\
    6739771 -51 22518131354239040;-26030800059987 -50 22518131354238992;47699782389943 -49 225\
    18131354238985;-12677121681431 -49 22518131354238984;-72989531518887 -50 22518131354238978\
    \x3b-33982379895447 -50 22518131354238977;49787688199113 -50 22518131352145928;-1398367769\
    1875 -51 22518131352145921;-168981814802925 -51 22518131352141896;-32747943374531 -51 2251\
    8131352141840;136234050641893 -50 22518131352141833;111945417051001 -49 22518131352141832;\
    10641050300361 -51 22518131352141826;-173749767541911 -51 22518131352141825;4150604854639\
    9 -51 22518131350048832;46936967519075 -51 22518131350048776;-23157046385509 -51 225181313\
    50048769;-31461526484765 -50 22518131350044800;-39194453503411 -51 22518131350044744;73262\
    405218881 -50 22518131350044737;24024084466431 -47 22518131350044736;10289387983601 -50 22\
    518131350044688;84079595310821 -50 22518131350044681;88839161358197 -49 22518131350044680;\
    51794280610231 -50 22518131350044674;163676238403415 -51 22518131350044673;-7930067203093 \
    -51 22518064851456064;18941041776385 -51 22518064851456008;7374288810633 -50 2251806485145\
    6001;36832552238369 -51 22518064851452032;47710805629135 -50 22518064851451976;-3097137432\
    1347 -51 22518064851451969;43171088473799 -51 22518064851451968;-41717742940945 -51 225180\
    64851451920;-50227029801077 -50 22518064851451913;43357415726383 -51 22518064851451912;-59\
    32800715553 -50 22518064851451906;44556812476397 -50 22518064851451905;16297932450805 -51 \
    22518064849358912;-31629864823745 -51 22518064849358849;-13462712112929 -50 22518064849354\
    880;76516198368077 -51 22518064849354817;-11879342392327 -49 22518064849354816;-3604866163\
    311 -49 22518064849354761;14421836137487 -51 22518064849354754;-185935159699603 -51 225180\
    64849354753;350781635273 -45 22518064847261760;-34595476182431 -51 22518064847261704;-2506\
    8988157343 -51 22518064847261697;30054535440941 -51 22518064847257728;20123410245247 -50 2\
    2518064847257672;11787815717009 -50 22518064847257665;86652918277005 -51 22518064847257664\
    \x3b-1918336094633 -51 22518064847257616;-956681709767 -48 22518064847257609;-804630650311\
    9 -49 22518064847257608;13411295402511 -48 22518064847257602;234781198273005 -51 225180648\
    47257601;-219068112325 -50 22518064717238784;-13019799241717 -51 22518064717238273;1832571\
    0791493 -51 22518064717235200;7473851229475 -49 22518064717234689;-17499879694715 -49 2251\
    8064717234688;27514277150319 -51 22518064717234185;19296693360757 -51 22518064717234178;-1\
    20343765133607 -51 22518064717234177;28401959668863 -50 22518064713044480;-3219089155247 -\
    51 22518064713044032;-16834351877983 -51 22518064713043976;-62650705190849 -51 22518064713\
    043969;10335138409983 -51 22518064713040896;24162103435375 -50 22518064713040392;115905783\
    34795 -49 22518064713040385;-3510391556799 -47 22518064713040384;-18325701807139 -51 22518\
    064713040000;-334910843189 -51 22518064713039944;3469015750697 -49 22518064713039937;-1890\
    3796270941 -50 22518064713039936;-10920818975897 -51 22518064713039888;-3742641410821 -49 \
    22518064713039881;-235045385060091 -51 22518064713039880;169898024463719 -51 2251806471303\
    9874;120408999201089 -51 22518064713039873;361139964729 -48 22518064710946880;-46995949198\
    91 -51 22518064710946817;-12949778761911 -51 22518064710942848;-443672701313 -47 225180647\
    10942785;29592881464563 -50 22518064710942784;-27070795645589 -51 22518064710942729;197497\
    11638327 -50 22518064710942722;11152482638379 -51 22518064710942721;2424237697393 -48 2251\
    8064708850176;208325587893 -48 22518064708849665;2292031871331 -50 22518064708846592;-7824\
    52996681 -46 22518064708846081;-8650825484159 -51 22518064708846080;-95318240449841 -51 22\
    518064708845577;-7972087168597 -51 22518064708845570;-76505447276609 -51 22518064708845569\
    \x3b30642803303651 -51 22518060690710528;-966816998237 -46 22518060690706944"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "1791094885692\
    5 -51 22518060690706496;-1040967018493 -50 22518060690706433;203198344898390476635 -74 225\
    18060690706432;49222244916579 -51 22518060690703360;1209971014839 -50 22518060690702912;38\
    864560962171 -51 22518060690702849;-2208750549441076138953 -76 22518060690702848;133012262\
    0419 -45 22518060690702464;-78294116490321 -51 22518060690702401;-237286313360392131381 -7\
    6 22518060690702400;-86392001136055 -50 22518060690702345;2203834628231 -44 22518060690702\
    338;-8542891315364092362039 -77 22518060690702337;1110281834748173735907764088129 -104 225\
    18060690702336;-13634171535369 -51 22518060556492800;40434889303355 -51 22518060556489216;\
    74962755975 -46 22518060556488768;8626776875551 -47 22518060556488712;25844128724549 -50 2\
    2518060556488705;-12658390859536887767211 -76 22518060556488704;-64052557246627 -51 225180\
    60556485632;-60688889419193 -50 22518060556485184;-23476458143679 -48 22518060556485128;76\
    771713149227 -50 22518060556485121;-847684582453547590301 -75 22518060556485120;-439718655\
    91941 -50 22518060556484736;131451061024991 -51 22518060556484680;183302748481905 -51 2251\
    8060556484673;6511521904263750173163 -77 22518060556484672;-284259754327399 -51 2251806055\
    6484624;-40431927976229 -49 22518060556484617;498347828311785028145 -73 22518060556484616;\
    -121582438579271 -51 22518060556484610;827192813846143744699 -74 22518060556484609;-160894\
    6314419137577546556490779 -103 22518060556484608;55592572800087 -51 22518060554395648;-183\
    46645677967 -49 22518060554392064;9720091128109 -51 22518060554391616;-182337958785559 -5\
    1 22518060554391553;-1199457612768166073595 -76 22518060554391552;-70794040907811 -51 2251\
    8060554388480;-15571099419523 -51 22518060554388032;-191697784378655 -51 22518060554387969\
    \x3b-12979054711853174137947 -77 22518060554387968;-8111262588833 -51 22518060554387584;-5\
    035775596791 -46 22518060554387521;-4736092141523578194177 -75 22518060554387520;-10270457\
    3019231 -50 22518060554387465;93303039218339 -50 22518060554387458;-234948350653499404476\
    5 -75 22518060554387457;1315096925034839953014180021213 -103 22518060554387456;27584858463\
    2075 -52 22518060552298496;-1128934518019 -45 22518060552294912;-9940507802539 -51 2251806\
    0552294464;-206336515539619 -51 22518060552294408;-4902193047969 -48 22518060552294401;229\
    5960233863536606639 -77 22518060552294400;192411315876247 -52 22518060552291328;-156174440\
    72329 -51 22518060552290880;-33526096952471 -51 22518060552290824;99328757559405 -51 22518\
    060552290817;21888753016689489206179 -77 22518060552290816;202507488858065 -52 22518060552\
    290432;-31446989991821 -50 22518060552290376;-48557145341297 -50 22518060552290369;-235061\
    7099592250098701 -75 22518060552290368;645347757668063 -52 22518060552290320;3246904625350\
    1 -49 22518060552290313;3914086117857949866681 -75 22518060552290312;92407463116381 -51 22\
    518060552290306"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem blockPageLength33 :
    EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows.length = 159
    := by decide +kernel
private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 2227).take 406) =
      ((EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows).drop
        179).take 406 := by
  have h := PrefixCheckMain.two 179 406 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.blockPageLength31
      EN.Certificate.ReplayResidualRows.Merge00Part0932Slice030.blockPageLength33 (by decide)
  exact PrefixCheckMain.finish h

private theorem blockWindow1 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 13896).take 170) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows.drop 72).take
        170 := by
  have h := PrefixCheckMain.one 72 170 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength4
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.blockPageLength32 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 576
    (certificateNumeral% "119613037321836091041081500941923932517644698491488150769897437855350\
    0231562929383710583173263929851017699223389770615306678431311785328416865515247445157872\
    2863409776287759969619440215484353107636936984091511007450363769377958525023364936754281\
    1646889594624812252558529635953682754376582817674700208062420309")
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 2227).take 406)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 13896).take 170) = rows := by
  rw [blockWindow0, blockWindow1]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5009220852465956607283 -77 22518060552290\
    305;4353703885398247363949634454149 -104 22518060552290304;33418052102055 -51 2251806042227507\
    2;-1549106522919 -47 22518060422271488;-35822589703443 -51 22518060422271040;23564880866267 -4\
    9 22518060422270977;-684600390813892259195 -77 22518060422270976;-2606145649745 -48 2251806042\
    2267904;2420863534955 -51 22518060422267456;-3678701876079 -49 22518060422267393;1339547617530\
    003475489 -77 22518060422267392;-2862865285465 -51 22518060422267008;-4108695694879 -50 225180\
    60422266945;2752119393232892446579 -77 22518060422266944;44507899916579 -49 22518060422266889;\
    -62856845461289 -49 22518060422266882;-17025194425448535030553 -77 22518060422266881;288569805\
    905535306589536574293 -104 22518060422266880;10149416136927 -48 22518060418080768;-14003884496\
    8341 -50 22518060418077184;30770629095449 -50 22518060418076736;-149117282849623 -50 225180604\
    18076680;-64636727498421 -50 22518060418076673;-58152419395969045780363 -78 22518060418076672;\
    107258046216639 -51 22518060418073600;-76477575934421 -51 22518060418073152;-1290458171589 -4\
    4 22518060418073096;111099127510863 -51 22518060418073089;14941379706183359083287 -76 22518060\
    418073088;-13209834372351 -51 22518060418072704;64536052298603 -51 22518060418072648;-22675173\
    187623 -51 22518060418072641;996876848200916353477 -78 22518060418072640;73192942713047 -51 22\
    518060418072592;36816192315993 -49 22518060418072585;59129241017126687409867 -78 2251806041807\
    2584;44688382932913 -50 22518060418072578;4576330981596411210837 -78 22518060418072577;1081147\
    280883363416345836665543 -104 22518060418072576;18642920909681 -49 22518060413886464;-10688177\
    674103 -48 22518060413882880;-786483614605 -49 22518060413882432;-2606444287647 -49 2251806041\
    3882369;-1394258701455709898623 -75 22518060413882368;15511105910609 -49 22518060413879296;221\
    62519625163 -50 22518060413878848;-78625335278295 -50 22518060413878785;782907613065675897247 \
    -75 22518060413878784;2287921298997 -48 22518060413878400;-23508572050125 -51 2251806041387833\
    7;361190727864405468855 -77 22518060413878336;-92966259314187 -51 22518060413878281;7295970894\
    5439 -51 22518060413878274;-5062933095813024899459 -76 22518060413878273;897984434908012546542\
    571344177 -104 22518060413878272;1313770738909 -50 22518030351208512;2404603734425 -48 2251803\
    0351208449;-66902279497881 -51 22518030351204928;-37277120099989 -51 22518030351204480;8626977\
    033487 -48 22518030351204417;79934404811793 -50 22518030351204416;-28910850846879 -51 22518030\
    351204361;62747127811425 -51 22518030351204354;-96525715053149 -51 22518030351204353;-13745318\
    0619 -44 22518030349111808;-14878907514403 -51 22518030349111297;2628673897507 -50 22518030349\
    108224;-126364554376597 -51 22518030349107713;-44325980986327 -51 22518030349107712;1014402935\
    363 -46 22518030349107209;-47743965456395 -50 22518030349107202;-6079494466987 -51 22518030349\
    107201;40164778271427 -51 18014413543965704;232572069033 -45 18014413543965697;339555692365 -5\
    0 18014413543965256;-10409205788305 -50 18014413543965200;7549252666511 -48 18014413543965193;\
    66091985400081 -51 18014413543965192;-14276474480997 -49 18014413543965186;-27782526922177 -5\
    0 18014413543965185;-14839067143487 -50 18014413543964752;-70015500603949 -51 1801441354396474\
    5;-178691633617093 -49 18014413543964744;-8815528777203 -50 18014413543964696;-10826190096229 \
    -48 18014413543964689;-298264252898229 -51 18014413543964688;-70513337723141 -50 1801441354396\
    4682;481047378154047 -51 18014413543964681;-696589340585605 -51 18014413543964680;400670876157\
    7 -49 18014413543964675;-30765287487753 -49 18014413543964674;-192797083358995 -50 18014413543\
    964673;9286399158907 -49 18014413541868608;39014290748943 -51 18014413541868545;-527723032749\
    9 -50 18014413541868160;47748720868535 -51 18014413541868097;24455353537925 -51 18014413541868\
    096;-6067535612079 -51 18014413541868041;-55862150909137 -51 18014413541868034;27540953510833 \
    -51 18014413541868033;44663492430085 -52 18014413541867712;136806049480195 -51 180144135418676\
    49;-34291599463937 -50 18014413541867648;8377752960739 -50 18014413541867593;115639467686993 -\
    50 18014413541867586;49253267926805 -49 18014413541867585;452347059244203 -51 1801441354186758\
    4;223881629801667 -52 18014413541867530;4037217936287 -50 18014413541867529;310785792094293 -5\
    2 18014413541867523;39576600772159 -48 18014413541867522;1366356142541033 -52 1801441354186752\
    1"
theorem prefixPageLength : rows.length = 112 := by decide +kernel

private theorem blockWindow0 :
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 2633).take 86) =
      (EN.Certificate.ReplayResidualRows.Block312UpperMerge06Part0000Slice005.rows.drop 73).take
        86 := by
  have h := PrefixCheckMain.one 73 86 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.blockPageLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice030.blockPageLength33 (by decide)
  exact PrefixCheckMain.finish h

private theorem blockWindow1 :
    ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 14066).take 55) =
      (EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice027.rows.drop
        242).take 55 := by
  have h := PrefixCheckMain.one 242 55 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength4
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.blockPageLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.blockPageLength32 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 141 539199144159769488298404836120982
    ((EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 2633).take 86)
      ((EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 14066).take 55) = rows := by
  rw [blockWindow0, blockWindow1]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0932Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    (EN.Certificate.ReplayResidualRows.BlockSource325.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.prefixPageLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.leftWindowLength7 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.leftWindowLength8 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.leftWindowLength9 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.leftWindowLength10 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.leftWindowLength11 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.leftWindowLength12 (by decide))
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice023.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012
end
end
