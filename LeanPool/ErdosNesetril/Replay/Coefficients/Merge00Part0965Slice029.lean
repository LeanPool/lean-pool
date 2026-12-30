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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource331
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource332
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource337
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource338

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge00Part0965Slice029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.windowLength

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
private theorem rightWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.windowLength
private theorem rightWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.windowLength
private theorem rightWindowLength18 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.windowLength
private theorem rightWindowLength19 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.windowLength
private theorem rightWindowLength20 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.windowLength
private theorem rightWindowLength21 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.windowLength
private theorem rightWindowLength22 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.windowLength
private theorem rightWindowLength23 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.windowLength
private theorem rightWindowLength24 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.windowLength
private theorem rightWindowLength25 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.windowLength
private theorem rightWindowLength26 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.windowLength
private theorem rightWindowLength27 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.windowLength
private theorem rightWindowLength28 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.windowLength
private theorem rightWindowLength29 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 14848).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29 (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 14848).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength30 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 15360).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30 (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 15360).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength31 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 15872).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows).drop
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
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31 (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 15872).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4142766021813 -50 3013800;-460530870\
    18851 -50 3013798;49472332392145 -52 3013797;48024911492665 -51 3013739;112463302777955 -5\
    1 3013737;-42934159796689 -50 3013736;15433899053489 -51 3013734;-16144846757649 -50 30137\
    33;2588191972729 -49 3013732;35412336704839 -51 3013731;-512774114501 -48 3013707;70870241\
    355321 -51 3013704;37443599018479 -51 3013702;-16516708940035 -50 3013701;-55368618066299 \
    -51 3013699;1303815761123 -46 3013698;-8881865392353 -51 3013675;-19241970347483 -50 30136\
    72;-2639483736529 -49 3013670;38310077899111 -51 3013669;-6340709876333 -51 3013667;981702\
    18923723 -51 3013666;38306645223689 -51 3013665;60806198101 -47 3013643;28948377129543 -5\
    1 3013640;12690020097207 -50 3013638;-6724891561387 -51 3013637;34357531636485 -51 3013635\
    \x3b11697580157303 -50 3013634;-39781098858547 -51 3013633;86159558948615 -52 3013632;1843\
    1093883403 -50 3011851;-10695851298807 -51 3011849;14029894815559 -51 3011848;107383320542\
    3 -47 3011787;17337917300129 -50 3011784;6846396792249 -51 3011782;5690841383683 -49 30117\
    55;-16680858496447 -49 3011752;-13287791608889 -50 3011750;1795000697471 -50 3011749;17762\
    75785861 -48 3011691;16351900894765 -49 3011689;-19124753045597 -50 3011688;4807869275335 \
    -47 3011686;7328470143839 -50 3011685;-33053556103099 -51 3011684;14057287386549 -49 30116\
    83;-4176892007273 -50 3011659;4630371658449 -51 3011656;16998781983307 -51 3011654;-206706\
    10383713 -51 3011653;-2963819727627 -49 3011651;-4781917581795 -51 3011650;1209393758963 -\
    51 3011595;-20561728348441 -51 3011592;-9915203545487 -51 3011590;-13522653318605 -51 3011\
    589;-11730508149015 -51 3011587;-9088986701789 -51 3011586;6738737907273 -51 3011584;-3162\
    003645925 -48 3009803;-1997405234995 -51 3009801;20757786278375 -51 3009800;1317706343578\
    5 -50 3009739;-5944801342485 -50 3009736;8920259041027 -50 3009734;-3148539977421 -49 3009\
    707;-40020618981815 -49 3009704;-15023964130985 -49 3009702;2202757389429 -46 3009701;5281\
    155083649 -50 3009643;32068031026675 -51 3009641;-17347064371091 -50 3009640;-367245875604\
    21 -50 3009638;1747849165817 -48 3009637;-10662114197671 -49 3009636;20584232882693 -51 30\
    09635;-26180488432205 -51 3009579;-12212056452095 -51 3009576;-66804934533353 -51 3009574;\
    35217713671809 -50 3009573;17274421191559 -50 3009571;16575120184811 -50 3009569;-14970929\
    03675 -50 3009547;7197554752091 -49 3009544;15304395014423 -51 3009542;-22311062238087 -5\
    0 3009541;-3979576398427 -50 3009539;-5016961502997 -50 3009537;20652190780653 -51 3009536\
    \x3b-8020896107803 -50 3007755;-44117747363575 -51 3007753;30015784836595 -51 3007752;5384\
    325521673 -51 3007691;324570511981 -49 3007688;-187341656597 -45 3007686;16177124113403 -5\
    1 3007659;4492833859491 -51 3007656;-9488347234791 -51 3007654;4529248487483 -48 3007595;-\
    506701264499 -51 3007593;-11029224465685 -51 3007592;6451966091511 -51 3007590;10378031110\
    661 -51 3007589;-4063647326039 -50 3007588;11658093379985 -51 3007587;173709584881 -50 300\
    7499;5851412560079 -51 3007496;570190331165 -48 3007494;-920807559529 -50 3007493;18186778\
    21741 -49 3007491;199934505879 -51 3007488;7685781504711 -49 2997611;-6075949401349 -51 29\
    97547;25590303148943 -51 2997545;6290484548977 -51 2997515;784230130325 -47 2997513;124992\
    63775761 -51 2997512;26858616453749 -51 2997451;-48759515370503 -51 2997449;-3925050361434\
    9 -51 2997448;-6204120942479 -51 2997446;-7299587972447 -50 2997419;14559427037115 -50 299\
    7417;64796468867389 -51 2997416;21106295099541 -50 2997414;-15517783122431 -50 2997413;101\
    29063679405 -50 2997355;-28770348785617 -51 2997353;-30560088253427 -51 2997352;1420027033\
    9585 -50 2997350;-30948835671603 -51 2997349;4593500619969 -51 2997347;-5654836285017 -49 \
    2997323;1767701866927 -50 2997321;14782754036355 -51 2997320;18558356007971 -50 2997318;31\
    636233548787 -50 2997317;28201587351741 -51 2997315;-7029948755457 -51 2997314;21376508734\
    179 -51 2997291;5611886431275 -50 2997289;2231622328287 -50 2997288;-14065104734747 -51 29\
    97286;-6783646027 -47 2997285;-13714862963557 -51 2997283;29440152182847 -51 2997282;95336\
    5920551 -47 2997281;6753447758745 -50 2997259;-18927433624635 -51 2997257;-2450319729683 -\
    48 2997256;-7032682711107 -50 2997254;50229754590951 -51 2997253;45153289683441 -51 299725\
    1;1005767324539 -47 2997250;2259872141665 -51 2997249;-17998033455433 -51 2997248;56989512\
    975063 -51 2993323;7581383208997 -51 2993321;-2383111436433 -50 2993317;42060607463909 -5\
    1 2993259;94398250135815 -51 2993257;-306487847467 -50 2993256;-16926777936465 -50 2993253\
    \x3b6333049801923 -51 2993251;9701732961977 -51 2993195;69875604174491 -51 2993193;7158633\
    7780825 -51 2993192;217470156797 -47 2993190;-15613147222433 -50 2993189;-16927447910451 -\
    50 2993187;-5273169948381 -50 2993185;-9176280689233 -51 2993163;3064612506719 -51 2993157\
    \x3b-2105807239557 -51 2993155;5549800398425 -50 2993153;-5141317630557 -49 2993152;136937\
    3231769 -48 2948363;-9710594096673 -51 2948361;44453244417219 -52 2948360;12827967056513 -\
    51 2948267;11856974354185 -51 2948264;10030691175689 -49 2948261;-2107692575797 -50 294820\
    3;1708793856847 -48 2948201;10451699071325 -50 2948200;-40137709997637 -51 2948197;-113308\
    86903601 -49 2948196;130528333943661 -51 2948195;26011256627993 -51 2948139;-392341408996\
    9 -49 2948136;2679960667043 -48 2948133;-932127058609 -47 2948131;108504445237069 -52 2948\
    130;-605528831891 -48 2948129;-3861650264371 -51 2948107;-1287819522425 -51 2948104;119201\
    87138201 -50 2948101;22683396461531 -51 2948099;15807787545149 -51 2948097;3158501356777 -\
    52 2948096;19468422709199 -51 2944267;-5389385614251 -50 2944265;2504895861447 -51 2944264\
    \x3b-13876106957079 -50 2944171;561566545807 -48 2944168;-931335887505 -51 2944107;1159106\
    0900597 -51 2944105;1550546650657 -49 2944104;-3267382560297 -48 2944101;-99208970043613 -\
    51 2944100;1886588573087 -45 2944099;-4277293877501 -49 2944043;23155895290341 -51 2944040\
    \x3b-1883188550467 -47 2944037;-14631944067733 -50 2944035;-9848277568785 -51 2944033;3241\
    76119273 -48 2944011;-14610545490219 -51 2944008;600371040265 -49 2944005;6807333400537 -4\
    9 2944003;867496316257 -48 2944001;-1411309618931 -50 2944000;10093028813753 -51 2620683;8\
    78355165015 -50 2620680;2008056598935 -50 2620619;994921159477 -50 2620616;2189656168499 -\
    51 2620615;5592257431941 -51 2620614;2160443147771 -50 2620555;41627959426053 -51 2620552;\
    -18683642533169 -51 2620550;8417703561035 -50 2620549;-16042049707703 -51 2620548;-2767745\
    204949 -50 2620523;-17187136338115 -51 2620520;-3221539774797 -50 2620518;4054188922133 -5\
    1 2620516;11058423822119 -51 2620515;11025123679455 -50 2620459;24266723248269 -51 2620456\
    \x3b-5166634481919 -51 2620455;185431070105 -50 2620454;795563527525 -51 2620452;-57577226\
    0059 -49 2620451;18819729955709 -51 2620450;288579579149 -47 2620449;-1656055895387 -51 26\
    20427;37656870039 -50 2620424;11163684786449 -51 2620422;17234496498923 -50 2620420;262319\
    24980035 -51 2620419;-22899113694275 -51 2620417;-90691864793 -45 2620416;752980221385 -5\
    1 2616587;-160987158199 -50 2616584;-2456415904631 -49 2616552;-411657036131 -49 2616523;-\
    921741504755 -46 2616520;86445499103 -49 2616519;34460980467801 -51 2616518;5052589811166\
    1 -51 2616459;-6096924013271 -49 2616456;2083626471193 -46 2616455;-8428648930503 -51 2616\
    454;25093424828349 -51 2616453;30176934824883 -51 2616452;7749930940881 -50 2616427;144959\
    74305 -45 2616424;9873581838153 -51 2616423;13763231556845 -50 2616422;43855281715293 -51 \
    2616420;29276280144203 -50 2616419;-52857444379635 -51 2616363;15059220654625 -51 2616360;\
    -8481177859341 -50 2616359;-45017808794565 -51 2616358;-57535461322781 -51 2616356;-368269\
    88897373 -49 2616355;22337342974817 -50 2616353;-9716809975671 -51 2616331;-321420401691 -\
    48 2616328;-9564209491251 -51 2616327;183481296547 -45 2616326;-1981119960425 -50 2616324;\
    -1351885164729 -51 2616323;-379755156475 -47 2616321;-4994108788757 -51 2616320;4999063838\
    5199 -51 2608491;-52423399683575 -51 2608395;109207419402083 -51 2608392;-7797009808111 -5\
    1 2608363;22829133950321 -50 2608360;95866255547847 -52 2608359;5674246055713 -51 2608331;\
    6739039945179 -51 2608328;-960343341947 -49 2608327;39459669654183 -51 2608326;14948532594\
    79 -48 2608267;33445506236509 -51 2608264;-6616741499295 -50 2608263;-808683461911 -48 260\
    8262;108644641561223 -52 2608261;10595456857619 -51 2608171;3044398538145 -49 2608168;-210\
    72731791077 -51 2608167;2819776311729 -50 2608166;7199828251387 -50 2608164;2465129658037 \
    -47 2608161;-6950368514451 -49 2608139;42985314535269 -51 2608136;-8747253675759 -51 26081\
    35;-16084292833851 -51 2608134;181655821443 -50 2608132;-4248261474483 -50 2608129;1285027\
    33921299 -52 2608128;-5887968573755 -49 2489611;-2737135060357 -50 2489608;-1900114442792\
    3 -51 2489544;-12090967394935 -51 2489542;6521188547569 -49 2489480;12710774400507 -51 248\
    9478;-9389363309147 -51 2489477;-6796726086239 -49 2489476;-23133726819729 -51 2489419;-43\
    24866717699 -51 2489416;1536971373597 -47 2489414;-2562845934563 -49 2489412;1726496421519\
    7 -51 2489411;2715243342601 -48 2489410;-2387104089983 -48 2489355;-2490641677545 -50 2489\
    352;-7319044056783 -51 2489350;105381686641 -49 2489348;48887546252877 -51 2489347;-119795\
    01116309 -50 2489346;-18705351736225 -50 2489345;12946204263349 -50 2489344;-270934911492\
    7 -48 2481515;2913528640067 -50 2481419;-9562860071593 -51 2481355;7340558547815 -51 24813\
    52;-751904459701 -47 2481350;17830027414773 -49 2481291;3358678949997 -49 2481288;60011852\
    771711 -51 2481286;-21471227339019 -51 2481285;12468650532159 -51 2481284;-4362942034279 -\
    49 2481227;6057115388045 -48 2481224;37054302436529 -51 2481222;16044045006359 -50 2481220\
    \x3b7331933174085 -51 2481218;-12050342709093 -50 2481195;-7190692991623 -51 2481192;-2497\
    69145263 -50 2481190;266656100613 -50 2481188;-1515670226647 -51 2481186;2140573163 -48 24\
    81185;23358086295215 -51 2481163;-13756830249887 -49 2481160;13287113795679 -51 2481158;-8\
    7324375980799 -51 2481156;-108865901702825 -51 2481154;14448619610531 -51 2481153;66480438\
    876445 -51 2481152;409831412535 -46 1047751;128299790881889 -52 1047750;-31029008653239 -5\
    0 1047718;124857921804557 -52 1047717;12011846555315 -50 1047591;-2974186759311 -49 104759\
    0;3132949679481 -47 1047589;-5119527174373 -51 1047586;108859506118353 -52 1047585;3303121\
    8649325 -51 1047558;-4894672776145 -50 1047557;2151016206149 -50 1047553;30009411662955 -5\
    2 1047552;16603420232597 -50 1031337;-42767517481625 -51 1031333;66664888924727 -51 103120\
    9;33173671163687 -51 1031207;-8352966107481 -51 1031206;10517130208449 -50 1031205;3848742\
    9605719 -50 1031202;-14729160884487 -51 1031201;613695593921 -47 1031173;-35239349845279 -\
    51 1031169;-1295077111723 -48 1031168;1529152075143 -48 523463;-39567517893905 -51 523462;\
    37800261074389 -51 523398;-17966252951907 -51 523397;-39201462986723 -51 523396;6801001542\
    673 -48 523303;-21775888297917 -51 523302;2722920409237 -51 523300;-17614268244247 -50 523\
    298;7931947670953 -48 523297;-11473029636377 -51 523270;-2729732255397 -51 523268;27953251\
    31903 -48 523265;-2603920462173 -50 523264;15413310418385 -50 515336;39027267904845 -51 51\
    5272;-28642305783145 -51 515271;153660107825937 -52 515270;-4427950313335 -51 515208;-3498\
    8539939559 -50 515206;31621421504035 -50 515205;1795000697471 -50 515204;30220955934083 -5\
    1 515112;1317026105129 -50 515111;-24302715583449 -51 515110;57578040175855 -51 515108;-56\
    835293645 -42 515106;171017901545979 -52 515105;-13420986032029 -51 515080;-1670230184180\
    1 -51 515078;-5414250374855 -50 515076;-6234147749381 -49 515073;13033232000399 -52 515072\
    \x3b-20549365719727 -51 261319;90106278669589 -52 261318;-8021405789763 -50 261222;1390865\
    81535753 -52 261220;10030691175689 -49 261219;-10355765110305 -51 261159;-114641140713 -4\
    8 261158;-13104705938569 -50 261155;-17276521475227 -49 261154;2133182858301 -45 261153;11\
    88302906181 -49 261126;-1938696785233 -49 261123;-1566304187789 -49 261121;11190487435447 \
    -52 261120;-2352075512629 -51 27056780206936064;1541465539281 -49 27056780206932032;-16283\
    567440075 -51 27056780204838912;17779697627443 -49 27056780204834880;-11154708111 -48 2705\
    6780198576128;17519512922313 -51 27056780198543424;41533951530021 -51 27056780196478976;91\
    238834189325 -52 27056780196446272;51193371160337 -51 27056780009803776;-5579798847153 -5\
    0 27056780009800192;-1780395068397 -49 27056780009799744;420708201317 -50 2705678000770259\
    2;23825376493337 -51 27056779995152384;18190145148145 -51 27056779995123712;7516580879533 \
    -51 27056779995119680;80771140878731 -52 27056779990958080;2408514053377 -51 2705677999092\
    5824;25797924045905 -52 27056779990925376;37694299788307 -52 27056779988832256;19765028811\
    17 -49 27055681175556096;780538410967 -51 27055681175552001;36642668365823 -51 27055681171\
    361792;45884679615 -48 27055681171358208;29379191326601 -51 27055681171357697;-13876691444\
    83 -50 27055681169264640;34450302528067 -51 27055681169260552;12692440465211 -49 270556805\
    69507840;-19909925228951 -50 27055680569479168;19162635326807 -51 27055680569475584;731957\
    504397 -51 27055680569475136;34980294869407 -51 27055680569475080;-22311865796973 -51 2705\
    5680569475073;22062225197579 -50 27055680565313536;11579419703027 -49 27055680565284864;32\
    68214935327 -48 27055680565281280;6388058017491 -51 27055680565280776;24653063077899 -51 2\
    7055680565280769;951348916631 -51 27055680558993408;-6736398377127 -50 27055680558989320;-\
    12167904755873 -51 27055680558989313;11959439306037 -50 27055680556896256;290592762031 -4\
    8 27055680556892224;6367053135629 -51 27055680556892161;-1765053914053 -49 270556805547991\
    04;-8591133542861 -50 27055680554795520;6613642092499 -51 27055680554795009;-1500979876774\
    3 -51 27055680550633472;7516580879533 -51 27055680550604800;-10871697817055 -51 2705568055\
    0600712;10614859507439 -50 27055680550600705;46069122623605 -52 27055680548536320;60836949\
    890531 -52 27055680548507648;1523738750525 -48 27055680548503616;32271048591371 -51 270556\
    80548503553;2536600701261 -47 27055680546439168;91238834189325 -52 27055680546410496;-1232\
    218097509 -48 27055680546406912;21847758974579 -50 27055680546406401;11634654532875 -51 27\
    055680498176000;-4859882008403 -49 27055680498171912;-341546166399 -48 27055680498171905;3\
    613993453681 -48 27055680479330304;10299329600761 -50 27055680479301632;276181307343 -51 2\
    7055680479298048;14579105899667 -51 27055680479297600;549673960183 -48 27055680479297537;3\
    7694299788307 -52 27055680477204480;-8299666407111 -50 27055678411509760;-30506816287427 -\
    51 27055678411505672;207071233333 -50 27055678411505665;1859168101725 -49 2705567840940857\
    6;-18974571227519 -51 27055678409408513;-15764469021273 -51 27055678403149824;-3915381141 \
    -49 27055678403117064"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem rightWindowLength32 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 16384).take 438) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows).drop
        0).take 438 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 438 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "167940308613988636764634381903494709815612578721402970036812054006790\
    7659393071681577101567229134839040992720900399299236559383263596488753161554268083380307\
    8600142288176380289991109138375169151720181557598469683461126591134120996438293358445709\
    1165062439785289045")
    (EN.Certificate.ReplayResidualRows.BlockSource331.rows.take 74)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 16384).take 438) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "19647473525441 -51 27055678403117057;\
    -15870698561357 -50 27055678401052672;1257268245411 -49 27055678401019968;4353208789471 -5\
    1 27055678401019905;13912625762673 -50 27055678398923264;7985429824859 -51 270556783989227\
    53;3010847872041 -51 27039188096417792;-9333812118921 -50 27039188096385536;-631862256267\
    5 -51 27039188088000512;9118802983585 -50 27039188087996928;2299337515337 -48 270391880796\
    40576;9204687484487 -51 27039188079608320;-3437838822515 -49 27039187962200064;92610465781\
    49 -50 27039187962167808;5827870131707 -51 27039187953811456;-10949753858383 -50 270391879\
    53782784;-7580560573711 -50 27039187953779200;10353002265921 -51 27039187951685632;-164873\
    83261739 -51 27039187951682048;-40479422386389 -51 27039187949588480;14756700895863 -51 27\
    039187949584896;10179795022049 -51 27039187945422848;33165445574507 -51 27039187945390592;\
    10440204143875 -50 27039187943325696;1908770490705 -48 27039187943293440;18180062514465 -5\
    0 27039187941228544;20067811482437 -51 27039187941196288;15604201987683 -51 27039187827953\
    664;1370759068489 -50 27039187827950080;-35374876105109 -51 27039187825856512;-89176042422\
    07 -51 27039187825852928;20931570881397 -50 27039187821662208;-13806870120557 -50 27039187\
    821658624;-8866289501805 -51 27039187811205120;1436614908317 -50 27039187811176448;-547301\
    6700377 -50 27039187811172864;23060210973907 -51 27039187807010816;44584104222039 -51 2703\
    9187806982144;-9939026410137 -51 27039187806978560;-7392648200773 -50 27039187804913664;-8\
    886190573627 -51 27039187804881408;-2997630155859 -50 27039187802787840;17697432887743 -5\
    1 27039119913779208;-24496021922097 -51 27039119645376512;-8411386266199 -51 2703911964534\
    7840;-59621092011 -43 27039119645344256;9902207725929 -50 27039119645343752;2847069507345 \
    -50 27039119643279360;-9924214070475 -51 27039119643247104;20142358968085 -51 270391196432\
    46593;69711849376857 -52 27039119636987904;3705562916945 -49 27039119636959232;28119752141\
    423 -50 27039119636955137;25233970301029 -51 27039119511158784;-28870554302417 -51 2703911\
    9511130112;12352208385881 -51 27039119511126528;36767478926065 -51 27039119511126080;14891\
    790097069 -50 27039119511126024;-22499702029417 -50 27039119509061632;-11474397262081 -51 \
    27039119509032960;-5214936756023 -49 27039119509029376;-180453789443 -49 27039119509028928\
    \x3b-1525369856353 -48 27039119509028872;-2614972165831 -49 27039119509028865;-13730155145\
    17 -50 27039119506964480;10295008300895 -51 27039119506932224;7574358501955 -49 2703911950\
    6931720;-2190867873631 -51 27039119506931713;850430066581 -47 27039119504867328;-247021605\
    0947 -51 27039119504835072;-199823143089 -47 27039119504834624;-6392708598507 -49 27039119\
    504834568;37669673508725 -50 27039119502770176;1350372646365 -49 27039119502741504;2053547\
    7286747 -51 27039119502737472;24306985496177 -51 27039119502737416;-6243699494253 -51 2703\
    9119502737409;68510731200609 -51 27039119500673024;2972506017765 -50 27039119500644352;-46\
    82741358771 -49 27039119500640264;38711458842527 -51 27039119500640257;8746535267903 -49 2\
    7039119498575872;37849003984129 -51 27039119498547200;43302162400141 -51 27039119498543168\
    \x3b3807715712303 -48 27039119498543112;10882845915101 -50 27039119376941056;-657241841498\
    7 -51 27039119376908800;290592762031 -48 27039119376908296;1794492710067 -49 2703911936855\
    2448;15008535077637 -51 27039119368523776;3817794274067 -50 27039119368520192;-78435935652\
    97 -50 27039119368519681;14230604019507 -50 27039119364358144;-7268641075881 -50 270391193\
    64329472;-2153524800573 -48 27039119364325888;731957504397 -51 27039119364325440;-12167904\
    755873 -51 27039119364325384;-2436066067439 -49 27039119364325377;8269602551003 -49 270391\
    19360163840;1334008495827 -48 27039119360131584;893550664505 -47 27039119360131073;1873416\
    617283 -50 27039119242723328;-7631175566471 -51 27039119242691072;-4047197892875 -51 27039\
    119242690624;1046538817533 -48 27039119242690568;2353785522191 -47 27039119234334720;-6053\
    090934303 -49 27039119234306048;-33053904792525 -51 27039119234302464;-107459627663 -47 27\
    039119234302016;115055036139 -48 27039119234301960;-1495001950089 -47 27039119234301953;21\
    65155427315 -47 27039119232237568;5264147551413 -51 27039119232208896;-15163902851883 -51 \
    27039119232205312;-21235573782847 -51 27039119232204864;-16757684868743 -51 27039119232204\
    808;97608171557 -48 27039119232204801;19255084298239 -49 27039119230140416;-9207597405845 \
    -50 27039119230111744;2113828018469 -51 27039119230108160;7510089998829 -50 27039119230107\
    712;-2013224314555 -49 27039119230107656;521685088851 -50 27039119225946112;2025909962340\
    5 -51 27039119225913856;1523738750525 -48 27039119225913408;14579105899667 -51 27039119225\
    913352;2769609815447 -51 27039119225913345;2360504994043 -47 27039119223848960;40276901521\
    53 -48 27039119223816704;276181307343 -51 27039119223816200;9671441607655 -50 270391192238\
    16193;-308527029713 -46 27039119221751808;30442178500031 -51 27039119221719552;-1232218097\
    509 -48 27039119221719104;-14350115835415 -51 27039119108505600;-11736033434171 -51 270391\
    19108476928;-2272278420215 -49 27039119108473344;-133663775145 -49 27039119108472840;29085\
    552056863 -51 27039119106408448;-2866277194827 -51 27039119106379776;-1377631059915 -48 27\
    039119106376192;-5927928038709 -50 27039119106375688;-11764840753375 -51 27039119106375681\
    \x3b55606241840987 -51 27039119102214144;-2214639133419 -50 27039119102185472;-31315625305\
    49 -48 27039119102181888;2397015475857 -48 27039119102181440;-28237533084981 -51 270391191\
    02181384;-4980220540237 -51 27039119102181377;-14162526787173 -51 27039119100116992;570170\
    5831613 -49 27039119100088320;-20991960909467 -51 27039119100084232;-5484840525197 -50 270\
    39119100084225;-3767653435 -43 27039119095922688;-13130853046663 -51 27039119095894016;-13\
    80607565987 -48 27039119095889984;15651046171635 -50 27039119095889928;-13343349827191 -5\
    1 27039119095889921;-709654490305 -51 27039119091728384;3469209641447 -51 2703911909169971\
    2;-4452522641453 -50 27039119091696128;10614859507439 -50 27039119091695624;2703490888311 \
    -50 27039119091695617;-1657064616255 -51 27039119087534080;18398802781323 -51 270391190875\
    05408;3125273010397 -50 27039119087501824;-10871697817055 -51 27039119087501376;5496739601\
    83 -48 27039119087501320;4787390681495 -49 27039119087501313;-1093909392753 -51 2703911908\
    5436928;6553677047813 -51 27039119085404672;32271048591371 -51 27039119085404168;131143186\
    98837 -51 27039119085404161;102179710457427 -52 27039119083339776;8836132281529 -50 270391\
    19083311104;21847758974579 -50 27039119083307016;112516939337677 -52 27039119083307009;156\
    8560420563 -51 27039115079876608;-13978419946133 -50 27039115079847936;1373957153001 -48 2\
    7039115075649600;-5704309789095 -50 27039115075649544;-12932563675185 -50 2703911507355648\
    0;8081501618641 -51 27039115065196544;9247169888523 -50 27039115065167872;-2597774243629 -\
    49 27039114945626176;-35441640252551 -51 27039114945626120;255815789897 -46 27039114939367\
    424;128395496973 -44 27039114939338752;-16469254049425 -51 27039114939334720;3009072164095\
    3 -51 27039114939334664;-4284492711743 -50 27039114937237512;-11493513241135 -50 270391149\
    30978816;-4610089994355 -49 27039114930950144;11449611413121 -51 27039114930946112;1517046\
    902891 -49 27039114930946056;-1667559396045 -51 27039114928881664;3520996064831 -51 270391\
    14928852992;-3620716085243 -51 27039114928848904;3047446133909 -50 27039114926751808;13001\
    095456357 -51 27039114926751752;3267252247115 -51 27039114813505544;5904983671589 -50 2703\
    9114811412480;7530421951025 -51 27039114811408392;-10992480190833 -51 27039114807218176;25\
    77498699747 -49 27039114807214144;-10304743099703 -50 27039114807214088;-9558430267915 -5\
    0 27039114796761088;-7714048934893 -50 27039114796732416;-1591911280505 -48 27039114796728\
    328;6552398549285 -50 27039114792566784;14132256586263 -51 27039114792538112;-289105622395\
    3 -49 27039114792534080;22287351821703 -51 27039114792534024;3768955404383 -51 27039114788\
    343808;-3077419657601 -50 27036989542895616;8439608692737 -50 27036989542891584;9293258859\
    173 -49 27036989540798464;-5359295065217 -51 27036989540794880;25974585457359 -50 27036989\
    406580736;10090227993261 -51 27036989406577152;20932150044163 -51 27036989406576704;-23607\
    61692413 -49 27036989402386432;-995330960621 -47 27036989402382400;-46233931642953 -51 270\
    36989006053376;5178778682673 -48 27036989006024704;4245871392397 -51 27036989006020672;977\
    6951140465 -50 27036989003956224;-308356927717 -47 27036989003927552;5442928050297 -51 270\
    36989003923968;-17220884531301 -51 27036989003923520;365025840069 -47 27036988999761920;-1\
    2652064107715 -49 27036988999733248;2683209729155 -49 27036988999729664;29455161742043 -5\
    1 27036988999729216;-15102188037591 -50 27036988997636096;-193938546829 -50 27036988997632\
    064;-238774286595 -51 27036988995538944;-19331447721 -48 27036988995534912;1372851391559 -\
    50 27036988989276160;5001680455947 -50 27036988989247488;1827573172805 -49 270369889892434\
    56;46090172204293 -51 27036988987179008;16794659528181 -50 27036988987150336;182565322678\
    3 -48 27036988987146304;1241915548271 -47 27036988871835648;15873662588537 -51 27036988871\
    806976;-3773934824737 -50 27036988871803392;-10501086213037 -51 27036988871802944;40502231\
    2913 -46 27036988869738496;5531726581797 -49 27036988869709824;1588221221733 -50 270369888\
    69706240;18330660868029 -50 27036988869705792;-48849853890647 -51 27036988865544192;-13471\
    1489091 -50 27036988865515520;2124800683889 -51 27036988865511936;-10257090212953 -51 2703\
    6988865511488;169533464049 -44 27036988863447040;3226657146157 -49 27036988863418368;-3335\
    4105824057 -51 27036988863414784;199085286409 -47 27036988863414336;7529521841377 -49 2703\
    6988861349888;-31158970560441 -51 27036988861321216;-11099282415119 -51 27036988861317632;\
    -12987524907725 -51 27036988861317184;40964882607621 -51 27036988859224064;-3689921613409 \
    -50 27036988859220032;-47471912317181 -51 27036988857126912;91692249703 -51 27036988857123\
    328;-603804355129 -50 27036988857122880;39144785810431 -51 27036988855058432;2341691085235\
    1 -51 27036988855029760;-600673433017 -50 27036988855026176;106366477381 -51 2703698885502\
    5728;14978777434937 -49 27036988852961280;4204560102505 -49 27036988852932608;195105510760\
    31 -51 27036988852929024;35119493036761 -51 27036988852928576;-10372812849953 -51 27036988\
    850864128;13253812256629 -51 27036988850835456;1149479819545 -49 27036988850831424;3861427\
    1851877 -51 27036988848766976;20067811482437 -51 27036988848738304;-1376601397913 -51 2703\
    6988848734720;16209312549721 -51 27036988848734272;-2590298215807 -49 27036988802600960;79\
    2226440961 -49 27036988802597376;475450944209 -51 27036988802596928;220233359165 -51 27036\
    988798406656;659280197667 -50 27036988798402624;24989802184433 -50 27036988785852416;16715\
    580142543 -50 27036988785823744;-2130503419897 -51 27036988785820160;-4592239053621 -51 27\
    036988785819712;13533229987609 -51 27036988781658112;31862600316507 -51 27036988781629440;\
    -2643745975045 -51 27036988781625856;408704053031 -51 27036988781625408;-102421219633 -51 \
    27036988779532288;-1388090920597 -50 27036987395411968;11167265543785 -51 2703698739540793\
    6;-5234860769507 -51 27036987393314816;32877091741209 -51 27036987393311232;-1264757765155\
    1 -51 27036987393310721;22752729035549 -51 27036987259097088;-15216056066377 -50 270369872\
    59093504;13723893080177 -51 27036987259093056;185785869935 -44 27036987259092993;413169193\
    2637 -50 27036987254902784;-16798949258149 -51 27036987254898752;114611573327 -48 27036986\
    858569728;-120280920615 -50 27036986858541056;3972230598923 -50 27036986858537024;75997226\
    74401 -51 27036986858536968;-22791407418047 -51 27036986856472576;3465349720225 -50 270369\
    86856443904;10226591925971 -51 27036986856440320;28249763518159 -51 27036986856439872;3312\
    535339835 -50 27036986856439809;25383325235405 -51 27036986852278272;-5758137878763 -50 27\
    036986852249600;159957269381 -49 27036986852246016;61821204518777 -51 27036986852245568;29\
    64443030649 -50 27036986852245512;10940545567239 -51 27036986852245505;-58989742751 -43 27\
    036986850152448;-25459241722255 -51 27036986850148416;-15657992699 -49 27036986850148353;-\
    808287322533 -51 27036986848055296;2310293414365 -51 27036986848051264;-26379168169319 -5\
    1 27036986848051208;3445436721383 -49 27036986841792512;11870999276179 -51 270369868417598\
    08;227460297357 -45 27036986841759745;14008418271773 -51 27036986839695360;784978931811 -4\
    7 27036986839662656;5485554394471 -50 27036986839662600;-4222987974469 -51 270369867243520\
    00;5615970974289 -51 27036986724323328;-34982021947951 -51 27036986724319744;-70417412293 \
    -47 27036986724319296;6115933234997 -50 27036986724319240;-20219255275249 -50 270369867222\
    54848;2380827616937 -47 27036986722226176;-40665754912981 -50 27036986722222592;2015722943\
    9437 -51 27036986722222144;1507209582971 -51 27036986722222081;-658648288145 -51 270369867\
    18060544;693842333635 -51 27036986718031872;-21066293388567 -51 27036986718028288;-2548112\
    78653 -45 27036986718027840;3866779570865 -50 27036986718027777;563346200553 -51 270369867\
    15963392;-15580862451993 -51 27036986715934720;21082998258641 -51 27036986715931136;596738\
    258179 -47 27036986715930688;-9088792593537 -51 27036986715930632;8604310870685 -50 270369\
    86715930625;1564186287127 -51 27036986713866240;-7970258501341 -50 27036986713837568;72797\
    30903413 -51 27036986713833984;-1478351523857 -46 27036986713833536;9060630982277 -51 2703\
    6986713833480;-9406985960015 -50 27036986713833473;-12455904224485 -51 27036986711740416;-\
    8375523134217 -49 27036986711736384;-15618929074739 -51 27036986711736321;-2015913588313 -\
    49 27036986709643264;-6440731141085 -48 27036986709639680;10161114236915 -50 2703698670963\
    9232;-5562549264717 -50 27036986709639169;21458192801381 -50 27036986707574784;-1179060276\
    673 -50 27036986707542528;5554649045701 -49 27036986707542080;-15778872823231 -51 27036986\
    707542024;-5257567985715 -50 27036986707542017;-8265144177749 -51 27036986705477632;-24933\
    289143891 -51 27036986705445376;-19873505348305 -51 27036986705444928;-13416655252749 -51 \
    27036986705444872;7672119686025 -51 27036986705444865;1855445370929 -50 27036986703380480;\
    2739035944081 -51 27036986703347776;25973129649217 -51 27036986703347713;11396181640375 -5\
    1 27036986701283328;35300808380051 -51 27036986701251072;25413168907599 -51 27036986701250\
    624;18879813135283 -51 27036986701250561;3137731472593 -51 27036852171079680;237731650234\
    5 -48 27036852171046920;3590028529135 -51 27036851902644224;1586147143537 -49 270368519026\
    15552;-10774757881217 -50 27036851902611968;9072981785883 -50 27036851902611464;1384655624\
    071 -49 27036851900547072;4592822113997 -50 27036851900514816;25092930905189 -51 270368518\
    94255616;-11547628070813 -51 27036851894226944;47782471497013 -51 27036851835535360;-20905\
    66723529 -50 27036851835506688;1493641538445 -48 27036851835502656;-9103287920887 -51 2703\
    6851835502600;-12221753636655 -51 27036851833438208;1577369630649 -51 27036851833409536;10\
    295008300895 -51 27036851833405952;-1582160476027 -51 27036851833405504;-3958272776397 -5\
    0 27036851829243904;-5214936756023 -49 27036851829211648;9852175895733 -51 270368518292111\
    44;39261799873127 -51 27036851827146752;23974989561 -46 27036851827118080;12352208385881 -\
    51 27036851827114496;11697594895327 -50 27036851827113992;8498647458867 -50 27036851825049\
    600;5012092031559 -50 27036851825020928;136295947161 -48 27036851825016840;-5537814544593 \
    -50 27036851701317632;452917701719 -50 27036851701285376;-8683231245333 -51 27036851701284\
    872;24652217255239 -50 27036851692929024;1818704219773 -49 27036851692900352;-288705543024\
    17 -51 27036851692896768;2622665820261 -50 27036851692896264;5340159573111 -49 27036851690\
    831872;-5590197288809 -51 27036851690803200;-2470216050947 -51 27036851690799616;-19231441\
    926135 -51 27036851690799112;18880739680289 -50 27036851686637568;37849003984129 -51 27036\
    851686605312;6476979592503 -50 27036851634208768;-11403401177535 -50 27036851634176512;857\
    0201525143 -49 27036851634176008;-3779111620443 -48 27036851625820160;31485107800793 -51 2\
    7036851625791488;1299013866049 -48 27036851625787904;991280063889 -49 27036851623723008;-8\
    459529028075 -50 27036851623694336;-15163902851883 -51 27036851623690752;-4941754130307 -4\
    9 27036851623690304;21096005331115 -50 27036851623690248;2645826879007 -50 270368516195287\
    04;-10005434858967 -50 27036851619496448;-33078479484321 -51 27036851619495944;71238420356\
    07 -50 27036851617431552;-799623684719 -49 27036851617399296;32352146064831 -51 2703685149\
    9991040;4179975756407 -49 27036851499958784;-2995179067243 -50 27036851499958336;-54149901\
    13983 -51 27036851499958280;-14666115246709 -51 27036851497893888;-17967988866825 -51 2703\
    6851497865216;3806956228559 -51 27036851497861632;3105576283099 -50 27036851497861184;5172\
    7638578189 -51 27036851493699584;30342964641403 -51 27036851493667328;-14141658940889 -51 \
    27036851493666880;9897591662045 -51 27036851493666824;30404762176183 -51 27036851491602432\
    \x3b4697772376975 -49 27036851491573760;-25915839672473 -51 27036851491570176;130904148384\
    81 -51 27036851491569672;48275631373725 -51 27036851489505280;-683309900169 -48 2703685148\
    9476608;-2153524800573 -48 27036851489473024;-9501416339355 -51 27036851489472576;-3442128\
    71299 -47 27036851489472520;-1702897028217 -49 27036851485310976"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-8995723505871 -51 270368\
    51485282304;-22868460109539 -51 27036851485278720;9359771401537 -51 27036851485278272;-112\
    96940365321 -50 27036851485278216;16253169760365 -51 27036851483213824;-17590191799359 -5\
    1 27036851483185152;806005950817 -50 27036851483181568;-319194627937 -49 27036851483181120\
    \x3b-1378731582033 -49 27036851483181064;35003023968805 -51 27036851481116672;-60631774791\
    99 -50 27036851481084416;16584463792563 -51 27036851481083912;3850026566067 -49 2703685147\
    9019520;10157886185023 -51 27036851478987264;372637646167 -46 27036851478986816;2175360154\
    073 -51 27036851478986760;22725964935899 -51 27036851365773312;-14860254077057 -51 2703685\
    1365744640;-3970791940687 -49 27036851365741056;-15885142105193 -51 27036851365740608;-998\
    9475948427 -51 27036851365740552;-4923897226699 -50 27036851363676160;-25384177199697 -51 \
    27036851363647488;19210754987883 -51 27036851363643904;-10497319815321 -51 270368513636434\
    56;10913491716067 -50 27036851359481856;-2214639133419 -50 27036851359453184;-499083833547\
    5 -49 27036851359449600;9571402271519 -51 27036851359449152;-6308833523123 -50 27036851359\
    449096;229604389799 -51 27036851357384704;-22501892485729 -50 27036851357356032;-763117556\
    6471 -51 27036851357352448;-7378768222355 -51 27036851357351944;23221483244931 -50 2703685\
    1355287552;21364146306289 -51 27036851355258880;2113828018469 -51 27036851355255296;835365\
    9597519 -50 27036851355254792;27160910693021 -51 27036851351093248;-1811757852921 -47 2703\
    6851351064576;-9207597405845 -50 27036851351060992;5898052023459 -51 27036851351060488;671\
    4503449953 -51 27036851348996096;300375578937 -47 27036851348967424;65937212914635 -51 270\
    36851348963840;-3221992566739 -49 27036851348963392"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 74).take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "11180309186699 -51 27036851348963336;\
    -27751324270915 -50 27036851346898944;24105821926607 -51 27036851346870272;19679501148283 \
    -50 27036851346866688;76694008817 -50 27036851346866240;-2765952847079 -50 270368513468661\
    84;-1249879453143 -47 27036851344801792;3929778165987 -51 27036851344773120;2669409404931 \
    -50 27036851344769536;9270677919053 -51 27036851344769088;4611420371853 -48 27036851344769\
    032;-25552893825993 -51 27036851342704640;2764512029279 -50 27036851342672384;-29318034426\
    17 -50 27036851342671880;8467385321795 -51 27036851340607488;12807129842445 -50 2703685134\
    0578816;30442178500031 -51 27036851340575232;6388455411179 -49 27036851340574728;-59879174\
    40997 -51 27036847808974848;2461693196731 -50 27036847806877696;8679652951943 -51 27036847\
    806873601;-10488198099131 -51 27036847672659968;943685507425 -51 27036847672655873;3751835\
    437731 -51 27036847339241472;3496299549617 -51 27036847339212800;-815571470143 -49 2703684\
    7339208712;887332561753 -51 27036847337144320;-1824290586989 -49 27036847337115648;-359146\
    9374571 -48 27036847337111553;-3952558826515 -49 27036847332950016;6330426174919 -50 27036\
    847332921344;6351680429101 -51 27036847332917256;-6373051116507 -50 27036847332917249;-120\
    79392151417 -51 27036847328727040;1356703531661 -49 27036847328722945;-23381352158417 -51 \
    27036847322464256;12017256278101 -50 27036847322435584;-13372519620467 -51 270368473224314\
    89;28217310549583 -51 27036847272132608;-12854196205589 -51 27036847272103936;498664179348\
    9 -50 27036847272099848;5534627343847 -50 27036847270035456;-1252215256953 -47 27036847270\
    006784;-12859634504771 -51 27036847270002689;-3546494263243 -51 27036847265841152;-9161783\
    66763 -48 27036847265812480;160446793089 -50 27036847265808392;-6778191774339 -49 27036847\
    265808385;-3397635972609 -50 27036847263715328;-3084287755505 -49 27036847263711233;240861\
    72629299 -51 27036847261646848;-2996128306859 -51 27036847261618176;19579432856381 -51 270\
    36847261614088;27384531262045 -51 27036847255355392;-1594287584217 -49 27036847255326720;-\
    2703556711399 -51 27036847255322632;5243398809741 -51 27036847255322625;3076674603315 -50 \
    27036847253258240;11387563008427 -51 27036847253229568;-3778217356651 -50 2703684725322548\
    0;-40626580856185 -51 27036847205023744;-5387369349645 -50 27036847204990984;-681435728167\
    1 -51 27036847202926592;17309591259543 -50 27036847202897920;-5703199804931 -50 2703684720\
    2893825;5195286954551 -50 27036847198732288;219172553295 -46 27036847198699528;37044948995\
    243 -51 27036847196635136;4830925740163 -50 27036847196606464;-14425702771221 -51 27036847\
    196602376;22998477310767 -51 27036847196602369;-18886514022279 -51 27036847194537984;16570\
    850603709 -51 27036847194509312;3173086151297 -50 27036847194505224;-3592551045119 -51 270\
    36847194505217;52751518543855 -51 27036847190315008;-8835188236863 -51 27036847190310913;6\
    162574875155 -49 27036847188246528;-13057863876125 -51 27036847188217856;-1781171400801 -5\
    0 27036847188213768;-374893108721 -49 27036847188213761;-1557656447257 -51 270368471861493\
    76;-1861901240523 -51 27036847186120704;-7068190337407 -51 27036847186116616;-421192954287\
    3 -51 27036847186116609;5427991199987 -51 27036847184052224;18314237811585 -51 27036847184\
    019464;-9000693107233 -51 27036847068708864;-3548440897365 -50 27036847068680192;-79517543\
    45993 -50 27036847068676097;-1337023168587 -51 27036847064485888;-3396838209315 -49 270368\
    47064481793;-1973320440677 -49 27036847054028800;-3306373800573 -48 27036847054000128;-187\
    1615730357 -50 27036847053996040;-28140910890537 -51 27036847053996033;-22013459180429 -5\
    1 27036847051931648;7566566611213 -51 27036847051902976;-814288074513 -50 2703684705189888\
    8;446593334999 -48 27036847051898881;-9796267972659 -51 27036847049834496;-6663287961613 -\
    51 27036847049805824;13082065427445 -51 27036847049801736;277799890617 -47 270368470498017\
    29;-12554762943433 -51 27036847045611520;-114113355545 -45 27036847045607425;-280659159685\
    9 -50 27036783109767168;11643716314083 -51 27036783109734408;-3373610199959 -51 2703678310\
    9734401;4571774472103 -49 27036783107670016;2827840048075 -51 27036783107641344;3243724606\
    277 -51 27036783107637249;5375759737975 -50 27036783105572864;-3018993256753 -51 270367831\
    05540104;-31425764196599 -51 27036782644199424;-8625605053347 -50 27036782644170752;-30202\
    21039751 -50 27036782644167168;9752189012457 -50 27036782644166720;-222505718775 -47 27036\
    782644166657;3357515612919 -51 27036782640005120;12710754318717 -51 27036782639972416;6507\
    27798323 -48 27036782639972353;-1163887351577 -48 27036782635810816;-2125519432205 -49 270\
    36782635782144;775927271845 -49 27036782635778056;2228819713469 -48 27036782635778049;-483\
    21207785875 -51 27036782627422208;5930552057221 -50 27036782627389952;-1127693129777 -48 2\
    7036782627389448;-953465374473 -50 27036782627389441;1133689868073 -46 27036782623227904;-\
    427155208749 -49 27036782623195648;6618078629163 -50 27036782623195144;-11072558222807 -5\
    0 27036782623195137;7511446733899 -51 27036782621130752;-3373601919251 -51 270367826211020\
    80;14445340784199 -50 27036782621097985;-2247729405273 -51 27035890031267840;423031789964\
    1 -49 27035889360207872;6698817859285 -51 27035889360179200;-11250612757929 -51 2703588935\
    8110720;2528928489943 -49 27035889358082048;15379132361015 -50 27035889351790592;-37826021\
    30835 -51 27035889347596288;3922477086831 -50 27035889345499136;9108173972899 -50 27035889\
    343430656;19092780327465 -51 27035889343401984;21046274431101 -51 27035889339236352;168489\
    94414173 -51 27035889339207680;607292786613 -47 27035889337139200;24384631571875 -51 27035\
    889337110528;-10468683204335 -50 27035889290973184;35612666359753 -51 27035889270030336;26\
    722617136547 -51 27035889270001664;5892839092085 -51 27035889267904512;44891864377377 -52 \
    27035887881682945;816082640335 -51 27035887212691464;-7269340651849 -50 27035887210594816;\
    9656279417043 -51 27035887210594305;-4606233515801 -51 27035887204302856;16430579967149 -5\
    1 27035887204302849;2701124827533 -50 27035887200108608;2308960868715 -50 2703588720010854\
    5;564877610421 -48 27035887198011904;-19646336506947 -51 27035887198011393;81532106691849 \
    -52 27035887195914248;-11213018346981 -51 27035887195914241;2949394823223 -51 270358871917\
    20000;-1894013608943 -49 27035887191719937;83336050572337 -52 27035887189623296;3738487607\
    1455 -51 27035887189622785;30907345475089 -51 27034790381228032;4388404462377 -50 27034790\
    043615232;7418122442363 -51 27034790043586560;12279788683211 -51 27034790041489408;4582484\
    8878223 -51 27034790033129472;40264602962033 -51 27034790033100800;-1069337926173 -48 2703\
    4789848580096;8277610139421 -51 27034789848551424;-10860412065197 -50 27034789842288640;70\
    68107629295 -50 27034789842259968;-763320578283 -51 27034789840191488;12658780070669 -50 2\
    7034789840162816;38973426240609 -51 27034789835968512;-16521941443757 -51 2703478983387136\
    0;32544754849681 -51 27034789831802880;7782162654489 -50 27034789831774208;7841697767501 -\
    49 27034789827608576;85895359092003 -51 27034789827579904;112204474384017 -52 270347898255\
    11424;39951682835831 -51 27034789825482752;-1221405176417 -51 27034789775151104;4631431705\
    783 -49 27034789764694016;12993971276399 -51 27034789764665344;11943583395651 -51 27034789\
    758402560;-11124219858143 -51 27034789758373888;31584727611335 -51 27034789756276736;13135\
    069192847 -51 27034788233740800;1046538817533 -48 27034788233740296;17697432887743 -51 270\
    34788231643200;-1077573917557 -51 27034787896098880;228300601269 -47 27034787896098824;268\
    1843164869 -51 27034787701064192;-8297432129173 -51 27034787701063688;25641939441107 -51 2\
    7034787694772736;14891790097069 -50 27034787694772288;-2013224314555 -49 27034787694772232\
    \x3b-1502353568739 -51 27034787692675584;-1746949131269 -51 27034787692675080;144932629452\
    69 -51 27034787688480832;-17302293110305 -50 27034787688480776;-445530965793 -48 270347876\
    86384128;-6392708598507 -49 27034787686383624;-4421857019927 -50 27034787684286976;-213380\
    38491189 -51 27034787684286472;-36163883980471 -51 27034787680092224;24688450250771 -51 27\
    034787680092168;4425929936037 -50 27034787677995520;3807715712303 -48 27034787677995016;65\
    38454767221 -50 27034515574652928;30848592743405 -51 27034515574620224;9293258859173 -49 2\
    7034515570458624;-11746958552045 -51 27034515570426368;13606441929977 -51 2703451557042592\
    0;2084610480971 -47 27034515503349760;-16854416326287 -51 27034515503321088;-436781985876\
    1 -48 27034515503317504;9892985603915 -50 27034515503317056;-130979334891 -50 270345155012\
    19904;6176041124311 -50 27034515436240896;1978374083 -49 27034515436212224;34822999481653 \
    -51 27034515436208640;-44835431444999 -51 27034515436208192;-1430011782117 -51 27034515434\
    143744;452458066381 -48 27034515434115072;-8031984183213 -51 27034515434111040;18461442520\
    169 -51 27034515432046592;355215897055 -48 27034515432017920;203320201265 -51 270345152391\
    08608;29919814203325 -51 27034515239079936;32133817409553 -51 27034515239076352;1055191222\
    43 -48 27034515239075904;31377909244219 -51 27034515234914304;888472065831 -48 27034515234\
    885632;6552113986375 -51 27034515234882048;-26428928869027 -51 27034515234881600;-12713293\
    312595 -51 27034515232817152;-9816386497307 -51 27034515232788480;-16095780013391 -51 2703\
    4515232784896;-6817589902545 -51 27034515232784448;-73940783749 -47 27034515230720000;1383\
    979100151 -50 27034515230691328;10308074817677 -51 27034515230687744;17482996144763 -51 27\
    034515230687296;19696726965499 -51 27034515226525696;-12445434919971 -51 27034515226497024\
    \x3b-18206376099821 -51 27034515226492992;3030801585183 -50 27034515224428544;594931000239\
    7 -49 27034515224399872;-8751128817309 -51 27034515224396288;4183816324805 -51 27034515224\
    395840;5924087900777 -51 27034515167805440;-3197312963249 -51 27034515167776768;5442928050\
    297 -51 27034515167773184;-193938546829 -50 27034515167772736;17685925554707 -51 270345151\
    65708288;-18572554303097 -51 27034515165679616;-11099282415119 -51 27034515165675584;-7027\
    592531779 -51 27034515163611136;20459612071177 -51 27034515163582464;6453493077347 -49 270\
    34515157319680;38973548378941 -51 27034515157291008;2683209729155 -49 27034515157287424;19\
    9085286409 -47 27034515157286976;13628391355413 -50 27034515155222528;1461950223947 -49 27\
    034515155193856;-18374212391303 -50 27034515100696576;317215049815 -49 27034515100664320;7\
    1586262733 -50 27034515100663872;-8637804172631 -51 27034515098599424;-211076455691 -49 27\
    034515098570752;-23692023817613 -51 27034515098566720;-7694903824901 -50 27034515096502272\
    \x3b19649918075009 -51 27034515096473600;-24295599484115 -51 27034515096469568;99798015496\
    87 -50 27034515090210816;38567553941765 -51 27034515090182144;163838224829 -46 27034515090\
    178560;-693556859965 -48 27034515090178112;-10549947582399 -51 27034515088113664;820021335\
    9129 -51 27034515088084992;1827573172805 -49 27034515088080960;17978787495789 -51 27034515\
    086016512;1825653226783 -48 27034515085983808;15954874337093 -50 27034514970673152;-196220\
    73679377 -51 27034514970644480;-11629031291195 -51 27034514970640896;477929875699 -48 2703\
    4514970640448;11218358013573 -50 27034514966478848;-215846783361 -51 27034514966450176;-47\
    76228357007 -51 27034514966446592;4002734172797 -51 27034514966446144;-1792790725295 -48 2\
    7034514964381696;755627152303 -51 27034514964353024;7657188445653 -51 27034514964349440;59\
    25155991109 -50 27034514964348992;1945465267659 -48 27034514962284544;-36555514167421 -51 \
    27034514962255872;7619661536465 -51 27034514962252288;1117584883329 -51 27034514962251840;\
    35040782004965 -50 27034514958090240;-789175332079 -48 27034514958061568;-13919153717309 -\
    50 27034514958057984;-4086347685115 -51 27034514958057536;-11880312819585 -49 270345149559\
    93088;8030356482745 -51 27034514955964416;12880907638921 -50 27034514955960832;-1667427649\
    723 -50 27034514955960384;21227403108365 -50 27034514953895936;-12460619053611 -51 2703451\
    4953867264;19510551076031 -51 27034514953863680;-2130503419897 -51 27034514953863232;45474\
    675909127 -51 27034514951798784;-13187399361745 -51 27034514951770112;-600673433017 -50 27\
    034514951766528;-4592239053621 -51 27034514951766080;3745547097659 -50 27034514949701632;1\
    4134047773069 -50 27034514949672960;-2643745975045 -51 27034514949668928;5296972058245 -4\
    9 27034514947604480;11931655867039 -50 27034514947575808;-1376601397913 -51 27034514947572\
    224;-37537334232839 -51 27034514899369984;1605631412223 -48 27034514899341312;-48923632092\
    41 -49 27034514899337728;-18802160526697 -51 27034514899337280;-16410733412129 -51 2703451\
    4897272832;-1292707070985 -48 27034514897244160;485547494611 -49 27034514897240128;-911064\
    142011 -49 27034514895175680;20010300092399 -51 27034514895147008;9511818172943 -49 270345\
    14895142976;-2672502070771 -50 27034514888884224;151299168099 -48 27034514888855552;127659\
    10708631 -51 27034514888851968;3493536451991 -49 27034514888851520;22168267241243 -51 2703\
    4514886787072;736300819891 -47 27034514886758400;106366477381 -51 27034514886754368;169010\
    2507475 -51 27034514884689920;12062069528521 -51 27034514884661248;35119493036761 -51 2703\
    4514884657216;-5635920592103 -50 27034514880495616;18773175489681 -51 27034514880466944;11\
    49479819545 -49 27034514880463360;408704053031 -51 27034514880462912;203946461743 -46 2703\
    4514878398464;4767746418905 -51 27034514878369792;16209312549721 -51 27034514878365760;199\
    40850668175 -51 27034513427136576;-3026636605739 -50 27034513422942720;5160308348451 -50 2\
    7034513422942272;1282563935891 -49 27034513355833856;8662447396645 -51 27034513355833408;-\
    2262537938021 -51 27034513353736256;-3363526240085 -50 27034513288724992;-31135210436271 -\
    51 27034513288724544;-4575017460545 -50 27034513286627392;32443834480369 -51 2703451309159\
    2704;9123737016977 -51 27034513091592256;24255063691633 -51 27034513087398400;-46878923342\
    35 -49 27034513087397952;-2608235523659 -50 27034513085301248;-11680911430769 -50 27034513\
    085300800;-20636490721707 -51 27034513083204096;-16943181819661 -50 27034513083203648;9051\
    419692417 -50 27034513079009344;27786420188337 -51 27034513076912640;5582441889019 -50 270\
    34513076912192;-16469254049425 -51 27034513020289536;30090721640953 -51 27034513020289088;\
    -10992480190833 -51 27034513018191936;1373957153001 -48 27034513009803776;-5704309789095 -\
    50 27034513009803328;-8128089189187 -51 27034512953180672;6346332914055 -50 27034512953180\
    224;901800456071 -50 27034512951083072;-38088347509 -50 27034512948985920;24384112807865 -\
    51 27034512942694912;-13605857118859 -51 27034512942694464;-1591911280505 -48 270345129405\
    97312;-922335567759 -48 27034512823157248;-9855893149463 -51 27034512823156800;-5066031001\
    649 -49 27034512818962944;20667886221679 -51 27034512818962496;1166851280101 -51 270345128\
    16865792;1343318439255 -47 27034512816865344;-2922875733147 -50 27034512814768640;-3340909\
    8871507 -51 27034512814768192;288618434797 -49 27034512810574336;1270729237557 -47 2703451\
    2810573888;-25937327778973 -51 27034512808477184;-20609112026735 -51 27034512808476736;114\
    49611413121 -51 27034512806380032;1517046902891 -49 27034512806379584;-2891056223953 -49 2\
    7034512804282880;22287351821703 -51 27034512804282432;-3620716085243 -51 27034512802185280\
    \x3b3047446133909 -50 27034512800088576;13001095456357 -51 27034512800088128;2619724917737\
    7 -51 27034507118903808;6739490802467 -50 27034507118903304;-120280920615 -50 270345069175\
    80800;-16165941701027 -50 27034506917577216;-3379638219749 -51 27034506917576768;-23464529\
    934199 -51 27034506917576712;4037671768613 -48 27034506913386496;-9649129205607 -50 270345\
    06913382912;-4718591788065 -50 27034506913382408;-5234860769507 -51 27034506911289344;7856\
    541679305 -50 27034506911285760;-6197643141375 -51 27034506911285312;-6428399595653 -51 27\
    034506911285256;-58989742751 -43 27034506582065152;3465349720225 -50 27034506582036480;-30\
    823261164989 -51 27034506582032896;87463671465 -45 27034506582032392;-761099023289 -51 270\
    34506577870848;10678215486573 -51 27034506577842176;-6764247001261 -50 27034506577838592;-\
    6198459013373 -51 27034506577838088;5109335471895 -49 27034506575773696;-12180975235629 -5\
    1 27034506575745024;35949701982505 -51 27034506575741440;-15652070008865 -50 2703450657574\
    0936;-3843223311863 -50 27034506573647872;4971181230461 -50 27034506565287936;147570721673\
    1 -49 27034506565259264;-808287322533 -51 27034506514956288;304197087169 -51 2703450651492\
    4032;-5209151818661 -50 27034506514923584;-4974233629575 -49 27034506514923528;11461157332\
    7 -48 27034506510761984;1486213922383 -49 27034506510729728;8812152478775 -51 270345065107\
    29280;-11971743484399 -51 27034506510729224;-1796503361247 -51 27034506508664832;-39508034\
    31661 -49 27034506508636160;-27595698885085 -51 27034506508632576;4737007622161 -50 270345\
    06508632128;-97056334143 -48 27034506508632072;-11197882914311 -51 27034506506567680;-3550\
    10317945 -49 27034506506539008;794807770563 -48 27034506506535424;5794976039177 -50 270345\
    06506534976;-1353462290359 -49 27034506502344704;-13783933786107 -51 27034506502341120;319\
    1384866759 -49 27034506502340616;4420847120245 -51 27034506498179072;-2888483839841 -51 27\
    034506498150400;24514566546121 -51 27034506498146816;-3925156654281 -51 27034506498146312;\
    14008418271773 -51 27034506496081920;523178803001 -48 27034506496049664;-16855601097871 -5\
    1 27034506496049160;563346200553 -51 27034506380738560"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-5758137878763 -50 2703450638070988\
    8;85320089445187 -51 27034506380706304;884118556353 -48 27034506380705856;-10878109283857 \
    -51 27034506380705800;-16579657987419 -51 27034506376544256;-23459818697501 -51 2703450637\
    6515584;-14784123699913 -51 27034506376512000;328591054381 -47 27034506376511552;956071469\
    639 -48 27034506376511496;8061716173767 -51 27034506374447104;9090702210569 -51 2703450637\
    4418432;-16593208683159 -50 27034506374414848;7809182207693 -51 27034506374414400;51006029\
    3723 -51 27034506374414344;7424412603489 -49 27034506372349952;-188553915211 -46 270345063\
    72321280;-34162287114817 -51 27034506372317696;-16018674577863 -51 27034506372317248;78329\
    57598827 -50 27034506368155648;18030938376461 -50 27034506368126976;20636431281297 -51 270\
    34506368123392;-7611395781517 -51 27034506368122944;-7524589129913 -50 27034506368122888;2\
    2911183792173 -51 27034506366029824;7858581025811 -50 27034506366026240;-8484426265571 -5\
    0 27034506366025736;-16155924250971 -51 27034506363961344;33614500099471 -51 2703450636393\
    2672;-1952969649339 -50 27034506363929088;-16845755697023 -50 27034506363928584;3995264695\
    277 -50 27034506361864192;-11705142321499 -51 27034506361835520;-353219075007 -47 27034506\
    361831936;11510005274103 -51 27034506361831432;24180080557015 -51 27034506357669888;176597\
    3822565 -50 27034506357641216;-36840718219963 -51 27034506357637632;-9225574298789 -51 270\
    34506357637128;1564186287127 -51 27034506313601024;1342464782083 -48 27034506313597440;-22\
    90337907955 -50 27034506313596936;706391353385 -50 27034506307338240;-1170989957047 -50 27\
    034506307309568;-4607695273355 -51 27034506307305984;-5331872511631 -50 27034506307305536;\
    -11495405478921 -51 27034506307305480"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice001.windowLength
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice002.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 586).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice002.rows).drop
        74).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 74 512
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 586).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "19138398196853 -51 27034506296852480;\
    -1827917140307 -47 27034506296823808;23983762704527 -51 27034506296820224;2830012995319 -4\
    8 27034506296819720;2945265644651 -49 27034506294755328;-24385036464237 -51 27034506294726\
    656;-14313700449509 -51 27034506294723072;2675263652323 -49 27034506294722568;690948067596\
    9 -51 27034506290561024;-10443724384661 -51 27034506290532352;-6057377879579 -49 270345062\
    90528768;46984485017 -48 27034506290528264;848260652495 -46 27034506288435200;435693477068\
    5 -49 27034506288431616;-1328815337347 -51 27034504971420160;-552049162993 -50 27034504971\
    419656;3025475202315 -49 27034504770093568;22951479353753 -51 27034504770093120;-840926093\
    999 -51 27034504770093064;19941142422801 -51 27034504765899264;7935546329989 -49 270345047\
    65898760;1641170166285 -48 27034504763802112;10177314040229 -51 27034504763801664;-2063793\
    532993 -49 27034504763801608;-221167073887 -50 27034504434549248;-1480810193145 -51 270345\
    04434548744;-13301689764997 -51 27034504430354944;-556376845585 -48 27034504430354440;-225\
    158354889 -46 27034504428257792;-28914348478419 -51 27034504428257288;10793820284833 -50 2\
    7034504367440384;6072614222787 -51 27034504367439936;-439888989477 -50 27034504367439880;7\
    155857469197 -50 27034504363246080;9323760957939 -51 27034504363245632;-5970951805245 -49 \
    27034504363245576;-289523070323 -51 27034504361148928;-10464122995641 -51 2703450436114848\
    0;6662367150611 -49 27034504361148424;3703127203183 -51 27034504359051776;-1705716944867 -\
    49 27034504359051328;-6394617481119 -51 27034504354857472;-293070471133 -49 27034504354856\
    968;-10735251337975 -51 27034504350663168;753403887905 -46 27034504350662664;44932256961 -\
    45 27034504348566016;-4731062760229 -51 27034504348565512;-70401055125 -47 270345042332226\
    56;4419458390833 -50 27034504233222208;630091645845 -51 27034504233222152;-3885246017421 -\
    51 27034504229028352;-13276635376469 -51 27034504229027904;-4795061246165 -49 270345042290\
    27848;-761044554289 -48 27034504226931200;-4194287663983 -50 27034504226930752;-1086275251\
    1267 -50 27034504226930696;476402711497 -50 27034504224834048;-1964843511557 -48 270345042\
    24833600;-6248928780263 -51 27034504220639744;-3881263785083 -51 27034504220639296;-164917\
    5484035 -49 27034504220639240;1402937100607 -49 27034504218542592;5048546909089 -50 270345\
    04218542088;-9947871246611 -51 27034504216445440;1586319175523 -50 27034504216444936;-1303\
    7540979169 -51 27034504214348288;-15946067271403 -51 27034504214347784;-3141399393837 -50 \
    27034504210153984;16409494547331 -51 27034504210153480;-8011014442075 -50 2703449798790400\
    0;-13217790019385 -51 27034497987903552;-10961909800735 -51 27034497983713280;89918864778\
    7 -49 27034497975353344;5278358632197 -50 27034497975324672;-2313362071441 -51 27034497782\
    415360;-14402203999301 -50 27034497782386688;-12088424626127 -51 27034497782383104;-121733\
    37108663 -51 27034497782382656;-6284272108131 -51 27034497778188352;4246922264083 -51 2703\
    4497774026752;3294518792409 -48 27034497773998080;-24053765643601 -51 27034497773994496;-1\
    2895675982663 -51 27034497773994048;11634034619601 -50 27034497769832448;-679635639053 -5\
    1 27034497769803776;15663325017 -45 27034497769799744;-614707222401 -49 27034497767703040;\
    7624890791883 -51 27034497767702592;-14307091833067 -51 27034497719472128;-14193800483173 \
    -51 27034497719468544;-2151993424969 -50 27034497719468096;-1215228121057 -51 270344977173\
    70944;-5199472050287 -50 27034497706917888;1653550939485 -50 27034497706889216;69210285575\
    99 -49 27034497706885184;-17718669626575 -51 27034497700626432;3568426630737 -51 270344977\
    00597760;-2782435160515 -50 27034497700594176;2362285926427 -49 27034497700593728;17661340\
    473053 -51 27034497698500608;1384655624071 -49 27034378068590592;4592822113997 -50 2703437\
    8068558336;17694918426511 -50 27034378064396288;51678326948333 -51 27034378064367616;66490\
    2421781 -50 27034378064364032;25092930905189 -51 27034378062299136;-11547628070813 -51 270\
    34378062266880;2431766576083 -50 27034378001481728;-3143258103809 -50 27034378001449472;31\
    45930610215 -51 27034377995190272;19939327123503 -51 27034377995161600;18724821239667 -51 \
    27034377995158016;44495369068769 -51 27034377993093120;26993178534497 -51 2703437799306444\
    8;-8683563824225 -51 27034377800155136;624297243553 -47 27034377800122880;-1929047635273 -\
    47 27034377793863680;-4305751652385 -50 27034377793835008;-10224488208317 -51 270343777938\
    31424;-3187638591393 -49 27034377791766528;3606852363689 -51 27034377791737856;57430806234\
    17 -51 27034377791734272;11131261472049 -48 27034377785475072;41749791228261 -51 270343777\
    85446400;-2399033802331 -50 27034377785442816;12775697014179 -51 27034377733046272;-887887\
    5185965 -51 27034377733014016;-1481556853297 -48 27034377726754816;-10908634158307 -51 270\
    34377726726144;34847866246421 -51 27034377726722560;-3747795799945 -50 27034377724657664;8\
    72689365461 -51 27034377724628992;35489254464255 -51 27034377718366208;14390723715545 -51 \
    27034377718337536;347160579873 -47 27034377718333952;98236498048085 -52 27034377716269056;\
    49302573281493 -51 27034377716240384;-1574292698233 -50 27034377598828544;1299013866049 -4\
    8 27034377598796288;433978924045 -48 27034377594634240;8046198395141 -50 27034377594605568\
    \x3b-758032785183 -48 27034377594601984;-13542153783539 -50 27034377592537088;314851078007\
    93 -51 27034377592504832;188534723455 -51 27034377590439936;13771875142469 -51 27034377590\
    411264;-5636065325293 -51 27034377590407680;-3819410781953 -51 27034377584148480;450121270\
    6959 -49 27034377584119808;-6335023830419 -50 27034377584116224;-15071518125849 -50 270343\
    77582051328;30252990924919 -51 27034377582022656;15518264476413 -51 27034377582019072;1085\
    38641726617 -52 27034377579954176;79310962584619 -52 27034377579925504;33715691697411 -51 \
    27034377579921920;7123842035607 -50 27034377577857024;-799623684719 -49 27034377577824768;\
    -2200342201929 -48 27034377531719680;-6824071882763 -50 27034377531687424;11349342068227 -\
    51 27034377525428224;-4157954863539 -50 27034377525399552;-60861057571531 -51 270343775253\
    95968;-12955371297479 -51 27034377523331072;-24976155266877 -51 27034377523302400;-5996988\
    441115 -50 27034377523298816;7707646820421 -49 27034377517039616;-1032483728859 -49 270343\
    77517010944;-1442677020163 -51 27034377517007360;13335443235767 -51 27034377514942464;-626\
    3118802541 -50 27034377514913792;-1311949440913 -50 27034377514910208;-15975195390925 -51 \
    27034377510748160;15734851907555 -51 27034377510719488;-8063769459773 -51 2703437751071590\
    4;449281806633 -45 27034377508651008;73190992208619 -52 27034377508622336;992749390229 -4\
    8 27034377508618752;4893054786571 -51 27034377464610816;-9671710628743 -50 270343774645785\
    60;-20387785871139 -51 27034377458319360;-1568799962539 -51 27034377458290688;-22621108646\
    09 -50 27034377458287104;4502163510939 -50 27034377456222208;305705772023 -51 270343774561\
    93536;4542157238747 -50 27034377456189952;18567574156019 -50 27034377449930752;-5973585260\
    261 -50 27034377449902080;7667214781883 -50 27034377449898496;3388791416643 -50 2703437744\
    7833600;-179382991067 -50 27034377447804928;-805327418873 -49 27034377447801344;3773481562\
    9527 -51 27034377443639296;-69138322503 -48 27034377443610624;-13308268911909 -51 27034377\
    443607040;-2347209600875 -48 27034377441542144;6388635265481 -50 27034377441513472;2579576\
    535645 -48 27034377441509888;82309251300985 -52 27034377439444992;61532340337997 -52 27034\
    377439416320;-514181781593 -51 27034377439412736;5517183071031 -51 27034373974917128;-4354\
    488950867 -49 27034373773590592;-954012631657 -50 27034373773590536;-11922066139777 -51 27\
    034373769396232;-2304415137009 -51 27034373767299136;22168787351927 -51 27034373767299080;\
    9830844455271 -51 27034373505155080;549982546021 -47 27034373498863680;4201540458451 -51 2\
    7034373498863624;-3297691277807 -49 27034373438046216;18017766240627 -51 27034373431754816\
    \x3b-31327235760561 -51 27034373431754760;50013658199 -46 27034373423366152;7310837860119 \
    -50 27034373303828544;-18065168571815 -51 27034373303828488;8101132159175 -49 270343732996\
    34240;-7206104458559 -51 27034373299634184;-13513041736239 -50 27034373297537088;-20769925\
    019177 -51 27034373297537032;-16998650176335 -51 27034373289148480;884948729285 -51 270343\
    73289148424;-4694666409 -45 27034373287051328;4335523761475 -49 27034373287051272;-4367547\
    928287 -50 27034373284954120;-788908974279 -49 27034373282857024;-1055972338007 -50 270343\
    73282856968;-4672359125125 -51 27034373169610760;-6243792437137 -50 27034373163319360;8938\
    05757987 -49 27034373163319304;3601665698913 -51 27034373152833544;-11340170990661 -51 270\
    34373148639296;5866439725587 -51 27034373148639240;-817115646123 -51 27034371827433480;-50\
    3253303867 -48 27034371290562568;-2348639108195 -51 27034371275882504;27386506357275 -51 2\
    7034371156344896;-4518735720451 -50 27034371156344840;12638639210353 -51 27034371152150536\
    \x3b11664786080881 -51 27034371150053440;-4719541696959 -50 27034371150053384;241654253029\
    7 -51 27034371141664832;1526255222383 -49 27034371141664776;-6973819547893 -50 27034371139\
    567680;1505507385019 -47 27034371139567624;2690747476735 -50 27034371137470472;-3189200648\
    65 -49 27034371135373376;-2418518343695 -51 27034371135373320;-5987917440997 -51 270343608\
    21580288;-1201214786479 -49 27034360813223936;-2689346311903 -50 27034360813195264;-681435\
    7281671 -51 27034360553177088;-11507053135335 -51 27034360553144832;5903764935939 -49 2703\
    4360553144384;4838988324331 -48 27034360548950528;-4366595529897 -48 27034360548950080;144\
    3036892403 -51 27034360544788480;-20394526803553 -51 27034360544759808;-1746808521627 -51 \
    27034360536399872;6051198789675 -51 27034360536371200;887332561753 -51 27034360418959360;-\
    3035017734403 -49 27034360418927104;895800474511 -50 27034360418926656;-3377974290921 -50 \
    27034360414765056;-4954913611653 -50 27034360414736384;-4233766381339 -51 2703436041473280\
    0;26656938328467 -51 27034360414732352;1799109272553 -49 27034360410570752;-4686099984621 \
    -50 27034360410542080;3496299549617 -51 27034360410538496;-8490955309155 -51 2703436040424\
    7040;-1199455591281 -51 27034360404246592;31995062863473 -51 27034360402182144;10349200361\
    951 -51 27034360402153472;-2388285037661 -49 27034360402149888;-22909709308313 -51 2703436\
    0402149440;-23381352158417 -51 27034360397987840;883574268403 -50 27034360397955584;743801\
    4688731 -49 27034360397955136;1339849401965 -47 27034360343461888;1157741378095 -51 270343\
    60343433216;-9000693107233 -51 27034360343429632;-10200291777205 -51 27034360335073280;357\
    703393763 -48 27034360335044608;-1503306670613 -51 27034360335041024;-10425581107235 -51 2\
    7034360335040576;-5012474364773 -51 27034360330878976;-766491657121 -51 27034360330850304;\
    11436224564493 -51 27034360330846720;-5454565560207 -50 27034360330846272;-881425729063 -5\
    0 27034360328749568;793333945217 -49 27034360328749120;5534627343847 -50 27034360284741632\
    \x3b-5451594554279 -50 27034360284709376;-8536775816333 -51 27034360284708928;-40078125480\
    5 -50 27034360280547328;5849004915519 -50 27034360280518656;3868695997067 -51 270343602805\
    15072;-10980230520837 -51 27034360280514624;-3101811745533 -50 27034360278417920;-10663978\
    22799 -47 27034360278417472;3248608265231 -51 27034360276353024;-2074265767139 -51 2703436\
    0276324352;-12854196205589 -51 27034360276320768;-600034701901 -48 27034360270061568;-7704\
    022024943 -50 27034360270032896;-2996128306859 -51 27034360270029312;2182638500521 -49 270\
    34360267964416;-11609802295125 -51 27034360267935744;-1294842698193 -51 27034360267932160;\
    3487450009093 -49 27034360267931712;6370379542091 -49 27034360263770112;-4007616067 -46 27\
    034360263741440;-10397899001375 -51 27034360263737856;503821222725 -51 27034360263737408;-\
    2437676099735 -48 27034360261672960;-8999391100039 -51 27034360261644288;-1439229134719 -5\
    0 27034360261640704;2577947411035 -49 27034360261640256;16873047841255 -51 270343602595758\
    08;-1963187919849 -51 27034360259547136;11387563008427 -51 27034360259543552;-763487781959\
    3 -51 27034292236320832;47208052943493 -52 27034292232126976;7512670095207 -49 27034292232\
    126528;8267340573891 -51 27034292165018112;-2814884597723 -51 27034292165017664;5641227442\
    8599 -52 27034292162920512;-365572707367 -50 27034291632341504;-8886261845443 -51 27034291\
    632341056;-1665855290669 -50 27034291628147200;219986747419 -51 27034291628146752;30863471\
    78893 -50 27034291626050048;1723167372213 -51 27034291626049600;-1181780101945 -49 2703429\
    1611369536;37126523900947 -51 27034291609272832;46297391684521 -52 27034291609272384;-6827\
    900811563 -50 27034291561038336;-8988026440835 -50 27034291561037888;-5268221237593 -50 27\
    034291558940736;95419917971161 -52 27034291548454976;-12359561615839 -50 27034291542163968\
    \x3b-134318668905 -51 27034291542163520;6967895387567 -49 27034223311323648;148912053617 -\
    50 27034223311323200;-1596915871707 -49 27034223305035776;13606441929977 -51 2703422330503\
    1744;-1966949284751 -51 27034223181300224;163633310437 -49 27034223181299776;-428952296705\
    61 -51 27034223170818048;9892985603915 -50 27034223170814464;4002734172797 -51 27034223170\
    814016;3782748097975 -50 27034223168720896;5925155991109 -50 27034223168716864;-1309793348\
    91 -50 27034223166620160;17943782096179 -51 27034223103709184;-51910146397813 -51 27034223\
    103705152;3567773501363 -50 27034223099511296;40133371195 -47 27034223099510848;3960739431\
    019 -50 27034222841565184;-8224213645983 -51 27034222841561600;-2840772624673 -49 27034222\
    841561152;-5404908080449 -51 27034222839468032;-4629068557339 -49 27034222839464000;-17690\
    57003443 -50 27034222835273728;-26428928869027 -51 27034222835269696;3770617290281 -50 270\
    34222831079424;-6817589902545 -51 27034222831075840;-1667427649723 -50 27034222831075392;-\
    5312037613243 -50 27034222828982272;18868947100477 -51 27034222828978240;4816624821763 -5\
    1 27034222822687232;7590877259111 -50 27034222822686784;7174166552627 -51 2703422282059366\
    4;4183816324805 -51 27034222820589632;-8128089189187 -51 27034214658478080;6346332914055 -\
    50 27034214658474496;-8665592268049 -51 27034214654280192;19940850668175 -51 2703421465218\
    3040;-18596564610551 -51 27034214647992320;1071680634803 -47 27034214647988736;-3026636605\
    739 -50 27034214645895168;5160308348451 -50 27034214645891584;-1463651334973 -51 270342145\
    91365632;-6807690074905 -51 27034214578786304;8011642919231 -50 27034214578782720;-1507873\
    335601 -49 27034214576685568;-7606598646043 -51 27034214524256768;-545426742987 -49 270342\
    14511677440;-29102669055227 -51 27034214511673856;-5240000566067 -49 27034214509576704;140\
    74118008877 -51 27034214255824896;7003629080547 -51 27034214255821312;36340878668737 -51 2\
    7034214249533440;2092105479461 -51 27034214249529856;10652381197465 -50 27034214243241984;\
    -20920321386255 -51 27034214243238400;108596792879 -44 27034214241144832;-991715623969 -4\
    8 27034214241141248;-11102525571135 -50 27034214239047680;-370595234191 -47 27034214239044\
    096;10991991683801 -49 27034214232752640;615778705303 -46 27034214230659072;-229045499969 \
    -46 27034214230655488;-43372797460279 -51 27030391858663424;-20986349300611 -51 2703039185\
    8659840;-166354884765 -45 27030391856566272;39409894532525 -51 27030391856562688;-17239619\
    179331 -50 27030391850303488;520231546735 -51 27030391850271232;11974544384881 -51 2703039\
    1848206336;554439081909 -50 27030391848174080;26900183063505 -51 27030391728640000;1885714\
    622537 -50 27030391728636416;-3182635617395 -48 27030391713988608;-27487358761541 -51 2703\
    0391713959936;3809476619365 -51 27030391713956352;494081679729 -51 27030391711891456;-1655\
    91993857 -49 27030391711859200;1805098729415 -50 27030391709765632;-12610124224035 -50 270\
    30323413942272;-10970344221821 -51 27030323413910016;-2614972165831 -49 27030323413909512;\
    -2190867873631 -51 27030323413909505;3365254472989 -49 27030323411845120;15720125209881 -5\
    1 27030323411812864;20142358968085 -51 27030323411812416;2496199386615 -46 270303234076508\
    16;-29307350462423 -51 27030323407622144;-6243699494253 -51 27030323407618056;387114588425\
    27 -51 27030323407618049;116030783118357 -52 27030323405553664;486610811873 -48 2703032340\
    5524992;28119752141423 -50 27030323405520960;4687261169723 -51 27030323139215360;-54343416\
    403967 -51 27030323139186688;-8893505203931 -51 27030323139183104;-2436066067439 -49 27030\
    323139182656;-1495001950089 -47 27030323139182600;97608171557 -48 27030323139182593;234459\
    0359841 -51 27030323137118208;-1608767994131 -51 27030323137089536;-3277957043049 -51 2703\
    0323137085952;-7843593565297 -50 27030323137085504;3035873677793 -50 27030323130826752;127\
    49837590397 -51 27030323130794496;2769609815447 -51 27030323130793992;9671441607655 -50 27\
    030323130793985;7669039109727 -50 27030323128729600;-5071217621645 -50 27030323128697344;8\
    93550664505 -47 27030323128696896;14232849852335 -51 27030323009191936;-3315148492669 -49 \
    27030323009163264;9851764822487 -51 27030323009159680;-11764840753375 -51 2703032300915923\
    2;-4980220540237 -51 27030323009159169;790925182383 -49 27030323002900480;7629894429665 -4\
    9 27030323002871808;-5484840525197 -50 27030323002867776;-13343349827191 -51 2703032300286\
    7713;717472928323 -45 27030322994511872;-31796625714695 -50 27030322994483200;107523282942\
    01 -51 27030322994479616;2703490888311 -50 27030322994479168;4787390681495 -49 27030322994\
    479105;2883695245915 -50 27030322992414720;-17766313072053 -51 27030322992382464"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "131143186\
    98837 -51 27030322992381953;60180129921511 -52 27030322990317568;28330501213 -50 270303229\
    90288896;112516939337677 -52 27030322990284801;16457937100663 -51 27030318850539520;561688\
    2908955 -51 27030318850510848;5640801901547 -50 27030318848442368;-4318874684777 -51 27030\
    318848413696;-224817189309 -47 27030318844219392;11760670597185 -50 27030318842122240;-274\
    0640518593 -49 27030318835859456;-2401486403025 -48 27030318835830784;-7928109905937 -50 2\
    7030318833762304;4273718043295 -50 27030318833733632;-4103484595785 -50 27030318714195968;\
    12062290108409 -51 27030318699544576;-1921698108681 -49 27030318699515904;-7012032372609 -\
    51 27030318695321600;7485834593125 -49 27025994288205824;3241282299755 -50 270259942882022\
    40;-1924965794457 -48 27025994288201736;2398562155549 -49 27025994288201729;-806580969141\
    3 -50 27025994288201728;-2955282340989 -48 27025994286108672;112010694739 -45 270259942861\
    05088;5329831440863 -51 27025994286104640;654899405481 -49 27025994286104584;850999968163 \
    -48 27025994286104577;-14069543094843 -51 27025994286104576;-34164691784715 -51 2702599395\
    0593024;22229903373645 -51 27025993950564352;3060625356599 -48 27025993950560768;-41604547\
    887009 -51 27025993950560320;-1209910793259 -50 27025993950560264;1453731122921 -50 270259\
    93950560257;-26996728925823 -51 27025993950560256;49237617597595 -51 27025993948467200;405\
    5694372239 -50 27025993948463616;-6834554325325 -50 27025993948463112;5723727121205 -51 27\
    025993948463105;523717610121 -49 27025993948463104;46294768666075 -51 27025993940107264;71\
    525404089561 -51 27025993940078592;-1464812842807 -50 27025993940075008;6213633498613 -51 \
    27025993940074504"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 1098).take 495) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.rows).drop
        74).take 495 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 74 495 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 16822).take 26) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows).drop
        438).take 26 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 438 26 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 521
    (certificateNumeral% "163920903307802531183406963853157641700409371935486764810764382407406\
    5371587255064638546861171394094894684287631662750365082411426120748860283137727741040124\
    8094981399671563457011445626557421918511207278421884463913663582937535860507580889069926\
    19448884255327799442657792924749420978009128001253462723526656")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 1098).take 495)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 16822).take 26) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15974817685431 -51 27025993940074497\
    \x3b-12117453868707 -51 27025993940074496;20897709587835 -51 27025993818472448;-2479263258\
    749 -49 27025993818443776;758877633615 -49 27025993818440192;-104352415473 -46 27025993818\
    439744;-12354045304029 -51 27025993818439688;-2122018427199 -48 27025993818439681;-5487975\
    7441087 -51 27025993818439680;812491347951 -50 27025993816375296;49047074153813 -51 270259\
    93816346624;-1449288594439 -47 27025993816343040;22859876351081 -51 27025993816342592;-101\
    30406862247 -51 27025993816342536;-4840537273039 -50 27025993816342529;1973318032587 -49 2\
    7025993816342528;-24934290128609 -50 27025993814278144;-25528320837395 -51 270259938142494\
    72;13663381897245 -51 27025993814245888;38248924955329 -51 27025993814245440;-181976879850\
    11 -51 27025993814245384;2336024067 -49 27025993814245377;18163874204071 -51 2702599381424\
    5376;-35617834133245 -51 27025993812152320;-8552450938817 -50 27025993812148736;4203739785\
    779 -51 27025993812148232;5085137748869 -50 27025993812148225;-7707313144489 -51 270259938\
    12148224;-3638408165445 -51 27025993810055168;-5451684790169 -50 27025993810051584;9142717\
    242481 -51 27025993810051136;-38662171863 -45 27025993810051080;5430949478019 -50 27025993\
    810051073;27879300766515 -51 27025993810051072;-36948120009889 -51 27025993805889536;-1056\
    006366645 -50 27025993805860864;24530149753725 -51 27025993805857280;7162594353481 -51 270\
    25993805856832;11424266211273 -51 27025993805856776;10478946123795 -49 27025993805856769;5\
    950533373153 -49 27025993805856768;29128790148563 -51 27025993803792384;65866675682533 -5\
    1 27025993803763712;12877801675865 -51 27025993803760128;277548723751 -48 2702599380375962\
    4;1090478256345 -51 27025993803759617;14833698198443 -51 27025993803759616;4951571324127 -\
    51 27025993801695232;9116711856037 -51 27025993801666560;7655282052701 -51 270259938016629\
    76;6961382675273 -50 27025993801662528;-1637798221925 -48 27025993801662472;-1156415318438\
    9 -50 27025993801662465;-5893177783803 -50 27025993801662464;-46171736898215 -51 270259937\
    49266432;5339345329059 -50 27025993749237760;-27531723088911 -50 27025993749234176;3565366\
    3741053 -51 27025993749233728;3289625762889 -48 27025993749233672;341303757745 -51 2702599\
    3749233665;31422931266885 -51 27025993749233664;2896432428673 -51 27025993747169280;-45305\
    84868141 -51 27025993747140608;1947018247581 -48 27025993747137024;-7747604731737 -51 2702\
    5993747136520;-4066597156377 -50 27025993747136513;-66563594413 -50 27025993747136512;4495\
    2925422971 -51 27025993742974976;9007769631747 -50 27025993742946304;22793672225 -50 27025\
    993742942720;-17369770925039 -51 27025993742942272;-1176336192695 -47 27025993742942216;-1\
    69435536025 -46 27025993742942209;-12515253807263 -50 27025993742942208;-38586358984929 -5\
    1 27025993740849152;-9950870888279 -50 27025993740845568;-8894647764831 -51 27025993740845\
    064;-1351293928147 -50 27025993740845057;-351314127337 -51 27025993740845056;-658185629396\
    5 -49 27025993738780672;9488465225605 -51 27025993738752000;2160945313071 -50 270259937387\
    48416;-477167014613 -50 27025993738747912;-1203517561243 -48 27025993738747905;77753386313\
    71 -50 27025993738747904;3724930273857 -50 27025993734586368;22070660495775 -51 2702599373\
    4557696;-3086796713505 -49 27025993734554112;-414927209057 -47 27025993734553664;201042037\
    37219 -51 27025993734553608;-2623562212821 -48 27025993734553601;-45154909534757 -51 27025\
    993734553600;73779181307277 -52 27025993732489216;39951682835831 -51 27025993732460544;-17\
    85537016549 -48 27025993732456960;-3914366023627 -49 27025993732456456;115733806855 -45 27\
    025993732456449;3785192818283 -51 27025993732456448;-3303859267331 -51 27025993682128896;2\
    431718508769 -51 27025993682125312;-6307253753605 -51 27025993682124864;2166066212429 -50 \
    27025993682124808;5634800630689 -51 27025993682124801;-20394372400841 -51 2702599368212480\
    0;-7141816525907 -51 27025993671671808;17245644838149 -51 27025993671643136;2483069348923 \
    -49 27025993671639552;2426770718393 -49 27025993671639048;-689412297407 -51 27025993671639\
    041;6751765416525 -49 27025993671639040;-8620940860035 -49 27025993667477504;-701542335702\
    05 -51 27025993667448832;11402797232941 -50 27025993667445248;1027997881435 -48 2702599366\
    7444800;-12487370471 -43 27025993667444744;11025541043157 -51 27025993667444737;8103474804\
    693 -51 27025993667444736;12999583554499 -51 27025993665380352;3650518359215 -50 270259936\
    65351680;5693436768339 -51 27025993665348096;6534912320433 -51 27025993665347592;109448297\
    8261 -51 27025993665347585;-4399481358267 -49 27025993665347584;11870387089059 -50 2702599\
    3663254528;22037144856625 -51 27025992140722176;-23848460527409 -51 27025992140718592;1629\
    1661948547 -50 27025992140718088;16875866547373 -51 27025992140718081;4386191859325 -50 27\
    025992140718080;-4585661935983 -50 27025992138625024;3001985791449 -49 27025992138621440;-\
    10978779199257 -50 27025992138620992;-15016342219513 -51 27025992138620936;-3061489800381 \
    -49 27025992138620929;-5803584191237 -49 27025992138620928;-1261908543767 -49 270259918031\
    09376;633294341119 -48 27025991803080704;34936653343185 -51 27025991803077120;-52405548274\
    17 -51 27025991803076672;22039543139187 -51 27025991803076616;721500153829 -46 27025991803\
    076609;46494476286947 -51 27025991803076608;-1149404336747 -47 27025991800983552;291275227\
    2189 -51 27025991800979968;19437930983461 -51 27025991800979464;1557102950803 -49 27025991\
    800979457;-35344305761923 -51 27025991800979456;1184815734671 -50 27025991792623616;-30132\
    61243157 -50 27025991792591360;-4858991884767 -50 27025991792590856;-452643589549 -48 2702\
    5991792590849;26238498859523 -51 27025991792590848;13892543061697 -51 27025991670988800;-1\
    7994255016285 -51 27025991670960128;-18901858744999 -51 27025991670956544;12188366174921 -\
    50 27025991670956096;20913973622529 -51 27025991670956040;-12609474997155 -51 270259916709\
    56033;-27291687091665 -51 27025991670956032;1168847193391 -48 27025991668891648;2976641842\
    151 -51 27025991668862976;-62904757857 -46 27025991668859392;12649080239587 -51 2702599166\
    8858944;-5828191274187 -49 27025991668858888;-4871648415957 -51 27025991668858881;11017994\
    04599 -46 27025991668858880;2358831489075 -49 27025991666794496;-1705022400071 -50 2702599\
    1666765824;-5181352965253 -50 27025991666762240;-10518906949369 -51 27025991666761792;-226\
    7673961899 -50 27025991666761736;23528339752531 -51 27025991666761729;8021252734207 -50 27\
    025991666761728;-999107058625 -47 27025991664668672;-2006888716893 -49 27025991664665088;-\
    2430722363085 -51 27025991664664584;-10280583664059 -50 27025991664664577;-99259917712963 \
    -51 27025991664664576;1695819047159 -50 27025991662571520;-7880533729043 -50 2702599166256\
    7936;-18690975521449 -50 27025991662567488;10612095886077 -51 27025991662567432;9613622003\
    75 -50 27025991662567425;41539827532819 -51 27025991662567424;-14037118873397 -51 27025991\
    658405888;2360833048695 -51 27025991658373632;13131391367137 -51 27025991658373184;3240301\
    286789 -50 27025991658373128;6299598453103 -49 27025991658373121;-47189988990811 -51 27025\
    991658373120;-8972631930385 -51 27025991656308736;5570481508751 -49 27025991656276480;6351\
    007595445 -50 27025991656275976;-3604101600397 -50 27025991656275969;-73857195468461 -51 2\
    7025991656275968;1539528025259 -49 27025991654211584;-9270315818119 -50 27025991654179328;\
    3930037029271 -51 27025991654178880;311349183083 -47 27025991654178824;-3625968007323 -50 \
    27025991654178817;31888494865517 -50 27025991654178816;7148592240499 -50 27025991601782784\
    \x3b6387508618687 -51 27025991601754112;-15534227806803 -50 27025991601750528;-18249860305\
    29 -51 27025991601750080;-16755450774267 -51 27025991601750024;-3967894248077 -50 27025991\
    601750017;-24590576191409 -51 27025991601750016;-1291945097255 -48 27025991599685632;-2371\
    345833019 -50 27025991599656960;7153722680891 -51 27025991599653376;-33061899323981 -51 27\
    025991599652872;1333526695425 -49 27025991599652865;36393169292531 -50 27025991599652864;2\
    113542099377 -48 27025991595491328;5460911637117 -51 27025991595462656;1429426557565 -46 2\
    7025991595459072;3685532516075 -49 27025991595458624;-77880370393331 -51 27025991595458568\
    \x3b-1247874118209 -48 27025991595458561;-24528768605349 -50 27025991595458560;-1428084664\
    0521 -51 27025991593365504;2242793445181 -49 27025991593361920;-9244630665533 -51 27025991\
    593361416;398528538597 -51 27025991593361409;-16482741263449 -51 27025991593361408;5935284\
    87647 -47 27025991591297024;4867248931291 -50 27025991591264768;2795288984053 -50 27025991\
    591264264;5192930678093 -51 27025991591264257;-102059743319 -45 27025991591264256;17783979\
    419139 -51 27025991587102720;-40683972846645 -51 27025991587070464;-16095161922647 -51 270\
    25991587070016;30645062753363 -51 27025991587069960;4453593085309 -50 27025991587069953;43\
    055690463535 -51 27025991587069952;-14205803538115 -51 27025991585005568;5524595813067 -5\
    0 27025991584973312;24146722972817 -51 27025991584972808;11422728417167 -51 27025991584972\
    801;-14740496608837 -51 27025991584972800;-3959518198619 -51 27025925568757760;4330516737\
    3 -46 27025925568725504;15570262140089 -50 27025925568725000;-24872105164687 -51 270259255\
    68724993;5600298861711 -49 27025925568724992;9702120975963 -50 27025925566660608;-28723425\
    31449 -50 27025925566628352;4558671657113 -51 27025925566627904;11443790324463 -51 2702592\
    5566627848;14303837259751 -51 27025925566627841;714604003635 -48 27025925566627840;3300000\
    2747925 -51 27025925499551744;-1727201919269 -48 27025925499523072;-546982707829 -48 27025\
    925499519488;15670401286239 -50 27025925499519040;18123756808603 -51 27025925499518984;-91\
    4215890563 -49 27025925499518977;2005919379359 -49 27025925499518976;4189868071223 -50 270\
    25925497454592;-2434707057463 -51 27025925497425920;-13428552890071 -50 27025925367431168;\
    -52174912946271 -51 27025925367402496;26485067415719 -51 27025925367398912;668733862215 -4\
    8 27025925367398464;-3770313005555 -51 27025925367398408;-7019458759961 -50 27025925367398\
    401;4717638396123 -51 27025925367398400;24442982400565 -51 27025925365334016;354951199833\
    7 -51 27025925365305344;-8872960755361 -51 27025925365301760;-389319588217 -48 27025925365\
    301312;-1020442956025 -49 27025925365301256;2615198507885 -49 27025925365301249;2093678678\
    5579 -51 27025925365301248;30443296568571 -51 27025925363236864;-8114058657861 -49 2702592\
    5363208192;11697594895327 -50 27025925363204160;2622665820261 -50 27025925363204104;-15602\
    641675291 -50 27025925361139712;6007828055475 -49 27025925361111040;-19231441926135 -51 27\
    025925361106952;2794342872241 -51 27025925359042560;-11926293790133 -51 27025925359013888;\
    136295947161 -48 27025925359009856;3362256402369 -50 27025925231116288;-9573832776247 -50 \
    27025925231087616;-4513645773379 -50 27025925231084032;8682431070279 -50 27025925231083584\
    \x3b-9608144582853 -50 27025925231083528;-4464189252529 -49 27025925231083521;335684112059\
    11 -51 27025925231083520;18887871345395 -50 27025925229019136;7906715759215 -50 2702592522\
    8990464;13811579155667 -51 27025925228986880;-11083649692055 -51 27025925228986376;4740245\
    483049 -50 27025925228986369;1432995704549 -49 27025925228986368;1037712492873 -50 2702592\
    5224824832;-5059668269179 -51 27025925224796160;-11614248969015 -50 27025925224792576;4584\
    8990156021 -51 27025925224792128;-44809660730753 -51 27025925224792072;8272117882035 -50 2\
    7025925224792065;13351702181949 -51 27025925224792064;13498180364423 -51 27025925220630528\
    \x3b-1625308023501 -51 27025925220601856;-7274241493647 -50 27025925220598272;-13355051079\
    35 -51 27025925220597768;-4595641309201 -50 27025925220597761;15495897629025 -51 270259252\
    20597760;16587971089859 -50 27025925098995712;4164913117859 -50 27025925098967040;-9464663\
    174131 -50 27025925098963456;-17402064181885 -51 27025925098963008;-8225899408931 -50 2702\
    5925098962952;12937828064875 -50 27025925098962945;-23950301032551 -51 27025925098962944;9\
    454950617891 -49 27025925096898560;1073566981843 -47 27025925096869888;-19060895103009 -5\
    1 27025925096866304;-3236650252251 -50 27025925096865856;23255623505365 -51 27025925096865\
    800;5050367063249 -51 27025925096865793;-24445346141251 -51 27025925096865792;-31512011473\
    97 -49 27025925094801408;2741605068991 -51 27025925094772736;736692641079 -50 270259250947\
    69152;1260659351023 -51 27025925094768704;-30714113293773 -51 27025925094768648;-142874577\
    3919 -47 27025925094768641;-20727931777249 -51 27025925094768640;31973081166305 -51 270259\
    25092704256;-6969579215523 -49 27025925092675584;1146488096357 -51 27025925092672000;-1282\
    60284021 -51 27025925092671552;13539218683705 -51 27025925092671496;-13775130821089 -51 27\
    025925092671489;-45075959719499 -50 27025925092671488;21917628171803 -50 27025925090607104\
    \x3b-23645488200277 -51 27025925090578432;-541098981355 -50 27025925090574848;-31419108786\
    81 -51 27025925090574400;-4859387525403 -51 27025925090574344;-869741229225 -48 2702592509\
    0574337;3194986929203 -48 27025925090574336;-30093902565867 -50 27025925086412800;-3757199\
    4110793 -51 27025925086384128;-11169748067143 -50 27025925086380544;-1413354136031 -47 270\
    25925086380096;3392023040195 -49 27025925086380040;5215569293083 -50 27025925086380033;225\
    10661913821 -51 27025925086380032;-19321341058795 -51 27025925084315648;-5154323930889 -5\
    1 27025925084286976;-11754967612589 -51 27025925084283392;18256603128509 -51 2702592508428\
    2888;-3923356862991 -49 27025925084282881;320828154855 -46 27025925084282880;-237431680215\
    1 -49 27025925082218496;-25668343299053 -51 27025925082189824;9954148985129 -49 2702592508\
    2186240;-384857161469 -51 27025925082185792;12600078899137 -51 27025925082185736;968280751\
    0661 -50 27025925082185729;-16158996546791 -51 27025925082185728;-168263003313 -44 2702592\
    5029789696;9092423755059 -51 27025925029757440;-500342462651 -50 27025925029756992;-236114\
    49468149 -51 27025925029756936;20713862591209 -51 27025925029756929;-6705792796075 -48 270\
    25925029756928;-7399290710371 -51 27025925027692544;-154199110769 -51 27025925027663872;92\
    55170533283 -51 27025925027660288;5414459690243 -50 27025925027659784;-2697045637781 -51 2\
    7025925027659777;13159310195607 -51 27025925027659776;-17546293493991 -50 2702592502349824\
    0;-12941158994107 -50 27025925023469568;716747878191 -51 27025925023465984;-2483388996099 \
    -48 27025925023465536;-6265569998405 -49 27025925023465480;346404409225 -50 27025925023465\
    473;-7335666667701 -50 27025925023465472;-7225668213371 -51 27025925019303936;173772070785\
    9 -48 27025925019275264;-12492293045447 -50 27025925019271680;-19563987073 -45 27025925019\
    271176;5720644724495 -51 27025925019271169;-18940856422065 -51 27025925019271168;-15763716\
    240533 -51 27025925015109632;-10130185645961 -51 27025925015080960;-1085069071591 -48 2702\
    5925015077376;8330787999817 -49 27025925015076928;-29275406488905 -51 27025925015076872;-4\
    099435534481 -50 27025925015076865;45059684690735 -51 27025925015076864;-15954585666859 -5\
    0 27025925013012480;-3079157153329 -50 27025925012980224;15525800696821 -51 27025925012979\
    720;4382579803671 -50 27025925012979713;4801090053039 -51 27025925012979712;66232716119 -4\
    3 27025924962680832;4496600869739 -51 27025924962652160;14519629794505 -51 270259249626485\
    76;-14227473946283 -50 27025924962648128;-8796601797961 -50 27025924962648072;-67641246290\
    3 -48 27025924962648065;-9233048286829 -50 27025924962648064;-6819642105965 -50 2702592496\
    0583680;2748219226099 -51 27025924960555008;-7378768222355 -51 27025924960550920;216019827\
    9499 -48 27025924956389376;4011051836653 -47 27025924956360704;8353659597519 -50 270259249\
    56356672;5898052023459 -51 27025924956356616;-2232637818337 -47 27025924952195072;-5828635\
    188615 -50 27025924952166400;-4690691238701 -49 27025924952162816;2406807349651 -50 270259\
    24952162312;-7273661477741 -51 27025924952162305;4548415171755 -49 27025924952162304;-5565\
    500877877 -50 27025924948000768;-78098326342063 -51 27025924947972096;4731138520021 -49 27\
    025924947968512;4675321638697 -50 27025924947968064;-24040284213639 -51 27025924947968008;\
    12264273449393 -51 27025924947968001;1009010956299 -50 27025924947968000;530620107889 -49 \
    27025924945903616;1792308041415 -48 27025924945874944;3841350299767 -51 27025924945871360;\
    46446576922215 -51 27025924945870856;-9712428164307 -51 27025924945870849;-148462625753 -4\
    9 27025924945870848;-748411745489 -51 27025924943806464;-3610129398315 -51 270259249437777\
    92;6388455411179 -49 27025924943773704;-5959638952695 -50 27025923421274112;-427097489564\
    5 -48 27025923421241856;21927079208565 -51 27025923421241352;-32269319183123 -51 270259234\
    21241345;6535177631625 -50 27025923421241344;12438790059271 -51 27025923419176960;17313277\
    713011 -51 27025923419144704;19525332522177 -51 27025923419144256;14974892970755 -50 27025\
    923419144200;4568710901975 -50 27025923419144193;45125538844391 -50 27025923419144192;-793\
    4298951519 -51 27025923352068096;-3834394731221 -50 27025923352035840;17221738803075 -51 2\
    7025923352035392;16523783565631 -50 27025923352035336;-13376057038263 -51 2702592335203532\
    9;26828667818597 -50 27025923352035328;1511129438961 -48 27025923219947520;-190587337463 -\
    48 27025923219915264;20240292509605 -51 27025923219914816;-161704198929 -47 27025923219914\
    760;2675201185069 -50 27025923219914753;8344858761191 -51 27025923219914752;804755465247 -\
    50 27025923217850368;-17473001807665 -51 27025923217818112"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-3517580145477 -49 270259232178\
    17664;-10947794390879 -50 27025923217817608;-5786203936667 -51 27025923217817601;832140701\
    5253 -51 27025923217817600;862153499089 -48 27025923083632640;-4614388287637 -50 270259230\
    83600384;-16389460272905 -50 27025923083599936;-18143151916791 -51 27025923083599880;-9073\
    422945251 -51 27025923083599873;-152893346021201 -51 27025923083599872;14229826158331 -51 \
    27025923081535488;-2547713820627 -51 27025923081503232;-8963570572239 -50 2702592308150272\
    8;1761153367299 -50 27025923081502721;-31092001150923 -51 27025923081502720;4695629548249 \
    -49 27025923077341184;26776456859493 -50 27025923077308928;398289755023 -51 27025923077308\
    480;3121295873481 -50 27025923077308424;3827190222409 -49 27025923077308417;-3445616256304\
    9 -51 27025923077308416;-1619909907197 -50 27025923073146880;5534951946059 -51 27025923073\
    114624;3334991435349 -50 27025923073114120;7793348351275 -50 27025923073114113;35963020206\
    045 -51 27025923073114112;50608751911799 -51 27025922951512064;834668477087 -47 2702592295\
    1479808;15639330761881 -50 27025922951479360;-1759454569645 -49 27025922951479304;33762361\
    92021 -48 27025922951479297;10297892096135 -51 27025922951479296;-25338951111439 -51 27025\
    922949414912;-21732893174053 -50 27025922949382656;-523068002581 -48 27025922949382208;-86\
    33116221461 -50 27025922949382152;-455086662197 -49 27025922949382145;41245951401925 -51 2\
    7025922949382144;1001521659869 -50 27025922947317760;-838921327991 -51 27025922947285504;-\
    1236320332951 -51 27025922947285056;15084799659119 -51 27025922947285000;3183100381435 -5\
    1 27025922947284993;-20566582851697 -51 27025922947284992;-1200272021155 -49 2702592294522\
    0608;-26832121809931 -51 27025922945188352;8943003584315 -50 27025922945187904"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 1593).take 269) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.rows).drop
        57).take 269 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 57 269 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength33 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 16848).take 457) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows).drop
        464).take 457 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 464
    457 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 726
    (certificateNumeral% "290252545772849490542403548697750223201987275697461846367580804742875\
    3016402508080715015327525371237484946934328624341105190121197313322182502277811017901534\
    0635157232031817975570374365252080798275113128298132786703017015573477729144594286476741\
    638082092260126150270123724116783133610405959134476599250474661")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 1593).take 269)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 16848).take 457) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-26761284786455 -51 27025922945187848\
    \x3b-15396584646269 -51 27025922945187841;-27821112115537 -50 27025922945187840;-359653826\
    8919 -51 27025922943123456;502859173465 -50 27025922943091200;-11373984067805 -51 27025922\
    943090752;-5321267625953 -50 27025922943090696;-373539578753 -49 27025922943090689;3188508\
    074625 -47 27025922943090688;4051058336733 -50 27025922938929152;7185903521935 -50 2702592\
    2938896896;-22648246393 -48 27025922938896448;-2361667429629 -50 27025922938896392;6126506\
    008971 -50 27025922938896385;-32117470749983 -51 27025922938896384;4659363261989 -49 27025\
    922936832000;-8556509169371 -50 27025922936799744;2012446133981 -50 27025922936799240;4423\
    18725365 -49 27025922936799233;-135981494569771 -51 27025922936799232;519107815129 -47 270\
    25922934734848;-551272106213 -48 27025922934702592;-1913954396793 -50 27025922934702144;-5\
    533158955389 -50 27025922934702088;193286759137 -50 27025922934702081;88365014064915 -51 2\
    7025922934702080;-111753831193 -49 27025922882306048;-17412001927945 -51 27025922882273792\
    \x3b-2767978771135 -50 27025922882273344;4907531820557 -51 27025922882273288;-124772608910\
    19 -50 27025922882273281;4081539181601 -49 27025922882273280;268262173897 -50 270259228802\
    08896;-6456777073353 -51 27025922880176640;-4356896806609 -49 27025922880176136;-638628995\
    0189 -51 27025922880176129;-3704933102977 -50 27025922880176128;-18226164141777 -51 270259\
    22876014592;2771510065261 -50 27025922875982336;20639279217899 -51 27025922875981888;-5364\
    161426411 -51 27025922875981832;-16552825935709 -51 27025922875981825;551577709423 -51 270\
    25922875981824;-1583713089283 -51 27025922871820288;-1553760849611 -51 27025922871788032;-\
    5143925686793 -49 27025922871787528;10183070827465 -51 27025922871787521;-13271814172545 -\
    50 27025922871787520;20716358495921 -50 27025922867625984;5824431282763 -50 27025922867593\
    728;1415700024111 -50 27025922867593280;7641892509477 -51 27025922867593224;8720837505559 \
    -51 27025922867593217;-63387226896199 -51 27025922867593216;-3400735886487 -50 27025922865\
    528832;-9269718320717 -51 27025922865496576;-2041283348393 -48 27025922865496072;344124915\
    5807 -50 27025922865496065;4914186045033 -51 27025922865496064;8604627912815 -51 270259209\
    36148992;-136433195785 -44 27025920936120320;26324131449345 -51 27025920934023168;31985248\
    31719 -50 27025920925663232;8649410334741 -51 27025920925634560;5661917045095 -51 27025920\
    804028416;14384463609823 -51 27025920803999744;6756703662989 -50 27025920801931264;2300738\
    0031217 -51 27025920801902592;-17596873710201 -51 27025920799834112;-2392769998563 -50 270\
    25920799805440;-33904359884441 -51 27025920797708288;27866511900913 -51 27025920795611136;\
    -5696832387241 -50 27025920791445504;2018002198291 -49 27025920791416832;24797088865057 -5\
    1 27025920789348352;-31205468413675 -51 27025920789319680;-11464732479413 -50 270259207872\
    51200;188283665449 -47 27025920787222528;3991379627201 -49 27025920667684864;2002136497751\
    9 -51 27025920657227776;-1330935331721 -49 27025920657199104;1357670075097 -47 27025920653\
    033472;-1563678474181 -48 27025920653004800;-4240890517 -46 27025920648810496;126817859946\
    3 -48 27025719343218688;-2894878643987 -51 27025719343186432;-4523766709279 -50 2702571934\
    3185984;-2699744223893 -49 27025719343185921;-1841319109577 -51 27025719343185920;23171086\
    657057 -51 27025719339024384;25423938961003 -51 27025719338995712;-18468030688315 -51 2702\
    5719338991680;-54508733019 -51 27025719338991624;-7340037041169 -51 27025719338991617;7080\
    04928507 -51 27025719338991616;24829728072003 -51 27025719209000960;15008670693745 -50 270\
    25719208972288;1222685165401 -51 27025719208968704;2902937362815 -50 27025719208968256;146\
    45314002707 -51 27025719208968200;1686721488477 -49 27025719208968193;47707967605239 -51 2\
    7025719208968192;17176994660977 -51 27025719206903808;-13091465305301 -50 2702571920687155\
    2;-9090298380385 -51 27025719206871104;-16447339153501 -51 27025719206871041;-906463312888\
    3 -51 27025719206871040;409229677227 -48 27025719204806656;-12594768717311 -49 27025719204\
    777984;-16854416326287 -51 27025719204774400;349002265729 -45 27025719204773952;9665812897\
    141 -51 27025719204773896;17706763614289 -50 27025719204773889;14023412678761 -51 27025719\
    204773888;6569846257701 -51 27025719200612352;1773829786559 -51 27025719200583680;-1586450\
    629343 -50 27025719200579648;-971332814143 -51 27025719200579592;-3538651522169 -50 270257\
    19200579585;2401922790015 -51 27025719200579584;-865399690747 -51 27025719137697792;-14768\
    740554957 -51 27025719137669120;888472065831 -48 27025719137665536;11624137716805 -50 2702\
    5719137665088;-8231792706983 -49 27025719137665032;1242579097873 -51 27025719137665025;973\
    7005205343 -51 27025719137665024;24527816652779 -50 27025719133503488;-2355601879039 -50 2\
    7025719133474816;-9816386497307 -51 27025719133471232;5326142387841 -51 27025719133470784;\
    14084535507843 -50 27025719133470728;25106376093995 -51 27025719133470721;8632464652869 -4\
    9 27025719133470720;7752324970009 -50 27025719131406336;5949310002397 -49 2702571913137408\
    0;40612007624155 -51 27025719007674368;-9851676397243 -50 27025719007645696;6612636205405 \
    -50 27025719007642112;-5055115697047 -51 27025719007641664;-3276866702135 -49 270257190076\
    41608;3825361099571 -51 27025719007641601;5978956093487 -48 27025719007641600;417993160993\
    07 -51 27025719005577216;1815799171909 -50 27025719005548544;-14708501022059 -51 270257190\
    05544960;-14560351649211 -51 27025719005544512;2124640670561 -49 27025719005544456;-141947\
    6498269 -47 27025719005544449;-78699811135423 -51 27025719005544448;-19429895661997 -50 27\
    025719003480064;3777049030375 -50 27025719003451392;-9758261891173 -51 27025719003447808;-\
    15068210892979 -51 27025719003447360;-21761732398201 -51 27025719003447304;24429250272093 \
    -51 27025719003447297;-425994474035 -48 27025719003447296;42685520936335 -51 2702571899928\
    5760;-6542614190913 -51 27025718999257088;-29367342457957 -51 27025718999253504;-549477611\
    2293 -49 27025718999253056;7358624159353 -49 27025718999253000;-33104935231823 -51 2702571\
    8999252993;-23090148648701 -51 27025718999252992;11080125083363 -49 27025718997188608;1360\
    3176040743 -49 27025718997159936;685814973791 -51 27025718997156352;-5350587449549 -49 270\
    25718997155904;23938466799 -42 27025718997155848;-803481515649 -51 27025718997155841;30257\
    67308785 -51 27025718997155840;-3674933169419 -51 27025718995091456;-914919125473 -48 2702\
    5718995059200;-5182238279029 -50 27025718995058752;57644737043 -47 27025718995058689;-5465\
    8647006325 -51 27025718995058688;19390630049641 -50 27025718992994304;2200641272621 -51 27\
    025718992965632;28272862825413 -51 27025718992962048;10384796123781 -50 27025718992961600;\
    9120918320387 -50 27025718992961544;569249793953 -47 27025718992961537;23822210265859 -50 \
    27025718992961536;46153053644197 -51 27025718936371200;395411178871 -45 27025718936342528;\
    -27415905515647 -51 27025718936338944;-39758099601961 -51 27025718936338496;2417327397656\
    3 -51 27025718936338440;-22812342257595 -51 27025718936338433;-43438253168371 -51 27025718\
    936338432;-1276636619059 -49 27025718932176896;-10599268959777 -51 27025718932148224;38443\
    95255303 -51 27025718932144640;-5572932765781 -51 27025718932144192;-7189864780195 -51 270\
    25718932144136;11241401345893 -49 27025718932144129;9540095719627 -51 27025718932144128;20\
    429200999069 -50 27025718930079744;-5043971023647 -49 27025718930047488;4452081478547 -51 \
    27025718930047040;-174573013081 -45 27025718930046977;-18024965866605 -50 2702571893004697\
    6;61635452244777 -51 27025718925885440;2815216413041 -49 27025718925856768;17006328269021 \
    -51 27025718925853184;-5939853979933 -51 27025718925852736;-11738413433199 -51 27025718925\
    852680;18168095893539 -50 27025718925852673;65154846748971 -51 27025718925852672;-20698019\
    25261 -49 27025718923788288;-3711210713987 -50 27025718923756032;1324015274837 -48 2702571\
    8923755584;-12104770566943 -49 27025718923755521;-29392968015457 -51 27025718923755520;-13\
    252370942387 -50 27025718806347776;5746076017643 -51 27025718806319104;-35251929286545 -5\
    1 27025718806315520;-15046397964647 -50 27025718806315072;273469526493 -51 270257188063150\
    16;-1532957614667 -50 27025718806315009;20455302117011 -51 27025718806315008;-562853809041\
    49 -51 27025718804250624;-7084523324519 -50 27025718804221952;-11804380914941 -51 27025718\
    804218368;28179049881231 -51 27025718804217920;-6316501336783 -51 27025718804217864;-81152\
    74594125 -51 27025718804217857;4627980377915 -51 27025718804217856;-18111539220835 -51 270\
    25718802153472;-3305970980001 -51 27025718802124800;-215846783361 -51 27025718802121216;-4\
    03311395765 -48 27025718802120768;7993322694583 -50 27025718802120712;-15440270762245 -51 \
    27025718802120705;-31698407611825 -51 27025718802120704;-33164520971655 -51 27025718797959\
    168;35260196291379 -51 27025718797930496;755627152303 -51 27025718797926912;-2597213426515\
    9 -51 27025718797926464;9945304895695 -50 27025718797926408;16231717219703 -51 27025718797\
    926401;-15976663561185 -51 27025718797926400;-18705752907445 -50 27025718795862016;-692589\
    2776947 -51 27025718795833344;8030356482745 -51 27025718795829760;-22479334713185 -51 2702\
    5718795829312;5990365565603 -51 27025718795829256;-980529065423 -48 27025718795829249;9610\
    86303201 -47 27025718795829248;759156440899 -47 27025718793764864;11005587436627 -51 27025\
    718793736192;-1380719978927 -48 27025718793732608;21487070095565 -51 27025718793732160;130\
    77974631905 -51 27025718793732104;-11743904526555 -51 27025718793732097;12888689604169 -5\
    1 27025718793732096;3464219763199 -48 27025718791667712;-25068581290171 -51 27025718791639\
    040;-22164053943243 -50 27025718791635456;18501591792373 -51 27025718791635008;-7638032554\
    137 -49 27025718791634952;5656475177641 -50 27025718791634945;750105841721 -51 27025718791\
    634944;-16460795715113 -51 27025718789570560;7127088208833 -50 27025718789541888;513203370\
    4633 -49 27025718789538304;-5316500361463 -50 27025718789537856;-19992185406257 -51 270257\
    18789537800;-13279292269159 -51 27025718789537793;1658357878805 -49 27025718789537792;4409\
    420134041 -51 27025718787473408;-5177929157421 -49 27025718787441152;5610556643451 -50 270\
    25718787440704;-1354624732315 -50 27025718787440641;9353196456367 -50 27025718787440640;16\
    455852244783 -50 27025718785376256;3086590681457 -51 27025718785347584;11931655867039 -50 \
    27025718785344000;8799038060799 -50 27025718785343552;-13883020718465 -51 2702571878534349\
    6;9527724368663 -50 27025718785343489;16507039411295 -51 27025718785343488;-1048819809913\
    1 -51 27025715115331584;943685507425 -51 27025715115327552;2461693196731 -50 2702571511323\
    4432;8679652951943 -51 27025715113230400;-8496864873747 -50 27025715048251392;-34350753616\
    43 -48 27025715048222720;11928227473851 -51 27025715048218688;22171961091319 -51 270257150\
    48218632;-3442563552065 -51 27025715048218625;40838373435599 -51 27025715048218624;-445267\
    656519 -47 27025715046154240;-21027527470475 -51 27025715046125568;9387112577581 -51 27025\
    715046121536;-958594718167 -49 27025715046121480;20715304344907 -51 27025715046121473;7415\
    494342777 -50 27025715046121472;1732549332345 -49 27025715044057088;-3810665104309 -49 270\
    25715044028416;-589789768677 -51 27025715044024384;8476159291399 -50 27025715044024328;-16\
    433742426731 -51 27025715044024321;-12660562788271 -50 27025715044024320;-18272478358413 -\
    51 27025714914033664;1032807373915 -50 27025714914004992;7817378450615 -50 270257149140009\
    60;-22554382897135 -51 27025714914000904;-6543135637887 -51 27025714914000897;241842157258\
    9 -50 27025714914000896;-28133464298023 -51 27025714911936512;9335781043959 -51 2702571491\
    1907840;7600621158645 -51 27025714911903808;2854659525063 -51 27025714911903752;1579179938\
    97 -49 27025714911903745;267083287885 -44 27025714911903744;-45986134851299 -51 2702571490\
    9839360;74600463917 -50 27025714909810688;30234217359283 -51 27025714909806656;29452354624\
    43 -51 27025714909806600;14119275178967 -51 27025714909806593;24393099446291 -51 270257149\
    09806592;-1449713177965 -50 27025714905645056;-13897943843053 -50 27025714905616384;339948\
    5173923 -49 27025714905612352;-723925731971 -46 27025714905612296;21600929444221 -51 27025\
    714905612289;690223015273 -47 27025714905612288;5195286954551 -50 27025714846896128;219172\
    553295 -46 27025714846892096;-40626580856185 -51 27025714844798976;-5387369349645 -50 2702\
    5714844794944;2632472835047 -49 27025714842730496;-8879884290659 -51 27025714842701824;174\
    310799441 -47 27025714842697792;-8711622660233 -50 27025714842697736;2069653075495 -51 270\
    25714842697729;183164617857 -46 27025714842697728;-5918152192303 -51 27025714838536192;-54\
    24609956481 -51 27025714838507520;7333632674247 -51 27025714838503488;13046078358323 -51 2\
    7025714838503432;33062860114963 -51 27025714838503425;4767955594971 -49 27025714838503424;\
    5427991199987 -51 27025714836410368;18314237811585 -51 27025714836406336;1796609791353 -5\
    1 27025714779815936;-5775695363703 -49 27025714779787264;-20773785272613 -51 2702571477978\
    3232;-9551490511013 -51 27025714779783176;13005918630527 -51 27025714779783169;-2066864752\
    9937 -51 27025714779783168;16333959712663 -49 27025714777718784;5337068107925 -51 27025714\
    777690112;-5646345650611 -50 27025714777686080;-1779354228367 -50 27025714777686024;-18324\
    64945209 -50 27025714777686017;-27675673675793 -50 27025714777686016;11309800203123 -50 27\
    025714775621632;-670022969235 -47 27025714775592960;-14171939292827 -51 27025714775588928;\
    -6656664370635 -50 27025714775588872;-32342273727947 -51 27025714775588865;-9599149750385\
    7 -51 27025714775588864;-513806736367 -46 27025714771427328;45884315461199 -51 27025714771\
    398656;5240433240327 -50 27025714771394624;39974864836753 -51 27025714771394568;-260603576\
    7719 -51 27025714771394561;-6890055656085 -48 27025714771394560;18308001790573 -51 2702571\
    4769330176;38711807485255 -51 27025714769301504;-3902234439841 -51 27025714769297472;14256\
    72017303 -48 27025714769297416;-10376160765997 -50 27025714769297409;-13122284963537 -51 2\
    7025714769297408;21860624685421 -50 27025714767233024;-11692902388491 -50 2702571476720435\
    2;-18518650187019 -51 27025714767200320;1006146120405 -51 27025714767200264;-995714031430\
    7 -51 27025714767200257;27159766823807 -49 27025714767200256;8767972360949 -50 27025714712\
    707072;-224630525793 -51 27025714712678400;-6516963429011 -51 27025714712674368;-398778827\
    513 -48 27025714712674312;-9804383936487 -51 27025714712674305;-50437632263493 -51 2702571\
    4712674304;-3143764170465 -50 27025714710609920;18267315209529 -50 27025714710581248;-2390\
    1761906913 -51 27025714710577216;227912640863 -50 27025714710577160;1296121777401 -51 2702\
    5714710577153;-6975029938119 -49 27025714710577152;39576331691509 -51 27025714708512768;35\
    253942585791 -51 27025714708484096;13985275764029 -51 27025714708480064;8969717467375 -50 \
    27025714708480008;-574952772113 -51 27025714708480001;11904819164051 -50 27025714708480000\
    \x3b1647912053413 -49 27025714704318464;1199212298143 -50 27025714704289792;1555086965998\
    7 -51 27025714704285760;16747833340293 -51 27025714704285704;-5291828031933 -51 2702571470\
    4285697;-1567381409111 -51 27025714704285696;-8621841407 -46 27025714702221312;36414228596\
    403 -51 27025714702192640;-4492312875273 -51 27025714702188608;-15581024188901 -51 2702571\
    4702188552;-565996971327 -46 27025714702188545;-1691574902007 -48 27025714702188544;-11941\
    725401913 -50 27025714700124160;11733472557869 -49 27025714700095488;-6513062934405 -51 27\
    025714700091456;-16304164239975 -51 27025714700091400;9577376139607 -51 27025714700091393;\
    -18304844742975 -50 27025714700091392;-1938323438013 -48 27025714698027008;-2512199706237 \
    -51 27025714697998336;3225529166759 -50 27025714697994304;-6095076505659 -51 2702571469799\
    4248;-3173576977555 -49 27025714697994241;3019471937681 -47 27025714697994240;759763864270\
    5 -49 27025714645598208;5008548390867 -50 27025714645569536;-18123485563403 -51 2702571464\
    5565504;2236907513179 -49 27025714645565448;2191793567565 -50 27025714645565441;1055403211\
    5601 -50 27025714645565440;-15225235968777 -50 27025714643501056;-12938384689623 -51 27025\
    714643472384;-13332023325459 -50 27025714643468352;-3716937295091 -51 27025714643468296;-9\
    53592661623 -51 27025714643468289;46706428123831 -51 27025714643468288;20614732217937 -50 \
    27025714641403904;22780047721993 -51 27025714641375232;28948777270637 -51 2702571464137120\
    0;-607271584793 -48 27025714641371144;11216527373627 -51 27025714641371137;77681566447499 \
    -51 27025714641371136;-18788744681427 -51 27025714637209600;-254960768725 -49 270257146371\
    80928;6944290294433 -50 27025714637176896;-12784040995433 -50 27025714637176840;-397020318\
    4911 -51 27025714637176833;15492027071145 -50 27025714637176832;2007085396301 -51 27025714\
    635112448;-3944309559719 -50 27025714635083776;23361574851269 -51 27025714635079744;133476\
    24461419 -51 27025714635079688;-3232398891139 -51 27025714635079681;10993448529423 -50 270\
    25714635079680;-28160834681311 -51 27025714633015296;90610987469 -46 27025714632986624;142\
    7213391515 -47 27025714632982592;7547726826379 -50 27025714632982536;13152545272679 -50 27\
    025714632982529;-35683150732545 -50 27025714632982528;-5912317601591 -48 27025714630918144\
    \x3b-6465801371867 -48 27025714630889472;-9087891343589 -51 27025714630885440;-14882192138\
    207 -50 27025714630885384;-5992710141783 -51 27025714630885377"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "22428301917745 -51 27025714\
    630885376;27730267218715 -51 27025714628820992;-7128625679615 -51 27025714628792320;-24800\
    99724391 -49 27025714628788288;6211052879427 -51 27025714628788232;93041246217 -46 2702571\
    4628788225;37980946819737 -51 27025714628788224;2363769969369 -51 27025714511380480;-31564\
    00076245 -50 27025714511351808;-20365392897127 -51 27025714511347776;-10434834691491 -51 2\
    7025714511347720;4289051797033 -49 27025714511347713;-5221257521337 -49 27025714511347712;\
    199252773139 -49 27025714509283328;-24014937477639 -51 27025714509254656;-10923769464923 -\
    51 27025714509250624;-6146010357667 -51 27025714509250568;-2690120563347 -49 2702571450925\
    0561;1236532652439 -50 27025714509250560;-5634676752565 -50 27025714507186176;802246318307\
    5 -50 27025714507157504;-45870043605 -44 27025714507153472;-1477314594207 -50 270257145071\
    53416;-8247550371781 -51 27025714507153409;-1295619336103 -50 27025714507153408;-191188350\
    6331 -51 27025714502991872;7021285276333 -51 27025714502963200;17808420148115 -51 27025714\
    502959168;2963286867435 -51 27025714502959112;-4437190794733 -50 27025714502959105;-165454\
    19616623 -51 27025714502959104;-2483365220623 -49 27025714500894720;-15005917337659 -51 27\
    025714500866048;-1453569661425 -49 27025714500862016;303744005241 -51 27025714500861960;12\
    98095090809 -51 27025714500861953;-5675121409951 -51 27025714500861952;-2060858008131 -49 \
    27025714498797568;-38239871207147 -51 27025714498768896;-962254542915 -48 2702571449876486\
    4;-13850308789563 -51 27025714498764808;3994969600761 -49 27025714498764801;2908881661626\
    3 -51 27025714498764800;-10435171572719 -50 27025714496700416;-2006670246255 -49 270257144\
    96671744;1973188945973 -48 27025714496667712;-1133803330075 -51 27025714496667656"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 1862).take 232) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows).drop
        326).take 232 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 326 232 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength34 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 17305).take 468) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows).drop
        409).take 468 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 409 468
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rightWindowLength34 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 700
    (certificateNumeral% "297310787688767630893691294536660997392218009993344841340478521476683\
    6290937231114131955037664501716388003954050446298973989952049765928244389795491560351501\
    6545304847558771066413654264906404346755669581244216334541313560615462908742052080833364\
    709478032257579331734103008558078347945235954898016553417660053")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 1862).take 232)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 17305).take 468) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5749456218145 -50 27025714496667649;-\
    8266610533477 -49 27025714496667648;-5771075214463 -49 27025714494603264;-5903079851853 -5\
    0 27025714494574592;-12833521588491 -51 27025714494570560;1149716291061 -47 27025714494570\
    504;-9499540301153 -51 27025714494570497;26221385937709 -51 27025714494570496;98488076253\
    3 -48 27025714490408960;-21963484795005 -51 27025714490380288;-1239601183867 -51 270257144\
    90376256;3891506397231 -50 27025714490376200;-708830524337 -48 27025714490376193;519648505\
    0193 -50 27025714490376192;-3843223311863 -50 27025710417707520;10832425480447 -51 2702571\
    0413545472;6182158909483 -50 27025710413516800;-1342621151795 -48 27025710413513216;154820\
    04864413 -50 27025710409322496;-9404793394435 -51 27025710409318912;-9360899765287 -51 270\
    25710405156864;-8680351561929 -51 27025710405124608;4971181230461 -50 27025710403059712;14\
    75707216731 -49 27025710403027456;29534602128909 -51 27025710214316032;31578658474331 -51 \
    27025710214287360;4644826230765 -51 27025710214283776;-15787458015355 -51 2702571020383027\
    2;-5387821681833 -51 27025710203801600;-35858803352635 -51 27025710203798016;194514125269\
    1 -50 27025710201733120;-4129832968609 -50 27025710201704448;19952473274491 -51 2702571020\
    1700864;3198589934111 -51 27025710197538816;13126107695657 -51 27025710197506560;155969686\
    705 -43 27025710195412992;-295714763759 -47 27025710195409408;17236059725 -45 270256506237\
    41952;-8326844108921 -51 27025650623709696;-6984231762723 -51 27025650623709248;315402373\
    5 -45 27025650623709185;-614728481751 -51 27025650623709184;138792098523 -48 2702565061954\
    7648;2039677978001 -51 27025650619518976;17280028583673 -51 27025650619514944;362749677741\
    3 -51 27025650619514888;-702942077371 -50 27025650619514881;6598258224429 -51 270256506195\
    14880;-16244462469991 -51 27025650489524224;-8034513553853 -51 27025650489495552;406381112\
    5005 -50 27025650489491968;-5167977132633 -51 27025650489491520;-3757198638091 -50 2702565\
    0489491464;-3445501412607 -49 27025650489491457;-5994308633381 -51 27025650489491456;30151\
    952371193 -51 27025650487427072;9301515791957 -50 27025650487394816;2174462340945 -49 2702\
    5650487394368;-29856267953 -50 27025650487394305;-5115039776803 -50 27025650487394304;-208\
    24632348359 -51 27025650485329920;7585421606191 -51 27025650485301248;-11943829863961 -51 \
    27025650485297216;-13942582520935 -51 27025650485297160;2377916777411 -48 2702565048529715\
    3;969280287333 -49 27025650485297152;62377036149 -50 27025650481135616;-2761892198769 -48 \
    27025650481106944;-19550358963879 -51 27025650481102912;4110751013355 -50 2702565048110285\
    6;-3872085756967 -51 27025650481102849;-14699311388949 -51 27025650481102848;-132430163799\
    65 -50 27025650288197632;-3879792829487 -51 27025650288168960;179768451793 -50 27025650288\
    165376;28180005497553 -51 27025650288164928;-2743605913899 -51 27025650288164872;256570506\
    4101 -48 27025650288164865;36185169114243 -50 27025650288164864;12633879502805 -49 2702565\
    0286100480;-4059051687153 -51 27025650286071808;34753932185331 -51 27025650286068224;-2276\
    825360701 -51 27025650286067776;3261013123319 -51 27025650286067720;-1584589501345 -50 270\
    25650286067713;-9524855406717 -51 27025650286067712;8166682830349 -51 27025650284003328;13\
    31192600243 -48 27025650283974656;-4656066546589 -50 27025650283971072;2740903749221 -48 2\
    7025650283970624;-12335446678111 -51 27025650283970568;-9076774959315 -51 2702565028397056\
    1;12864375346501 -50 27025650283970560;1584092405215 -48 27025650279809024;-2896244283137 \
    -50 27025650279780352;-21732210005157 -51 27025650279776768;5029043093625 -50 270256502797\
    76320;-1915990179455 -51 27025650279776264;17104418590577 -50 27025650279776257;6799969956\
    0651 -51 27025650279776256;8830685150105 -50 27025650275614720;-15090845049983 -51 2702565\
    0275582464;-2903520146747 -50 27025650275582016;-1810522609191 -48 27025650275581953;-4288\
    2947534049 -50 27025650275581952;21946371572079 -50 27025650273517568;-7146486690729 -50 2\
    7025650273488896;2519719621263 -50 27025650273485312;-8508740127565 -50 27025650273484864;\
    1033867145741 -51 27025650273484808;-5191895370221 -50 27025650273484801;-33034814205555 -\
    51 27025650273484800;2785855132123 -49 27025650216894464;-9897039846763 -51 27025650216865\
    792;-1554357131605 -51 27025650216862208;4203941941073 -51 27025650216861760;1018130424474\
    9 -51 27025650216861704;-8075005113361 -51 27025650216861697;9119437022437 -50 27025650216\
    861696;-9060063541893 -50 27025650212700160;-5904235987703 -50 27025650212671488;-41353475\
    14583 -50 27025650212667904;5304514167 -40 27025650212667456;450755156477 -47 270256502126\
    67400;-8974396704909 -50 27025650212667393;2688460733729 -51 27025650212667392;-5634593058\
    055 -51 27025650206408704;-17254589634981 -51 27025650206380032;4245449109575 -50 27025650\
    206376448;10698631995 -45 27025650206376000;9723612215661 -51 27025650206375944;2658341357\
    5667 -51 27025650206375937;6586737903981 -51 27025650206375936;9989516021423 -50 270256502\
    04311552;5412195940955 -50 27025650204279296;-8868681883271 -51 27025650204278848;-2427768\
    134225 -51 27025650204278785;2460995876209 -50 27025650204278784;29300861568537 -51 270256\
    50086871040;14511966498923 -51 27025650086842368;3396865198139 -51 27025650086838784;24667\
    256368935 -51 27025650086838336;-6998827988341 -51 27025650086838280;4223921052115 -51 270\
    25650086838273;13315465585577 -51 27025650086838272;-15926857411677 -51 27025650084773888;\
    -14735628309861 -51 27025650084745216;-7213298415021 -49 27025650084741632;3258832374083 -\
    50 27025650084741184;1039188892291 -47 27025650084741128;-1272454606791 -51 27025650084741\
    121;14233979262795 -50 27025650084741120;-69764550253707 -51 27025650082676736;-5025113696\
    585 -51 27025650082648064;726487938823 -50 27025650082644032;-5505986683977 -50 2702565008\
    2643976;-3312074364923 -51 27025650082643969;-19837515295043 -51 27025650082643968;4559833\
    324661 -49 27025650078482432;224761811225 -44 27025650078453760;2774365329011 -48 27025650\
    078449728;-2893230135163 -49 27025650078449672;14122346972689 -51 27025650078449665;-19833\
    410655339 -50 27025650078449664;7005064730253 -51 27025650074288128;-8267392965535 -51 270\
    25650074259456;21654779880615 -51 27025650074255872;2636801309629 -51 27025650074255424;-2\
    1151443418053 -51 27025650074255368;-4348297719585 -51 27025650074255361;4480177940565 -4\
    9 27025650074255360;11246872621631 -50 27025650072190976;-1367573816325 -51 27025650072162\
    304;484193628019 -49 27025650072158720;868347218579 -51 27025650072158272;-5151721318775 -\
    49 27025650072158216;-13241305132313 -51 27025650072158209;-87489063817187 -51 27025650072\
    158208;-95868209134115 -51 27025650070093824;-21470606380977 -51 27025650070065152;3954717\
    021243 -50 27025650070061568;-12693338998663 -51 27025650070061120;4241271460313 -49 27025\
    650070061064;-787951610351 -48 27025650070061057;9274883904753 -50 27025650070061056;-8049\
    088253111 -51 27025650067996672;-11565289706721 -50 27025650067964416;-4373644706411 -48 2\
    7025650067963968;910003744999 -49 27025650067963905;-14912991367279 -51 27025650067963904;\
    -3033467102957 -49 27025650065899520;-50686012497 -46 27025650065870848;13428141062281 -5\
    0 27025650065866816;-2917019091645 -51 27025650065866760;6827278153293 -51 270256500658667\
    53;15953276341081 -51 27025650065866752;-8574531627641 -51 27025646328774656;-185970462486\
    57 -50 27025646328745984;450532556675 -50 27025646328741952;-21464534215937 -51 2702564632\
    8741896;3341942088433 -49 27025646328741889;26605197540607 -51 27025646328741888;-79677275\
    11107 -50 27025646326677504;5050203635571 -50 27025646326648832;-15230736002819 -50 270256\
    46326644800;-6440827947587 -50 27025646326644744;-6585433006129 -51 27025646326644737;2582\
    3383478017 -51 27025646326644736;11889456770477 -51 27025646324580352;1984495633879 -47 27\
    025646324551680;9226622304175 -51 27025646324547648;7557789430155 -51 27025646324547592;18\
    829081700039 -51 27025646324547585;3467616977965 -50 27025646324547584;820523740329 -50 27\
    025646194556928;12613121333619 -50 27025646194528256;1182253272067 -48 27025646194524224;7\
    358436500101 -51 27025646194524168;7515122394923 -51 27025646194524161;36970139332519 -51 \
    27025646194524160;20217159076059 -51 27025646192459776;-17279482434439 -51 270256461924311\
    04;8605545896765 -49 27025646192427072;2574579844887 -51 27025646192427016;26622927019247 \
    -51 27025646192427009;28056506648837 -51 27025646192427008;-36652344914761 -51 27025646190\
    362624;6895205510317 -49 27025646190333952;-5802581238113 -49 27025646190329920;1150246350\
    6903 -51 27025646190329864;632486181407 -51 27025646190329857;-15984861780571 -51 27025646\
    190329856;6707421376471 -50 27025646186168320;4504672509155 -50 27025646186139648;64195237\
    49757 -49 27025646186135616;-10097421151859 -51 27025646186135560;1294416281981 -51 270256\
    46186135553;10356289677599 -51 27025646186135552;3061872546999 -48 27025646060339200;-4930\
    294476855 -50 27025646060310528;-15824380569745 -51 27025646060306496;-1399346812297 -51 2\
    7025646060306440;472123600717 -48 27025646060306433;70274897925975 -51 27025646060306432;2\
    865052373687 -50 27025646058242048;-16290535402657 -50 27025646058213376;-9161989422895 -5\
    1 27025646058209344;4834650914351 -51 27025646058209288;-8049695792773 -49 270256460582092\
    81;17748284286143 -49 27025646058209280;-4125368064067 -48 27025646056144896;-20302356282\
    3 -50 27025646056116224;-1462698116021 -48 27025646056112192;-2427602899717 -51 2702564605\
    6112136;-36629737624851 -51 27025646056112129;18432683508397 -51 27025646056112128;5035698\
    288835 -50 27025646051950592;7788810708693 -50 27025646051921920;-5635884442295 -50 270256\
    46051917888;-697836757755 -47 27025646051917832;-8419825128665 -50 27025646051917825;-9731\
    6267659357 -51 27025646051917824;-1884618756425 -51 27025646047756288;5624646231619 -51 27\
    025646047727616;-17584158617691 -51 27025646047723584;-10069695854815 -50 2702564604772352\
    8;325524590473 -51 27025646047723521;30273647744573 -50 27025646047723520;21760381434233 -\
    51 27025645993230336;13460297018063 -51 27025645993201664;-22128656717473 -51 270256459931\
    97632;19145425049045 -51 27025645993197576;1064145511973 -47 27025645993197569;-8349580707\
    5 -49 27025645993197568;17501426859219 -51 27025645991133184;9826668710575 -51 27025645991\
    104512;-9134723166681 -51 27025645991100480;-7365593999465 -51 27025645991100424;-20313064\
    18945 -48 27025645991100417;-1815138900873 -48 27025645991100416;-10384410670505 -51 27025\
    645989036032;32816314849499 -51 27025645989007360;4611068337043 -49 27025645989003328;-126\
    90546531079 -51 27025645989003272;-5069504262315 -51 27025645989003265;927383496355 -51 27\
    025645989003264;3613306112027 -49 27025645984841728;-3199382551071 -50 27025645984813056;-\
    18110759762367 -50 27025645984809024;11480034218471 -51 27025645984808968;-6130176928501 -\
    50 27025645984808961;-20825192334167 -51 27025645984808960;-19064482573075 -51 27025645980\
    647424;5432188660073 -49 27025645980618752;7050169969363 -49 27025645980614720;22845001755\
    69 -49 27025645980614664;706404699373 -50 27025645980614657;-5337722023369 -50 27025645980\
    614656;86087940513 -49 27025645978550272;-1148237689735 -48 27025645978521600;919646349137\
    5 -50 27025645978517568;-3314730491765 -50 27025645978517512;-3315900679387 -51 2702564597\
    8517505;7397052890487 -50 27025645978517504;-16205316001329 -51 27025645926121472;-2784711\
    486957 -51 27025645926092800;-4252952285681 -49 27025645926088768;-8897585938409 -51 27025\
    645926088712;17137927493209 -51 27025645926088705;-120704316658231 -51 27025645926088704;-\
    3183216271671 -48 27025645924024320;-3976857063323 -49 27025645923995648;4075391358009 -5\
    1 27025645923991616;-23220335336101 -51 27025645923991560;-9742835256667 -51 2702564592399\
    1553;-120408385189101 -51 27025645923991552;20143491344105 -50 27025645921927168;117818786\
    3059 -50 27025645921898496;12305767488019 -51 27025645921894464;-3509247393129 -51 2702564\
    5921894408;-2875977434973 -51 27025645921894401;27837414033985 -51 27025645921894400;62258\
    2921515 -49 27025645917732864;23485408217607 -51 27025645917704192;9779871969615 -51 27025\
    645917700160;-10158099458739 -51 27025645917700104;71512321927 -51 27025645917700097;-5679\
    80158687 -49 27025645917700096;-1493090788905 -51 27025645913538560;5395332115805 -49 2702\
    5645913509888;-13183590322113 -51 27025645913505856;3544311015511 -50 27025645913505800;-2\
    792972805331 -51 27025645913505793;-54568520828067 -51 27025645913505792;-9510987754301 -5\
    0 27025645911441408;189200087799 -50 27025645911412736;21244061231 -41 27025645911408704;-\
    10001830169645 -51 27025645911408648;-20070491398083 -51 27025645911408641;16897300388745 \
    -50 27025645911408640;-554490918397 -50 27025645909344256;-14496841381755 -51 270256459093\
    15584;1042146873379 -51 27025645909311552;-2718024921211 -49 27025645909311496;42786164534\
    09 -51 27025645909311489;40790182511179 -51 27025645909311488;1909679056443 -49 2702564579\
    1903744;8538681799083 -51 27025645791875072;-4376469178523 -49 27025645791871040;-67945395\
    4675 -47 27025645791870984;-3706418138863 -49 27025645791870977;-349398085303 -50 27025645\
    791870976;7419598695825 -50 27025645789806592;9776441806261 -51 27025645789777920;-4224314\
    087841 -49 27025645789773888;639867236071 -49 27025645789773832;-6609062927841 -50 2702564\
    5789773825;4694389443257 -49 27025645789773824;-8606466240091 -51 27025645787709440;280336\
    4521931 -51 27025645787680768;-70362887657 -45 27025645787676736;-590894970369 -48 2702564\
    5787676680;-14162565171569 -51 27025645787676673;10311859441409 -50 27025645787676672;-897\
    9613960517 -49 27025645783515136;7973081606063 -49 27025645783486464;-22105733067405 -51 2\
    7025645783482432;11343766512661 -51 27025645783482376;-1849708049303 -49 27025645783482369\
    \x3b-28101852646395 -51 27025645783482368;4955219139409 -51 27025645779320832;-10550610666\
    709 -50 27025645779292160;6046357763 -42 27025645779288128;-3919535910591 -49 270256457792\
    88072;1274033668613 -47 27025645779288065;27919969036367 -50 27025645779288064;-2702625132\
    3961 -51 27025645777223680;6605942664805 -51 27025645777195008;5672714062193 -50 270256457\
    77190976;-17326652771881 -50 27025645777190920;28540430497805 -51 27025645777190913;-54829\
    37200765 -50 27025645777190912;-4568100889007 -49 27025645775126528;3953904036701 -49 2702\
    5645775097856;-8891738320593 -51 27025645775093824;6815768429219 -50 27025645775093768;-70\
    73640485311 -51 27025645775093761;28977285362649 -50 27025645775093760;-7472662455515 -51 \
    27025645770932224;-2589480778155 -51 27025645770903552;271262967241 -49 27025645770899520;\
    457889335557 -50 27025645770899464;1244214653357 -50 27025645770899457;18959615351087 -50 \
    27025645770899456;-7886245504983 -50 27025444331094016;11574840658477 -51 2702544433106176\
    0;-2159090765801 -48 27025444331061256;4251004489035 -50 27025444331061249;-1849259308753 \
    -46 27025444331061248;11980102723433 -50 27025444328996864;3367643822647 -50 2702544432896\
    4608;873991186021 -51 27025444328964160;7330795169879 -50 27025444328964104;4860579837451 \
    -51 27025444328964097;-9896249237843 -51 27025444328964096;-273063029493 -50 2702544432480\
    2560;-7029723272969 -49 27025444324773888;4736481612091 -51 27025444324769800;-17731586296\
    665 -51 27025444324769793;-4917683193983 -49 27025444324769792;-3618156613315 -49 27025444\
    322705408;38055706228149 -51 27025444322676736;621311695075 -51 27025444322672704;14660184\
    633751 -51 27025444322672648;7815078039647 -50 27025444322672641;3947371417195 -51 2702544\
    4322672640;-17209470663759 -51 27025444255596544;-5144631505999 -50 27025444255567872;-354\
    9989433007 -51 27025444255563840;-7369564120401 -50 27025444255563784;-2934008787049 -51 2\
    7025444255563777;496899234799 -49 27025444255563776;-3165433527977 -49 27025444188487680;-\
    13294410657553 -51 27025444188459008;1437848602345 -49 27025444188455424;2298699363105 -4\
    8 27025444188454976;-3743653783283 -50 27025444188454920;2244124574127 -50 270254441884549\
    13;10454190611445 -48 27025444188454912;3537790274021 -50 27025444186390528;1009539634071 \
    -49 27025444186358272;11691015297135 -51 27025444186357768;277831138189 -51 27025444186357\
    761;-8141801362073 -51 27025444186357760;709478681733 -50 27025444184293376;-357709795543 \
    -49 27025444184261120;-1534571095707 -51 27025444184260616;3215789540319 -50 2702544418426\
    0609;-1083927937735 -48 27025444184260608;11253128669415 -50 27025444056367104;40372051896\
    5 -51 27025444056338432;-6838852845219 -50 27025444056334848;13416511813973 -51 2702544405\
    6334400;-9760451729787 -51 27025444056334344;-5638317888943 -51 27025444056334337;75932541\
    562313 -51 27025444056334336;-19109900846529 -50 27025444054269952;8978756212447 -51 27025\
    444054241280;-4442308413397 -51 27025444054237696;84324908841 -50 27025444054237248;-23564\
    51881231 -51 27025444054237192;-5129590286973 -50 27025444054237185;-17157621810785 -50 27\
    025444054237184;7924881633325 -51 27025444052172800;-690579884661 -46 27025444052140544;-2\
    08675394993 -51 27025444052140096;4192437940157 -51 27025444052140040;1839327680073 -51 27\
    025444052140033;6455631008713 -50 27025444052140032;-10155756193479 -51 27025444050075648;\
    10841708257265 -50 27025444050043392;9899484158393 -51 27025444050042944;-3332445594891 -4\
    8 27025444050042888;-21234860275085 -51 27025444050042881;4170889664645 -51 27025444050042\
    880;-11101374472357 -51 27025444047978496;2838591429371 -50 27025444047946240"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-29946311564\
    1 -50 27025444047945736;9217429133477 -51 27025444047945729;4569744316401 -51 270254440479\
    45728;7875808687671 -50 27025444045881344;5149582995261 -50 27025444045849088;159528106462\
    3 -51 27025444045848640;-15883050059351 -51 27025444045848584;1179002137801 -50 2702544404\
    5848577;690068602645 -50 27025444045848576;-16917240967479 -50 27025443926343680;-48347383\
    65805 -49 27025443926315008;-1445587869655 -50 27025443926311424;5052851457493 -51 2702544\
    3926310976;1207836780177 -51 27025443926310920;409093479889 -51 27025443926310913;-1159391\
    806427 -50 27025443926310912;-42526675157969 -51 27025443920052224;-1086853469781 -47 2702\
    5443920023552;-46380695525831 -51 27025443920019520;-21718580790421 -51 27025443920019464;\
    -3572502940403 -51 27025443920019457;-21383552474933 -50 27025443920019456;-4184313877709 \
    -49 27025443917955072;-4265459498615 -49 27025443917926400;148352775489 -46 27025443917922\
    312;-1612019462197 -49 27025443917922305;-664914996605 -49 27025443917922304;-587804272321\
    1 -49 27025443915857920;1270394911149 -49 27025443915829248;-2170685586921 -51 27025443915\
    825664;2059381745 -45 27025443915825160;-9731482968401 -50 27025443915825153;-625588041408\
    7 -48 27025443915825152;-6036735156265 -51 27025443911663616;-2077347867227 -49 2702544391\
    1634944;12821370507261 -51 27025443911631360;-295509263153 -49 27025443911630912;112714795\
    72965 -50 27025443911630856;33359527813153 -51 27025443911630849;38010354926241 -51 270254\
    43911630848;1571440452597 -50 27025443909566464;-6197345611947 -51 27025443909534208;12112\
    04116701 -49 27025443909533704;4868130609045 -50 27025443909533697;617070985185 -49 270254\
    43909533696"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2094).take 204) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows).drop
        46).take 204 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 46 204 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength35 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 17773).take 489) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows).drop
        365).take 489 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 365 489 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rightWindowLength34
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rightWindowLength35 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 693
    (certificateNumeral% "181430343050380935879530839800018661636319705012599274166703634859530\
    0538524644494373967031345183838462182092266528047062635500488248715884163475296889631098\
    8440780516255921842898863666686761572357088877869571278382469175969484175208833049173712\
    36531493993952929455889951604912208753992045642618563908490917")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2094).take 204)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 17773).take 489) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2115124609483 -51 27025443907469312;-\
    14106514171731 -51 27025443907440640;9590201295551 -50 27025443907436552;-4051932530393 -5\
    0 27025443907436545;8655715971365 -51 27025443907436544;-337005207429 -47 2702544023742464\
    0;-5209151818661 -50 27025440237420552;26197249177377 -51 27025440235327488;6739490802467 \
    -50 27025440235323456;-23202064865013 -51 27025440036126720;2726784500227 -50 270254400360\
    98048;16106462833327 -51 27025440036094016;-743384987047 -51 27025440036093960;49492432241\
    23 -51 27025440036093953;-7429792204273 -49 27025440036093952;2812473928007 -50 2702544003\
    4029568;-3349605733305 -50 27025440034000896;-20143810591059 -51 27025440033996864;-708407\
    5930317 -51 27025440033996808;3259259589099 -50 27025440033996801;-35308130287851 -51 2702\
    5440033996800;1188890830835 -48 27025440029835264;2910424360925 -50 27025440029806592;-177\
    84485561421 -51 27025440029802504;7241890519089 -51 27025440029802497;1734598526935 -51 27\
    025440029802496;-6768088163855 -51 27025440027738112;-961816658509 -51 27025440027709440;3\
    524171925531 -49 27025440027705408;-428152690275 -50 27025440027705352;-13346251518899 -5\
    1 27025440027705345;24144926523541 -51 27025440027705344;6504981811171 -51 270254399668920\
    32;-23464529934199 -51 27025439966888000;8812152478775 -51 27025439966887944;-112218055810\
    33 -51 27025439960629248;4399444427013 -51 27025439960600576;-565748997919 -47 27025439960\
    596544;1834440401235 -50 27025439960596488;-557320781933 -50 27025439960596481;-4066243863\
    891 -50 27025439960596480;-2393483526525 -49 27025439958503424;-6428399595653 -51 27025439\
    958499336;-4560487199521 -49 27025439899811840;-17048841359131 -50 27025439899783168;21991\
    806707795 -51 27025439899779136;23820819873411 -51 27025439899779080;-3492350985521 -51 27\
    025439899779073;127785380445 -48 27025439899779072;10649298626057 -51 27025439893520384;-1\
    5423161936017 -51 27025439893491712;5944729881983 -51 27025439893487680;-69627873091463 -5\
    1 27025439893487624;4034756598641 -51 27025439893487617;12927113296691 -50 270254398934876\
    16;-2114962308675 -51 27025439891423232;36465175387037 -51 27025439891394560;-322517959530\
    59 -51 27025439891390472;-3007766787053 -51 27025439891390465;10638794199011 -51 270254398\
    91390464;1060787242999 -50 27025439889326080;3359499093427 -50 27025439889297408;-66328655\
    049 -50 27025439889293320;346330299663 -51 27025439889293313;11349224656219 -50 2702543988\
    9293312;-2382062270193 -48 27025439767691264;29060430669991 -51 27025439767662592;26097171\
    81565 -51 27025439767658560;-1244710528601 -51 27025439767658504;-4617235725149 -51 270254\
    39767658497;8741089431959 -49 27025439767658496;-14210393844303 -50 27025439765594112;-288\
    26813566145 -51 27025439765565440;-4238417293301 -49 27025439765561408;-15983044592879 -5\
    1 27025439765561352;-3212205160229 -49 27025439765561345;27370824743617 -51 27025439765561\
    344;10891334932911 -50 27025439761399808;-820838782461 -48 27025439761371136;-29357847755\
    9 -47 27025439761367104;-30784889609821 -51 27025439761367048;10086914889341 -51 270254397\
    61367041;-21319414168615 -51 27025439761367040;2727003674797 -47 27025439759302656;-176001\
    86314081 -51 27025439759273984;36093154009207 -51 27025439759269952;-788859671491 -49 2702\
    5439759269896;-7345710858733 -50 27025439759269889;19829737377441 -51 27025439759269888;23\
    860700271977 -51 27025439757205504;-7956442328841 -51 27025439757176832;212926844893 -48 2\
    7025439757172800;-20327320159135 -51 27025439757172744;-3111303321937 -49 2702543975717273\
    7;6575008262137 -51 27025439757172736;190681450643 -47 27025439755108352;1153140342529 -4\
    7 27025439755079680;-17222579603759 -50 27025439755075648;3936781829791 -51 27025439755075\
    592;-6970119065715 -49 27025439755075585;-8570881329655 -48 27025439755075584;-55606146518\
    17 -51 27025439753011200;-1648466932099 -49 27025439752982528;-573728116371 -46 2702543975\
    2978440;-3516740808079 -50 27025439752978433;1916398274151 -51 27025439752978432;-42804002\
    9533 -51 27025439750914048;-7688451439341 -51 27025439750885376;-19190942884801 -51 270254\
    39750881344;-1637453017603 -51 27025439750881288;-2777998581061 -51 27025439750881281;6109\
    94175263 -49 27025439750881280;15752560943415 -51 27025439631376384;50724410825495 -51 270\
    25439631347712;3585520869943 -50 27025439631343680;-9022589764301 -50 27025439631343624;28\
    3887149941 -50 27025439631343617;17895515676705 -50 27025439631343616;-2790231307001 -49 2\
    7025439625084928;23745603167073 -51 27025439625056256;137315047537 -48 27025439625052224;1\
    021913796129 -47 27025439625052168;1566289250083 -50 27025439625052161;-34237836670189 -5\
    0 27025439625052160;-3450054579857 -51 27025439622987776;-1619680621613 -48 27025439622959\
    104;2727451550501 -51 27025439622955016;-2340323685643 -50 27025439622955009;201691406677\
    9 -50 27025439622955008;15857544802983 -51 27025439620890624;23120729814875 -50 2702543962\
    0861952;-18131060767025 -51 27025439620857864;14560205132229 -51 27025439620857857;1867984\
    8465267 -51 27025439620857856;-5126568989837 -50 27025439616696320;-37876625379591 -51 270\
    25439616667648;-12265238950575 -51 27025439616663616;5626072508347 -49 27025439616663560;-\
    14410097153385 -51 27025439616663553;14077152177975 -50 27025439616663552;-7519009208863 -\
    51 27025439612502016;-3273182267897 -49 27025439612473344;-13043225585529 -50 270254396124\
    69256;999488784219 -50 27025439612469249;9113218862477 -51 27025439612469248;-109619098007\
    35 -51 27025427218301440;899188647787 -49 27025427212013568;5278358632197 -50 270254272120\
    09984;-4499122851041 -50 27025427151196160;-12348666050289 -51 27025427151192576;-22793067\
    75741 -50 27025427144904704;13223143614099 -51 27025427144901120;-5199472050287 -50 270254\
    27077795840;1653550939485 -50 27025427077792256;-808162777535 -48 27025427075698688;-56770\
    64139547 -51 27025427075695104;17661340473053 -51 27025427073597952;-8011014442075 -50 270\
    25427010686976;-13217790019385 -51 27025427010683392;-12088424626127 -51 27025427008589824\
    \x3b-12173337108663 -51 27025427008586240;-14307091833067 -51 27025427006489088;-141938004\
    83173 -51 27025426876469248;-2151993424969 -50 27025426876465664;-1215228121057 -51 270254\
    26872271360;6921028557599 -49 27025426870174208;6684883630641 -51 27025426748542976;-16455\
    741948313 -51 27025426748539392;-532289885007 -51 27025426746445824;-1437995555781 -49 270\
    25426746442240;8805535815565 -51 27025426742251520;13133006725173 -51 27025426742247936;11\
    634034619601 -50 27025426740154368;-679635639053 -51 27025426740150784;-11253367406295 -5\
    1 27025426738057216;2311372692571 -49 27025426738053632;-24053765643601 -51 27025426735960\
    064;-12895675982663 -51 27025426735956480;-2782435160515 -50 27025426731765760;23622859264\
    27 -49 27025426731762176;15663325017 -45 27025426729665024;-614707222401 -49 2702542672757\
    1456;7624890791883 -51 27025426727567872;18223862291931 -51 27025423057555456;607261422278\
    7 -51 27025423057551424;-1328815337347 -51 27025423055458304;-552049162993 -50 27025423055\
    454272;-7669987757705 -51 27025422921240576;4419458390833 -50 27025422921236544;-788291741\
    985 -47 27025422856228864;-10464122995641 -51 27025422856224832;2082226056763 -48 27025422\
    854131712;22951479353753 -51 27025422854127680;5300818993563 -51 27025422849937408;-419428\
    7663983 -50 27025422849933376;5866584573843 -50 27025422847840256;10177314040229 -51 27025\
    422847836224;-1640313655581 -48 27025422789120000;9323760957939 -51 27025422789115968;-113\
    8976911211 -49 27025422787022848;-840926093999 -51 27025422787018816;467889679375 -47 2702\
    5422782828544;-13276635376469 -51 27025422782824512;19941142422801 -51 27025422780731392;7\
    935546329989 -49 27025422780727360;698096091297 -50 27025422778634240;-2063793532993 -49 2\
    7025422778630208;3703127203183 -51 27025422722011136;-1705716944867 -49 27025422722007104;\
    -221167073887 -50 27025422719913984;-1480810193145 -51 27025422719909952;476402711497 -50 \
    27025422715719680;-1964843511557 -48 27025422715715648;-13301689764997 -51 270254227136225\
    28;-556376845585 -48 27025422713618496;-225158354889 -46 27025422711525376;-2891434847841\
    9 -51 27025422711521344;-6394617481119 -51 27025422587793408;-293070471133 -49 27025422587\
    789376;3363778277735 -51 27025422585696256;-439888989477 -50 27025422585692224;-1891273707\
    9423 -51 27025422581501952;-3881263785083 -51 27025422581497920;13717112091521 -50 2702542\
    2579404800;-5970951805245 -49 27025422579400768;12323144801437 -51 27025422577307648;66623\
    67150611 -49 27025422577303616;-10735251337975 -51 27025422575210496;753403887905 -46 2702\
    5422575206464;44932256961 -45 27025422571016192;-4731062760229 -51 27025422571012160;15829\
    76037395 -48 27025422453575680;-1649175484035 -49 27025422453571648;6543570875705 -51 2702\
    5422451478528;630091645845 -51 27025422451474496;1402937100607 -49 27025422447284224;50485\
    46909089 -50 27025422447280192;-11371480887421 -51 27025422445187072;-4795061246165 -49 27\
    025422445183040;-11389175427875 -51 27025422443089920;-10862752511267 -50 2702542244308588\
    8;-9947871246611 -51 27025422440992768;1586319175523 -50 27025422440988736;-1303754097916\
    9 -51 27025422436798464;-15946067271403 -51 27025422436794432;-3141399393837 -50 270254224\
    32604160;16409494547331 -51 27025422432600128;-16661593036487 -51 27025375611617280;187302\
    34665975 -50 27025375611584520;910568361149 -48 27025375611584513;-4988520237035 -51 27025\
    375611584512;-6706463156047 -48 27025375605325824;2515546208053 -51 27025375605297152;-269\
    85121255741 -51 27025375605293568;-3461111004263 -49 27025375605293064;-10557761137769 -5\
    1 27025375605293057;-38276571291645 -50 27025375605293056;19243295515881 -50 2702537560322\
    8672;-11661242993579 -51 27025375603195968;-2011949872241 -51 27025375603195912;6389497322\
    007 -50 27025375603195905;182428707273 -49 27025375603195904;14346138465793 -51 2702537546\
    9010944;38314030529281 -51 27025375468978240;-1280935175809 -50 27025375468978184;-1037704\
    4860355 -50 27025375468978177;1066919527283 -51 27025375468978176;470393881935 -49 2702537\
    5464816640;3261351435543 -50 27025375464783880;-2790438288675 -50 27025375464783873;-26148\
    526565471 -50 27025375464783872;-17964305946783 -51 27025375206866944;-11023156351343 -51 \
    27025375206838272;1260345770405 -49 27025375206834688;-2223338617143 -49 27025375206834240\
    \x3b4885264713303 -51 27025375206834184;-18490701656247 -51 27025375206834177;350246293786\
    01 -51 27025375206834176;-33913257792483 -51 27025375200575488;-1829377563127 -50 27025375\
    200546816;-7939780335679 -50 27025375200543232;-14598214161045 -51 27025375200542784;15616\
    271969409 -51 27025375200542728;-4232584071813 -49 27025375200542721;50215256417497 -50 27\
    025375200542720;10571457251327 -49 27025375196381184;-41859898306905 -51 27025375196352512\
    \x3b4330996386037 -50 27025375196348928;-15595883210061 -49 27025375196348424;166993240906\
    9 -48 27025375196348417;52084618162675 -50 27025375196348416;-37121312620463 -51 270253751\
    92186880;18380379108925 -51 27025375192154176;29272942765351 -51 27025375192154120;9969277\
    287739 -51 27025375192154113;-21075767073531 -49 27025375192154112;-21232449182447 -50 270\
    25375190089728;-7698230199125 -51 27025375190057472;5425919218323 -50 27025375190056968;75\
    57970222459 -51 27025375190056961;-10780531907463 -50 27025375190056960;-18303297566971 -5\
    1 27025375187992576;132322490221 -46 27025375187963904;6387714727663 -51 27025375187960320\
    \x3b31519774266679 -51 27025375187959816;-708937072195 -50 27025375187959809;-211536425637\
    85 -50 27025375187959808;207659056045 -46 27025358431748096;11535931164727 -51 27025358431\
    719424;12409899300323 -51 27025358431715840;-3686776287515 -50 27025358431715392;-61992816\
    66767 -49 27025358431715329;17365582501647 -49 27025358431715328;-12024274769951 -51 27025\
    358429650944;-8242597591 -49 27025358429618688;-1480577443395 -51 27025358429618240;342298\
    778703 -51 27025358429618177;-67373566647 -49 27025358429618176;-1535636173861 -51 2702535\
    8425456640;-3352760245461 -51 27025358425427968;21219114426257 -51 27025358425424384;-3517\
    7992895747 -51 27025358425423936;-1909406997527 -49 27025358425423873;19892276951391 -51 2\
    7025358425423872;-1433206100325 -49 27025358423359488;9606737720795 -51 27025358423330816;\
    -707739125801 -49 27025358423327232;-4138786890489 -49 27025358423326784;2520902288495 -5\
    1 27025358423326721;-5107142100793 -50 27025358423326720;1588678849299 -46 270253582912389\
    12;-383598382499 -51 27025358291210240;-30543863957951 -51 27025358291206656;-135676621818\
    3 -49 27025358291206208;-15097188900405 -51 27025358291206145;8369815832341 -51 2702535829\
    1206144;8506565366273 -51 27025358289141760;-2416647051863 -51 27025358289113088;168097765\
    83045 -50 27025358289109504;1098929654827 -51 27025358289109056;-9750050056083 -49 2702535\
    8289108993;31070321948383 -50 27025358289108992;4854049736403 -50 27025358284947456;-11507\
    340872459 -50 27025358284915200;6379833041097 -51 27025358284914752;-4352694210453 -51 270\
    25358284914689;-8630743960415 -51 27025358284914688;-6057290493455 -51 27025358157021184;-\
    9772749775041 -51 27025358156992512;-4983700335867 -51 27025358156988928;7715532199743 -5\
    1 27025358156988480;6427498197559 -51 27025358156988417;-379393324065 -48 2702535815698841\
    6;-35818219806035 -51 27025358154924032;-17946678474677 -51 27025358154895360;65054011237 \
    -49 27025358154891776;-5282814580183 -50 27025358154891328;1640867635935 -51 2702535815489\
    1265;15943176579197 -51 27025358154891264;124614593953 -47 27025358150729728;-861723541528\
    7 -50 27025358150697472;22510526762647 -51 27025358150697024;-3479346418911 -49 2702535815\
    0696961;-3870880581605 -49 27025358150696960;5391540958831 -50 27025358146535424;282484471\
    7327 -49 27025358146503168;-2162852404515 -51 27025358146502720;-19868213963461 -51 270253\
    58146502657;-5341263870081 -49 27025358146502656;-19944133863237 -51 27025358029094912;-25\
    93918958059 -50 27025358029066240;10848335535275 -50 27025358029062656;-10432470985335 -4\
    9 27025358029062208;-1544584765799 -51 27025358029062145;-30910034488899 -50 2702535802906\
    2144;21320418381775 -50 27025358026997760;3417755339017 -51 27025358026969088;86619796344\
    9 -50 27025358026965504;16001433964561 -50 27025358026965056;6617594269597 -49 27025358026\
    964993;41907288058265 -50 27025358026964992;423038240871 -47 27025358022803456;-8985134297\
    955 -51 27025358022774784;2654780600825 -49 27025358022771200;-740992984289 -51 2702535802\
    2770752;-2925788881 -45 27025358022770689;6838056009105 -51 27025358022770688;109587246302\
    05 -50 27025358020706304;-1193635992467 -51 27025358020677632;7614259889541 -49 2702535802\
    0674048;-37123732929703 -51 27025358020673600;-49084827552301 -51 27025358020673537;-61659\
    723719 -49 27025358020673536;-14658644620541 -51 27025358016512000;36428331947 -48 2702535\
    8016483328;-32633940941033 -51 27025358016479744;-11038025061325 -50 27025358016479296;-79\
    436555639 -46 27025358016479233;-25127161013041 -49 27025358016479232;673959844099 -49 270\
    25358012317696;4088205893367 -49 27025358012289024;-9461627900323 -51 27025358012285440;13\
    167405008553 -51 27025358012284992;13228635385317 -50 27025358012284929;34208820258631 -5\
    1 27025358012284928;-132264369217 -51 27025358010220544;-3765659876429 -51 270253580101882\
    88;-39523024939531 -51 27025358010187840;8085038112889 -51 27025358010187777;-477652632366\
    3 -48 27025358010187776;-6642125492247 -51 27025358008123392;3749666843723 -49 27025358008\
    094720;-2311475655479 -49 27025358008091136;5494466338945 -50 27025358008090688;1459573476\
    569 -48 27025358008090625;32525722126149 -51 27025358008090624;-5120471878589 -51 27023794\
    860228608;5755175001901 -49 27023794860199936;-3744429576825 -49 27023794858102784;2734762\
    2839537 -51 27023794856005632;-19671314693229 -51 27023794849742848;-1736057789747 -48 270\
    23794849714176;71084117969779 -52 27023794847645696;146323030295237 -52 27023794847617024;\
    13161731699643 -51 27023794726010880;-3582890111747 -51 27023794725982208;-15564467433407 \
    -50 27023794721816576;-17101234854633 -49 27023794721787904;-405552450015 -48 270237947196\
    90752;261249768075 -46 27023794717593600;-53473740575827 -51 27023794713427968;-5666098964\
    71 -48 27023794713399296;28248060507155 -52 27023794711330816;5199211777531 -51 2702379471\
    1302144;-469392696489 -51 27023794709233664;8007833692219 -51 27023794709204992;2808424523\
    691 -51 27023794658873344;325219256877 -49 27023794646319104;-6350838385969 -50 2702379464\
    6290432;3291721874121 -50 27023794642124800;-3202629545027 -49 27023794642096128;371439421\
    52527 -52 27023794639998976;44891864377377 -52 27023793115365440;816082640335 -51 27023792\
    712712256;-4606233515801 -51 27023792710615104;81532106691849 -52 27023792702226496;-72693\
    40651849 -50 27023792578494976;9656279417043 -51 27023792578494528;2701124827533 -50 27023\
    792574300672;2308960868715 -50 27023792574300224;16430579967149 -51 27023792572203072;5648\
    77610421 -48 27023792570106368;-19646336506947 -51 27023792570105920;2949394823223 -51 270\
    23792565912064;-1894013608943 -49 27023792565911616;-11213018346981 -51 27023792563814464;\
    83336050572337 -52 27023792561717760;37384876071455 -51 27023792561717312;44495369068769 -\
    51 27023657823928320;26993178534497 -51 27023657823896064;1436980432665 -49 27023657689710\
    592;-62646009982305 -51 27023657689681920;19939327123503 -51 27023657689678336;13772567099\
    91 -50 27023657689677888;5945481446277 -50 27023657689677832"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "17997327255261 -51 2702365768\
    9677825;16204559932249 -50 27023657689677824;32330615118125 -51 27023657687613440;-2860156\
    2153497 -51 27023657687584768;51678326948333 -51 27023657687581184;5092469285053 -50 27023\
    657687580736;-7130479189035 -51 27023657687580673;19336657662067 -51 27023657687580672;484\
    63199007441 -51 27023657685516288;3305854876625 -50 27023657685487616;-3727980109643 -49 2\
    7023657685483584;6306530099951 -51 27023657685483528;7583869081809 -51 27023657685483521;2\
    741599865099 -49 27023657685483520;-6837117687261 -50 27023657555492864;-1521326651443 -4\
    8 27023657555464192;3606852363689 -51 27023657555460608;-30287971576155 -50 27023657551298\
    560;2772771581867 -48 27023657551269888;-4305751652385 -50 27023657551266304;-306441453806\
    1 -50 27023657551265856;1296849274945 -50 27023657551265800;936200910665 -50 2702365755126\
    5793;18484375583749 -51 27023657551265792;51687672860149 -51 27023657547104256;-1581918028\
    5117 -51 27023657547075584;41749791228261 -51 27023657547072000;-18979550899073 -51 270236\
    57421275136;-27708718142289 -51 27023657421246464;13771875142469 -51 27023657421242880;641\
    3806515565 -51 27023657421242432;-912631739627 -50 27023657421242376;1918598955341 -51 270\
    23657421242369;1820640441439 -51 27023657421242368;-10997909415019 -50 27023657419177984;-\
    17080481051337 -51 27023657419149312;8046198395141 -50 27023657419145728;-1336156936879 -4\
    8 27023657419145280;-14847579400153 -50 27023657419145224;779208592555 -49 270236574191452\
    17;-2191198484947 -50 27023657419145216;96508676504717 -51 27023657417080832;5311608625216\
    1 -51 27023657417052160;14427448207433 -50 27023657417048128;11589040121189 -51 2702365741\
    7048072;-502493972521 -48 27023657417048065;-31837703211063 -51 27023657417048064"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2298).take 327) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows).drop
        250).take 327 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 250 327
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.leftWindowLength4
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength36 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 18262).take 346) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows).drop
        342).take 346 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 342 346 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rightWindowLength34)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rightWindowLength35
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rightWindowLength36 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 673
    (certificateNumeral% "453490121348105735214419199944073006899226809533249327282972675634924\
    4468292758314430186859575613347152251025001619026589008045468134862803591878044862608179\
    9369329536751611104208942593375546449784850081700352130809358947373673969592941480617161\
    9479831552664081081816089781343610763649650739881460887978330")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2298).take 327)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 18262).take 346) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "9560384630271 -50 27023657412886528;3\
    4835994954993 -51 27023657412857856;4501212706959 -49 27023657412854272;-7552653059411 -5\
    0 27023657412853824;2546741979507 -49 27023657412853768;-10590833184217 -51 27023657412853\
    761;-28833454958127 -51 27023657412853760;40446766005437 -52 27023657410789376;-1519305869\
    1325 -51 27023657410760704;79310962584619 -52 27023657410757120;-1266414465783 -50 2702365\
    7410756672;-4767535677401 -50 27023657410756609;12356179486233 -50 27023657410756608;-1108\
    796425199 -48 27023657408692224;877933286531 -50 27023657408663552;1419491561487 -50 27023\
    657408659520;2000488355965 -51 27023657408659464;-21893611717635 -51 27023657408659457;-16\
    93307052641 -50 27023657408659456;-1122641956629 -48 27023657354166272;6157324450301 -50 2\
    7023657354137600;872689365461 -51 27023657354134016;3616345727281 -51 27023657354133568;31\
    2279386953 -49 27023657354133505;312893270981 -51 27023657354133504;-44578121486279 -51 27\
    023657349971968;-13844743203591 -51 27023657349943296;-10908634158307 -51 2702365734993971\
    2;17253748452677 -51 27023657349939264;3807551978333 -51 27023657349939208;-2538192005329\
    9 -51 27023657349939201;-579818133753 -50 27023657349939200;18220748068599 -51 27023657345\
    777664;-4504409176469 -50 27023657345748992;14390723715545 -51 27023657345745408;363188604\
    0715 -49 27023657345744960;-4035629107591 -50 27023657345744897;4978478596785 -51 27023657\
    345744896;-28724161064481 -51 27023657341583360;-2723321675801 -48 27023657341554688;30252\
    990924919 -51 27023657341551104;-2204766083723 -51 27023657341550656;-5566312362841 -51 27\
    023657341550600;9152408541757 -51 27023657341550593;10937390286641 -49 27023657341550592;7\
    2138956328973 -52 27023657339486208;385320517013 -49 27023657339457536;49302573281493 -51 \
    27023657339453952;-4475498678375 -50 27023657339453504;15236587809319 -51 2702365733945344\
    1;-541623796429 -48 27023657339453440;6602250067637 -50 27023657287057408;20455028752537 -\
    51 27023657287028736;305705772023 -51 27023657287025152;-5507835120225 -51 270236572828631\
    04;-8986750878699 -50 27023657282834432;-1568799962539 -51 27023657282830848;583729092816\
    9 -51 27023657282830400;3453347041741 -49 27023657282830344;-59904851641 -46 2702365728283\
    0337;1961080862745 -51 27023657282830336;2709970688109 -49 27023657278668800;-110183601030\
    73 -50 27023657278640128;-5973585260261 -50 27023657278636544;38944445080415 -51 270236572\
    74474496;-16230258281489 -50 27023657274445824;-69138322503 -48 27023657274442240;31886680\
    51787 -49 27023657274441792;-3371414185581 -51 27023657274441736;-3311729578249 -51 270236\
    57274441729;-23390760315171 -51 27023657274441728;-11071837439415 -51 27023657272377344;47\
    6984510901 -48 27023657272348672;-179382991067 -50 27023657272345088;925608618581 -50 2702\
    3657272344640;-45966090283 -43 27023657272344577;8304049399873 -50 27023657272344576;54071\
    312324131 -52 27023657270280192;-15525908055763 -51 27023657270251520;61532340337997 -52 2\
    7023657270247936;-18792855655767 -51 27023657219948544;35620086314709 -51 2702365721991987\
    2;-24976155266877 -51 27023657219916288;11839041551179 -51 27023657219915840;-983285224409\
    7 -50 27023657219915777;-13096659764957 -51 27023657219915776;-20925007944005 -51 27023657\
    215754240;17348653587069 -50 27023657215725568;-4157954863539 -50 27023657215721984;-14902\
    54289543 -48 27023657215721536;-1576434164309 -50 27023657215721480;8296916900171 -51 2702\
    3657215721473;9037063563193 -49 27023657215721472;-6117260148803 -51 27023657211559936;255\
    3375908793 -47 27023657211531264;-1032483728859 -49 27023657211527680;1735372718627 -50 27\
    023657211527232;415210419909 -49 27023657211527169;-3320239310623 -50 27023657211527168;-3\
    6290111861429 -51 27023657207365632;-37135905390261 -51 27023657207336960;15734851907555 -\
    51 27023657207333376;362196995643 -48 27023657207332928;2126377654447 -51 2702365720733287\
    2;-5265880978279 -51 27023657207332865;-25954414059857 -51 27023657207332864;4275016346131\
    9 -51 27023657205268480;54492274491361 -51 27023657205239808;-6263118802541 -50 2702365720\
    5236224;6408837341901 -50 27023657205235776;-22984701891 -42 27023657205235713;-9103735398\
    919 -51 27023657205235712;1694016986227 -51 27023657203171328;-13550479378647 -51 27023657\
    203142656;6388635265481 -50 27023657203139072;378102537545 -47 27023657203138624;-12958782\
    312041 -51 27023657203138561;-2175377092257 -50 27023657203138560;19892418994501 -51 27023\
    657201074176;-7463015979283 -51 27023657201045504;73190992208619 -52 27023657201041920;460\
    269732221 -50 27023657201041472;-18808771641711 -51 27023657201041409;10753055171211 -51 2\
    7023657201041408;33175182467887 -51 27023653126307840;-12788940200529 -51 2702365312627916\
    8;21828229339419 -51 27023653126275584;-2697603662527 -49 27023653126275136;1223184079435\
    1 -51 27023653126275080;-48427562722585 -51 27023653126275073;-31153619627007 -51 27023653\
    126275072;-15891529842215 -51 27023653124182016;22150169744739 -51 27023653124177984;-3500\
    10169955 -48 27023653124177921;26783376184871 -50 27023653124177920;-10958093097795 -50 27\
    023653122084864;-806114141221 -51 27023653122080832;14512060941523 -51 27023653122080776;-\
    4225470502527 -50 27023653122080769;-17974802451299 -50 27023653122080768;1765893381655 -5\
    0 27023653115822080;8945534472073 -51 27023653115793408;8157126176553 -49 2702365311578982\
    4;12125414392519 -51 27023653115789376;-16997102935609 -51 27023653115789313;1345783562852\
    5 -51 27023653115789312;1014098647039 -50 27023653113724928;-7768616111375 -50 27023653113\
    696256;-30877834961075 -51 27023653113692672;-4811640225143 -51 27023653113692224;66481549\
    25879 -50 27023653113692168;-344003854717 -51 27023653113692161;-12813421032901 -51 270236\
    53113692160;-13073449224977 -51 27023653059198976;811950295069 -49 27023653059170304;26964\
    1796089 -49 27023653059166272;8839646751571 -51 27023653059166209;3868491128313 -49 270236\
    53059166208;-17591172149629 -51 27023653055004672;-38858332394747 -51 27023653054976000;55\
    44059040165 -51 27023653054972416;-222225467199 -51 27023653054971968;17426839848787 -51 2\
    7023653054971912;-18240830815713 -50 27023653054971905;-6650709112539 -50 2702365305497190\
    4;4438221824071 -51 27023653050781696;6715332434285 -51 27023653050777664;24739827798581 -\
    51 27023653050777601;20278432624755 -51 27023653050777600;-21807296336919 -51 270236530466\
    16064;11102034599653 -51 27023653046587392;2947279786937 -51 27023653046583808;-8585357991\
    225 -50 27023653046583360;-12254696441973 -51 27023653046583304;-6138954767765 -49 2702365\
    3046583297;-88738432796607 -51 27023653046583296;5680075575543 -51 27023653044518912;38734\
    5602843 -48 27023653044490240;1147066705165 -47 27023653044486208;613165026157 -47 2702365\
    3044486145;5977527987 -45 27023653044486144;-9616039544785 -51 27023652924952576;232026156\
    0035 -51 27023652924948544;19757880024417 -51 27023652924948481;14035915216707 -51 2702365\
    2924948480;4062336082603 -50 27023652912398336;11238866924907 -51 27023652912369664;292137\
    8316361 -49 27023652912366080;-4071792530071 -50 27023652912365632;-2433732530607 -48 2702\
    3652912365576;1267556671593 -50 27023652912365569;-11118856675845 -49 27023652912365568;51\
    73945793627 -50 27023652910301184;-9366109090843 -50 27023652910272512;-984516972089 -49 2\
    7023652910268928;1495841497057 -51 27023652910268480;33292655131133 -51 27023652910268417;\
    7934415546913 -51 27023652910268416;9833290283823 -51 27023652906078208;505116603575 -49 2\
    7023652906074176;6081333399019 -49 27023652906074113;-8725387258317 -51 27023652906074112;\
    -2191392142753 -51 27023648831340544;-2173967089903 -49 27023648831311872;-28855753399573 \
    -51 27023648829214720;26324131449345 -51 27023648827117568;3726486580555 -50 2702364882085\
    4784;1672453852647 -48 27023648820826112;3198524831719 -50 27023648818757632;864941033474\
    1 -51 27023648818728960;557950880721 -49 27023648697122816;13663127357997 -50 270236486970\
    94144;-10389971401267 -50 27023648692928512;-3054002360717 -51 27023648692899840;434517070\
    6543 -51 27023648688705536;16913013003837 -51 27023648684539904;-17301199217487 -51 270236\
    48684511232;-884155643369 -48 27023648680345600;-2767448719703 -50 27023648680316928;12086\
    243850187 -50 27023648629985280;4850102298451 -49 27023648617431040;-7858472686915 -50 270\
    23648617402368;5140693438429 -50 27023648613236736;2785284344111 -50 27023648613208064;687\
    6323876065 -51 27023648611110912;-4184300124421 -50 27023588970233856;-8900340934261 -50 2\
    7023588970205184;-14593551166289 -51 27023588970201152;-8937436307731 -51 2702358897020109\
    6;-944592619631 -50 27023588970201089;9417777598419 -51 27023588970201088;4545135370005 -5\
    1 27023588968136704;-11193228072609 -51 27023588968108032;-2886671012869 -49 2702358896810\
    4000;-144223810335 -50 27023588968103937;6447023146383 -50 27023588968103936;1500289129875\
    03 -52 27023588966039552;37009304296691 -52 27023588966010880;-4545161311665 -51 270235889\
    66006848;4377643430955 -50 27023588966006792;14625942374195 -50 27023588966006785;17873785\
    966079 -50 27023588966006784;-7382818852969 -51 27023588701798400;7962117579565 -51 270235\
    88701769728;613871644569 -47 27023588701765696;1048611097557 -50 27023588701765640;1022719\
    4633753 -50 27023588701765633;-42022530166173 -51 27023588701765632;6449260797261 -51 2702\
    3588699701248;1436379013757 -48 27023588699672576;-3504522497827 -49 27023588699668544;-17\
    41079465151 -50 27023588699668488;1484408197203 -50 27023588699668481;-37880203138433 -51 \
    27023588699668480;-384791200571 -51 27023588697604096;7086589815291 -50 27023588697575424;\
    12093355657693 -50 27023588697571392;-920776765131 -51 27023588697571336;-1173157863469 -4\
    9 27023588697571329;-26594264250605 -51 27023588697571328;-360833384841 -47 27023588691312\
    640;5489862866455 -50 27023588691283968;-8730090696787 -50 27023588691279936;496629054600\
    3 -51 27023588691279873;2972516554589 -49 27023588691279872;24140681223843 -51 27023588689\
    215488;106156038994267 -52 27023588689186816;-8970483607409 -51 27023588689182784;-3759597\
    867647 -50 27023588689182728;1303304648821 -50 27023588689182721;-15253989196749 -50 27023\
    588689182720;8170846650769 -51 27023588567580672;202965955841 -50 27023588567552000;-15613\
    88420929 -50 27023588567548416;-11196200432597 -51 27023588567547905;38238171669723 -51 27\
    023588567547904;-3886210856293 -51 27023588563386368;-35894778415905 -51 27023588563357696\
    \x3b-902134520595 -48 27023588563354112;-7709994192619 -51 27023588563353664;173676672104\
    7 -50 27023588563353608;-17958609004573 -51 27023588563353601;22534955583219 -50 270235885\
    63353600;1684807733061 -50 27023588554997760;-8571501581419 -51 27023588554969088;-6562197\
    103063 -51 27023588554965504;1099689262309 -50 27023588554965056;4709493855177 -51 2702358\
    8554965000;-4723710767097 -49 27023588554964993;16609698431611 -50 27023588554964992;42028\
    123622403 -52 27023588552900608;6625310012289 -49 27023588552871936;-2862955090553 -51 270\
    23588552867904;-6017354908597 -51 27023588552867841;29037182421685 -51 27023588552867840;7\
    457003386143 -51 27023588550803456;11795971611573 -51 27023588550774784;13020697416549 -5\
    1 27023588550771200;-2143536357911 -51 27023588550770689;-10383141809363 -51 2702358855077\
    0688;3898876775769 -49 27023588500471808;16343237362519 -51 27023588500443136;-44024562884\
    9 -50 27023588500439104;-2921442983221 -50 27023588500439041;-20211059074685 -51 270235885\
    00439040;34707004645611 -51 27023588496277504;17203863461019 -51 27023588496248832;-153003\
    0021313 -48 27023588496244800;-5464313105403 -51 27023588496244744;4111459167413 -51 27023\
    588496244737;8194341742025 -50 27023588496244736;3260890735151 -50 27023588487888896;20571\
    777694477 -51 27023588487860224;2645440209907 -50 27023588487856192;17776642928071 -51 270\
    23588487856136;4748576324529 -50 27023588487856129;-75802848839695 -51 27023588487856128;-\
    1478003019415 -50 27023588483694592;8792019760405 -51 27023588483665920;-8494310218055 -5\
    1 27023588483662336;-6538535545179 -50 27023588483661888;-858897452807 -47 270235884836618\
    25;-17604948721469 -51 27023588483661824;7160165583281 -50 27023588481597440;164735155871 \
    -44 27023588481568768;898807632023 -47 27023588481564736;-7748771770847 -51 27023588481564\
    673;-7586775172693 -50 27023588481564672;-13630250254643 -50 27023580380299264;-7945228465\
    857 -51 27023580380270592;308438612117 -49 27023580380267008;30849810660251 -51 2702358038\
    0266504;-690972740603 -48 27023580380266497;11236850605009 -50 27023580380266496;-20479473\
    01061 -50 27023580378202112;-6689645623211 -50 27023580378173440;-484306725295 -48 2702358\
    0378169856;-11798506900589 -51 27023580378169345;10391139259369 -51 27023580378169344;4557\
    116082339 -50 27023580376104960;3114494270461 -51 27023580376076288;588910248189 -50 27023\
    580376072704;-1635059644913 -50 27023580376072200;9095156290417 -51 27023580376072193;2902\
    454444079 -49 27023580376072192;2597202576559 -49 27023580111863808;1886977896939 -51 2702\
    3580111835136;-4341379400761 -51 27023580111831552;-148215846359 -50 27023580111831048;525\
    3320210599 -51 27023580111831041;-4178071653561 -49 27023580111831040;-317317294295 -48 27\
    023580109766656;949312819795 -48 27023580109737984;4107724367949 -48 27023580109734400;158\
    72311611087 -51 27023580109733896;3753808874719 -49 27023580109733889;2208648482047 -51 27\
    023580109733888;-14640680527341 -51 27023580107669504;8970056466241 -51 27023580107640832;\
    -10229226395411 -51 27023580107637248;3314439717845 -51 27023580107636744;-21662038482681 \
    -51 27023580107636737;-45303275456067 -51 27023580107636736;-1439547063231 -51 27023580101\
    378048;8758759306315 -51 27023580101349376;592485272103 -50 27023580101345792;183996737560\
    93 -51 27023580101345281;-152248718848493 -51 27023580101345280;-1113291791893 -51 2702358\
    0099280896;-4050937029745 -50 27023580099252224;-15548491864079 -51 27023580099248640;2314\
    578829641 -51 27023580099248136;-2347131867437 -48 27023580099248129;155069961813445 -51 2\
    7023580099248128;8043007257225 -50 27023579977646080;631493252393 -50 27023579977617408;82\
    05667012013 -51 27023579977613824;-14358861760367 -51 27023579977613313;-16159104025759 -5\
    1 27023579977613312;-9410780093041 -51 27023579973451776;-6819133811537 -51 27023579973423\
    104;-6173217907177 -51 27023579973419520;640785739873 -50 27023579973419016;-4512747724344\
    7 -51 27023579973419009;-9390881924469 -50 27023579973419008;-9196235100207 -51 2702357996\
    5063168;16569690452549 -51 27023579965034496;22256958428655 -51 27023579965030912;12596429\
    35181 -49 27023579965030408;300937389945 -46 27023579965030401;18183914692025 -51 27023579\
    965030400;2060972965601 -50 27023579960868864;-1347874112769 -49 27023579960840192;3704650\
    58581 -48 27023579960836608;18614535824831 -51 27023579960836097;48755189573539 -51 270235\
    79960836096;7359276220801 -51 27023579910537216;-6804539048819 -51 27023579910508544;86459\
    5197381 -50 27023579910504960;2058954505937 -48 27023579910504449;-26065351597331 -51 2702\
    3579910504448;301922597899 -46 27023579906342912;-6210123467091 -51 27023579906314240;5615\
    008898487 -50 27023579906310656;-936442160927 -49 27023579906310152;6292926412933 -51 2702\
    3579906310145;-2365992379017 -50 27023579906310144;-5473389175115 -51 27023579897954304;-6\
    70291077825 -47 27023579897925632;748504069719 -51 27023579897922048;20563015255903 -51 27\
    023579897921544;-7930381727605 -50 27023579897921537;-33313175120895 -51 27023579897921536\
    \x3b1277172461997 -49 27023579893760000;4794216391885 -51 27023579893731328;519411796945 -\
    51 27023579893727744;19610977076049 -51 27023579893727233;-45438573556083 -51 270235798937\
    27232;194421694629 -50 27023579891662848;1576538510715 -49 27023579891634176;859211782867\
    9 -51 27023579891630592;-1082548249799 -51 27023579891630081;-6080746406771 -51 2702357989\
    1630080;-7811967918773 -51 27023245372850176;8953616113125 -51 27023245372821504;-16384301\
    783649 -51 27023245372817472;7891125823177 -51 27023245372817416;-10604166223891 -51 27023\
    245372817409;-1107651184295 -48 27023245372817408;20936385007511 -51 27023245368655872;711\
    2112760455 -51 27023245368627200;1229492991365 -49 27023245368623168;8736465876599 -51 270\
    23245368623112;-1998333922583 -51 27023245368623105;14698165778849 -51 27023245368623104;-\
    3711951919653 -51 27023245238632448;-43942462516999 -51 27023245238603776;-5948712671691 -\
    51 27023245238600192;-4344238963499 -50 27023245238599688;5018987625659 -50 27023245238599\
    681;79101791643 -49 27023245238599680;-2022337106239 -50 27023245234438144;-1058723497039\
    3 -50 27023245234409472;-8064282687537 -51 27023245234405888;-8446961951379 -51 2702324523\
    4405440;-787321616327 -47 27023245234405384;-3146996547653 -50 27023245234405377;944185154\
    5091 -51 27023245234405376;8376920659669 -51 27023245232340992;-8089558305965 -50 27023245\
    232312320;-1697704753227 -50 27023245232308288;2158210549007 -51 27023245232308232;-795204\
    8471587 -51 27023245232308225;10246670258335 -51 27023245232308224;15530459898527 -51 2702\
    3245230243840;-2479589862191 -51 27023245230215168;1903438510767 -50 27023245230211584;772\
    0406465361 -51 27023245230211080;-292103475275 -48 27023245230211073;9504688171035 -49 270\
    23245230211072;5026701673549 -49 27023245171523584;-780377881321 -48 27023245171494912;-20\
    0252947729 -45 27023245171490880;-3696738997581 -51 27023245171490824;-43995619089 -44 270\
    23245171490817;-6628603689529 -51 27023245171490816;-974428695811 -50 27023245167329280"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-7\
    454051829527 -51 27023245167300608;20597928185465 -51 27023245167296576;-6681512032469 -5\
    0 27023245167296520;-2255765411705 -50 27023245167296513;27659265338441 -51 27023245167296\
    512;23358998169983 -51 27023245163134976;-23706805151865 -51 27023245163106304;-3092915091\
    1 -45 27023245163102720;5528570227283 -51 27023245163102272;15765690878155 -51 27023245163\
    102216;2505366984645 -51 27023245163102209;5562533061627 -49 27023245163102208;-1247894856\
    97 -47 27023245161037824;1956383544367 -51 27023245161009152;4251218906103 -50 27023245161\
    005120;-4315865434505 -49 27023245161005064;-748851077877 -50 27023245161005057;-135910910\
    00555 -51 27023245161005056;18073905266423 -51 27023245104414720;2803343047497 -49 2702324\
    5104386048;1390070601903 -49 27023245104382016;-12227523126735 -51 27023245104381960;69445\
    366637 -44 27023245104381953;-34656600392093 -51 27023245104381952;2242879388711 -48 27023\
    245100220416;-21028327097197 -51 27023245100191744;-5136561204267 -51 27023245100187712;61\
    83821489783 -51 27023245100187656;-1969990291313 -50 27023245100187649;14272724729053 -51 \
    27023245100187648;2410231115643 -48 27023245096026112;-1069130151295 -49 27023245095997440\
    \x3b32841581624831 -51 27023245095993856;6546105875483 -51 27023245095993408;573860144377\
    1 -50 27023245095993352;-1769771279541 -51 27023245095993345;1239760069553 -51 27023245095\
    993344;55482333865043 -51 27023245093928960;-1912964595095 -50 27023245093900288;-24738498\
    571079 -51 27023245093896256;-18325356776661 -50 27023245093896200;-8047800214341 -51 2702\
    3245093896193;-3931728458305 -51 27023245093896192;24194725965255 -51 27023245091831808;15\
    70768478713 -47 27023245091803136"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2625).take 153) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows).drop
        65).take 153 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 65 153
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength37 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 18608).take 463) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows).drop
        176).take 463 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 176 463
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rightWindowLength34)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rightWindowLength35)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rightWindowLength36
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rightWindowLength37 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 616
    (certificateNumeral% "116114731107350409903868615270104307270876395858934648159399482351406\
    8017810324760413053602217185236344499303229310671130158032888504266688474375171888983164\
    3807575012294153241365849116382388979958822784680477962187912898577254371079932605799695\
    7032000903643845397234636850192858222343858326830980873778795850")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2625).take 153)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 18608).take 463) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4233226511141 -49 27023245091799104;\
    -28133367833 -42 27023245091799048;3973758332097 -51 27023245091799041;-8521910058383 -49 \
    27023245091799040;693664583685 -51 27023244970196992;1982975013309 -51 27023244970168320;7\
    852299973097 -51 27023244970164736;11142264099763 -51 27023244970164232;-407186565633 -51 \
    27023244970164225;27441267998157 -51 27023244970164224;10798017474733 -51 2702324496600268\
    8;58123063059 -47 27023244965974016;7545873486059 -50 27023244965970432;9529990287743 -50 \
    27023244965969984;-10877590501453 -51 27023244965969928;3130383095169 -48 2702324496596992\
    1;-8361072736283 -51 27023244965969920;-20638382438811 -50 27023244963905536;-651890480181\
    61 -51 27023244963876864;2865045573445 -51 27023244963873280;-1445343517655 -51 2702324496\
    3872832;4470195786937 -50 27023244963872776;-11089207832163 -51 27023244963872769;88694352\
    61767 -51 27023244963872768;-1344843853201 -49 27023244961808384;16370906599 -48 270232449\
    61779712;4381703333025 -50 27023244961776128;-7005356753153 -51 27023244961775624;-9898407\
    151161 -50 27023244961775617;5766082922093 -50 27023244961775616;7842020579975 -51 2702324\
    4959711232;11553822338243 -50 27023244959682560;15149025981531 -51 27023244959678976;-2453\
    075488843 -51 27023244959678528;529192125897 -47 27023244959678472;-6591484220361 -50 2702\
    3244959678465;-35493128172637 -51 27023244959678464;12435061444413 -51 27023244957614080;-\
    4107027820651 -48 27023244957585408;-1884016139163 -49 27023244957581824;1601025974753 -4\
    9 27023244957581376;-84399585111 -48 27023244957581320;-2215137466685 -50 2702324495758131\
    3;-11455222982031 -49 27023244957581312;2701124905131 -50 27023244955516928;1759115504769 \
    -49 27023244955488256;2407812264931 -50 27023244955484224;-2706071052447 -51 2702324495548\
    4168;-7743423812385 -50 27023244955484161;23682232019711 -50 27023244955484160;73598866922\
    09 -51 27023244953419776;700514630987 -50 27023244953391104;-8392085886375 -51 27023244953\
    387520;-110898151323 -50 27023244953387016;11502183559525 -51 27023244953387009;-151140875\
    39975 -51 27023244953387008;-14400900475269 -51 27023244903088128;-14762240095101 -51 2702\
    3244903059456;75864141611 -44 27023244903055424;13746193764715 -51 27023244903055368;46305\
    88006855 -50 27023244903055361;-19409179209323 -51 27023244903055360;-6103161326787 -51 27\
    023244898893824;-595114133145 -49 27023244898865152;159285954947 -45 27023244898861120;-39\
    25079588205 -48 27023244898861064;12656647394237 -50 27023244898861057;-9553853657435 -50 \
    27023244898861056;-12271262808961 -50 27023244894699520;28706273363105 -51 270232448946708\
    48;8882570447963 -51 27023244894667264;7258666987667 -50 27023244894666816;163969989767 -4\
    7 27023244894666760;-15067899244151 -50 27023244894666753;-49389462183423 -51 270232448946\
    66752;-11663078022233 -51 27023244892602368;-36753358255509 -51 27023244892573696;-2268719\
    9517601 -51 27023244892569664;34790492765257 -51 27023244892569608;2201932314423 -49 27023\
    244892569601;7492675432947 -50 27023244892569600;17604799325051 -51 27023244890505216;1325\
    1631721119 -51 27023244890476544;-3450104276047 -48 27023244890472512;22480346649893 -51 2\
    7023244890472456;23025585618429 -51 27023244890472449;-2840918112345 -49 27023244890472448\
    \x3b-354728176243 -46 27023244886310912;-5273078571937 -49 27023244886282240;-312695640419\
    57 -51 27023244886278656;2726839290703 -48 27023244886278208;11293130683317 -51 2702324488\
    6278152;-5362068052043 -50 27023244886278145;-11088372998677 -50 27023244886278144;-134588\
    6723687 -51 27023244884213760;-283906710149 -50 27023244884185088;-11291918391535 -51 2702\
    3244884181056;-11087412514117 -50 27023244884181000;-1525304309955 -50 27023244884180993;-\
    9391334937185 -51 27023244884180992;5517183071031 -51 27023243359551552;9830844455271 -51 \
    27023243225333824;-4354488950867 -49 27023243091116544;-954012631657 -50 27023243091116096\
    \x3b549982546021 -47 27023243086922240;4201540458451 -51 27023243086921792;-1192206613977\
    7 -51 27023243084824640;-2304415137009 -51 27023243082727936;22168787351927 -51 2702324308\
    2727488;-3297691277807 -49 27023243024007232;50013658199 -46 27023243019812928;18017766240\
    627 -51 27023243015619072;-31327235760561 -51 27023243015618624;-4672359125125 -51 2702324\
    2956898368;-6243792437137 -50 27023242948510208;893805757987 -49 27023242948509760;3601665\
    698913 -51 27023242946412608;7310837860119 -50 27023242822681088;-18065168571815 -51 27023\
    242822680640;-16998650176335 -51 27023242818486784;884948729285 -51 27023242818486336;8101\
    132159175 -49 27023242816389632;-7206104458559 -51 27023242816389184;-13513041736239 -50 2\
    7023242814292480;-20769925019177 -51 27023242814292032;-4694666409 -45 27023242812195328;4\
    335523761475 -49 27023242812194880;-11340170990661 -51 27023242810098176;5866439725587 -5\
    1 27023242810097728;-4367547928287 -50 27023242808000576;-788908974279 -49 270232428059038\
    72;-1055972338007 -50 27023242805903424;-1201214786479 -49 27023236917104640;-268934631190\
    3 -50 27023236917101056;-179853653287 -49 27023236782915584;-27788626860471 -51 2702323678\
    2886912;-36276563050061 -51 27023236782883328;-7108207577317 -51 27023236782882824;-353323\
    69306905 -51 27023236782882817;-13001944777497 -50 27023236782882816;3862500954793 -49 270\
    23236778721280;-7869407894147 -51 27023236778692608;-1807502555395 -50 27023236778689024;2\
    977699627285 -51 27023236778688520;-1460793998079 -48 27023236778688513;422800417043 -49 2\
    7023236778688512;1443036892403 -51 27023236715778048;-20394526803553 -51 27023236715774464\
    \x3b16671209369779 -51 27023236711612416;-25148999189589 -51 27023236711583744;41779540936\
    1 -50 27023236711580160;-1504975250591 -50 27023236711579656;-465189089377 -47 27023236711\
    579649;41110565893959 -51 27023236711579648;-1746808521627 -51 27023236709486592;605119878\
    9675 -51 27023236709483008;-31515884465205 -51 27023236648697856;-17545071605581 -51 27023\
    236648669184;-20587910902721 -51 27023236648665600;1420328040415 -50 27023236648665096;223\
    43522065429 -51 27023236648665089;13743648929527 -51 27023236648665088;-13048981847571 -5\
    0 27023236644503552;-24326993348707 -51 27023236644474880;2334012124761 -50 27023236644471\
    296;6192599994399 -51 27023236644470792;694217377945 -49 27023236644470785;16231587000173 \
    -50 27023236644470784;13981738757323 -51 27023236642406400;-64856540489 -51 27023236642377\
    728;-974656075277 -47 27023236642374144;-19396566362597 -51 27023236642373640;-84713622749\
    67 -51 27023236642373633;2070148948349 -51 27023236642373632;-385293917193 -47 27023236640\
    309248;-1064578487101 -49 27023236640280576;5863695140253 -51 27023236640276992;1136374800\
    4385 -51 27023236640276488;1348868496539 -48 27023236640276481;651983167313 -50 2702323664\
    0276480;-12375002494173 -51 27023236581588992;-17452636185987 -50 27023236581560320;154728\
    33233993 -50 27023236581556736;702878398427 -48 27023236581556232;-229419050503 -48 270232\
    36581556225;-5600512114297 -50 27023236581556224;13703849709429 -51 27023236577394688;-124\
    48152616795 -51 27023236577366016;-8447755541059 -50 27023236577362432;-2930047507395 -50 \
    27023236577361928;-7179908980091 -50 27023236577361921;-6731893586985 -49 2702323657736192\
    0;64382910729 -49 27023236575297536;12819373359629 -50 27023236575268864;-30444082046769 -\
    50 27023236575265280;3358907494727 -51 27023236575264776;-6152255326645 -51 27023236575264\
    769;10904826710741 -50 27023236575264768;4399351070051 -51 27023236573200384;-203919200227\
    3 -48 27023236573171712;34299380461993 -51 27023236573168128;-8854011001631 -50 2702323657\
    3167624;15017476876567 -51 27023236573167617;1757785224813 -47 27023236573167616;-95214468\
    1229 -51 27023236571103232;22483394263333 -51 27023236571074560;-7131373037357 -51 2702323\
    6571070976;1754513008439 -48 27023236571070472;22520934064447 -51 27023236571070465;351940\
    5391427 -48 27023236571070464;50167966509083 -51 27023236514480128;501764382773 -45 270232\
    36514451456;14844573550801 -51 27023236514447872;-447126020553 -48 27023236514447368;35120\
    103345479 -51 27023236514447361;37001057590169 -51 27023236514447360;2413198681465 -49 270\
    23236510285824;13180247721563 -50 27023236510257152;-2038158508001 -49 27023236510253568;7\
    914076399915 -50 27023236510253064;-12851146002711 -50 27023236510253057;-4867466769837 -5\
    1 27023236510253056;25226109749045 -51 27023236508188672;10936064301969 -51 27023236508160\
    000;-7100087387973 -50 27023236508156416;2756612323389 -50 27023236508155912;-235209877211\
    7 -51 27023236508155905;-5873634852081 -49 27023236508155904;-225309062319 -46 27023236506\
    091520;7160375638575 -49 27023236506062848;-26332627500761 -51 27023236506059264;234777350\
    84087 -51 27023236506058760;19614915889785 -50 27023236506058753;33617780004443 -50 270232\
    36506058752;8299110963295 -51 27023236503994368;42327251858733 -51 27023236503965696;-4511\
    513135901 -49 27023236503962112;-8107967037237 -50 27023236503961608;-23504283986759 -51 2\
    7023236503961601;1531345205801 -51 27023236503961600;30316022836457 -51 27023236501897216;\
    3249771026789 -51 27023236501868544;-1167105823761 -49 27023236501864960;-1930253617963 -5\
    0 27023236501864456;24169371778701 -51 27023236501864449;27994953360535 -49 27023236501864\
    448;-41577116574873 -51 27023236380262400;-10821188916591 -50 27023236380233728;-538410102\
    795 -50 27023236380230144;5858012191253 -49 27023236380229640;-6259188870303 -51 270232363\
    80229633;-35156987601891 -51 27023236380229632;15499938099149 -50 27023236376068096;108284\
    38742613 -50 27023236376039424;29646552840347 -51 27023236376035840;-1288954834869 -48 270\
    23236376035336;10092049278301 -51 27023236376035329;-4145792576595 -49 27023236376035328;2\
    0241109396797 -51 27023236373970944;26575823032523 -51 27023236373942272;17686584126103 -5\
    1 27023236373938688;-3423640354289 -51 27023236373938184;3745128721339 -51 270232363739381\
    77;-32999149267501 -50 27023236373938176;-3096219121883 -48 27023236371873792;-15832504438\
    777 -51 27023236371845120;-12596619804521 -51 27023236371841536;-4994492803293 -49 2702323\
    6371841032;-15381772412059 -51 27023236371841025;-73860947339887 -51 27023236371841024;-12\
    601679850699 -51 27023236369776640;-17014196369229 -51 27023236369747968;-23625487153541 -\
    51 27023236369744384;-1457961225927 -48 27023236369743880;-35140448464449 -51 270232363697\
    43873;-53678496460371 -51 27023236369743872;-778954370299 -46 27023236367679488;-581915478\
    1593 -49 27023236367650816;1384234395365 -51 27023236367647232;-13486408456373 -51 2702323\
    6367646728;-14447012169591 -51 27023236367646721;-20099226943535 -48 27023236367646720;979\
    24379045 -43 27023236363485184;-13530978466659 -51 27023236363456512;21814970028573 -50 27\
    023236363452928;13365099336497 -51 27023236363452424;5903862351515 -50 27023236363452417;4\
    2265603440225 -50 27023236363452416;408221466951 -48 27023236313153536;539900970989 -49 27\
    023236313124864;-1200796619901 -50 27023236313121280;452761947905 -47 27023236313120776;-5\
    08496981545 -46 27023236313120769;-3674763521853 -51 27023236313120768;164808720089 -46 27\
    023236308959232;-1677903862187 -49 27023236308930560;-5758586054593 -51 27023236308926976;\
    -12558533391475 -51 27023236308926472;-2686152859829 -51 27023236308926465;-1291979760485 \
    -47 27023236308926464;7032417154987 -51 27023236306862080;375086473097 -50 270232363068334\
    08;9710093213179 -51 27023236306829824;-16765123198287 -51 27023236306829320;518896310401\
    1 -51 27023236306829313;-24516002024967 -51 27023236306829312;18793508487231 -51 270232363\
    04764928;2326351412825 -49 27023236304736256;6699819717281 -51 27023236304732672;744375949\
    6221 -51 27023236304732168;6349452665939 -51 27023236304732161;4727529939747 -50 270232363\
    04732160;-3810114332659 -51 27023236302667776;-28185745287451 -51 27023236302639104;-14043\
    840897715 -49 27023236302635520;8568347913577 -51 27023236302635016;3767931234375 -51 2702\
    3236302635009;-13378911399741 -51 27023236302635008;-3366680775043 -50 27023236300570624;-\
    19963229054015 -51 27023236300541952;2068652193415 -51 27023236300538368;15293758734445 -5\
    1 27023236300537864;2916253182587 -51 27023236300537857;3538148739811 -50 2702323630053785\
    6;-4534762298029 -49 27023236296376320;7728531221437 -51 27023236296347648;-5197097301135 \
    -50 27023236296344064;-1220814188797 -50 27023236296343560;194793996627 -47 27023236296343\
    553;2848378800461 -50 27023236296343552;19943508527087 -50 27023236294279168;-114600454601\
    61 -51 27023236294250496;12393573618363 -51 27023236294246912;331765001779 -50 27023236294\
    246408;-3571426067391 -49 27023236294246401;-20657336221617 -51 27023236294246400;-8171156\
    46123 -51 27023226179682368;-503253303867 -48 27023225844138048;-2348639108195 -51 2702322\
    5839943744;27386506357275 -51 27023225642811904;-4518735720451 -50 27023225642811456;24165\
    42530297 -51 27023225638617600;1526255222383 -49 27023225638617152;12638639210353 -51 2702\
    3225636520000;11664786080881 -51 27023225634423296;-4719541696959 -50 27023225634422848;-6\
    973819547893 -50 27023225632326144;1505507385019 -47 27023225632325696;2690747476735 -50 2\
    7023225628131392;-318920064865 -49 27023225626034688;-2418518343695 -51 27023225626034240;\
    5745567843135 -51 27023107933896704;-317257052535 -48 27023107933864448;4203027454383 -49 \
    27023107933863944;-26341398540667 -51 27023107933863937;-31942334873219 -51 27023107933863\
    936;-5352326188905 -50 27023107929702400;-17528122266737 -51 27023107929673728;21723321412\
    09 -49 27023107929670144;-67232703127 -43 27023107929669640;-2254370638643 -51 27023107929\
    669633;32975115761467 -51 27023107929669632;9889838590657 -51 27023107795484672;-786408834\
    4313 -50 27023107795456000;9686273965361 -50 27023107795452416;18717440379619 -51 27023107\
    795451968;34511171783841 -51 27023107795451912;-4666860524463 -48 27023107795451905;479791\
    76585249 -50 27023107795451904;14119053019801 -51 27023107791290368;-13147769412507 -51 27\
    023107791258112;676395243109 -49 27023107791257608;944967883355 -47 27023107791257601;6339\
    385090929 -48 27023107791257600;26532341508515 -51 27023107728375808;-20489800037491 -51 2\
    7023107728347136;-2507645666893 -48 27023107728343552;-3054236495051 -51 27023107728343104\
    \x3b-6945755396825 -50 27023107728343048;175183550235 -45 27023107728343041;-5518032488703\
    1 -51 27023107728343040;-19824716730219 -51 27023107724181504;902930238953 -50 27023107724\
    149248;-7131408590173 -51 27023107724148744;-4082363983219 -50 27023107724148737;-41651005\
    459347 -51 27023107724148736;-1137013191053 -48 27023107722084352;-1643651371453 -50 27023\
    107722052096;15684570131621 -51 27023107722051592;3600210704287 -50 27023107722051585;-330\
    56573520505 -51 27023107722051584;30083159147 -48 27023107598352384;-20166176887407 -51 27\
    023107598323712;-5341905060723 -49 27023107598320128;27071242367801 -51 27023107598319680;\
    -3346923025185 -48 27023107598319617;-75998737750583 -51 27023107598319616;9258294317493 -\
    51 27023107594158080;1113375636723 -51 27023107594129408;6202256818051 -49 270231075941258\
    24;93784698299 -47 27023107594125376;-4623320522813 -50 27023107594125320;17866494346361 -\
    51 27023107594125313;-28533644703945 -51 27023107594125312;-36365727485317 -51 27023107589\
    963776;-3282545020929 -47 27023107589935104;5108449632645 -51 27023107589931520;-267445536\
    43365 -51 27023107589931072;-2064127116733 -49 27023107589931016;10272645334519 -49 270231\
    07589931009;23202474863383 -50 27023107589931008;26645334119891 -51 27023107587866624;6798\
    0568910657 -51 27023107587837952;-7730848263959 -50 27023107587834368;7432048448161 -51 27\
    023107587833920;16004239047729 -51 27023107587833864;35239697445647 -51 27023107587833857;\
    243983009837 -45 27023107587833856;14624166011135 -51 27023107585769472;-1929393640019 -4\
    8 27023107585737216;12556571598041 -51 27023107585736712;40042423151 -48 27023107585736705\
    \x3b-27996180535387 -50 27023107585736704;20328383185377 -50 27023107583672320;16507181632\
    467 -51 27023107583643648;8521192251019 -51 27023107583640064;-7356864673759 -51 270231075\
    83639616;4496279126827 -49 27023107583639553;-2061296467945 -50 27023107583639552;58445512\
    226935 -51 27023107464134656;-6414566520769 -49 27023107464105984;9868457873329 -50 270231\
    07464102400;11501227716641 -50 27023107464101952;17228058418423 -51 27023107464101896;-706\
    715515089 -47 27023107464101889;-24349684153549 -51 27023107464101888;-4293469660367 -50 2\
    7023107459940352;7806239221471 -51 27023107459911680;-14999767972051 -51 27023107459908096\
    \x3b-4924545811537 -49 27023107459907648;-2593709565487 -50 27023107459907592;-53486392866\
    07 -51 27023107459907585;27307839783165 -51 27023107459907584;7914239073151 -51 2702310745\
    5746048;1486409157661 -51 27023107455717376;-20030369008765 -50 27023107455713792;-3983879\
    7261479 -51 27023107455713344;5332304330953 -50 27023107455713288;-15011650400445 -51 2702\
    3107455713281;-13609997885699 -51 27023107455713280;-1343618874569 -48 27023107453648896;-\
    50756835587399 -51 27023107453620224;12761340173203 -51 27023107453616640;27461275884483 -\
    51 27023107453616192;-6032845647541 -50 27023107453616136;-16645687236361 -51 270231074536\
    16129;7755908218231 -50 27023107453616128;2048797273231 -51 27023107451551744;-18492485138\
    639 -50 27023107451523072;-6842138508817 -51 27023107451519488;14252609362815 -51 27023107\
    451519040;-11470650221745 -51 27023107451518984;18378213605071 -50 27023107451518977;68897\
    465054747 -51 27023107451518976;-833981958631 -48 27023107449454592"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-6975729179607 -50 270\
    23107449425920;12551277818155 -50 27023107449422336;-897626704453 -48 27023107449421888;-3\
    602476734025 -50 27023107449421832;-727888673179 -51 27023107449421825;-66799589411441 -5\
    1 27023107449421824;-52960788487641 -51 27023107447357440;-3303134395639 -49 2702310744732\
    5184;13332852194215 -51 27023107447324680;-3925199325619 -51 27023107447324673;-3632474122\
    8401 -50 27023107447324672;34863330372033 -51 27023107445260288;7039203144631 -50 27023107\
    445231616;-19919431529269 -51 27023107445228032;-29659756807275 -51 27023107445227584;-942\
    8166380481 -50 27023107445227528;-24257310195193 -51 27023107445227521;29858841876763 -50 \
    27023107445227520;1235148321171 -48 27023090888245248;4468359164165 -49 27023090888216576;\
    12463636919413 -50 27023090888212992;2050532016095 -51 27023090888212544;256526516809 -47 \
    27023090888212481;62717557811939 -51 27023090888212480;-9331112226961 -50 2702309075402752\
    0;-26199683691337 -51 27023090753998848;6388711456701 -51 27023090753995264;1538083378830\
    7 -51 27023090753994816;-48297487530211 -51 27023090753994753;-12195414487655 -50 27023090\
    753994752;-18405606430057 -51 27023090619809792;13728926061545 -50 27023090619781120;42291\
    010070803 -51 27023090619777536;13496624580271 -51 27023090619777088;-11831913449385 -50 2\
    7023090619777025;13135171540507 -49 27023090619777024;164800155419 -49 27023090615615488;-\
    4053254072039 -51 27023090615586816;-557925705533 -48 27023090615583232;14732752140981 -5\
    1 27023090615582784;1603357342175 -46 27023090615582721;-234995702947 -51 2702309061558272\
    0;14866687919101 -51 27023090611421184;1083689860669 -49 27023090611392512;-1713706209529\
    1 -51 27023090611388928;17742495876475 -51 27023090611388480;-8686624784861 -51 2702309061\
    1388417"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2778).take 238) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows).drop
        218).take 238 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 218 238
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength38 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 19071).take 459) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows).drop
        127).take 459 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 127 459 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rightWindowLength34)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rightWindowLength35)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rightWindowLength36)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rightWindowLength37
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rightWindowLength38 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 697
    (certificateNumeral% "673037432817042265031658022254864364650726419959637327820893474437177\
    6720995245744425154956681166215211575091483097820817137847895125910976973956314186266899\
    4661386638732950925609724658633023935972054470687395683542458922940940253146547958324041\
    41498066530897960352216164052147527325909263089498490442963541")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 2778).take 238)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 19071).take 459) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "3155668769941 -49 27023090611388416;-\
    2427475356935 -49 27023090552700928;-56946379533207 -50 27023090552672256;2848453228631 -5\
    0 27023090552668672;-28192135385251 -51 27023090552668224;-40124547898481 -51 270230905526\
    68161;-122299898202691 -50 27023090552668160;2257224593437 -50 27023090548506624;-19152485\
    628919 -51 27023090548477952;16474475409027 -51 27023090548474368;5607761318161 -51 270230\
    90548473920;18749308947229 -51 27023090548473857;3423976021063 -51 27023090548473856;-2509\
    213611899 -51 27023090544312320;-2515763820729 -48 27023090544283648;3041715430647 -48 270\
    23090544280064;-52313074674509 -51 27023090544279616;17325791137875 -49 27023090544279553;\
    39723091994131 -51 27023090544279552;-18340177344927 -51 27023090542215168;23103873296581 \
    -51 27023090542186496;1859701885823 -51 27023090542182912;46131602657359 -51 2702309054218\
    2464;1075933653199 -47 27023090542182401;134620825276433 -51 27023090542182400;-9182001363\
    631 -51 27023090418483200;-24249213993883 -50 27023090418454528;-9884231985791 -50 2702309\
    0418450944;-12244558273813 -50 27023090418450496;7631376941805 -49 27023090418450433;-2590\
    2752991381 -50 27023090418450432;10620300971609 -50 27023090414288896;-4707920732503 -49 2\
    7023090414260224;-6849290554597 -50 27023090414256640;4446748490881 -51 27023090414256192;\
    3238156149305 -50 27023090414256129;27843449104417 -50 27023090414256128;-4305203668317 -4\
    9 27023090410094592;-1400874838283 -51 27023090410065920;46882168742793 -51 27023090410062\
    336;-35183513201267 -51 27023090410061888;-194015917903 -51 27023090410061825;-34081879561\
    859 -50 27023090410061824;-5099566894541 -49 27023090407997440;27378718724917 -51 27023090\
    407968768;37755496421655 -51 27023090407965184;1143398833177 -51 27023090407964736;4033298\
    6766731 -51 27023090407964673;14130998267005 -49 27023090407964672;-5079525802367 -51 2702\
    3090403803136;1768419487195 -50 27023090403774464;6234932965699 -49 27023090403770880;-257\
    616877887 -51 27023090403770432;1705278896185 -50 27023090403770369;6557856669081 -51 2702\
    3090403770368;-19504177726513 -51 27023090351374336;7907824154139 -51 27023090351345664;-3\
    3861840926251 -51 27023090351342080;-7991668034965 -51 27023090351341632;-6096210864591 -5\
    0 27023090351341569;-135244271717 -46 27023090351341568;9081227490813 -50 2702309034718003\
    2;-5541462207471 -51 27023090347151360;-3915542056027 -50 27023090347147776;7573590767851 \
    -51 27023090347147328;-7057137742831 -50 27023090347147265;2189589588169 -49 2702309034714\
    7264;-4387701018975 -49 27023090342985728;-4617711642827 -50 27023090342957056;18932133099\
    871 -49 27023090342953472;4874352507953 -51 27023090342953024;-10785467167507 -51 27023090\
    342952961;5493572217303 -50 27023090342952960;-4375760745983 -49 27023090340888576;-249404\
    32021327 -51 27023090340859904;-1832315612173 -50 27023090340856320;18750617997363 -49 270\
    23090340855872;-6799476030765 -51 27023090340855809;-89847059301321 -51 27023090340855808;\
    28987865817633 -51 27023090336694272;13586862134433 -50 27023090336665600;-1580323658821 -\
    49 27023090336662016;4730985345505 -49 27023090336661568;3793259377267 -51 270230903366615\
    05;-5430767925223 -50 27023090336661504;-34357084623553 -51 27023090334597120;-35556158696\
    83 -49 27023090334568448;-13507728410267 -51 27023090334564864;-13092337119661 -51 2702309\
    0334564416;8104806670519 -51 27023090334564353;20112553425301 -50 27023090334564352;716715\
    46827 -44 27023090284265472;-5604598992169 -50 27023090284236800;12464378505163 -51 270230\
    90284233216;-10213229291579 -50 27023090284232768;205026288283 -50 27023090284232705;-7791\
    9110841155 -51 27023090284232704;-43687349002909 -51 27023090280071168;1267702572783 -49 2\
    7023090280042496;-3627419994689 -50 27023090280038912;1113573079729 -50 27023090280038464;\
    -30558428093843 -51 27023090280038401;-38313007302139 -50 27023090280038400;-4249571992504\
    9 -51 27023090275876864;8626027406905 -50 27023090275848192;20418839797119 -51 27023090275\
    844608;-26056983275027 -50 27023090275844160;-25855111032403 -51 27023090275844097;-723006\
    28995603 -51 27023090275844096;-1574681521769 -48 27023090273779712;17124953772861 -50 270\
    23090273751040;-3175912087963 -49 27023090273747456;2698837020791 -50 27023090273747008;-2\
    7019068032739 -51 27023090273746945;63021087040231 -51 27023090273746944;-16111024419163 -\
    51 27023090269585408;4780200605567 -51 27023090269556736;881090590351 -51 2702309026955315\
    2;12260531567583 -50 27023090269552704;-2457708507801 -51 27023090269552641;-9752205572949\
    3 -51 27023090269552640;-9553616173817 -50 27023090267488256;12439186784047 -50 2702309026\
    7459584;-13832247100395 -50 27023090267456000;452636990369 -49 27023090267455552;-18213807\
    411961 -51 27023090267455489;4425935241647 -48 27023090267455488;779536654921 -48 27023090\
    265391104;3298294448801 -50 27023090265362432;-1371786755947 -50 27023090265358848;3127753\
    865041 -50 27023090265358400;-8458957760469 -51 27023090265358337;33079475369431 -49 27023\
    090265358336;-7634877819593 -51 27022961837867520;47208052943493 -52 27022961831579648;751\
    2670095207 -49 27022961831576064;8267340573891 -51 27022961764470784;-2814884597723 -51 27\
    022961764467200;56412274428599 -52 27022961762370048;-6827900811563 -50 27022961630253056;\
    -8988026440835 -50 27022961630249472;-5268221237593 -50 27022961628152320;95419917971161 -\
    52 27022961626055168;-365572707367 -50 27022961435217920;-8886261845443 -51 27022961435214\
    336;-1665855290669 -50 27022961428926464;219986747419 -51 27022961428922880;3086347178893 \
    -50 27022961426829312;1723167372213 -51 27022961426825728;-12359561615839 -50 270229614226\
    35008;-134318668905 -51 27022961422631424;-1181780101945 -49 27022961418437120;37126523900\
    947 -51 27022961416343552;46297391684521 -52 27022961416339968;-3282507351793 -48 27022695\
    208062976;-1696036441263 -51 27022695205965824;16781124809943 -52 27022695199703040;-27465\
    25815755 -51 27022695199674368;71451124773245 -52 27022695197605888;83801428040181 -52 270\
    22695197577216;-4307966525259 -50 27022695130497024;-6184618257133 -51 27022695130468352;6\
    0052243936621 -52 27022695128371200;790819166713 -49 27022145720713216;-558381785683 -50 2\
    7022145720684544;21359492285143 -51 27022145720680512;-15570140666201 -50 2702214572068045\
    6;-2948625960391 -49 27022145720680449;27582554238485 -51 27022145720680448;3483100570044\
    3 -51 27022145718616064;8911359846003 -50 27022145718587392;-1549953966167 -51 27022145718\
    583808;8651612090933 -50 27022145718583304;18439071540447 -51 27022145718583297;1454266360\
    153 -49 27022145718583296;-173215407157 -48 27022145651507200;-21935043034439 -51 27022145\
    651478528;-61794381768971 -51 27022145651474944;194035303137 -46 27022145651474440;-391438\
    5515393 -51 27022145651474433;-237987119680237 -51 27022145651474432;-24920750298697 -51 2\
    7022145649410048;290164146763 -47 27022145649381376;26072332662833 -50 27022145649377288;1\
    3811582737917 -51 27022145649377281;38892881971169 -50 27022145649377280;22059864032747 -4\
    9 27022145452277760;-15474361322671 -51 27022145452249088;-1804879252169 -51 2702214545224\
    5504;-46536557084509 -51 27022145452245056;1934127535103 -51 27022145452245000;59900290746\
    73 -48 27022145452244993;32275805063039 -50 27022145452244992;11383992366359 -50 270221454\
    50180608;12894348627793 -51 27022145450151936;-2114255346761 -49 27022145450148352;-549157\
    87379265 -51 27022145450147848;-20218057398059 -51 27022145450147841;-14044512899283 -48 2\
    7022145450147840;-5263186688613 -48 27022145448083456;22997568414885 -51 27022145448054784\
    \x3b13632579321475 -50 27022145448051200;34865203028909 -51 27022145448050696;-52812363343\
    47 -51 27022145448050689;88810871478241 -51 27022145448050688;2516035875067 -51 2702214544\
    3889152;-32075766830315 -51 27022145443860480;5979525902871 -51 27022145443856448;-3236119\
    5075047 -51 27022145443856392;-22919680098713 -51 27022145443856385;-3404822510497 -47 270\
    22145443856384;-21141102179891 -51 27022145441792000;4867399967745 -49 27022145441763328;-\
    4389451563227 -50 27022145441759744;2461247156777 -48 27022145441759240;13793182501577 -5\
    1 27022145441759233;51656306026537 -50 27022145441759232;-1724184676199 -51 27022145383071\
    744;-12523217194291 -51 27022145383043072;-10383613928507 -50 27022145383039488;5194617570\
    3035 -51 27022145383038984;8657765645235 -51 27022145383038977;17475155304887 -50 27022145\
    383038976;707950230355 -51 27022145380974592;924140272763 -51 27022145380945920;1255381638\
    479 -50 27022145380941832;7687665636707 -51 27022145380941825;-57043005203483 -51 27022145\
    380941824;-17067842858053 -50 27022145374683136;-3532593482945 -49 27022145374654464;38343\
    033866333 -51 27022145374650880;-176061062711 -51 27022145374650376;25602476569955 -51 270\
    22145374650369;18067631339953 -50 27022145374650368;-14949354007795 -51 27022145372585984;\
    -2645567859535 -49 27022145372557312;2787221118829 -51 27022145372553224;-1968132443223 -5\
    0 27022145372553217;1868390894981 -51 27022145372553216;1013538777601 -49 2702212847580364\
    8;-11010668124823 -51 27022128475799616;892825064079 -48 27022128475799553;-5858054612983 \
    -50 27022128475799552;-221276039095 -50 27022128469540864;4524547976499 -50 27022128469512\
    192;-442882371251 -46 27022128469508160;-804610071645 -51 27022128469508097;-2147139303393\
    1 -51 27022128469508096;26557077873401 -50 27022128274505728;10984004248275 -50 2702212827\
    4477056;6147934679803 -49 27022128274473472;6231431278857 -51 27022128274473024;2433881445\
    471 -49 27022128274472968;-3226748337073 -50 27022128274472961;-24060931890967 -51 2702212\
    8274472960;23461527543255 -51 27022128272379904;-14367831413 -50 27022128272375872;-756906\
    0210695 -51 27022128272375809;-15081506217433 -51 27022128272375808;-2219285501873 -51 270\
    22128270282752;-12755705905387 -51 27022128270279168;-661257794815 -49 27022128270278720;-\
    2677452144233 -50 27022128270278657;3892962707269 -48 27022128270278656;-3363434211937 -4\
    9 27022128268214272;8878734585327 -49 27022128268185600;1267896256373 -50 2702212826818201\
    6;-8038911611799 -49 27022128268181568;3598089478449 -49 27022128268181512;40566463553 -4\
    6 27022128268181505;-32837283627665 -50 27022128268181504;-284171029863 -45 27022128264019\
    968;393830318893 -49 27022128263991296;880607718411 -47 27022128263987264;9886019164169 -5\
    1 27022128263987208;-2446757955865 -49 27022128263987201;-6394177816181 -47 27022128263987\
    200;-6625634632589 -50 27022128261922816;-880922591493 -48 27022128261894144;-212586807652\
    31 -51 27022128261890560;-29745890377557 -50 27022128261890112;9398858754245 -51 270221282\
    61890056;-1758678296465 -50 27022128261890049;24310625996815 -50 27022128261890048;-231209\
    7984009 -48 27022128201105408;-46681193814517 -51 27022128201076736;4638503137135 -49 2702\
    2128201072704;12332731838411 -51 27022128201072648;-2538001784277 -49 27022128201072641;25\
    319340351937 -51 27022128201072640;-267861459061 -49 27022128194813952;6014672966595 -49 2\
    7022128194785280;10252708217569 -51 27022128194781696;11456278386509 -51 27022128194781248\
    \x3b-3323126126071 -51 27022128194781192;-14155891718675 -51 27022128194781185;37347176696\
    5 -51 27022128194781184;23653670855245 -51 27022128192688128;243666564001 -51 270221281926\
    84096;-43883364215 -51 27022128192684033;-2346836611205 -49 27022128192684032;-78017004951\
    65 -51 27021870842806272;-14009803947459 -50 27021870842777600;8554147599471 -50 270218708\
    42773568;-5561011473571 -51 27021870842773505;-36668889942723 -51 27021870842773504;603159\
    85282547 -52 27021870840709120;111086119872389 -52 27021870840680448;-8504986462447 -51 27\
    021870840676864;-9426198438103 -51 27021870840676416;7688679549319 -51 27021870840676353;-\
    111529276921 -51 27021870840676352;19581290282629 -51 27021870706491392;-50121883930695 -5\
    1 27021870706462720;1169320244417 -51 27021870706459136;6808484511267 -49 2702187070645868\
    8;-5302608124507 -50 27021870706458632;-668443138917 -48 27021870706458625;55809964935219 \
    -50 27021870706458624;18952297469265 -52 27021870704394240;21382659448707 -51 270218707043\
    65568;-23923376063767 -51 27021870704361536;-4025579767543 -50 27021870704361473;-46562209\
    18297 -51 27021870704361472;2200982866705 -49 27021870702297088;-4864482110739 -50 2702187\
    0702268416;-12640973698323 -50 27021870702264384;130445279535 -46 27021870702264328;163129\
    19891449 -50 27021870702264320;46634658807689 -51 27021870574370816;34693222071649 -51 270\
    21870574342144;79982527153023 -51 27021870574338560;4989699006685 -49 27021870574338112;39\
    25788421991 -48 27021870574338049;12255993082187 -49 27021870574338048;-1533960820767 -48 \
    27021870572273664;-27027383029337 -51 27021870572244992;-3659127030319 -48 270218705722414\
    08;-6495281714093 -50 27021870572240960;-22209535986237 -51 27021870572240897;-15710837532\
    519 -51 27021870572240896;3118599315789 -47 27021870568079360;31829745381015 -51 270218705\
    68050688;2775110639229 -51 27021870568047104;-31118906771115 -51 27021870568046656;1946817\
    080033 -49 27021870568046600;742913003939 -51 27021870568046593;-9990883917901 -47 2702187\
    0568046592;8196434374897 -51 27021870565982208;-3473770340257 -50 27021870565953536;207056\
    4922091 -50 27021870565949504;-19115032079095 -51 27021870565949441;-242527187204199 -51 2\
    7021870565949440;20500250820765 -50 27021870563885056;113296785915419 -52 2702187056385638\
    4;1661611929789 -51 27021870563852800;-8578230863931 -50 27021870563852352;12645294132727 \
    -50 27021870563852289;212914934902483 -51 27021870563852288;9665436489823 -50 270218705051\
    64800;2337220316783 -49 27021870505136128;5811907603845 -49 27021870505132544;-47387929895\
    79 -50 27021870505132096;5926999770071 -51 27021870505132033;-5824926484145 -50 2702187050\
    5132032;-2059355894657 -49 27021870500970496;-2612942954703 -50 27021870500941824;-2793233\
    8064229 -50 27021870500937792;-3527255661101 -51 27021870500937736;-153939393575 -47 27021\
    870500937729;22665801446793 -51 27021870500937728;-45579990621773 -51 27021870496776192;83\
    86313000797 -50 27021870496747520;24730912499209 -51 27021870496743936;-18427577816645 -5\
    1 27021870496743488;11138450540437 -50 27021870496743425;-38070308522103 -51 2702187049674\
    3424;1190439717401 -47 27021870494679040;8735195424995 -51 27021870494650368;-210742809225\
    5 -51 27021870494646336;646038286821 -51 27021870494646273;180656216451 -49 27021870494646\
    272;-4263406408747 -49 22519095647801856;-58423239432993 -50 22519095647798272;18269088661\
    99 -47 22519095647797824;1111285944111 -50 22519095647797768;-50961094880947 -49 225190956\
    47797761;83558393146775 -51 22519095647797760;-3880878907991 -48 22519095647797376;7231357\
    986343 -51 22519095647797313;-45845388914759 -50 22519095647797312;-26374903187185 -51 225\
    19095645704704;-36255321259001 -50 22519095645701120;-3293285618473 -51 22519095645700672;\
    4038175540351 -49 22519095645700616;1863207460357 -48 22519095645700609;-26511674044063 -5\
    1 22519095645700608;-270385099481 -47 22519095645700224;-3376384386903 -49 225190956457001\
    68;-8779515422559 -50 22519095645700161;92205187971417 -51 22519095645700160;-260542486430\
    1 -48 22519095641513984;7797562144337 -50 22519095641509952;10399695687287 -51 22519095641\
    509889;21961337980383 -51 22519095641509888;-2922348947469 -49 22519095641505920;817856193\
    9803 -50 22519095641505857;4451602837887 -50 22519095641505856;256412685059 -46 2251909563\
    9416832;375647461733 -48 22519095639412800;105676986773 -44 22519095639412744;121859132545\
    65 -51 22519095639412737;92567022174047 -51 22519095639412736;-2603534644159 -50 225190956\
    39408768;45926878613 -44 22519095639408712;-31274807628809 -51 22519095639408705;119787905\
    922363 -51 22519095639408704;-1080997280543 -50 22519095515681280;-59047944283641 -51 2251\
    9095515677696;266000669369 -50 22519095515677248;2615573683759 -49 22519095515677192;-5095\
    333305455 -48 22519095515677185;13278259548749 -50 22519095515677184;375201463335 -46 2251\
    9095515676800;-22785989755127 -51 22519095515676744;-7403626759679 -50 22519095515676737;-\
    40052169530577 -51 22519095515676736;-126505853761201 -51 22519095505199104;-608770353343\
    7 -51 22519095505195520;15193954179557 -51 22519095505195072;-23503853788023 -49 225190955\
    05195016;-384587488275 -50 22519095505195009;36341270744463 -50 22519095505195008;-3919915\
    1381115 -51 22519095505191936;-6581987737587 -51 22519095505191432;-12185470264891 -50 225\
    19095505191425;51944933995615 -51 22519095505191424;21364079316643 -51 22519095505191040;1\
    99812838245 -51 22519095505190984;6716790244677 -51 22519095505190977;-18380759885331 -51 \
    22519095505190976;-119435550899 -47 22519095503101952;-4792404341295 -50 22519095503097920\
    \x3b-23662295027911 -51 22519095503097857;-3842231806441 -51 22519095503097856;10366420173\
    297 -51 22519095503093888;14217694080983 -51 22519095503093825;12673108038543 -51 22519095\
    503093824;-18392643769439 -51 22519095501001216;710904845095 -51 22519095500997632;-761071\
    4735351 -50 22519095500997121;-3314528508927 -49 22519095500997120;-6023319160331 -50 2251\
    9061493587968;7963671364681 -50 22519061493583873;-9843824690731 -49 22519061493583872;390\
    4998491343 -51 22519061493579848;-67917576983 -50 22519061493579841;1442784858205 -50 2251\
    9061493579778;6828114301993 -50 22519061493579777;-26529187609693 -51 22519061489393664;-4\
    0532643164225 -51 22519061489390080;-4790280109807 -49 22519061489389632;25531066829539 -5\
    1 22519061489389569;71242665901765 -51 22519061489389568"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-42190705090427 -51 2251906148938\
    6496;98510206633257 -51 22519061489385985;-36092401123367 -51 22519061489385984;8646629205\
    941 -51 22519061489385537;34578961234949 -51 22519061489385474;7555295352041 -49 225190614\
    89385473;-7782765069261 -51 22519061487296512;23338167462213 -51 22519061487292424;-112873\
    10521267 -49 22519061487292417;94090949315811 -51 22519061487292416;17352936338831 -51 225\
    19061487288840;9146937842229 -51 22519061487288392;-14827910647967 -51 22519061487288336;1\
    54682514318027 -51 22519061487288328;-39581788691621 -50 22519061155946496;-21653473311798\
    5 -51 22519061155942912;-22078422357391 -51 22519061155942464;-69978312349719 -51 22519061\
    155942408;-10655495354095 -50 22519061155942401;-36723934673423 -51 22519061155942400;-530\
    0563828943 -51 22519061155939328;4517676414811 -50 22519061155938824;-9285375591587 -50 22\
    519061155938817;13483147940957 -50 22519061155938816;-29059686334315 -50 22519061155938432\
    \x3b-213615195143249 -51 22519061155938376;-2613174729363 -49 22519061155938369;-176337705\
    23433 -49 22519061155938368;-89302632153521 -51 22519061155938320;22468241344113 -51 22519\
    061155938312;-12971016348007 -50 22519061155938306;-89276247706125 -51 22519061155938305;-\
    54574819979625 -51 22519061151752192;27289470512191 -51 22519061151748608;-1250805618115 -\
    51 22519061151748160;-24149461495983 -51 22519061151748104;32731585082707 -51 225190611517\
    48097;-14188830552941 -49 22519061151748096;15645181232191 -51 22519061151745024;-90822165\
    4477 -45 22519061151744520;-16798750626315 -50 22519061151744513;-7403293275293 -49 225190\
    61151744512;-911655283845 -50 22519061151744072;867275932341 -47 22519061151744065;-193649\
    75452601 -49 22519061151744016;6550581499993 -50 22519061151744008;-1187708810247 -49 2251\
    9061151744002;49565727519221 -51 22519061151744001"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 3016).take 268) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows).drop
        456).take 268 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 456 268 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.leftWindowLength5
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.leftWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 19530).take 352) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows).drop
        74).take 352 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 74 352 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rightWindowLength33)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rightWindowLength34)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rightWindowLength35)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rightWindowLength36)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rightWindowLength37)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rightWindowLength38 (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 620
    (certificateNumeral% "328180335445128491340371268842905701220044050993560938842518988839479\
    5404754884704432682611213175114961505378046178616248373888937043648024740430781818074824\
    7947403706660913460644631653690257079265465079313858892967491688289899929")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 3016).take 268)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 19530).take 352) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042
end
end

/- ENReplay.Coefficients.Merge00Part0965Slice043 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-3243031300821 -51 22519061145460736;\
    2180604843483 -50 22519061145456648;45896152856589 -51 22519061145456641;-31502829677577 -\
    51 22519061145456640;82647848639 -44 22519061145453064;16717352857471 -50 2251906114545261\
    6;8084228925995 -51 22519061145452609;3769926338941 -49 22519061145452560;-22363450865113 \
    -50 22519061145452552;21221504561745 -51 22519061145452546;7333392060793 -48 2251906114545\
    2545;785049855419 -47 22519061143363584;4767157978911 -48 22519061143359552;2527972064001\
    7 -51 22519061143359489;-10508463844305 -49 22519061143359488;270404843971 -50 22519061143\
    355520;211111945423 -45 22519061143355457;20463820275623 -51 22519061143355456;36403638505\
    15 -49 22519061143355394;1537060696877 -46 22519061143355393;16095625138505 -51 2251906114\
    1266432;27120102376155 -51 22519061141262848;7442484814097 -51 22519061141262400;101966483\
    81121 -49 22519061141262337;142744306081637 -51 22519061141262336;5915211698819 -51 225190\
    61141259264;865464773583 -46 22519061141258753;-7209067981841 -51 22519061141258752;581803\
    329197 -50 22519061141258305;2111349629441 -50 22519061141258242;70392201448855 -51 225190\
    61141258241;9818935524379 -50 22518545961197568;360915105439 -49 22518545961193984;-642323\
    238403 -51 22518545961193480;-6416240918863 -49 22518545961193473;18589428898705 -50 22518\
    545961193472;-30840829078431 -51 22518545961190400;18993650796407 -51 22518545961189896;-1\
    4125551785787 -51 22518545961189889;-39278812143407 -50 22518545961189888;-2889436677203 -\
    49 22518545959096832;-8357778359183 -50 22518545959093248;18306031090307 -51 2251854595909\
    2744;19073027434943 -50 22518545959092737;41344176274571 -51 22518545959092736;93269183524\
    25 -51 22518545952808960;1638149793001 -49 22518545952805376;11594510680467 -51 2251854595\
    2804872;20437217386883 -51 22518545952804865;15764214432227 -49 22518545952804864;10552933\
    543069 -50 22518545952801792;11011507509059 -51 22518545952801288;-213245375417 -49 225185\
    45952801281;90663859156039 -51 22518545952801280;33530606784187 -51 22518545826979840;-523\
    6967896859 -51 22518545826976256;16613892033673 -51 22518545826975808;-7251535361329 -51 2\
    2518545826975745;23328843703135 -51 22518545826975744;13649635393159 -51 22518545826972672\
    \x3b-1587146092951 -50 22518545826972224;-1594750462667 -47 22518545826972161;697989289593\
    7 -49 22518545826972160;-26604017233687 -50 22518545824882688;-88671083810669 -51 22518545\
    824879104;-104294728320933 -51 22518545824878656;-32053250565939 -51 22518545824878600;-15\
    724854345419 -51 22518545824878593;11021666875683 -49 22518545824878592;-58461157784561 -5\
    0 22518545824875520;1445301432365 -49 22518545824875072;2059742655653 -48 2251854582487501\
    6;-99773780100751 -50 22518545824875009;-32038112403085 -49 22518545824875008;-15245056504\
    243 -50 22518545822781952;-79915606703283 -51 22518545822778368;887958077371 -49 225185458\
    22777920;-52906908160217 -51 22518545822777864;-13902626098763 -51 22518545822777857;49131\
    717334789 -51 22518545822777856;3570775928441 -51 22518545820684800;-52605869862001 -51 22\
    518545820681216;-7833854136291 -50 22518545820680768;-7552123100589 -50 22518545820680705;\
    23565216135013 -50 22518545820680704;-30378662920193 -50 22518545818591232;-4767913926433 \
    -50 22518545818587648;3057492410043 -49 22518545818587200;3552810959211 -50 22518545818587\
    144;9461799774857 -50 22518545818587137;-31349887899509 -51 22518545818587136;-29358023173\
    181 -51 22518545818584064;-23145775153755 -51 22518545818583616;-7637784211629 -49 2251854\
    5818583560;-513840235597 -50 22518545818583553;-29205809255877 -51 22518545818583552;-8440\
    207753333 -50 22518545816494080;10861832275889 -51 22518545816490496;-1560672955867 -48 22\
    518545816489992;5614182165393 -49 22518545816489985;27830790723175 -51 22518545816489984;-\
    11977550176715 -51 22518545816486912;-8577900391 -46 22518545816486408;-1669769008211 -48 \
    22518545816486401;17311474336579 -49 22518545816486400;-1353749119747 -47 2251854581439692\
    8;6737985224769 -49 22518545814393344;24772768756905 -51 22518545814392896;214975343071 -4\
    9 22518545814392833;27112833540627 -50 22518545814392832;22437239170443 -50 22518545814389\
    760;729889873267 -50 22518545814389312;-7821956214375 -51 22518545814389249;10463617186344\
    9 -51 22518545814389248;-6244793751823 -50 22518545759867392;-2309222921303 -49 2251854575\
    9863808;-3978007494011 -51 22518545759863304;-3151376186781 -50 22518545759863297;-1092006\
    0670233 -50 22518545759863296;-10273617144049 -49 22518545751482368;-11560822211 -49 22518\
    545751478784;518039569881 -51 22518545751478280;2243130458101 -48 22518545751478273;-24568\
    94890895 -50 22518545751478272;-5397669130383 -50 22518545751475200;-10944711219001 -51 22\
    518545751474696;934531736277 -48 22518545751474689;-7123893490789 -49 22518545751474688;-9\
    230210388489 -49 22518545747288064;-10265496884955 -50 22518545747284480;6101689777711 -4\
    9 22518545747284032;-3195214153695 -51 22518545747283976;12041394085185 -51 22518545747283\
    969;-28461170747323 -50 22518545747283968;-696881861999 -49 22518545747280896;650754205715\
    5 -50 22518545747280448;-2750504227877 -49 22518545747280392;-11645809768101 -51 225185457\
    47280385;-22321966070207 -51 22518545747280384;2924931627353 -48 22518545745187328;-123490\
    60795407 -51 22518545745183744;3720237168073 -49 22518545745183240;11526790243123 -51 2251\
    8545745183233;-6193594412181 -51 22518545745183232;2866169150855 -50 22518544082141704;-30\
    80340153299 -51 22518544082141256;-5978922331575 -50 22518544082141200;8587669378891 -49 2\
    2518544082141192;-10873267941749 -51 22518543813709832;1960958663251 -48 22518543813706248\
    \x3b-16920188675 -49 22518543813705800;11348429461443 -51 22518543813705744;3970655586665 \
    -49 22518543813705736;-13000678712321 -51 22518543679492160;25349233894865 -51 22518543679\
    492104;-33558154743927 -51 22518543679488576;-15375732813839 -51 22518543679488520;-186537\
    36951899 -51 22518543679488128;-24490281591627 -51 22518543679488072;-89662695420033 -51 2\
    2518543679488064;-18546499137047 -51 22518543679488016;22006947479729 -50 2251854367948800\
    8;-3539770458725 -49 22518543677395008;19802707652033 -51 22518543677394952;237131781149 -\
    46 22518543677391424;-1324528922551 -50 22518543677391368;-12608405724613 -50 225185436773\
    90976;-5997079698017 -48 22518543677390920;-833667876707 -46 22518543677390912;-2173883233\
    0315 -51 22518543677390864;-13352905409841 -50 22518543677390856;-316095605039 -48 2251854\
    3675294272;-53938050183965 -50 22518543675294216;-6224944677331 -51 22518543675293768;-182\
    09102581561 -50 22518543675293712;43001607141717 -50 22518543675293704;-2254547546059 -50 \
    22518543673197120;19307086450593 -50 22518543673197064;23003778133437 -51 2251854367319667\
    2;5253195731751 -51 22518543673196616;-11400995888113 -51 22518543673196608;-1489516615798\
    1 -51 22518543673196560;-80942838544155 -51 22518543673196552;-1405900641527 -50 225185436\
    71103552;5960004129999 -50 22518543671103496;-1781547406591 -48 22518543671099968;-4675502\
    696917 -50 22518543671099912;-361374891361 -51 22518543671099520;-1340232118891 -51 225185\
    43671099464;17739366975141 -51 22518543671099456;12823260140733 -51 22518543671099408;3943\
    597919759 -48 22518543671099400;57681929231101 -51 22518543669006344;3288010068823 -51 225\
    18543669002760;-3036593365991 -48 22518543669002312;-27924313210825 -51 22518543669002256;\
    -52156723760447 -50 22518543669002248;-3303967459825 -50 22518543666909248;-473853973667 -\
    51 22518543666909192;1805044035895 -51 22518543666905664;-4749328032423 -48 22518543666905\
    608;771966788245 -48 22518543666905216;5747117254651 -51 22518543666905160;3742530946139 -\
    47 22518543666905152;5478914815757 -51 22518543666905104;72011607623111 -50 22518543666905\
    096;-7467144838551 -50 22518477443047424;25957502949259 -51 22518477443043392;14001903296\
    1 -47 22518477443043329;-19128486721353 -51 22518477443043328;10706573082813 -51 225184774\
    43039808;-17017176370301 -51 22518477443039360;-12484923709735 -50 22518477443039304;39748\
    462947441 -50 22518477443039296;19563604939069 -51 22518477440950272;22574009450353 -50 22\
    518477440946688;14577294682341 -51 22518477440946240;9242363286215 -51 22518477440946177;7\
    9412534301649 -51 22518477440946176;29208213718977 -51 22518477440943104;6669181468959 -5\
    1 22518477440942656;27919150734995 -51 22518477440942593;95466049758825 -51 22518477440942\
    592;17556836054997 -51 22518477306732544;4052242277143 -48 22518477306728960;1953491431430\
    5 -51 22518477306728512;-4317001425449 -49 22518477306728456;-14296177549 -50 225184773067\
    28449;47740167148623 -51 22518477306728448;-2962164467547 -51 22518477306725376;4358615595\
    5233 -51 22518477306724928;20858939153859 -50 22518477306724865;-9712227112847 -48 2251847\
    7306724864;11031134264661 -51 22518477306724480;12036315319479 -51 22518477306724424;-6938\
    345762147 -51 22518477306724416;17014819953827 -50 22518477302538240;7781799645845 -49 225\
    18477302534208;22044671340777 -51 22518477302534145;47304429852453 -51 22518477302534144;-\
    50322723435683 -51 22518477302530624;-35215419898721 -51 22518477302530176;-2286741109847 \
    -50 22518477302530120;-3065027782763 -47 22518477302530112;-66303296021541 -51 22518477174\
    611968;-16452788611377 -51 22518477174608384;-3935641114317 -50 22518477174607936;-2967197\
    9262603 -51 22518477174607880;-28627994514341 -50 22518477174607872;-13172210878637 -51 22\
    518477174604352;-11653168824145 -51 22518477174603904;-5486696340005 -51 22518477174603848\
    \x3b-15400517634177 -51 22518477174603840;-7131164012143 -51 22518477172514816;-2830738022\
    1371 -51 22518477172511232;1984088383897 -51 22518477172510784;-3873031253139 -48 22518477\
    172510728;16642390103259 -51 22518477172510721;12773885313331 -51 22518477172510720;-34451\
    580976923 -51 22518477172507648;10928822282693 -50 22518477172507200;-7031541782139 -50 22\
    518477172507137;19709891171687 -51 22518477172507136;-5569281929669 -50 22518477172506752;\
    -4937076314347 -51 22518477172506696;-34374419473191 -50 22518477172506688;-1030259774466\
    5 -49 22518477168320512;78426691619 -48 22518477168316928;-6286294369769 -49 2251847716831\
    6480;-57341236495271 -51 22518477168316424;1095179396225 -48 22518477168316417;-4919472693\
    183 -51 22518477168316416;-6339590497545 -49 22518477168313344;-297633503889 -43 225184771\
    68312896;-2381517525075 -49 22518477168312833;22846273731611 -51 22518477168312832;-262537\
    2619991 -47 22518477168312448;-3166146607575 -49 22518477168312392;69483844846573 -51 2251\
    8477168312384;-2637268042233 -48 22518477166223360;-9071541270521 -50 22518477166219328;-1\
    2948832013319 -49 22518477166219265;-16303672634405 -50 22518477166219264;-3382647623075 -\
    48 22518477166215744;-2409285865593 -48 22518477166215296;-1135673830481 -48 2251847716621\
    5240;50187660671583 -51 22518477166215232;7765780715463 -51 22518477164126208;-64240041902\
    49 -51 22518477164122624;19577496812245 -50 22518477164122176;-7441337138607 -51 225184771\
    64122120;54156345452743 -51 22518477164122112;-2881532331077 -49 22518477164118592;3860882\
    824993 -48 22518477164118144;-6732099388501 -51 22518477164118088;61930615619981 -50 22518\
    477164118080;-40886740873063 -51 22518477040394240;-81279866196951 -50 22518477040390656;-\
    12358600789807 -50 22518477040390208;-8840195151253 -50 22518477040390152;10587126286663 -\
    51 22518477040390145;-24252677497247 -50 22518477040390144;3133096746141 -51 2251847704038\
    7072;5834164241795 -50 22518477040386624;10489454907233 -51 22518477040386561;639770037130\
    7 -51 22518477040386560;-70144680850489 -51 22518477040386176;-54374738447295 -51 22518477\
    040386120;-130445510686327 -51 22518477040386112;825981128871 -48 22518477038297088;-25830\
    694776447 -50 22518477038293504;280684929777 -51 22518477038293056;2687811746757 -51 22518\
    477038293000;24126681641417 -51 22518477038292993;9656057657663 -49 22518477038292992;-184\
    72974610901 -50 22518477038289920;-31084121708379 -51 22518477038289472;-6983137177107 -5\
    1 22518477038289409;-28607772986231 -51 22518477038289408;1063943634345 -50 22518477038289\
    024;-51294645012969 -51 22518477038288968;70476629117379 -51 22518477038288960;-987795069 \
    -36 22518477034102784;5071870001835 -50 22518477034099200;3719770124009 -50 22518477034098\
    752;507097854035 -48 22518477034098696;-9023545985023 -49 22518477034098689;2625318273641\
    7 -51 22518477034098688;-3389434555045 -51 22518477034095616;10661424684293 -50 2251847703\
    4095168;-3873268850137 -51 22518477034095105;49468074421093 -51 22518477034095104;-3397664\
    78107 -47 22518477034094720;-9941653828899 -51 22518477034094664;2149771023481 -49 2251847\
    7034094656;-51503969171881 -51 22518477032005632;33466798812299 -51 22518477032002048;-205\
    36871973085 -50 22518477032001600;-9680305268471 -51 22518477032001544;-13493119958247 -5\
    0 22518477032001537;7083025033547 -51 22518477032001536;-816227512241 -50 2251847703199846\
    4;-11144073159163 -51 22518477031998016;25541358825047 -51 22518477031997953;-241252412106\
    71 -51 22518477031997952;-4186440063791 -48 22518477031997568;-17198411861865 -50 22518477\
    031997512;2619862239761 -48 22518477031997504;-3864699515613 -50 22518477029908480;1712773\
    2336587 -51 22518477029904896;-25167273837563 -51 22518477029904448;19052523098973 -50 225\
    18477029904392;6550731637471 -51 22518477029904385;-562463850519 -46 22518477029904384;328\
    7431177259 -49 22518477029901312;-25525141640805 -51 22518477029900864;1045354108541 -50 2\
    2518477029900801;-23366196674739 -51 22518477029900800;-55493856368653 -51 225184770299004\
    16;16056484910451 -51 22518477029900360;6317423854449 -51 22518477029900352;-1277372287671\
    1 -49 22518477027811328;8910554186433 -50 22518477027807296;19037013739011 -51 22518477027\
    807233;-57078672112017 -51 22518477027807232;16695118114273 -51 22518477027803712;12537562\
    483849 -51 22518477027803264;4325752756223 -49 22518477027803208;6550836999057 -50 2251847\
    7027803200;-4954708480867 -50 22518477025714176;-16260873895639 -51 22518477025710592;-625\
    7897635753 -51 22518477025710144;17651257441707 -51 22518477025710088;3046455604133 -51 22\
    518477025710081;16170132823985 -50 22518477025710080;4503911377269 -50 22518477025707008;-\
    2506879583125 -48 22518477025706560;7540183318035 -50 22518477025706497;9172581190895 -50 \
    22518477025706496;2200300096383 -51 22518477025706112;5494539923189 -51 22518477025706056;\
    548446419695 -45 22518477025706048;19375430626163 -51 22518400066523200;-4000871874707 -4\
    9 22518400066519616;11042798019165 -49 22518400066519168;7514963532007 -50 225184000665191\
    12;5961998836327 -50 22518400066519104;-8551137841129 -51 22518400062329344;-4040704458112\
    1 -51 22518400062328896;10711547673011 -51 22518400062325760;9112581164745 -51 22518400062\
    325312;11178280569711 -51 22518400062325256;-5462659501461 -49 22518400062325248;838391661\
    0931 -51 22518400062324864;5191909184779 -50 22518400062324808;14675161623629 -49 22518400\
    062324800;-735780172855 -48 22518399995220480;921510459875 -49 22518399995220032;-23362752\
    64469 -51 22518399995216896;-1393035273787 -51 22518399995216448;-1007184464297 -48 225183\
    99995216392;-57786406803593 -51 22518399995216384;5031565355185 -49 22518399995216000;2431\
    65612997 -50 22518399995215944;-11639884940123 -49 22518399995215936;2102377107319 -51 225\
    18399993122880;3978812265477 -51 22518399993119296;14023533203157 -51 22518399993118848;51\
    4938964091 -51 22518399993118792;188482957455 -50 22518399993118784;17224630303857 -51 225\
    18399928111616;6730596721433 -49 22518399928111168;7936709355543 -49 22518399928108032;411\
    1944991489 -50 22518399928107584;3169470826853 -50 22518399928107528;80102828517391 -51 22\
    518399928107520;-33169523666083 -51 22518399928107136;-8677308065275 -50 22518399928107080\
    \x3b-55204425081887 -50 22518399928107072;-11725635782491 -51 22518399926014016;-272901205\
    09203 -51 22518399926010432;798882485405 -49 22518399926009984;-4196051601921 -51 22518399\
    926009928;13658778403103 -50 22518399926009920;-4823309301107 -48 22518399730979328;567990\
    1272691 -51 22518399730978880;-10598595025259 -51 22518399730975744;27091742949473 -51 225\
    18399730975296;-25115767590909 -51 22518399730975240;67296153027193 -51 22518399730975232;\
    3166657762051 -48 22518399730974848;933465276677 -51 22518399730974792;-39977668676111 -5\
    1 22518399730974784;-21358838860779 -51 22518399726785024;-4869092128339 -51 2251839972678\
    4576;-9004541333395 -51 22518399726781440;-1216301696259 -47 22518399726780992;14809200669\
    437 -50 22518399726780936;-37548945439763 -50 22518399726780928;-36355295000191 -51 225183\
    99726780544;-2390101107147 -51 22518399726780488;-8225944507599 -47 22518399726780480;2216\
    7304027153 -51 22518399724687872;17866170196335 -51 22518399724687424;-7433732272965 -50 2\
    2518399724684288;2061419135069 -51 22518399724683840;-10535175089751 -51 22518399724683784\
    \x3b-18604657641271 -50 22518399724683776;970760472109 -47 22518399724683392;2325238964217\
    3 -51 22518399724683336;-2942297708429 -51 22518399724683328;590483630085 -44 225183997225\
    90720;3937102146081 -51 22518399722590272;56740895828391 -51 22518399722587136;-1513325574\
    0969 -51 22518399722586688;-309233106187 -49 22518399722586632;2691098760689 -47 225183997\
    22586624;-9616714831229 -51 22518399722586240;-6298357497975 -49 22518399722586184;6196591\
    8583 -47 22518399722586176;3389964134465 -49 22518399718395968;-7720838623955 -50 22518399\
    718392384;28743949822717 -51 22518399718391936;-1869627336725 -51 22518399718391880"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-48165\
    72797223 -50 22518399718391872;6093518520627 -51 22518399716299264;-6904952343211 -50 2251\
    8399716298816;5936157096693 -51 22518399716295680;11244343374151 -50 22518399716295232;109\
    45720132953 -50 22518399716295176;-5178477462391 -50 22518399716295168;2258846817131 -50 2\
    2518399716294784;144270741459 -49 22518399716294728;13188780256807 -51 22518399716294720;1\
    0485153049327 -51 22518270944875008;-2547338562033 -49 22518270944871424;-1883119257269 -5\
    1 22518270944870976;-92848440819379 -51 22518270944870920;51029054745295 -51 2251827094487\
    0913;-101939965802013 -51 22518270944870912;1449508788109 -48 22518270942777856;9377813280\
    147 -49 22518270942774272;18455690010933 -49 22518270942773824;5520919712467 -49 225182709\
    42773761;97860829543087 -51 22518270942773760;1937378720445 -48 22518270938587136;-1954333\
    4498709 -51 22518270938583552;-3546606930371 -49 22518270938583048;-19001579452131 -51 225\
    18270938583041;-69815999543061 -50 22518270938583040;51876101739 -45 22518270938579968;-19\
    54562621275 -51 22518270938579464;-22785254306597 -51 22518270938579457;-9487613590405 -4\
    8 22518270938579456;22914142987321 -51 22518270936489984;-156384146669 -48 225182709364864\
    00;17089557528857 -50 22518270936485952;-4944824255493 -51 22518270936485889;3515579867526\
    5 -51 22518270936485888;3224200648709 -50 22518270936482816;5934952614733 -51 225182709364\
    82368;-9832005601199 -51 22518270936482305;65396221435921 -51 22518270936482304;1071120718\
    273 -49 22518270869381120;-9080215054525 -51 22518270869377536;7033552914541 -50 225182708\
    69377088;12091373955733 -51 22518270869377025;61558366666239 -51 22518270869377024;-437649\
    8082149 -48 22518270869373952;-8127552563607 -51 22518270869373504;-29433111614023 -51 225\
    18270869373441;-16626704077747 -51 22518270869373440"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice001.windowLength
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice002.windowLength
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice003.windowLength
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice004.windowLength
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice005.windowLength
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.windowLength
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows.length = 421
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 3284).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows).drop
        212).take 512 := by
  have h := PrefixCheckMain.two 212 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength6
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength7 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 3284).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "969356301763 -51 22518270867280384;-1\
    804088882931 -51 22518270867276800;5597700533621 -51 22518270867276289;-110893340121 -49 2\
    2518270867276288;-29983174212667 -51 22518133707251712;-684805100443 -47 22518133707248128\
    \x3b-36137187223 -50 22518133707247624;-1955108000907 -49 22518133707247617;-981009796817\
    7 -48 22518133707247616;-5876309429011 -50 22518133707244544;1736660161049 -48 22518133707\
    244040;521184368773 -51 22518133707244033;-2577994488997 -46 22518133707244032;-7735010465\
    97 -51 22518133707243592;-4892157756531 -51 22518133707243536;-5751230456805 -51 225181337\
    07243529;10336456280597 -49 22518133707243528;-599366039687 -45 22518133707243522;-7704719\
    4124035 -51 22518133707243521;-3416805486217 -50 22518133707243520;16545968746603 -49 2251\
    8133705154560;27293219088229 -51 22518133705150976;5129772548379 -50 22518133705150528;162\
    0844959331 -47 22518133705150472;-387692874739 -51 22518133705150465;40255239986669 -50 22\
    518133705150464;67018783872161 -51 22518133705147392;2361339085195 -47 22518133705146944;-\
    4881909090171 -50 22518133705146888;13833624498977 -51 22518133705146881;3875715606757 -4\
    9 22518133705146880;39800613649657 -51 22518133705146496;11100571404603 -51 22518133705146\
    440;-9897936085109 -50 22518133705146433;10233992651567 -50 22518133705146432;433791383277\
    65 -51 22518133705146384;1399867800131 -50 22518133705146377;43696917200873 -51 2251813370\
    5146376;99173078479993 -52 22518133705146370;19160392115711 -50 22518133705146369;17339108\
    61909 -45 22518133705146368;-4430967518749 -49 22518133638045696;-5910265793681 -49 225181\
    33638042112;-7236632950053 -51 22518133638041664;12490937830077 -51 22518133638041608;-965\
    1372940477 -50 22518133638041601;2735128120305 -50 22518133638041600;-2884223748083 -51 22\
    518133638038528;-17346528092843 -50 22518133638038080;7486575569079 -50 22518133638038024;\
    -6435611499029 -51 22518133638038017;-14802182333929 -51 22518133638038016;-7928552862373 \
    -50 22518133638037632;-9133616564861 -50 22518133638037576;14032035915459 -51 225181336380\
    37569;-6182822432571 -48 22518133638037568;-9042738713751 -50 22518133638037520;1540224121\
    951 -48 22518133638037513;-64437149671805 -51 22518133638037512;429630310659 -51 225181336\
    38037506;-298374639167 -49 22518133638037505;-70670776365075 -51 22518133638037504;2943852\
    8879399 -52 22518133635948544;-8979639211509 -51 22518133635944960;-16443829612229 -51 225\
    18133635944456;758161000687 -50 22518133635944449;-6372977679171 -50 22518133635944448;344\
    61314398911 -52 22518133635941376;3530102381527 -51 22518133635940872;5283748150457 -50 22\
    518133635940865;10173366199839 -51 22518133635940864;-2783437282699 -50 22518133635940424;\
    18588405555011 -50 22518133635940368;13820321533543 -51 22518133635940361;3723726568189 -4\
    8 22518133635940360;4277386981181 -49 22518133635940354;16695115873871 -51 225181336359403\
    53;184079739601089 -52 22518133635940352;-1236609988937 -49 22518133505925120;-81653568512\
    9 -49 22518133505921536;-12909384259585 -49 22518133505921088;5637739338717 -51 2251813350\
    5921032;-9193114280021 -51 22518133505921025;41343608468059 -50 22518133505921024;11976594\
    4283 -43 22518133505917952;10116035381639 -50 22518133505917504;-33795233283377 -50 225181\
    33505917448;-1029031285807 -51 22518133505917441;-28104543906923 -51 22518133505917440;-31\
    00858773521 -50 22518133505917056;-205082609717 -49 22518133505917000;2563489885553 -51 22\
    518133505916993;42687058019193 -51 22518133505916992;-18639300552727 -51 22518133505916944\
    \x3b-8889468818249 -50 22518133505916937;3339223234927 -50 22518133505916936;640587882889\
    3 -51 22518133505916930;69659454737723 -51 22518133505916929;-31032907914821 -50 225181335\
    05916928;11436572928667 -50 22518133503827968;17054595126963 -49 22518133503824384;2357380\
    8674213 -51 22518133503823936;-12655960549009 -51 22518133503823880;28269109128053 -51 225\
    18133503823873;-25155980637005 -51 22518133503823872;4199998740497 -47 22518133503820800;1\
    2060013351121 -50 22518133503820352;433900299939 -46 22518133503820296;426402540377 -48 22\
    518133503820289;-332982027233 -43 22518133503820288;-1171297675371 -49 22518133503819904;9\
    503595655107 -49 22518133503819848;-931666009411 -51 22518133503819841;-48828061854255 -5\
    1 22518133503819840;-1432189031401 -50 22518133503819792;-8718037365973 -51 22518133503819\
    785;-1987878737581 -46 22518133503819784;-16995687777953 -51 22518133503819778;-3283896078\
    6359 -51 22518133503819777;-37542292786381 -50 22518133503819776;20283408287211 -51 225181\
    33501730816;1311464213345 -51 22518133501727232;-5229811556047 -50 22518133501726784;42384\
    37489957 -50 22518133501726728;-1516715971107 -49 22518133501726721;-65739088032643 -51 22\
    518133501726720;-12616510453707 -51 22518133501723648;-459976842411 -50 22518133501723200;\
    -24168879869203 -50 22518133501723144;-10173509989405 -51 22518133501723137;3078428925331\
    7 -51 22518133501723136;12492160043065 -51 22518133501722752;-118149828789 -44 22518133501\
    722696;986733998181 -49 22518133501722689;55714906857509 -51 22518133501722688;44103761013\
    79 -49 22518133501722640;-344162047069 -48 22518133501722633;15197417129965 -51 2251813350\
    1722632;-22577763353807 -51 22518133501722626;-35637660901007 -51 22518133501722625;-25375\
    893794051 -50 22518133501722624;-8937857891789 -50 22518133499633664;-5530597008255 -51 22\
    518133499630080;-1638681690129 -48 22518133499629576;-16957834340191 -50 22518133499629569\
    \x3b-117111851191955 -51 22518133499629568;9618759360841 -51 22518133499626496;-2090294107\
    091 -50 22518133499625992;-4296092357823 -48 22518133499625985;-103492305319639 -51 225181\
    33499625984;-3303947590189 -50 22518133499625544;-3057489581577 -51 22518133499625488;3964\
    260963943 -49 22518133499625481;11474062300447 -49 22518133499625480;-12608038091423 -51 2\
    2518133499625474;-6386244471957 -51 22518133499625473;-110253901396555 -51 225181334996254\
    72;47155751347607 -52 22518133497536512;14657438233211 -50 22518133497532928;-786323908419\
    77 -51 22518133497532480;-10421635360337 -50 22518133497532424;1398999608319 -48 225181334\
    97532417;19276498861121 -51 22518133497532416;138886051895525 -52 22518133497529344;769133\
    6306785 -51 22518133497528896;26200447068371 -51 22518133497528840;18338772681195 -50 2251\
    8133497528833;-716380420845 -48 22518133497528832;26627974214751 -51 22518133497528448;-42\
    65591036811 -50 22518133497528392;-5491639356957 -50 22518133497528385;-8189824383007 -51 \
    22518133497528384;74297737429949 -52 22518133497528336;19112768990831 -51 2251813349752832\
    9;-883769812343 -48 22518133497528328;21991648598809 -50 22518133497528322;22925451170587 \
    -51 22518133497528321;445760531070745 -52 22518133497528320;-5321625239323 -48 22518133436\
    719104;-1149634260541 -51 22518133436715520;11384774317447 -51 22518133436715072;-10958958\
    693661 -51 22518133436715016;-16208947321423 -51 22518133436715009;-25087434322035 -51 225\
    18133436715008;17393864268445 -50 22518133436711936;15412290051455 -51 22518133436711488;1\
    1402377719861 -50 22518133436711432;-5154723396845 -50 22518133436711425;50556004205009 -5\
    1 22518133436711424;-18853042112979 -51 22518133436711040;-874084457643 -47 22518133436710\
    984;-1906794393005 -49 22518133436710977;-27972555819335 -50 22518133436710976;-9670622199\
    817 -51 22518133436710928;4978178450329 -49 22518133436710921;1630867899991 -51 2251813343\
    6710920;8475836687131 -51 22518133436710914;10002155568817 -51 22518133436710913;-32894319\
    71581 -48 22518133436710912;-2457459319261 -50 22518133434621952;571429754351 -49 22518133\
    434618368;3340389750953 -48 22518133434617864;-438334785555 -49 22518133434617857;-7078246\
    19841 -51 22518133434617856;31269987468325 -51 22518133434614784;-3535567040897 -48 225181\
    33434614280;-9072809075871 -51 22518133434614273;1057096408321 -47 22518133434614272;88773\
    13774899 -51 22518133434613832;259782822981 -48 22518133434613776;-3981393575117 -50 22518\
    133434613769;20583627773091 -51 22518133434613768;-10539659971399 -51 22518133434613762;-1\
    4022840720919 -51 22518133434613761;-39156890912103 -51 22518133434613760;-352094375531 -4\
    8 22518133430427648;8443274632963 -51 22518133430424064;57470905987409 -51 225181334304236\
    16;13951070686631 -50 22518133430423560;30408056317577 -51 22518133430423553;1663038701501\
    9 -49 22518133430423552;18804337995085 -51 22518133430420480;2333587604953 -50 22518133430\
    420032;22063560917105 -51 22518133430419976;4146288566123 -51 22518133430419969;-354304936\
    2533 -46 22518133430419968;1368291923923 -50 22518133430419584;2111104480061 -51 225181334\
    30419528;1688611018575 -51 22518133430419521;32259252870649 -51 22518133430419520;-5186141\
    376205 -51 22518133430419472;-1524517510699 -48 22518133430419465;-7590452830941 -51 22518\
    133430419464;254229129575 -47 22518133430419458;-12315356323213 -50 22518133430419457;2666\
    0821583095 -50 22518133430419456;19272109624945 -51 22518133428330496;12339171125231 -51 2\
    2518133428326912;-2336372767885 -49 22518133428326408;-12276227608773 -51 2251813342832640\
    1;-3001814393947 -51 22518133428326400;29441838119037 -52 22518133428323328;-162391871975 \
    -50 22518133428322824;-195035902639 -49 22518133428322817;-9350610805427 -50 2251813342832\
    2816;-1568681543153 -50 22518133428322376;69739114410391 -52 22518133428322320;-1945185130\
    425 -49 22518133428322313;-2248562330349 -48 22518133428322312;30346246240335 -52 22518133\
    428322306;-68697752795 -51 22518133428322305;45974270055151 -51 22518133428322304;-2344616\
    4181521 -50 18014465156973184;-53505940409629 -50 18014465156973121;-108483328890825 -50 1\
    8014465156973120;-6320383694897 -50 18014465156972736;-29069276968995 -50 1801446515697268\
    0;-13806479292735 -51 18014465156972673;-505946337994839 -51 18014465156972672;-2485788647\
    49 -48 18014465156972624;-37963908737041 -51 18014465156972617;-47425118237101 -50 1801446\
    5156972616;49607498380487 -51 18014465156972610;-328920083131685 -50 18014465156972609;-61\
    272596547929 -50 18014465156972608;9615167094087 -51 18014465154876032;-17769904737627 -4\
    9 18014465154875976;-17473828072937 -51 18014465154875969;-36663638505597 -50 180144651548\
    75968;44289243466487 -51 18014465154875584;17048844787611 -51 18014465154875528;8920713625\
    359 -50 18014465154875521;-99869935605165 -50 18014465154875520;-10434548980347 -51 180144\
    65154875472;-8666091383557 -49 18014465154875465;67099569263803 -51 18014465154875464;-168\
    55794283657 -51 18014465154875458;19982169655553 -49 18014465154875457;-11123688736265 -4\
    9 18014465154875456;20407254233419 -49 18014465152779776;5373528967 -38 18014465152779328;\
    30169892845227 -49 18014465152779265;-7288553224841 -51 18014465152779264;7375073059265 -5\
    1 18014465152778880;6324792001633 -48 18014465152778817;-45821860766791 -51 18014465152778\
    816;58535778527 -43 18014465152778761;46219461032303 -51 18014465152778754;15692516918701\
    3 -51 18014465152778753;-94764349020633 -51 18014465152778752;10687855194303 -50 180144651\
    52778432;11265889537411 -49 18014465152778369;-75316028800711 -50 18014465152778368;-19606\
    16655651 -48 18014465152778313;-3723052233829 -50 18014465152778306;54356183799817 -51 180\
    14465152778305;-37001771154025 -49 18014465152778304;266475578526095 -52 18014465150682624\
    \x3b12949333022543 -48 18014465150682176;161365430435901 -51 18014465150682120;19754207758\
    9 -46 18014465150682113;38251261399587 -49 18014465150682112;46474896470593 -50 1801446515\
    0681728;11334276457927 -49 18014465150681672;25212308170015 -50 18014465150681665;14480652\
    5034045 -51 18014465150681664;165079716763943 -51 18014465150681616;3249298693929 -48 1801\
    4465150681609;71086700927613 -51 18014465150681608;81390470509361 -52 18014465150681602;37\
    30100623259 -47 18014465150681601;429768084453133 -51 18014465150681600;86179376336191 -5\
    1 18014465150681280;3338066253637 -49 18014465150681224;29167753735587 -51 180144651506812\
    17;103697184620679 -51 18014465150681216;26477797766243 -51 18014465150681168;265247134266\
    9 -51 18014465150681161;41135109310007 -51 18014465150681160;153983354598629 -52 180144651\
    50681154;-44795925231019 -50 18014465150681153;425763324128275 -51 18014465150681152;84707\
    52848599 -51 18014465083573760;17216066767659 -51 18014465083573312;7458605649305 -51 1801\
    4465083573256;5200546881253 -50 18014465083573249;-38197819869785 -51 18014465083573248;10\
    461650313869 -50 18014465083572864;5663880821757 -50 18014465083572808;-5004977277277 -51 \
    18014465083572801;-1053196284469 -50 18014465083572800;21084591458539 -51 1801446508357275\
    2;-15214814669887 -51 18014465083572745;7521520203587 -50 18014465083572744;-456001511975\
    7 -51 18014465083572738;-36466703417713 -51 18014465083572737;-14220493898103 -48 18014465\
    083572736;4071750364949 -51 18014465083572416;6312440434825 -49 18014465083572360;-9513430\
    69645 -50 18014465083572353;5881665755375 -50 18014465083572352;3276990743819 -50 18014465\
    083572304;-3747216085253 -51 18014465083572297;22368307809149 -50 18014465083572296;408449\
    136725 -48 18014465083572290;-511481577439 -49 18014465083572289;2470022621199 -50 1801446\
    5083572288;1055850266755 -48 18014465081475712;5046141969435 -51 18014465081475649;-103760\
    57432779 -51 18014465081475648;18664488035563 -51 18014465081475264;-2992220548873 -51 180\
    14465081475201;-5769753843581 -51 18014465081475200;-1886655950557 -50 18014465081475145;3\
    9159630314153 -51 18014465081475138;2058973674641 -49 18014465081475137;228268611339 -43 1\
    8014465081475136"
theorem prefixPageLength : rows.length = 357 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 3796).take 209) =
      ((EN.Certificate.ReplayResidualRows.Block331UpperMerge07Part0000Slice007.rows).drop
        212).take 209 := by
  have h := PrefixCheckMain.one 212 209 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.leftWindowLength7 (by decide)
  exact PrefixCheckMain.finish h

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
private theorem rightWindowLength16 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.windowLength
private theorem rightWindowLength17 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.windowLength
private theorem rightWindowLength18 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.windowLength
private theorem rightWindowLength19 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.windowLength
private theorem rightWindowLength20 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.windowLength
private theorem rightWindowLength21 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.windowLength
private theorem rightWindowLength22 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.windowLength
private theorem rightWindowLength23 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.windowLength
private theorem rightWindowLength24 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.windowLength
private theorem rightWindowLength25 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.windowLength
private theorem rightWindowLength26 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.windowLength
private theorem rightWindowLength27 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.windowLength
private theorem rightWindowLength28 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.windowLength
private theorem rightWindowLength29 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.windowLength
private theorem rightWindowLength30 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.windowLength
private theorem rightWindowLength31 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.windowLength
private theorem rightWindowLength32 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.windowLength
private theorem rightWindowLength33 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.windowLength
private theorem rightWindowLength34 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.windowLength
private theorem rightWindowLength35 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.windowLength
private theorem rightWindowLength36 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.windowLength
private theorem rightWindowLength37 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.windowLength
private theorem rightWindowLength38 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.windowLength
private theorem rightWindowLength39 :
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows.length = 162
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 19882).take 248) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows).drop
        426).take 248 := by
  have h := PrefixCheckMain.two 426 248 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength13)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength14)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength15)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength16)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength17)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength18)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength19)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength20)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength21)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength22)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength23)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength24)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength25)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength26)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength27)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength28)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength29)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength30)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength31)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength32)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength33)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength34)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength35)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength36)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength37)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength38
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rightWindowLength39 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 457
    (certificateNumeral% "174589482225421330869509198111967354308420651870091533417555539153649\
    45921094205109404550031037589210579686332912043965685060956218325152084342661081600")
    ((EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 3796).take 209)
      ((EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 19882).take 248) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.windowLength

theorem checked : ReplayPlan000325.merge 512 0
    (EN.Certificate.ReplayResidualRows.BlockSource337.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.windowLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength8 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice008.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.leftWindowLength8 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength9 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice009.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.leftWindowLength9 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength10 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice010.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.leftWindowLength10 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength11 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice011.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.leftWindowLength11 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength12 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice012.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.leftWindowLength12 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.windowLength

-- Residual merge page-window format v2
private theorem leftWindowLength13 :
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.windowLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice013.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.leftWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.leftWindowLength7)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.leftWindowLength8)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.leftWindowLength9)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.leftWindowLength10)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.leftWindowLength11)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.leftWindowLength12)
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.leftWindowLength13 (by decide))
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice014.rows)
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
    ((EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013
end
end
