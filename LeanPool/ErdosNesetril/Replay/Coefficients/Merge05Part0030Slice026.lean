/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge04Part0060
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0487Slice057
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataPage048

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge05Part0030Slice026 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 13218).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 9936).take 445) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.rows).drop 208).take 445 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 208 445 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 957
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 13218).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 9936).take 445) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 13730).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10381).take 297) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.rows).drop 141).take 297 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 141 297 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 809
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 13730).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10381).take 297) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 14242).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10678).take 102) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows).drop 438).take 102 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 438
    102 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 614
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 14242).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10678).take 102) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 14754).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10780).take 185) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows).drop 28).take 185 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 28
    185 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 697
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 14754).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10780).take 185) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 15266).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10965).take 82) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows).drop 213).take 82 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 213
    82 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 594
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 15266).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 10965).take 82) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 15778).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11047).take 363) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows).drop 295).take 363 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 295 363
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 875
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 15778).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11047).take 363) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice032



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 16290).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11410).take 306) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows).drop 146).take 306 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 146 306
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 818
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 16290).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11410).take 306) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice033



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 16802).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11716).take 275) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows).drop 452).take 275 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 452 275 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 787
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 16802).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11716).take 275) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice034



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 17314).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11991).take 224) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows).drop 215).take 224 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 215 224 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 736
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 17314).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 11991).take 224) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice035



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 17826).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12215).take 223) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows).drop 439).take 223 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 439 223 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 735
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 17826).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12215).take 223) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice036



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 18338).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12438).take 214) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows).drop 150).take 214 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 150 214 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 726
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 18338).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12438).take 214) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice036
end
end

/- ENReplay.Coefficients.Merge05Part0030Slice037 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice037



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 18850).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12652).take 164) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows).drop 364).take 164 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 364
    164 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 676
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 18850).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12652).take 164) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice038



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 19362).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12816).take 102) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows).drop 16).take 102 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 16
    102 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 614
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 19362).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12816).take 102) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice039



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 19874).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 19874).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice040



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 20386).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12918).take 266) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows).drop 118).take 266 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 118
    266 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 778
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 20386).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 12918).take 266) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice040
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice041



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 20898).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13184).take 257) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows).drop 384).take 257 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 384 257
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 769
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 20898).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13184).take 257) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice041
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice042



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 21410).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13441).take 108) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows).drop 129).take 108 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 129 108
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 620
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 21410).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13441).take 108) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice042
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice043



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 21922).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13549).take 96) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows).drop 237).take 96 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 237 96 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 608
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 21922).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13549).take 96) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice043
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice044



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 22434).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13645).take 57) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows).drop 333).take 57 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 333 57 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 569
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 22434).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13645).take 57) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice044
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice045



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 22946).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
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
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13702).take 67) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows).drop 390).take 67 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 390 67 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 579
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 22946).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13702).take 67) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice045
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice046



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 23458).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13769).take 205) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows).drop 457).take 205 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 457 205 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 717
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 23458).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13769).take 205) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice046
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice047



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 23970).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13974).take 171) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows).drop 150).take 171 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 150 171 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 683
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 23970).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 13974).take 171) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice047
end
end

/- ENReplay.Coefficients.Merge05Part0030Slice048 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice048



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 24482).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14145).take 236) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows).drop 321).take 236 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 321 236 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 748
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 24482).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14145).take 236) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice048
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice049



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 24994).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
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
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14381).take 167) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows).drop 45).take 167 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 45 167 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 679
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 24994).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14381).take 167) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice049
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice050



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 25506).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14548).take 37) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows).drop 212).take 37 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 212 37 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 549
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 25506).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14548).take 37) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice050
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice051



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 26018).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14585).take 264) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows).drop 249).take 264 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 249
    264 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 776
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 26018).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14585).take 264) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice051
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice052



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 26530).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14849).take 234) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows).drop 1).take 234 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 1 234
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 746
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 26530).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 14849).take 234) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice052
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice053



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 27042).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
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
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15083).take 86) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows).drop 235).take 86 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 235
    86 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 598
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 27042).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15083).take 86) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice053
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice054



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 27554).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15169).take 187) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows).drop 321).take 187 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 321
    187 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 699
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 27554).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15169).take 187) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice054
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice055



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 28066).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 418 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15356).take 85) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 508).take 85 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 508 85 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 597
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 28066).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15356).take 85) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice055
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice056



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 28578).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15441).take 69) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 81).take 69 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 81 69 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 581
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 28578).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15441).take 69) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice056
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice057



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 29090).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows).drop 418).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 512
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
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15510).take 53) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 150).take 53 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 150 53 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 565
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 29090).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15510).take 53) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice057
end
end
