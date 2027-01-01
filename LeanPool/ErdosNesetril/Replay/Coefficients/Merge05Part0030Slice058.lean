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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataPage048

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge05Part0030Slice058 -/
section
/- ENReplay.Coefficients.Merge05Part0030Slice058 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice058



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 29602).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows).drop 418).take 511 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 418 511 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15563).take 104) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 203).take 104 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 203 104
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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

theorem checked : mergeCollected replayPatternDescending 615
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 29602).take 511)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15563).take 104) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice058
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice059



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 30113).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows).drop 417).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 417 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15667).take 55) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 307).take 55 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 307 55 (PrefixCheckMain.add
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

theorem checked : mergeCollected replayPatternDescending 567
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 30113).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15667).take 55) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice059
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice060



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 30625).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows).drop 417).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 417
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15722).take 31) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 362).take 31 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 362 31 (PrefixCheckMain.add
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

theorem checked : mergeCollected replayPatternDescending 543
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 30625).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15722).take 31) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice060
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice061



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 31137).take 503) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows).drop 417).take 503 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 417 503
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15753).take 41) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows).drop 393).take 41 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 393 41 (PrefixCheckMain.add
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

theorem checked : mergeCollected replayPatternDescending 544
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 31137).take 503)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15753).take 41) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice061
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice062



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 31640).take 464) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows).drop 408).take 464 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 408 464 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15794).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows).drop 434).take 506 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 434 506 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 970
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 31640).take 464)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 15794).take 506) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice062
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice063



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 32104).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows).drop 360).take 511 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 360 511 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 16300).take 501) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows).drop 428).take 501 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 428 501 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1012
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 32104).take 511)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 16300).take 501) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice063
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice064



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 32615).take 510) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows).drop 359).take 510 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 359
    510 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 16801).take 176) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows).drop 417).take 176 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 417
    176 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 686
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 32615).take 510)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 16801).take 176) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice064
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice065



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 33125).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 357 512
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 16977).take 454) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows).drop 81).take 454 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 81 454 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 966
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 33125).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 16977).take 454) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice065
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice066



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 33637).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 357 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 17431).take 287) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows).drop 23).take 287 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 23 287 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 799
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 33637).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 17431).take 287) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice066
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice067



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 34149).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 357 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 17718).take 158) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows).drop 310).take 158 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 310 158
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 670
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 34149).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 17718).take 158) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice067
end
end

/- ENReplay.Coefficients.Merge05Part0030Slice068 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice068



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 34661).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 357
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 34661).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice068
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice069



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 35173).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 357 512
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 17876).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows).drop 468).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 468 321 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 833
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 35173).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 17876).take 321) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice069
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice070



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 35685).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 357 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18197).take 399) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows).drop 277).take 399 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 277 399 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 911
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 35685).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18197).take 399) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice070
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice071



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 36197).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 357 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18596).take 176) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows).drop 164).take 176 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 164 176 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 688
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 36197).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18596).take 176) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice071
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice072



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 36709).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 357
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18772).take 52) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows).drop 340).take 52 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 340 52 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 564
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 36709).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18772).take 52) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice072
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice073



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 37221).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 357 512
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 37221).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice073
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice074



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 37733).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 357 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18824).take 216) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows).drop 392).take 216 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 392 216
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 728
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 37733).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 18824).take 216) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice074
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice075



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 38245).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows).drop 357).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 357 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19040).take 188) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows).drop 96).take 188 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 96 188
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 700
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 38245).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19040).take 188) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice075
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice076



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 38757).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows).drop 357).take 511 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 357
    511 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19228).take 73) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows).drop 284).take 73 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 284 73
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 584
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 38757).take 511)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19228).take 73) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice076
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice077



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 39268).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 356 512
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19301).take 61) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows).drop 357).take 61 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 357 61
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 573
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 39268).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19301).take 61) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice077
end
end

/- ENReplay.Coefficients.Merge05Part0030Slice078 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice078



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 39780).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 356 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 39780).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice078
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 40292).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 356 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength (by decide))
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

private theorem rightWindowLength38 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19362).take 164) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows).drop 418).take 164 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 418 164 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.rightWindowLength38 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 676
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 40292).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19362).take 164) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice080



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 40804).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 356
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 40804).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice080
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice081



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 41316).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 356 512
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 41316).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice081
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice082



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 41828).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 356 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 41828).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice082
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice083



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 42340).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows).drop 356).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 356 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 42340).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice083
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice084



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 42852).take 507) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows).drop 356).take 507 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 356
    507 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19526).take 57) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows).drop 70).take 57 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 70 57 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.rightWindowLength38 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 564
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 42852).take 507)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19526).take 57) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice084
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 43359).take 483) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows).drop 351).take 483 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 351 483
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength39 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows.length = 71 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19583).take 456) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows).drop 127).take 456 := by
  have h := PrefixCheckMain.two 127 456 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.rightWindowLength38
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085.rightWindowLength39 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 939
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 43359).take 483)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.drop 19583).take 456) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice086



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 43842).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows).drop 322).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 322 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 43842).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice086
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice087



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 44354).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows).drop 322).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 322 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 44354).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice087
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice088



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 44866).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows).drop 322).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 322 512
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 44866).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice088
end
end
end

/- ENReplay.Coefficients.Merge05Part0030Slice089 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows

-- Residual merge page-window format v1
private theorem leftWindowLength89 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 45378).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows).drop 322).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 322 512 (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.leftWindowLength89 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 45378).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows

-- Residual merge page-window format v1
private theorem leftWindowLength90 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows.length = 341 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 45890).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows).drop 322).take 512 := by
  have h := PrefixCheckMain.two 322 512 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.leftWindowLength89
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090.leftWindowLength90 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 45890).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030Slice091



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 46402).take 19) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows).drop 322).take 19 := by
  have h := PrefixCheckMain.one 322 19 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.leftWindowLength89)
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090.leftWindowLength90 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 19
    ((EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.drop 46402).take 19) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge05Part0030Slice091
end
end
