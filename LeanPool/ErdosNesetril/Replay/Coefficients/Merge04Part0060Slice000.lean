/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0058Slice028
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge03Part0121
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge04Part0060Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice000.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice000.prefixPageLength

theorem checked : mergeCollected replayPatternDescending 512
    [] (EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice001.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice001.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice002.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice002.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 3584).take 512) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-948039640391 -52 384810182;147553811\
    37893 -51 384810153;-20994122690297 -51 384810150;592244755825 -46 384810149;-144994728032\
    59 -51 384809997;-3721460875703 -48 384809995;7022182079181 -50 384809993;29755195571999 -\
    51 384809990;-667671936041 -45 384809989;43532415190963 -51 384809985;12542532313001 -50 3\
    84809984;48768683727825 -52 384802386;-3801537643473 -50 384802066;-43888459555243 -51 384\
    802061;66112518523439 -51 384802060;25296016745163 -50 384802057;53115990337277 -51 384802\
    056;14002852099489 -51 384802002;-14575690001431 -51 384801999;21807103700767 -51 38480199\
    2;2503437166501 -51 384801991;80216760102051 -52 384801990;-3945642092487 -51 384801970;-5\
    767459106117 -49 384801960;3103762696201 -49 384801958;28543880214125 -51 384801957;-11024\
    966282633 -51 384801810;5729812454567 -48 384801804;-10157280825459 -51 384801803;17326438\
    711051 -50 384801800;-17890180453545 -50 384801798;-7411639072585 -50 384801797;1334873337\
    20125 -52 384801793;66611769826329 -51 384801792;18315744376787 -51 384798192;390903237294\
    9 -50 384798191;-22224324538807 -49 384797938;40543762174615 -51 384797935;-8278494648764\
    9 -51 384797932;1748088962653 -51 384797931;301912534675697 -52 384797928;30422595248471 -\
    50 384797927;615224591493 -47 384797903;-25989998870925 -51 384797895;8251931316931 -51 38\
    4797894;-3123885691273 -50 384797871;36779504324547 -51 384797863;-8057713415167 -51 38479\
    7862;15736600338843 -51 384797861;315278570105 -49 384797711;-1845717753737 -47 384797707;\
    55286054227605 -51 384797703;7583219633777 -49 384797702;11537391904601 -49 384797701;1339\
    0828935979 -51 384797697;33027090842663 -51 384797696;-3821639844245 -51 384796018;1081934\
    80317695 -52 384796012;3203562813893 -47 384796011;1593575595467 -51 384795855;-6372366326\
    223 -50 384795851;-38546457017319 -51 384795847;110714387311573 -52 384795846;-12562571503\
    695 -51 384795819;14175521731929 -50 384795814;31916222603471 -51 384795813;-70811786407 -\
    44 384795659;1197260628393 -48 384795654;6767636842449 -50 384795653;23976077143113 -50 38\
    4795648;-22188527611975 -50 268434537;58117144638277 -51 268434536;12941415541187 -51 2684\
    34532;210038666466995 -52 268434531;-63800872233727 -51 268434444;-738479718059 -50 268434\
    443;-21916970496583 -50 268434435;105404896735769 -52 268434433;15876757395417 -51 2684344\
    32;23009007541145 -50 266337680;28737401650393 -50 266337679;-3165917089021 -48 266337677;\
    200564918563341 -52 266337676;-1846106904481 -50 266337389;24696457923999 -50 266337388;-2\
    3336086751405 -51 266337385;128016554717561 -52 266337384;-55099783508505 -51 266337380;18\
    4494245355677 -52 266337379;-88476405586993 -51 266337327;-23922587036193 -49 266337324;17\
    102639247917 -51 266337320;-13344657330507 -51 266337319;2493234530665 -48 266337318;25784\
    238365191 -51 266337315;117893015862227 -52 266337314;1187135630019 -51 266337313;-2794164\
    7506895 -51 266337292;-4462258863465 -48 266337283;-13092660880811 -51 266337281;158767573\
    95417 -51 266337280;-7215923856817 -49 266336365;-5705238172329 -50 266336364;305942881340\
    61 -51 266336361;96222972280931 -52 266336360;2785688424489 -51 266336356;212809623319307 \
    -52 266336355;16092138857387 -49 266336296;-4961276430381 -50 266336295;-27367669624465 -5\
    0 266336291;4487292816877 -49 266336290;5810115150527 -51 266336289;3480468523429 -47 2662\
    06704;310740448809447 -52 266206703;-7653227520615 -51 266206480;63012512261889 -51 266206\
    479;349956815665 -46 266206477;175089746677523 -52 266206476;10147914953405 -50 266206473;\
    17491867766817 -50 266206472;25191776049907 -50 266206415;865905296075 -50 266206408;-6084\
    90553481 -47 266206406;-69181216503813 -51 266206320;-33872731637697 -51 266206319;4790404\
    759415 -49 266206313;-11284486258881 -49 266206312;-21262564495051 -51 266206310;-30412094\
    262809 -50 266206308;156907174723635 -52 266206307;-11349757702149 -51 266206287;-75805111\
    4305 -50 266206280;-3082901190501 -50 266206278;3726381596821 -48 266206275;6785892147641\
    5 -52 266206274;-39395383096127 -51 266206223;-90875127609169 -51 266206220;-299411313951\
    7 -49 266206216;-1545440818017 -49 266206214;-1356238491567 -47 266206211;3425237857873 -5\
    1 266206210;25302887833601 -52 266206209;1187135630019 -51 266206208;53752868927271 -50 26\
    6204560;-26560869308403 -50 266204559;227342496506661 -52 266204557;182729840835965 -52 26\
    6204556;5130441137447 -48 266204272;-5961783801457 -49 266204271;32386446871 -39 266204269\
    \x3b-5798310392371 -50 266204268;-22560579639105 -49 266204265;-82567400947469 -51 2662042\
    64;91915729155551 -52 266204260;534611634503 -45 266204259;-59773481765873 -51 266204239;-\
    18414581529527 -51 266204236;41361887177503 -51 266204232;14933055584605 -51 266204230;-89\
    94713780825 -50 266204227;39237315962775 -51 266204226;-33094491227387 -51 266204172;34426\
    256255827 -51 266204163;5880289304131 -50 266204162;19733857488771 -51 266204160;-12736437\
    22379 -47 266203248;119919754304311 -51 266203247;-2280665692493 -46 266203241;10929057781\
    809 -51 266203240;73773649383245 -52 266203236;410973444987487 -52 266203235;853313483876\
    5 -51 266203208;655545340005 -47 266203206;29243565404853 -51 266203203;12684250525123 -5\
    0 266203202;97132638241091 -52 266202608;77661380001377 -50 266202607;17398077166845 -49 2\
    66202224;10525947178809 -48 266202223;1609730776399 -47 266202217;177993291828725 -51 2662\
    02216;1552834133919 -45 266202212;268762651880727 -52 266202211;5065322365859 -51 26620212\
    7;3141341217369 -50 266202124;-22532434613991 -51 266202115;15104046622445 -51 266202113;1\
    2106424987769 -49 266202112;41302441875017008511 -72 266140941;341677887615548999241 -72 2\
    66140937;1599381170489291227941 -75 266140936;360388366539205581223 -75 266140684;48074201\
    850950620297 -73 266140680;-25808871541141 -51 266140675;60284587232659 -52 266140673;3128\
    8814663921 -49 266140672;3299736704335 -51 134217200;15903499115955 -50 134217199;81450448\
    47693 -50 134216879;-9576648967213 -51 134216874;15429682342313 -50 134216869;127101824342\
    45 -51 134216816;29648831099285 -51 134216815;-17823948726335 -51 134216810;1777789156073 \
    -51 134216809;1688450386845 -52 134216808;35457034550851 -51 134216805;-9155487009763 -49 \
    134216804;8793127274401 -49 134216803;15546963490433 -50 134216783;-10474422936321 -51 134\
    216778;-21405932252481 -51 134216776;62217052885877 -52 134216775;2813943804205 -49 134216\
    773;-26044331786089 -51 134216771;19813875729603 -51 134216770;-26681290605209 -50 1342167\
    19;-23611205617119 -51 134216718;5202946451641 -50 134216716;6120385504011 -51 134216715;7\
    556355619101 -51 134216709;-5862023567707 -50 134216707;561863791875 -45 134216706;1845504\
    3125043 -52 134216705;-16734693934475 -51 134216704;6145501289697 -49 134151664;1149481278\
    9533 -49 134151663;1593207945737 -48 134151503;18536171434067 -51 134151502;-1871637884053\
    7 -51 134151498;-73960211022003 -51 134151440;-37494043176377 -50 134151439;-9995945606150\
    1 -51 134151438;33025632239511 -51 134151437;-51581903295375 -52 134151436;-2496219653644\
    9 -50 134151434;17793280855741 -51 134151433;56154991271917 -51 134151432;-45755711113633 \
    -51 134151407;-1044484536927 -49 134151406;-102010459874661 -51 134151404;-32415312485529 \
    -52 134151403;-19691523189171 -51 134151402;-75398480043871 -50 134151400;-22347113234299 \
    -51 134151399;-10414041631969 -51 134151343;22463743461017 -51 134151338;-10604549401229 -\
    49 134151336;5503176891443 -49 134151335;-35544809491457 -51 134151333;5269247410681 -51 1\
    34151280;-3422515161889 -49 134151279;1342375938693 -46 134151274;23321654729091 -51 13415\
    1273;10662283873339 -50 134151272;-1737464509963 -49 134151271;-6446335541919 -49 13415126\
    9;14070356931883 -50 134151268;16937507436869 -51 134151267;37159685889739 -51 134151247;1\
    0044060443597 -51 134151242;40047643091649 -51 134151240;7322524883971 -51 134151239;52444\
    98435161 -51 134151237;-20364270952361 -51 134151235;19813875729603 -51 134151234;-1292344\
    249499 -51 134151183;-22930779402431 -51 134151182;19348379985507 -51 134151180;5342451154\
    523 -51 134151179;15457323959647 -49 134151178;-33661901779187 -51 134151176;-499637625249\
    17 -51 134151175;-14876256451591 -50 134151173;-2482951401217 -48 134151171;-890481298035\
    9 -50 134151170;-29838801831369 -52 134151169;4413381543413 -49 134151168;29911381065211 -\
    50 134149616;173052613863523 -52 134149615;-31812502436513 -49 134149583;21852356812181 -5\
    0 134149582;30857157932749 -51 134149520;-16848570123273 -50 134149519;-12373670928253 -5\
    0 134149518;-22809980368355 -52 134149517;-2187615148659 -52 134149516;-14300346210013 -4\
    9 134149487;-15743717833531 -51 134149486;-52434883383283 -50 134149484;101522352297563 -5\
    2 134149483;-8250434524023 -48 134149295;2918634439257 -49 134149294;-1293026642829 -45 13\
    4149292;20364137169027 -51 134149291;14412977505807 -50 134149290;31435093865419 -50 13414\
    9285;-9150756448811 -50 134149232;1397180068343 -50 134149231;-542692757877 -45 134149230;\
    -15822555396785 -49 134149229;18117879368139 -48 134149228;-60432438065363 -49 134149227;-\
    151283107801899 -51 134149226;-41214282585837 -50 134149225;86997106577275 -52 134149224;-\
    14596825406775 -49 134149221;83908139060677 -52 134149220;37160673907879 -49 134149219;-12\
    053399408627 -51 134149199;-8543411597 -49 134149198;10289037841555 -49 134149196;-6252722\
    783377 -49 134149195;-7069789740687 -51 134149194;57805971765301 -50 134149192;18435113228\
    633 -50 134149191;-34529785708791 -51 134149189;87130806257439 -51 134149187;4968854445226\
    1 -50 134149186;4260366612281 -50 134149135;63804676130983 -51 134149134;29734007369541 -5\
    1 134149132;8420515345999 -49 134149131;39433341114525 -51 134149125;2541975963539 -47 134\
    149123;57930972438113 -51 134149122;45950268248099 -52 134149120;12331587343085 -51 134148\
    592;68011124739475 -52 134148591;419925540479502698785 -73 134148271;41247167881500141935\
    7 -75 134148266;1520591454755696725621 -74 134148261;-44710861297158696709 -73 134148208;-\
    453513790257548268739 -74 134148207;7726665385672060119351 -75 134148202;-8126729615564340\
    2647 -74 134148201;843752841689518095729 -73 134148200;-22925046243672218793 -75 134148197\
    \x3b460315042974631110907 -74 134148196;-148858475550487814263 -73 134148195;3605200617731\
    1 -50 134148175;1559061938938165095753 -75 134148170;68719429188463400237 -72 134148168;-5\
    483304777783 -51 134148167;116494988894211779965 -72 134148165;-905874028921994037355 -74 \
    134148163;196412947153505 -52 134148162;-28945832601579 -51 132120048;25793838696351 -50 1\
    32120047;-6358477937379 -50 132120015;8975940500471 -51 132120014;3861621362823 -51 132119\
    952;4547652047237 -51 132119951;17365946886725 -51 132119950;506550077749 -45 132119949;10\
    846821421705 -49 132119948;-103126882682663 -51 132119727;-6724831766547 -51 132119726;-11\
    289383327145 -48 132119724;8423379576163 -51 132119722;28171838163893 -51 132119717;-27430\
    84389373 -47 132119664;-12738831207187 -51 132119663;816228381797 -50 132119662;7075752827\
    203 -49 132119661;-1929640303873 -50 132119660;11260120689933 -49 132119658;3271746409799\
    1 -51 132119657;17820980053949 -51 132119656;-29530202964127 -51 132119653;-5242436598650\
    5 -50 132119652;18584211729081 -49 132119651;17479629844039 -51 132119631;10682617725775 -\
    51 132119630;49679375763249 -51 132119628;-2724478352195 -47 132119626;10160710978215 -50 \
    132119624;951156304275 -50 132119623;19946997045001 -50 132119621;4792353996441 -51 132119\
    619;-4091877012935 -50 132119618;37372208006371 -51 132119599;70279018244991 -51 132119598\
    \x3b-12330820911185 -51 132119596;46004210564615 -51 132119594;17369490005721 -49 13211959\
    2;46207346837655 -51 132119591;3932716609157 -48 132119590;-8646640195557 -51 132119589;-6\
    327961222707 -51 132119587;-2368137884965 -50 132119586;38051201771295 -51 132119585;-5383\
    424912789 -50 132119567;239197902205 -48 132119566;19383758435985 -50 132119564;-330659036\
    72703 -51 132119557;-32596960939213 -51 132119555;6734996240483 -50 132119554;-12732934002\
    41 -48 132119553;-16734693934475 -51 132119552;98497893849855 -52 132119024;5849937747143\
    1 -51 132119023;-127858767531985 -51 132118991;12470786600051 -49 132118990;1076225348940\
    7 -49 132118928;-32627973910317 -50 132118927;-9830717680231 -50 132118926;18729750590479 \
    -49 132118925;377898904073 -47 132118924;-109840888773379 -51 132118703;30500281286603 -5\
    1 132118702;11524927099905 -51 132118700;-334599498041 -49 132118698;57130409725971 -50 13\
    2118693;-8539304612119 -47 132118640;-37492391598383 -51 132118639;-32954012406083 -49 132\
    118638;-121577220297 -45 132118637;-2271126114341 -48 132118636;10063841818225 -51 1321186\
    34;-3954264734705 -51 132118633;24711769753343 -50 132118632;-10742821284237 -49 132118629\
    \x3b5895842780947 -48 132118628;10991185934035 -51 132118627;9160872163789 -51 132118607;4\
    1023340495181 -51 132118606;-14068871814435 -51 132118604;71485690653 -49 132118602;386696\
    4677701 -49 132118600;5565423442133 -49 132118599;74559075503911 -51 132118597;-5258439257\
    651 -50 132118595;59782126373237 -51 132118594;43777970250057 -51 132118575;6506061213899 \
    -51 132118574;-14933548909407 -51 132118572;-1416822182381 -48 132118570;-33494396262301 -\
    51 132118568;32705798039255 -50 132118567;29379120518867 -51 132118566;-14978174049989 -5\
    1 132118565;2069818615659 -50 132118563;-10421898777219 -51 132118562;6463711096857 -48 13\
    2118561;197673376604129 -52 132054512;19287739893409 -51 132054511;-71634321176219 -50 132\
    054479;6226494186461 -47 132054478;-183550745990145 -51 132054416;-12404820475925 -49 1320\
    54415;-16011306881721 -50 132054414;228690317807269 -52 132054413;332407551757 -51 1320544\
    12;-50413500992709 -50 132054351;-11007948704871 -48 132054350;-117259210898251 -51 132054\
    348;97062924446619 -52 132054346;12079373719115 -51 132054288;-14948737657655 -48 13205428\
    7;88237162744431 -51 132054286;129758210199783 -51 132054285;-37738075045777 -51 132054284\
    \x3b-66917696180017 -51 132054282;110179397562375 -52 132054281;39786038873547 -50 1320542\
    80;30513412752103 -49 132054255;58958327242617 -51 132054254;-98715444404151 -51 132054252\
    \x3b-55801793212889 -51 132054250;-23546201347477 -49 132054248;106531722258939 -52 132054\
    247;53583288525587 -51 132054191;-23848010528783 -51 132054190;34807039277139 -51 13205418\
    8;4095965419113 -48 132054186;1837847747667 -51 132054184;15512899767531 -49 132054183;918\
    491310683 -52 132054181;-20917994003209 -49 132054128;-51442010100361 -51 132054127;-38898\
    00770601 -47 132054126;76374912548627 -51 132054125;-29723027484347 -51 132054124;54453278\
    338247 -49 132054122;65771978672027 -51 132054121;8632168810007 -50 132054120;170047473792\
    95 -49 132054119;-96405081833989 -51 132054117;35330306364331 -52 132054116;-1780303645948\
    3 -51 132054115;-27578421940659 -51 132054095;80382589705771 -51 132054094;-2434463427999 \
    -48 132054092;-24092201294343 -50 132054090;23285792976027 -49 132054088;-13780478785379 -\
    51 132054087;-31187069633939 -51 132054085;3060371146237 -50 132054083;15091280956593 -50 \
    132054082;18114921965875 -50 132054063;20919319724091 -51 132054062;-91193534203607 -51 13\
    2054060;-12770790036623 -51 132054058;-18202863630237 -51 132054056;29335697706043 -50 132\
    054055;21248867843255 -51 132054053;3028470690657 -51 132054051;-23691253393175 -50 132054\
    050;2060612884907 -48 132054049;-65082437760495 -51 132054031;-47342884692245 -51 13205403\
    0"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 4096).take 412) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows).drop 0).take 412 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 412 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 854
    (EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.take 442)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 4096).take 412) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3733562016445 -48 132054028;536221707\
    93083 -51 132054026;-18499122627689 -50 132054024;-11762045461375 -49 132054023;-503902327\
    00455 -51 132054021;-33545280190731 -51 132054019;21577776180425 -51 132054018;-3984743539\
    7017 -51 132054017;28291875185591 -50 132054016;6240681515815 -48 132053488;7924847095741 \
    -48 132053487;-73672455503067 -50 132053455;124109903046265 -52 132053454;-14915415565620\
    7 -51 132053392;22584566259547 -51 132053391;7911318911471 -51 132053390;131910833687985 -\
    52 132053389;55572151032997 -51 132053388;22046284951513 -50 132053327;-819323278413 -45 1\
    32053326;-20669902197809 -50 132053324;86825696704605 -52 132053322;-138587952665849 -51 1\
    32053264;-20244386715313 -51 132053263;-44270952761957 -49 132053262;-30426755470555 -51 1\
    32053261;-27104531943801 -50 132053260;17503260964017 -48 132053258;25230249068921 -50 132\
    053257;53000797396743 -51 132053256;-51716715686541 -51 132053231;22389611174915 -49 13205\
    3230;-13929342004475 -49 132053228;8944602511895 -51 132053226;-3231764665275 -51 13205322\
    4;436589227201 -45 132053223;20442290321457 -50 132053167;-21437658449227 -51 132053166;29\
    012176176533 -50 132053164;-65630613268195 -51 132053162;-16144825747401 -48 132053160;533\
    15015632919 -51 132053159;33355890017521 -52 132053157;-2067957743461 -49 132053104;534448\
    93333247 -50 132053103;38651728981553 -51 132053102;24672914797881 -50 132053101;198543242\
    803303 -51 132053100;-46742452287805 -51 132053098;-123560763180843 -51 132053097;12708818\
    3897037 -51 132053096;-59201562488943 -51 132053095;-51168637078375 -51 132053093;-2103326\
    98669883 -52 132053092;14927145011637 -49 132053091;-62714757224889 -51 132053071;33433937\
    169311 -51 132053070;81898498225065 -51 132053068;-20117855863937 -50 132053066;3256291990\
    8719 -51 132053064;-8880715629723 -49 132053063;26188177503197 -50 132053061;6716509731556\
    7 -51 132053059;5838697385325 -48 132053058;130459801500523 -51 132053039;56398980854367 -\
    50 132053038;34404455902989 -50 132053036;14640915357799 -49 132053034;-64850181929841 -5\
    1 132053032;4898258916411 -48 132053031;-28913482799907 -50 132053029;7091771984139 -49 13\
    2053027;7306514707459 -51 132053026;11989045865859 -51 132053025;43095610124205 -51 132052\
    464;204040636803295 -52 132052463;-58776843991549 -49 132052431;-3588654514015 -52 1320524\
    30;-2029915014245 -51 132052368;-36121714527427 -49 132052367;47173844882471 -50 132052366\
    \x3b-30856169866567 -52 132052365;23099833614779 -51 132052364;-35772330683195 -48 1320521\
    43;-134350950860661 -51 132052142;71456428497799 -51 132052140;143779675660181 -52 1320521\
    38;72768576249505 -51 132052133;9476559880363 -50 132052080;9477732753127 -48 132052079;13\
    166180702967 -51 132052078;170968735178329 -51 132052077;147516137354091 -51 132052076;843\
    91704179689 -50 132052074;-74465456512841 -51 132052073;156534639893071 -51 132052072;7215\
    4578849737 -51 132052069;249868826482517 -52 132052068;9816234932879 -50 132052067;-130339\
    527810319 -51 132052047;-27795353688195 -49 132052046;81545544669865 -51 132052044;-853694\
    83225 -44 132052042;4256215723505 -47 132052040;-20566239186811 -52 132052039;-55418853483\
    379 -50 132052037;2449269494125 -48 132052035;226512329520489 -52 132052034;-1611496665254\
    9 -51 132051983;5865514523363 -50 132051982;43462063838981 -50 132051980;8932514888277 -5\
    1 132051973;-25771266535851 -51 132051971;-7314234452603 -50 132051970;-5451256604829 -51 \
    132051968;616623882938946777225 -73 132051406;3683422116327787398603 -75 132051118;1881534\
    443262933104623 -75 132051116;-109327632793675804841 -75 132051114;310764990729714470285 -\
    74 132051109;2600736019913155688987 -74 132051054;-40529869031405436161 -75 132051050;-163\
    5956658225795046555 -75 132051049;1369625417105005307957 -74 132051045;1190105355120104628\
    559 -75 132051044;-40905177394523402983 -74 132051043;5254207516489 -49 132051023;-2071747\
    03144681745537 -73 132051022;885028927918693062927 -74 132051020;-34297290666714501137 -7\
    0 132051018;-2958385323449315970491 -75 132051016;205344830572683 -52 132051015;2419014523\
    43134900401 -74 132051013;-283668753246307910871 -73 132051011;163550555639069 -52 1320510\
    10;93365275684351 -52 131988976;66455958444111 -51 131988975;6912749654823 -49 131988815;1\
    0059486423197 -51 131988814;133023690109303 -52 131988810;-56206793826703 -51 131988752;10\
    31726666141 -46 131988751;-40406912097475 -49 131988750;-56805722256477 -51 131988749;1865\
    5996716453 -50 131988748;-86860045225857 -51 131988746;317704061921961 -52 131988745;43157\
    206486381 -50 131988744;-34719847488183 -50 131988687;65877003621611 -51 131988682;-376521\
    63417269 -50 131988680;44194510481287 -51 131988678;374052533171 -44 131988655;42528447747\
    01 -50 131988650;-21940258926541 -49 131988648;20839045107789 -50 131988646;2482188833619\
    7 -50 131988645;-4272810858341 -49 131988592;50447798507805 -51 131988591;-2261677911687 -\
    48 131988586;19929863394825 -49 131988585;-4656683685185 -50 131988584;1379675452465 -48 1\
    31988582;-30635543881997 -51 131988581;27411074836749 -51 131988580;241987630995497 -52 13\
    1988579;2785156565041 -50 131988559;-72604964748153 -51 131988554;3504852727493 -48 131988\
    552;6835082905417 -49 131988550;6584164784729 -50 131988549;33646048781361 -51 131988547;1\
    02725371688985 -52 131988546;79321864507091 -51 131988495;-23458105021675 -50 131988494;99\
    23735892447 -51 131988492;83375680701801 -51 131988490;-81035263804745 -51 131988488;15278\
    311091391 -51 131988486;5801992693511 -50 131988485;-24481484947023 -51 131988483;-2157530\
    5305517 -51 131988482;2756443223811 -49 131988481;248721147785285 -52 131988480;1438876397\
    0505 -51 131986928;29996894378631 -50 131986927;-161193859499305 -51 131986895;30073894629\
    677 -51 131986894;-164611356005097 -51 131986832;7706634282775 -51 131986831;-189945834103\
    819 -51 131986830;15888054479827 -51 131986829;-45188905504547 -51 131986828;-104793402512\
    915 -51 131986767;-38638932453193 -50 131986766;36854804061937 -49 131986764;-292434689585\
    11 -52 131986762;-170600224890739 -51 131986704;-160861206936255 -51 131986703;-2810491149\
    08017 -51 131986702;9781706803857 -49 131986701;-46820753498455 -51 131986700;-17078112595\
    525 -49 131986698;172989225487879 -52 131986697;13614206659705 -49 131986696;8605374621971\
    3 -51 131986639;-100459497085769 -51 131986638;12483798090145 -50 131986636;9405750519667 \
    -50 131986634;-19303607408307 -51 131986632;20816652091173 -50 131986630;-176226675221125 \
    -51 131986607;-88300266169357 -51 131986606;-822927436393 -44 131986604;10150146977475 -5\
    0 131986602;20107938469725 -51 131986600;7421937171651 -51 131986598;112664436318959 -52 1\
    31986597;-268375021057 -42 131986544;-114039550152815 -51 131986543;-8337610328121 -51 131\
    986542;68825077811733 -51 131986541;-26353982159779 -51 131986540;-9820379614743 -48 13198\
    6538;-11314705371171 -49 131986537;-4894365666725 -51 131986536;-34488471816861 -51 131986\
    534;-220542030892505 -51 131986533;-124080796805849 -52 131986532;7666805756531 -51 131986\
    531;-65737662741447 -51 131986511;9820960365647 -51 131986510;-4198608713885 -51 131986508\
    \x3b-6646647526471 -47 131986506;-18548088515647 -49 131986504;18030707724033 -50 13198650\
    2;15066526611229 -51 131986501;23946928328761 -51 131986499;75543113139173 -52 131986498;3\
    39979064645 -49 131986447;-16152393030985 -49 131986446;14364469918777 -49 131986444;-5128\
    7494980201 -51 131986442;-8647930459077 -47 131986440;4562572409971 -50 131986438;57229980\
    57463 -50 131986437;-40421511485227 -51 131986435;-3640441320749 -50 131986434;21584457650\
    845 -52 131986432;-10823738948175 -51 131985904;19623535627105 -49 131985903;-260966164295\
    575 -51 131985743;38379492175681 -51 131985742;215739233096057 -52 131985738;-192551188727\
    253 -51 131985680;60715527422305 -50 131985679;10440776961393 -51 131985678;-3088643153830\
    3 -50 131985677;232307520214579 -52 131985676;25680011142179 -51 131985674;27165417887351\
    3 -52 131985673;-40857514239223 -51 131985672;31454944570825 -51 131985615;-7307849703965 \
    -49 131985610;28128019846401 -50 131985608;15289445838869 -51 131985606;-18173007089063 -5\
    0 131985583;-33897832729807 -49 131985578;-174671913377223 -51 131985576;38177618788859 -5\
    1 131985574;16794321399663 -52 131985573;-88901925637699 -51 131985520;-64927654115787 -5\
    0 131985519;-72769483848713 -50 131985514;8609327717855 -49 131985513;7713048077045 -49 13\
    1985512;-144049457860939 -51 131985510;15204554475441 -49 131985509;63185809102645 -52 131\
    985508;112391383821345 -52 131985507;-16401987926573 -48 131985487;-112914063785529 -51 13\
    1985482;-668691756499 -48 131985480;80364387373855 -51 131985478;-17054870617965 -50 13198\
    5477;10284741481367 -50 131985475;10367487253121 -51 131985474;398775290595 -45 131984880;\
    53853315777841 -50 131984879;219388823667095 -51 131984559;136382964450151 -51 131984554;2\
    0922561165309 -52 131984549;95261603038599 -50 131984496;90458534292551 -50 131984495;2827\
    69686844903 -51 131984490;39088500453183 -49 131984489;133439300589169 -52 131984488;-1764\
    939888499 -48 131984485;6776166431351 -48 131984484;179127315048719 -52 131984483;12055860\
    220311 -49 131984399;46469576085733 -51 131984398;34851387511643 -51 131984396;-3185374586\
    065 -51 131984389;-25586424636457 -50 131984387;2038503590493 -48 131984385;2817584763209\
    3 -51 131984384;-8793280374774278823775 -76 131923279;-925582813789693428751 -75 131923278\
    \x3b1620835677058256805727 -76 131923274;-3026001221428530853747 -76 131923214;-8310538384\
    782099916481 -77 131923213;-5110316074936677573827 -77 131923210;-7277698902182848066185 -\
    77 131923209;404571926452321926573 -77 131923208;6949158860861934882705 -77 131923023;-132\
    403669868533291087 -77 131923018;1083223718541603401683 -75 131923016;-300497805871 -47 13\
    1923013;65907979974367 -52 131923010;5281792328187401315799 -76 131922959;-488885511507331\
    871213 -73 131922958;-455134563020169410967 -77 131922956;1797144208925645354741 -76 13192\
    2954;-1103627358042769640343 -76 131922952;565706624969 -50 131922949;-717211880081 -49 13\
    1922947;13815547211859 -51 131922946;-10605032067315 -50 131922945;101293510411467 -52 131\
    922944;-16465614833171 -51 125828560;20448595763933 -50 125828558;7532707370101 -50 125828\
    496;-13282639018397 -51 125828495;3375310513767 -48 125828494;32068763678867 -52 125828492\
    \x3b977308057019 -47 125828462;1047927193905 -50 125828460;578110885081 -46 125828459;1994\
    91976929 -48 125828240;-12344048261469 -50 125828239;-7309170538911 -49 125828238;-4378575\
    2272975 -51 125828236;-32969392073973 -51 125828235;-31375972192165 -50 125828234;44032570\
    531449 -51 125828233;52948277637311 -51 125828229;-13754855927205 -51 125828228;-231760243\
    477 -50 125828206;222978771113 -48 125828204;3434478611369 -50 125828203;58363889339817 -5\
    1 125828201;70850007355175 -52 125828200;60558367298523 -51 125828196;-17382126741119 -51 \
    125828195;-79936150914517 -51 125828144;-33685464581423 -50 125828143;566760735639 -49 125\
    828142;110903963543 -43 125828140;17007666858655 -49 125828139;-9404464616611 -48 12582813\
    8;-39129615919767 -51 125828137;30573306944005 -51 125828136;-30513234663559 -51 125828135\
    \x3b29665780497003 -51 125828134;-11052482852617 -51 125828133;-6602567523185 -49 12582813\
    2;43444571716137 -51 125828131;2431078759517 -49 125828130;1022466161689 -50 125828129;-68\
    08791262429 -51 125828110;-7477785899463 -51 125828108;-2301035269415 -50 125828107;-71513\
    04046523 -51 125828100;31531717110467 -51 125828099;25604579514145 -51 125828097;-10475377\
    354003 -51 125828096;6503078900867 -51 125827536;-2366069999817 -51 125827534;-92466524689\
    07 -50 125827472;-37317894272643 -51 125827471;-191829540999 -48 125827470;79897689469771 \
    -52 125827468;-1976976611077 -50 125827438;-12912328513201 -51 125827436;11661663629571 -5\
    0 125827435;640249911297 -46 125827216;-4016805409105 -49 125827215;3890957216151 -50 1258\
    27214;14487837769511 -49 125827212;22360198724561 -51 125827211;586565952059 -50 125827210\
    \x3b71951049457087 -51 125827209;16770716219197 -51 125827205;58477650717901 -51 125827204\
    \x3b-97526699500489 -51 125827182;39021422875267 -50 125827180;-9098920894637 -51 12582717\
    9;-15132873861819 -49 125827177;-68268572062583 -52 125827176;-42832414071589 -51 12582717\
    2;7168282143937 -50 125827171;-2995029425995 -49 125827120;-27205739134149 -50 125827119;-\
    14206739403395 -48 125827118;-11545975754337 -50 125827116;-3073330071061 -48 125827115;17\
    20512969801 -48 125827114;-169792375209 -47 125827113;-146348911405917 -51 125827112;-1249\
    3059374597 -51 125827111;-727035861405 -47 125827110;-30909169407813 -51 125827109;-953142\
    99084751 -51 125827108;-27747419213961 -51 125827107;2549903553619 -51 125827106;-83825134\
    3419 -46 125827105;27749683282109 -50 125697552;6169483361561 -48 125697520;1032944217921\
    1 -48 125697519;21062100959519 -51 125697488;-6170400550953 -51 125697487;-106107368165 -4\
    5 125697486;-6459397583855 -49 125697424;2588014010561 -47 125697423;55414685181 -41 12569\
    7422;2717036177503 -49 125697420;-348077731341 -49 125697392;1634587461435 -48 125697391;-\
    2019756597327 -49 125697390;63745167429571 -51 125697388;5650321209305 -49 125697387;-2010\
    7040792575 -50 125697360;-24630359867089 -51 125697359;36348713759365 -50 125697358;236182\
    04205207 -50 125697356;4735098479063 -48 125697355;6347959945879 -51 125697354;14719382151\
    597 -50 125697328;23977170653405 -50 125697327;2187785250397 -48 125697326;-9287377299629 \
    -50 125697324;58639346653229 -51 125697323;-40888384994387 -51 125697322;19934629720433 -5\
    0 125697321;42294076929275 -51 125697296;-78093026183567 -51 125697295;-2965457026205 -49 \
    125697294;-20892941453763 -51 125697292;77346219475591 -51 125697291;10072398391637 -49 12\
    5697290;55926725725475 -51 125697289;-37584474692719 -51 125697288;42002900162173 -51 1256\
    97232;-3635412953649 -49 125697231;-13541494099201 -51 125697230;35868460313211 -51 125697\
    228;-4002750504887 -51 125697227;-14170720953957 -49 125697226;-12404555819807 -51 1256972\
    25;17349562679587 -51 125697224;103446586689 -49 125697222;-118718043151 -43 125697200;-34\
    984935244063 -50 125697199;-57788486441281 -51 125697198;-16838542442139 -51 125697196;-63\
    06313386575 -49 125697195;-653447346337 -48 125697194;-7480928330829 -50 125697193;-733874\
    5903553 -51 125697192;-10117185625555 -48 125697190;-46481850741281 -51 125697189;-3578925\
    31683 -51 125697168;-28096212443729 -50 125697167;25133761183975 -51 125697166;-2898713751\
    8369 -51 125697164;-3646855965473 -47 125697163;45525719301131 -51 125697162;-188028153658\
    5 -49 125697161;3006525413129 -49 125697160;43774015105291 -51 125697158;-2101260936335 -4\
    8 125697157;-4057544611331 -49 125697156;12003308496021 -50 125697136;-58829484601995 -51 \
    125697135;-38373067562997 -51 125697134;702071846221 -50 125697132;19285948858247 -50 1256\
    97131;32821137238667 -50 125697130;-786639775735 -45 125697129;-1858151589561 -49 12569712\
    8;-18567100307413 -51 125697126;23969480590277 -51 125697125;-103946274807 -48 125697124;4\
    91346826345 -47 125697123;-8042693517233 -50 125697104;-29611789204211 -51 125697103;-1018\
    1062985455 -51 125697102;54025850896395 -50 125697100;-3292672616313 -51 125697099;3994697\
    5127403 -51 125697098;-6867316441899 -50 125697097;-40079114963575 -51 125697096;271232043\
    1817 -50 125697094;37883791735137 -51 125697093;-9622158609767 -50 125697092;-638946871755\
    5 -47 125697091;-17551640842255 -51 125697090;-26986568492057 -51 125697072;621813809561 -\
    49 125697071;-13987014287719 -49 125697070;20831069558235 -51 125697068"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 4508).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows).drop 412).take 506 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 412 506 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1018
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 442).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 4508).take 506) = rows := by
  rw [rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9132136661097 -49 125697067;-7609093\
    526811 -49 125697066;-1685784848173 -51 125697065;-2028608539985 -50 125697064;-4658944532\
    581 -50 125697062;-7918480486219 -50 125697061;-20236053931009 -51 125697060;4013715102021\
    9 -51 125697059;-3647218143721 -49 125697058;-15005402661065 -51 125697057;33302689657949 \
    -51 125697040;-78300568616431 -51 125697039;-3392882668431 -48 125697038;-14972782307189 -\
    50 125697036;-5356501124389 -50 125697035;42157634334219 -50 125697034;51808891617053 -51 \
    125697033;-51298007849931 -51 125697032;12553275210653 -50 125697030;-44198586694097 -51 1\
    25697029;-38636904018531 -50 125697028;22375111113889 -49 125697027;5404768938263 -48 1256\
    97026;16824699940625 -49 125697025;-4932052356471 -49 125697024;51061315142695 -51 1256965\
    28;14563436432577 -48 125696496;101015868766403 -51 125696495;-26260602769747 -49 12569646\
    4;-37530396997147 -51 125696463;5689435475117 -49 125696462;12574049339765 -50 125696400;7\
    5936516528511 -51 125696399;16822077713305 -51 125696398;39455616652549 -50 125696396;3311\
    00976093 -43 125696368;55299293289077 -51 125696367;-5524395197603 -49 125696366;-13413666\
    10599 -51 125696364;-31629518984559 -51 125696363;-18174482609025 -48 125696336;-886298899\
    86953 -50 125696335;-15138268772159 -49 125696334;-143201174406759 -51 125696332;143241964\
    07 -48 125696331;94597559712265 -50 125696330;-6143310093373 -51 125696304;-1497172276886\
    1 -47 125696303;-12894970488957 -50 125696302;-75900059543623 -51 125696300;-205462687527\
    1 -51 125696299;-101332199357697 -51 125696298;4777430391589 -51 125696297;2214809501789 -\
    47 125696272;-3732627817241 -48 125696271;-104725887727993 -51 125696270;2434153718309 -4\
    6 125696268;-816523048417 -51 125696267;-63473973848977 -51 125696266;-11291575442685 -51 \
    125696265;5852953651991 -48 125696264;97283753461423 -51 125696208;292703727047 -49 125696\
    207;-52735874005617 -51 125696206;-37005784067299 -50 125696204;-101096129491665 -51 12569\
    6203;-141604855484151 -51 125696202;-12949233607425 -50 125696201;119158031171201 -51 1256\
    96200;-4986076221813 -49 125696198;-6796818798937 -48 125696176;-89471055340493 -51 125696\
    175;-61392870149415 -51 125696174;-90999491231051 -51 125696172;18896456466509 -51 1256961\
    71;-76064636416963 -50 125696170;46434551298305 -50 125696169;1286454421195 -51 125696168;\
    -97830892500257 -51 125696166;-9492417341549 -49 125696165;5117978991327 -50 125696144;362\
    80433883769 -51 125696143;27695061620659 -50 125696142;-4533798687863 -51 125696140;134013\
    079037223 -51 125696139;-114402669400837 -51 125696138;-11007669410849 -50 125696137;51957\
    812095667 -51 125696136;-27440147329753 -51 125696134;52780627028243 -51 125696133;2556809\
    932315 -48 125696132;-48581206245955 -51 125696112;-26375752256095 -50 125696111;-63749051\
    759401 -51 125696110;54974577395265 -51 125696108;32485843239069 -50 125696107;45484646238\
    89 -48 125696106;15245115534423 -50 125696105;-82543954914257 -51 125696104;-9701681312208\
    7 -51 125696102;-17674994268557 -50 125696101;-18341865081077 -51 125696100;4556215822685 \
    -49 125696099;-27494146765533 -51 125696080;-12904332232347 -50 125696079;-59314893985093 \
    -50 125696078;64237802286135 -51 125696076;4761264807417 -47 125696075;43358090956551 -50 \
    125696074;7860274567345 -48 125696073;9391310711041 -50 125696072;32124671236137 -50 12569\
    6070;-54703039601021 -49 125696069;49006363106961 -51 125696068;55160727144645 -51 1256960\
    67;6829683754065 -49 125696066;-470150216815 -48 125696048;-49852461659615 -51 125696047;3\
    2151395895565 -51 125696046;3707367101067 -50 125696044;-48936536688611 -50 125696043;1304\
    7461849401 -51 125696042;7386617958661 -48 125696041;-52074417222787 -50 125696040;6100890\
    902647 -51 125696038;6529288078143 -51 125696037;-26556325194545 -51 125696036;-2504442072\
    4009 -50 125696035;-88432032355003 -51 125696034;35899201323215 -51 125696033;-1653982837\
    5 -42 125695440;20683977712797 -51 125695438;132526022814727 -51 125695376;28205696775067 \
    -50 125695375;65000548091013 -50 125695374;78718818381455 -51 125695372;20448880679263 -5\
    0 125695342;34474266877485 -51 125695340;-11092183625901 -50 125695339;-2635877784429 -50 \
    125695152;-2601402314203 -51 125695151;-241892317363 -47 125695150;-14281445277805 -50 125\
    695148;-65702069430385 -51 125695147;-87894982352855 -51 125695145;18858958897317 -51 1256\
    95141;45619989080511 -50 125695120;-3713203429001 -51 125695119;-27688182167323 -51 125695\
    118;27480265028181 -50 125695116;-73918948377891 -51 125695115;478220493617 -51 125695114;\
    34661991733871 -51 125695113;-25225329003255 -49 125695109;15842901281967 -51 125695108;-1\
    33041981116241 -51 125695088;30157941520241 -51 125695087;40154859167143 -51 125695086;319\
    17895449287 -51 125695084;17271997476465 -50 125695083;113009022730309 -51 125695082;-7413\
    015338437 -48 125695081;-7727934248921 -49 125695080;-4169887506575 -48 125695077;24593091\
    215025 -51 125695076;-16379894678875 -50 125695075;-5690872257073 -51 125695056;2039555797\
    419 -46 125695055;-1068342526933 -51 125695054;47607138363309 -51 125695052;-1125100175500\
    1 -49 125695051;-44138220072047 -51 125695050;-84172412539975 -51 125695049;1607945909327\
    3 -51 125695048;-82840840728429 -51 125695046;-89327451274515 -51 125695045;-1086214368481\
    99 -51 125695044;46692013694489 -51 125695043;2220287958917 -51 125695042;-4819851627691 -\
    51 125694990;-1747773124059 -46 125694988;-19560906897537 -51 125694987;95022658168453 -5\
    1 125694981;-14255127309077 -51 125694980;24242575391323 -50 125694979;-3349522414297 -47 \
    125694978;1202325193987 -48 125694976;828504079439 -45 125694416;12501190547509 -49 125694\
    414;131135121602691 -51 125694352;72469506965687 -51 125694351;154678247093197 -51 1256943\
    50;48842818999343 -49 125694348;-27724998790919 -51 125694318;-49187039472459 -51 12569431\
    6;-1068339602875 -48 125694315;-34862389558831 -51 125694128;-5903686404669 -47 125694127;\
    -38603170877837 -50 125694126;-253138760829771 -51 125694124;-1061118131227 -45 125694123;\
    3262331250077 -49 125694121;71226550937421 -51 125694117;-279994862000461 -51 125694096;-5\
    1400289358035 -51 125694095;-23533374570217 -51 125694094;-40410373513905 -49 125694092;-2\
    3851163083567 -50 125694091;-12674147801431 -48 125694090;-48963069002193 -49 125694089;26\
    015572226839 -50 125694085;38907834680303 -51 125694084;-7702643042695 -50 125694064;-2778\
    7716162611 -51 125694063;183648063110805 -51 125694062;4722993372813 -51 125694060;-368563\
    81291735 -50 125694059;-43748890057035 -51 125694058;59701763194857 -51 125694057;-2336488\
    9943853 -51 125694056;33101934241491 -48 125694053;-84922759636943 -51 125694052;-59262817\
    62519 -49 125694051;-19046638609947 -50 125694032;55468871405243 -50 125694031;-4426927019\
    9799 -51 125694030;-2581700974257 -47 125694028;6916994060273 -47 125694027;1782416516057 \
    -51 125694026;2214786869839 -50 125694025;-13595617520335 -51 125694024;-129889875599253 -\
    51 125694022;39078687308767 -50 125694021;-72054731857391 -51 125694020;-4382848695269 -4\
    7 125694019;17186968369027 -50 125694018;36156907923059 -50 125693456;17717205049775 -51 1\
    25693424;154305668500731 -52 125693423;15898506561369 -50 125693392;-44838544776077 -51 12\
    5693391;50561605802723 -52 125693390;-8529539803993 -50 125693328;7153444962601 -50 125693\
    327;18822663131861 -51 125693326;109506708570833 -52 125693324;-5016971089147 -49 12569329\
    6;1588700618537 -51 125693295;6701859219005 -50 125693294;35396493834101 -51 125693292;817\
    08623649763 -52 125693291;-30223379569347 -49 125693104;-16126457279471 -47 125693103;5575\
    905533331 -46 125693102;18702240135731 -50 125693100;-33133962594355 -49 125693099;-358790\
    011872393 -52 125693098;1898588138475 -50 125693093;-61957636420813 -51 125693072;-8583046\
    6049263 -51 125693071;759044160619 -50 125693070;7587484158119 -51 125693068;-532467268580\
    21 -51 125693067;-167364617047823 -51 125693066;1954744398521 -48 125693065;-1331157792619\
    1 -51 125693061;-28154542162621 -51 125693060;-13714537728773 -50 125693040;-4984264041075\
    3 -50 125693039;-31327044210019 -50 125693038;-4227847871919 -48 125693036;12940417305483 \
    -50 125693035;-3938025873621 -47 125693034;-24633232152975 -49 125693033;24513325349467 -5\
    1 125693032;-268570968312819 -51 125693029;-1341091216915 -49 125693028;-23061238749363 -5\
    1 125693027;8151720106695 -49 125692976;-89777519845291 -51 125692975;44077399991577 -51 1\
    25692974;4494131755435 -49 125692972;8830856286783 -49 125692971;5703984100231 -50 1256929\
    70;-166065475614925 -51 125692969;-21387161572789 -49 125692968;98591928421657 -52 1256929\
    66;5065517658169 -47 125692965;22067183067033 -50 125692964;1542625815677 -47 125692963;11\
    820458300129 -51 125692961;-7684455896553 -51 125692944;-18323566388549 -50 125692943;-513\
    8446763249 -49 125692942;-45106809683577 -51 125692940;-33755285330267 -51 125692939;-1973\
    5397897577 -51 125692933;-2999856230369 -50 125692932;18143737598559 -50 125692931;3391668\
    7178617 -50 125692929;-6538853804273 -50 125692928;28146731130310786913379 -77 125692432;-\
    5785868269991333586723 -77 125692400;1979386410796951016145 -76 125692399;2296155168221341\
    671799 -76 125692368;-325360786156963379979 -72 125692367;41322005472371 -52 125692366;968\
    384735885852863119 -75 125692304;7098174321968812201297 -77 125692303;788006160233 -49 125\
    692302;11753335804885 -52 125692300;2791349375999360530669 -76 125692272;34595910074489199\
    909957 -77 125692271;4430852023513 -50 125692270;-14697281806615 -51 125692268;10539700863\
    3655 -52 125692267;-33092340587400890079877 -77 125692080;-19517252631645094248841 -75 125\
    692079;-6993923600787159005687 -76 125692078;-353037855884837087755 -76 125692076;-6265887\
    047560527505105 -76 125692075;-2123622607393122592187 -76 125692074;331559870942556848961\
    9 -75 125692069;-1191888460198029938057 -77 125692048;-3457260486903212244797 -74 12569204\
    7;9513914775260177280371 -77 125692046;3496839942496158336529 -77 125692044;-5328585519059\
    801867387 -77 125692043;-29420671091677285025023 -77 125692042;-12125555682074033555 -69 1\
    25692041;-17210313174664393978767 -76 125692037;5698227467066474429723 -76 125692036;15639\
    172969888090257239 -77 125692016;-2575796156430794520457 -77 125692015;-986081243616469017\
    317 -76 125692014;-6668186430001475125709 -77 125692012;2514982944774152678391 -75 1256920\
    11;-3486742321361928255511 -74 125692010;-9780803543640520266145 -77 125692009;-4091455280\
    619691259781 -76 125692008;-6958097524455336562955 -77 125692005;8086227705961791504453 -7\
    6 125692004;-4842166153466591849153 -76 125692003;-108316448706397132927 -76 125691952;728\
    4367701002195942425 -76 125691951;27372437604297 -51 125691950;5321335714293 -49 125691948\
    \x3b-89795207247435 -51 125691947;1782461112482573688287 -76 125691946;3326580195626783484\
    043 -76 125691945;-3635443907479657460471 -75 125691944;-75141260821605 -52 125691942;4625\
    094343156605108001 -76 125691941;546765222561001355859 -75 125691940;297034161244685252378\
    01 -77 125691939;3192412847963 -50 125691937;38586820511737 -51 125631952;-18562353347859 \
    -50 125631950;127835999315475 -51 125631888;48220886044283 -50 125631887;61788153356241 -5\
    0 125631886;15920408304567 -49 125631884;-108640854306063 -51 125631854;-4815893737813 -4\
    8 125631852;-7068838034265 -50 125631851;-65573241316903 -51 125631792;-18790449350753 -5\
    0 125631791;-68932040273113 -51 125631790;-4964856873211 -49 125631788;-62139002125455 -5\
    0 125631787;5700281578949 -49 125631786;-66309211627569 -51 125631785;-32522960531995 -50 \
    125631758;8337612014653 -51 125631756;-6990730659771 -49 125631755;-173641123153873 -51 12\
    5631753;-1492207391257 -47 125631752;66310005808967 -51 125631632;-32439508318767 -51 1256\
    31631;9448098397801 -51 125631630;-70753532939693 -51 125631628;9280439376791 -49 12563162\
    7;96461447053763 -51 125631626;199015190881395 -51 125631625;15326723908971 -49 125631624;\
    -15969841639763 -51 125631621;-1770600666009 -48 125631620;74057336383225 -50 125631598;24\
    628708352727 -50 125631596;67227868917309 -51 125631595;-135310456473559 -51 125631593;-12\
    413190466859 -49 125631592;-31322763455105 -51 125631588;26382391991955 -51 125631587;6110\
    7583574975 -51 125631536;9157396797543 -50 125631535;8297556959953 -51 125631534;310677724\
    73853 -50 125631532;151666669125387 -51 125631531;-24512191358987 -51 125631530;9705091244\
    515 -48 125631529;-41175275744319 -51 125631528;4166344671783 -49 125631525;-7855425595538\
    9 -51 125631524;-32667300293623 -51 125631523;38217156315577 -51 125631522;17657763140675 \
    -51 125631521;-81949753236399 -51 125631502;4371365081169 -50 125631500;-17082643048445 -5\
    1 125631499;26972766155383 -51 125631497;15460585585647 -51 125631496;11404962216019 -49 1\
    25631492;48735529750799 -51 125631491;-5278307188181 -50 125631489;5948335626007 -48 12563\
    1488;20487420083749 -50 125630928;21033987556465 -48 125630926;218719535963775 -51 1256308\
    64;132655746023359 -51 125630863;268657966486745 -51 125630862;66349202110381 -50 12563086\
    0;-22343146346067 -50 125630830;-988433647955 -50 125630828;12726765664667 -51 125630827;-\
    72228542360247 -50 125630768;-250007572001873 -50 125630767;-323926112991755 -51 125630766\
    \x3b-62616894208835 -50 125630764;-121913635926777 -50 125630763;25828193810993 -48 125630\
    762;-15005856421551 -49 125630761;-45926894245205 -49 125630734;-22524835308669 -51 125630\
    732;-111725138563189 -51 125630731;-74983979168361 -49 125630729;-82752229768677 -51 12563\
    0728;-144402659286785 -51 125630608;-23791630986377 -48 125630607;-110430579060405 -50 125\
    630606;-354751956212083 -51 125630604;8353143013561 -48 125630603;-113826711087819 -51 125\
    630602;-127224047451761 -50 125630601;3283178155117 -49 125630600;-75979333848675 -51 1256\
    30597;8557785881213 -51 125630596;73125552068335 -51 125630574;97707304073219 -51 12563057\
    2;172176726499819 -51 125630571;188723832603223 -50 125630569;-57849742717 -49 125630568;-\
    52086301876679 -50 125630564;4114159329539 -49 125630563;-6334771497259 -51 125630512;4422\
    4835273091 -51 125630511;-2312391954183 -49 125630510;18744546456803 -49 125630508;-788571\
    6367259 -49 125630507;-99681798022257 -51 125630506;-12321524434631 -50 125630505;46207256\
    494373 -51 125630504;-65403594838243 -51 125630501;-61558730602295 -50 125630500;-22252817\
    919667 -49 125630499;-11552952868493 -49 125630498;11228200370257 -51 125630497;1717910174\
    90783 -51 125627920;30371899019805 -51 125627888;33976672277211 -51 125627887;133018894690\
    335 -51 125627856;80433335953859 -51 125627855;13501783039857 -50 125627854;4000964962570\
    3 -49 125627792;288894841305799 -51 125627791;37223859618305 -49 125627790;98647997042527 \
    -51 125627788;-135754473719127 -51 125627760;156581252821695 -51 125627759;18487779273987 \
    -51 125627758;-38351146797515 -51 125627756;46064003018085 -50 125627755;15815990029541 -5\
    1 125627728;-196511078943953 -51 125627727;-182958296282349 -51 125627726;-22497070569899 \
    -50 125627724;-40783553701235 -48 125627723;-29743218746987 -49 125627722;-20339085152417 \
    -49 125627696;-867250265631 -43 125627695;-32818012230587 -49 125627694;-197618389477 -45 \
    125627692;-109228187901379 -50 125627691;128535404473383 -51 125627690;-93068577512935 -5\
    1 125627689;-247897900473221 -51 125627664;-126285063500893 -51 125627663;-2937519354719 -\
    49 125627662;70620163366561 -51 125627660;31496016879959 -51 125627659;-184607260854453 -5\
    1 125627658;-46402462653493 -49 125627657;-86138560266049 -51 125627656;4622602312551 -51 \
    125627568;-126962395592917 -51 125627567;29369651712687 -48 125627566;16040257535327 -49 1\
    25627564;8888467376657 -49 125627563;20540111612527 -51 125627562;-26753022936239 -51 1256\
    27561;-62602277973817 -51 125627560;11478223310805 -49 125627557"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 954).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.rows).drop 442).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 442 512
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 5014).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows).drop 406).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 406 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 954).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 5014).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-17802046637439 -48 125627536;-117656\
    842314847 -50 125627535;126953953565931 -51 125627534;-109504061766889 -51 125627532;-7203\
    752615541 -50 125627531;70789607794359 -51 125627530;15805083348571 -48 125627529;-9477270\
    306267 -47 125627528;-6972887775545 -51 125627525;3111007407099 -49 125627524;124534824961\
    323 -51 125627504;-119737971882559 -51 125627503;63489900237317 -50 125627502;-6507755622\
    7 -51 125627500;30375072941047 -49 125627499;-87635192992111 -50 125627498;12495047786677 \
    -48 125627497;-104559347022987 -51 125627496;-14055318309525 -51 125627493;12650789762821 \
    -49 125627492;6326889243007 -49 125627491;-116726903693627 -51 125627440;9318406339885 -4\
    8 125627439;-28201914034601 -51 125627438;71234804923727 -51 125627436;20553881931347 -51 \
    125627435;-90804180883327 -50 125627434;1605128286463 -45 125627433;-71917577833867 -50 12\
    5627432;73929723276631 -51 125627429;-45414172725349 -51 125627428;3574408157129 -47 12562\
    7427;30644294063163 -51 125627425;14747933593549 -51 125627408;-77207723255969 -51 1256274\
    07;1284213915281 -48 125627406;46760214579237 -49 125627404;6604461872215 -49 125627403;41\
    900921553071 -50 125627402;-152633293251339 -51 125627401;3115369777441 -47 125627400;-916\
    596454211 -48 125627397;24485169426253 -50 125627396;38982795258253 -50 125627395;-4260439\
    706383 -51 125627393;295605067985 -47 125627392;353645061087977 -51 125626734;147440535652\
    677 -51 125626731;-161222448567100255789 -70 125626704;-14222494350451172988237 -75 125626\
    702;-9174793012689088646647 -75 125626699;30880019364271835735189 -76 125626698;4054965649\
    4962969263779 -77 125626667;-25856693870094251205615 -77 125626666;2967721735220796626337\
    5 -76 125626665;-41283168359961951959471 -76 125626544;-71170563702773534489611 -77 125626\
    543;16736643691237677038457 -76 125626542;7606391294691356182587 -75 125626539;-2915093200\
    798536863063 -77 125626538;-46213255956697386993575 -77 125626537;7027209973451404041253 -\
    76 125626533;-7181004287190829215855 -75 125626512;-16531811196266214120737 -75 125626511;\
    31584644743861217720923 -77 125626510;10625871610178129117461 -76 125626507;69738533543034\
    21895663 -77 125626506;10075245772627218361283 -75 125626505;-18349702814652027568707 -77 \
    125626504;-28549236157012644652767 -77 125626501;4412407462120917394107 -77 125626500;8234\
    339233151574511823 -75 125626475;204367495830396210009 -75 125626474;124211559203106554682\
    29 -76 125626473;-282068495670546554157 -77 125626469;-6351741078039094993083 -77 12562646\
    8;700147209879723760671 -77 125626467;-7694798530015537249081 -75 125626416;37472404322070\
    92971477 -76 125626415;46591776079033 -49 125626414;2751794529523 -50 125626412;2484201430\
    89383 -51 125626411;5943563825441795958839 -75 125626410;2720472835952188747509 -74 125626\
    409;-25984350149952714663475 -77 125626408;21824479843497998340333 -77 125626405;124237325\
    729722991675 -70 125626404;10105163149372018917081 -77 125626403;22147766458935 -49 125626\
    401;54254850543225 -50 125625808;769609911577689 -52 125625806;333844182508089 -51 1256257\
    44;136367774278529 -51 125625743;58696882809125 -50 125625742;217768334693563 -52 12562574\
    0;-341344814907 -49 125625710;89833398918069 -51 125625708;102101806181969 -52 125625707;2\
    92086940418743 -51 125625488;-52791339808005 -49 125625487;14375238762885 -49 125625486;-2\
    34295700677375 -50 125625484;-303306833671485 -51 125625483;-262757023790269 -51 125625482\
    \x3b-97906178069803 -51 125625481;32074120314873 -51 125625477;61369804655023 -50 12562547\
    6;12665733166555 -51 125625454;-178273739224711 -51 125625452;-53823877851759 -51 12562545\
    1;-193013604493597 -50 125625449;-166029583853651 -52 125625448;-131626847537151 -51 12562\
    5444;-104807084591469 -51 125625443;96763485839013 -51 125625358;-39468070722865 -49 12562\
    5356;2859244931719 -47 125625355;-41452643837483 -49 125625348;11350576673063 -51 12562534\
    7;22303668413895 -51 125625344;269872172277 -45 125566256;-60903181587 -43 125566254;44091\
    75926875 -48 125566252;-14015957367177 -50 125566250;1273312364191 -47 125566249;-41006031\
    238237 -50 125566159;-537251110463 -49 125566154;-9883330030809 -51 125566153;295709104308\
    3 -50 125566151;-922078710617 -48 125566150;-40587228838431 -51 125566062;-8018875313127 -\
    48 125566060;-828513104709 -50 125566059;-33907858663353 -51 125566057;-18568855863685 -5\
    1 125566054;-3418114523475 -48 125566052;49195813929 -49 125566051;-7227245592065 -51 1255\
    65966;-14226094817971 -50 125565964;22536999120555 -51 125565963;-36686611398311 -51 12556\
    5961;429249035173 -47 125565958;14428656643641 -51 125565956;-32373387107643 -51 125565955\
    \x3b-12727586709859 -51 125565953;11864033356981 -50 125565952;86612585083657 -51 12556235\
    2;52083560505851 -50 125562351;-28782265898183 -50 125562192;10226929637391 -48 125562191;\
    3483596382253 -48 125562190;-17112010331849 -51 125562186;145425860673457 -51 125562160;-4\
    009705108813 -49 125562159;-55507507980703 -50 125562158;4288258186869 -48 125562156;58727\
    355414561 -51 125562154;-11249802330697 -51 125562153;36614410438187 -51 125562096;-621769\
    43213451 -50 125562095;19827889576019 -49 125562094;16034494344157 -50 125562092;652363862\
    54035 -51 125562091;4178391976175 -49 125562090;-18858823799557 -51 125562089;-10946123992\
    933 -51 125562087;38929018149809 -51 125562063;-22004954125039 -50 125562058;-682572033108\
    5 -49 125562057;11207671474399 -50 125562055;14095766908935 -51 125562054;-53950584794717 \
    -50 125562031;39807647929983 -51 125562026;-7908042387525 -50 125562025;31194245765 -42 12\
    5562023;-32891319075919 -51 125562022;-6098394156005 -50 125562021;44355873449767 -51 1255\
    61968;-18713261151905 -51 125561967;61088530681327 -51 125561966;-11533081957315 -51 12556\
    1964;24897765721437 -51 125561963;39526923886111 -50 125561962;17072817874025 -50 12556196\
    1;1093644637877 -50 125561959;-36082444614747 -50 125561958;13249289493001 -51 125561957;-\
    32905490310921 -51 125561956;28987224109305 -51 125561955;-39774908762925 -50 125561872;-6\
    0179385112707 -50 125561871;-44961569289479 -50 125561870;4100253518357 -47 125561868;8632\
    1824487565 -51 125561867;15327098053277 -50 125561866;-90361184630977 -51 125561865;-33719\
    61248721 -50 125561863;-2857703608579 -51 125561862;-19777088539999 -51 125561861;28798734\
    45669 -51 125561860;269545010215 -50 125561859;994634569347 -48 125561857;2953910850737 -4\
    8 125561856;84048651810549 -51 125560272;2502295477199 -49 125560270;83614400952127 -51 12\
    5560208;27129785849323 -51 125560207;212488757640939 -51 125560206;7640619246627 -47 12556\
    0204;-43394920782303 -49 125560174;-108745571476679 -51 125560172;1092971886167 -50 125560\
    171;145914002692621 -51 125560112;45787555125635 -50 125560111;7732908597287 -50 125560110\
    \x3b120620611804443 -51 125560108;32132768971839 -51 125560107;18554140818369 -50 12556010\
    6;-2969668796263 -50 125560105;68157780244733 -51 125560016;-6303152678633 -50 125560015;2\
    61941281980225 -51 125560014;58993983134311 -51 125560012;86494750960603 -51 125560011;-21\
    260668521975 -49 125560010;29865008284299 -49 125560009;52029599149585 -51 125560007;-1626\
    539436153 -51 125560006;-72254238975153 -51 125559952;-185118890834259 -51 125559951;-1047\
    00146215601 -50 125559950;-7842299247815 -48 125559948;-113650551661969 -51 125559947;-127\
    857332212517 -51 125559946;-13280743449603 -49 125559945;112379611258165 -51 125559943;242\
    3206965871 -47 125559942;-17523770998847 -51 125559941;-142547084350663 -51 125559940;1196\
    31826374013 -51 125559918;3830174314829 -47 125559916;34955456061137 -51 125559915;1724079\
    2602719 -49 125559913;66974785368113 -51 125559910;-29129872150515 -48 125559908;163869420\
    2219 -50 125559907;-36735820347813 -51 125559822;-111180232147353 -51 125559820;-980064584\
    7085 -51 125559819;27111688864671 -49 125559817;26927510592187 -51 125559814;1136079660900\
    25 -51 125559812;-5405370987631 -49 125559811;-13638432030209 -51 125559808;9545829043142\
    1 -51 125559088;442249949199923 -51 125559086;-78979618573615 -51 125559084;-3882832171939\
    5 -49 125559082;49240254093545 -49 125559081;79283570302851 -49 125558991;46300576386655 -\
    49 125558986;26596148608473 -48 125558985;39672354820699 -50 125558983;32722981352207 -51 \
    125558982;-148291777663489 -50 125558894;-51165656976739 -49 125558892;18414355021911 -51 \
    125558891;-512997583730851 -51 125558889;-63596450437289 -50 125558886;-636545024537153 -5\
    1 125558884;-313652749920987 -51 125558883;-6244240191543 -47 123731408;317086677661 -48 1\
    23731406;-157068294833 -47 123731344;-36664828877139 -51 123731343;34685315595389 -51 1237\
    31342;-375091421627 -51 123731340;4408303987355 -51 123731088;72709550036663 -51 123731087\
    \x3b-9969978460143 -50 123731086;10296201543787 -49 123731084;-10106571138189 -49 12373108\
    2;-13446585017135 -51 123731081;15353636570803 -51 123731077;8367662382157 -51 123731076;-\
    25685241772289 -51 123731054;3319705392995 -49 123731052;4999399828559 -48 123731049;32776\
    229193597 -51 123731048;-4435607771387 -51 123731044;-19111548324179 -50 123731043;-759341\
    98387791 -50 123730992;-93585036856607 -51 123730991;25083123307055 -50 123730990;-3146615\
    881059 -47 123730988;1261277814155 -51 123730986;-14248047834075 -50 123730985;56406114379\
    27 -50 123730984;6323990661275 -50 123730983;-15952397905377 -51 123730982;3761537942381 -\
    48 123730981;36498712827245 -51 123730980;9739744209727 -50 123730979;63964285539887 -51 1\
    23730978;-2028082792055 -49 123730977;13026272553845 -51 123730958;-26650474274201 -50 123\
    730956;-882628111163 -48 123730948;-841308253561 -47 123730947;4965341812333 -50 123730945\
    \x3b-10475377354003 -51 123730944;-52092663924457 -51 123730384;6349545200291 -50 12373038\
    2;-30042270082283 -49 123730320;-22494130817777 -51 123730319;-2921124762807 -51 123730318\
    \x3b-1852913735383 -49 123730316;9625063679397 -51 123730064;-935826673737 -50 123730063;-\
    24783334474445 -49 123730062;-518495711869 -50 123730060;-1226142071779 -48 123730058;-106\
    1363654541 -46 123730057;8016954036721 -49 123730053;3444890756287 -49 123730052;-39822839\
    125083 -51 123730030;22035273060715 -51 123730028;-4507233650875 -50 123730025;17221004482\
    49 -50 123730024;71831717719839 -51 123730020;40019508092793 -50 123730019;-4304624257049\
    7 -51 123729968;-657717895465 -45 123729967;-45201819834295 -50 123729966;-2365951066917 -\
    47 123729964;-21991925363855 -51 123729962;54418644214867 -51 123729961;-21585773113229 -5\
    0 123729960;5851709733731 -48 123729959;-1137364821705 -48 123729958;-5955374178777 -50 12\
    3729957;-24653104454389 -51 123729956;71919206028701 -51 123729955;42658909625315 -50 1237\
    29954;-1161660820235 -47 123729953;30835802474743 -50 123600400;7266435598763 -49 12360036\
    8;40269972095121 -51 123600367;20505189996815 -51 123600336;129879009374019 -51 123600335;\
    3474217505677 -48 123600334;5820862496877 -49 123600272;-534304895 -49 123600271;895171567\
    06989 -51 123600270;-780424654989 -47 123600268;-35622914338411 -51 123600208;-39822364751\
    37 -48 123600207;-47340959600255 -51 123600206;42693870726395 -51 123600204;-2945949513672\
    9 -51 123600202;-54715017841625 -51 123600176;42217971562871 -51 123600175;20102674541721 \
    -49 123600174;-23003613843351 -51 123600172;-37270195604585 -51 123600170;62350823475303 -\
    51 123600169;-9009415569633 -48 123600144;-4398967565323 -48 123600143;4943193610615 -50 1\
    23600142;-88101662250875 -51 123600140;36807993685347 -50 123600138;4272552800209 -49 1236\
    00137;281597382983 -47 123600136;-9561010809429 -51 123600080;34187304277951 -51 123600079\
    \x3b122981148697367 -51 123600078;-80534288922667 -51 123600076;-132048394495813 -51 12360\
    0074;-42063997597797 -51 123600073;-6953719284587 -49 123600072;2847269837855 -51 12360007\
    0;1226769465703 -48 123600048;-84469475891 -47 123600047;-50557708617525 -51 123600046;543\
    6648726491 -48 123600044;-6189860554813 -48 123600042;6224014753345 -50 123600041;17405670\
    703291 -51 123600040;-28276856307121 -51 123600038;-16794076003151 -50 123600037;-25836390\
    130251 -51 123600016;-29359139380827 -50 123600015;-27767091681529 -50 123600014;155700143\
    99653 -51 123600012;2646784194213 -47 123600010;17239352261569 -49 123600009;3365279898842\
    3 -50 123600008;5437694184189 -48 123600006;-23858191423277 -51 123600005;-5993369792051 -\
    51 123600004;-62751083170801 -50 123599984;22944522313583 -51 123599983;19469695409271 -4\
    9 123599982;213458816509 -47 123599980;52103268043987 -51 123599978;10520711338671 -51 123\
    599977;60244244488655 -51 123599976;-2726683914521 -50 123599974;12955105427077 -50 123599\
    973;-3990313932329 -49 123599972;-6434878196271 -51 123599971;-10092840664377 -51 12359995\
    2;-57060098998131 -51 123599951;-70572346698715 -51 123599950;99556649854347 -51 123599948\
    \x3b-12306019994157 -49 123599946;8429919000921 -50 123599945;-59995159087835 -51 12359994\
    4;-14476046829917 -49 123599942;50324434297489 -51 123599941;-1634433357503 -46 123599940;\
    -41551649080157 -50 123599939;16274580374937 -51 123599938;55658643847825 -51 123599920;-1\
    0374705586799 -50 123599919;28300344153881 -51 123599918;-55189990828459 -51 123599916;-36\
    811132502383 -51 123599914;-8865055767295 -51 123599913;11508238551791 -50 123599912;-8280\
    899398557 -48 123599910;19219176832931 -51 123599909;40400309014213 -51 123599908;62841020\
    69451 -49 123599907;8844938999319 -49 123599906;10154785830267 -49 123599905;-391370801701\
    05 -51 123599888;-61614260496775 -51 123599887;-13543877831155 -50 123599886;-395681523649\
    7 -51 123599884;-696880268069 -48 123599882;-25117559833137 -51 123599881;-78248339432627 \
    -51 123599880;7226065183615 -50 123599878;-36801994606223 -51 123599877;-39093087929015 -5\
    0 123599876;3055478384571 -51 123599875;9951360919821 -49 123599874;-20917871963275 -51 12\
    3599873;-16544833059373 -49 123599872;22603978063817 -50 123599376;15964022264093 -51 1235\
    99344;45358421871955 -51 123599343;18647564025449 -49 123599312;10055899013559 -50 1235993\
    11;-13469145804369 -51 123599310;107995726798401 -51 123599248;-11334679909181 -49 1235992\
    47;6646530847973 -49 123599246;-12011286091929 -50 123599244;-58847051460407 -51 123599184\
    \x3b-28250271982053 -50 123599183;-13705146370027 -48 123599182;-123298649145119 -51 12359\
    9180;108425933725795 -51 123599178;-33602525060017 -51 123599152;-92169287157343 -50 12359\
    9151;-5832225176219 -46 123599150;-22014395089391 -51 123599148;-81527081456097 -51 123599\
    146;65539516283465 -51 123599145;-40772320689389 -49 123599120;-142289805720807 -51 123599\
    119;-69900564263301 -51 123599118;35474103251607 -51 123599116;107800615317063 -51 1235991\
    14;-25539971848497 -51 123599113;56456331389361 -50 123599112;57629671763371 -50 123599056\
    \x3b-4555925015563 -49 123599055;-36932666503615 -50 123599054;1552581455515 -48 123599052\
    \x3b-4167801484251 -48 123599050;-38002718666293 -51 123599049;33793409756387 -51 12359904\
    8;-43438469974611 -51 123599046;8102537821159 -50 123599024;-106443457079947 -51 123599023\
    \x3b-6544071111387 -50 123599022;-25198087201361 -51 123599020;-226007090549945 -51 123599\
    018;67816949175557 -51 123599017;6150066127429 -49 123599016;-88146606269149 -51 123599014\
    \x3b-672325977431 -45 123599013;41825324020239 -51 123598992;97150035558677 -51 123598991;\
    -22099352457135 -51 123598990;-49693565044531 -51 123598988;-46967340727429 -51 123598986;\
    -95065574570739 -50 123598985;-40205253204515 -50 123598984;48889357857443 -50 123598982;-\
    107886830240819 -51 123598981;99458114554489 -51 123598980;-5189909329845 -51 123598960;10\
    955338612601 -50 123598959;-37898083691745 -50 123598958;51637054965635 -51 123598956;-508\
    91734979985 -51 123598954;58546651646423 -50 123598953;-7602412603903 -51 123598952"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 1466).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.rows).drop 442).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 442
    512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 5526).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows).drop 406).take 511 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 406
    511 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1023
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 1466).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 5526).take 511) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "11705918402189 -50 123598950;-1609253\
    4283539 -49 123598949;-145415983235331 -51 123598948;301318910755 -49 123598947;8482451844\
    617 -51 123598928;-5111383478999 -48 123598927;47318408721923 -51 123598926;9815918407984\
    5 -51 123598924;-57448504180927 -51 123598922;28474614424101 -50 123598921;-2062665966085\
    5 -50 123598920;-7376885380973 -50 123598918;-15744346696061 -49 123598917;-27190898971 -4\
    3 123598916;2666869198837 -51 123598915;-5473041865599 -51 123598914;139664837377681 -51 1\
    23598896;6218569909751 -48 123598895;13489785061989 -49 123598894;-7288083313733 -49 12359\
    8892;124869640961 -49 123598890;-44909701164041 -49 123598889;-11018738243725 -48 12359888\
    8;-20020822550669 -51 123598886;-1139744418163 -51 123598885;-7634363313163 -48 123598884;\
    -30842336972569 -51 123598883;547702299623 -51 123598882;-17800775638755 -49 123598881;-13\
    699106892497 -50 123598288;3618423396715 -49 123598286;17046149793461 -48 123598224;286828\
    03493243 -51 123598223;-12815303111539 -51 123598222;53962983806111 -51 123598220;-3910322\
    3725701 -51 123598000;-1845790873937 -46 123597999;2350779629823 -48 123597998;-7565787992\
    4333 -51 123597996;2055937054393 -49 123597993;12679392633231 -50 123597989;3428586184439\
    3 -50 123597968;-12614000595605 -50 123597967;4475747586389 -50 123597966;3274761315751 -4\
    8 123597964;22245601620853 -51 123597962;12645292570357 -48 123597961;-10372044904839 -51 \
    123597957;24087937419705 -51 123597956;-66705409010397 -51 123597936;27482825425715 -51 12\
    3597935;-76831369730771 -51 123597934;65095826836349 -51 123597932;50508659475005 -50 1235\
    97930;28852647211917 -51 123597929;2101125778759 -50 123597928;-5248156399031 -51 12359792\
    5;21712290398781 -50 123597924;-520628603137 -48 123597923;-3304187488985 -51 123597904;-2\
    3980975641115 -51 123597903;-8064244249641 -49 123597902;3578150978843 -51 123597900;-4280\
    6467724893 -51 123597898;3606556182063 -48 123597897;14161385611407 -51 123597896;52610153\
    33011 -49 123597894;-36481241797079 -51 123597893;-694833622097 -49 123597892;227728680838\
    27 -51 123597891;-40019774978213 -51 123597890;13104045530047 -51 123597838;-4417707117263\
    5 -51 123597836;3782124045835 -50 123597829;640100722989 -49 123597828;31671250190445 -51 \
    123597827;28004312642321 -51 123597826;396920280973 -49 123597824;30113479025359 -50 12359\
    7264;145091919314535 -51 123597262;30879368725429 -51 123597200;37522131683997 -50 1235971\
    99;31593828576397 -51 123597198;72999681950175 -51 123597196;-10677601084315 -49 123596976\
    \x3b-19191166751549 -49 123596975;147762869024101 -51 123596974;-218859049936219 -51 12359\
    6972;-30648591938501 -50 123596969;-1771479743131 -50 123596965;6255392686679 -50 12359694\
    4;-8363206211715 -51 123596943;62258209626229 -51 123596942;-4661739479035 -46 123596940;-\
    88542072225147 -51 123596938;-265295820583839 -51 123596937;-73965758036127 -50 123596933;\
    34214934609805 -49 123596932;8179633289373 -48 123596912;80850409081773 -51 123596911;-295\
    57342335755 -49 123596910;-49082667924081 -51 123596908;14499432060199 -49 123596906;20413\
    989378771 -50 123596905;10133285566019 -50 123596904;69350417241833 -51 123596901;-4256123\
    4522683 -51 123596900;46017011818207 -51 123596899;93817724882295 -51 123596880;-635181843\
    2217 -51 123596879;-30926255255829 -49 123596878;44299824526307 -50 123596876;-29532864663\
    055 -50 123596874;33852088751185 -51 123596873;22556177783763 -51 123596872;-3867925429085\
    7 -51 123596870;-4654036960023 -48 123596869;-51538299500303 -51 123596868;-3452733936384\
    5 -51 123596867;8373009112523 -50 123596866;-12282295104023 -50 123596304;-34682628817319 \
    -50 123596272;50766576507693 -51 123596271;49218027665663 -51 123596240;30554878294119 -4\
    9 123596239;-8894114387647 -51 123596238;3956025201153 -50 123596176;-71154408989243 -51 1\
    23596175;-6553784325131 -51 123596174;-5346441898425 -50 123596172;-19573725778813 -50 123\
    595952;-18711767615945 -49 123595951;29969549714343 -49 123595950;312057376979 -50 1235959\
    48;-24196420365677 -49 123595946;4212115938953 -46 123595941;-30355019066655 -49 123595920\
    \x3b-95542359216651 -51 123595919;1069665052117 -50 123595918;12969868435025 -51 123595916\
    \x3b-14479011196483 -50 123595914;-97348181108269 -51 123595913;108886263914129 -51 123595\
    909;21516344601547 -49 123595908;-51583592354777 -50 123595888;-38271647089495 -51 1235958\
    87;66252063018137 -50 123595886;-101779076411983 -51 123595884;-13706286140273 -51 1235958\
    82;-16759164913051 -51 123595881;-23403753788367 -51 123595880;-58406085498219 -50 1235958\
    77;4876933757979 -51 123595876;11243477574241 -49 123595875;-983731357705 -48 123595824;20\
    786588609763 -51 123595823;18062083730779 -50 123595822;98924413032029 -51 123595820;-1958\
    90814285653 -51 123595818;-151536798280787 -51 123595817;-133124451475661 -51 123595816;-1\
    8012802360725 -50 123595814;76970930133969 -51 123595813;83933668586479 -51 123595812;1670\
    0046988735 -49 123595811;2091517276011 -50 123595809;6614206574939 -51 123595792;-58742524\
    323929 -51 123595791;-81837410493 -43 123595790;-7397982326005 -51 123595788;-333858451248\
    5 -50 123595781;19876827696517 -51 123595780;-22697710630541 -51 123595779;77984549565275 \
    -51 123595777;-23827082649287 -51 123595776;89564834132213 -51 123534800;5502720507857 -5\
    0 123534798;-211240804915169 -51 123534640;8092674673827 -50 123534639;607662007084269 -5\
    1 123534638;-28644512584003 -49 123534636;32335190066643 -50 123534634;134980831127825 -5\
    1 123534633;16590825089483 -50 123534606;6110942204333 -46 123534601;2607187458273 -50 123\
    534600;-37331693279419 -50 123534384;-76584980811 -48 123534383;-61952061632007 -50 123534\
    382;-22867812728737 -50 123534380;-20797402510087 -49 123534378;13669149487561 -48 1235343\
    77;10669342011257 -51 123534376;82844017046775 -51 123534373;16743729146045 -51 123534372;\
    -13650894572177 -50 123534370;844331307079 -49 123534369;-86194494652539 -50 123534350;319\
    52888661059 -50 123534348;-101160713059057 -51 123534345;-2306307659101 -48 123534344;7738\
    8130329485 -51 123534340;15250581882337 -51 123534339;-9698060925769 -50 123534337;1952647\
    3184539 -51 123534336;-44378933667159 -50 123469264;-13000239891 -47 123469262;-1125265516\
    42733 -51 123469200;-1550282181565 -51 123469199;40393661008213 -51 123469198;-58664290844\
    21 -48 123469196;-45532132344253 -51 123469104;-54727198650367 -51 123469103;6216452385299\
    7 -51 123469102;37994892878215 -51 123469100;-48649510633209 -51 123469098;-6718082029357 \
    -51 123469097;298139639963 -44 123469008;32814803570615 -51 123469007;1760871410907 -49 12\
    3469006;37037545361225 -51 123469004;17565551609735 -51 123469002;-976036210165 -48 123469\
    001;7920233648317 -51 123468999;19352681669439 -51 123468998;11454591808401 -49 123468944;\
    -14094232712771 -49 123468943;6037730766905 -51 123468942;13175489977349 -50 123468940;-11\
    647925501801 -50 123468938;-10674310227741 -49 123468937;-8875703352451 -51 123468935;1365\
    0561206387 -49 123468934;-70725955401191 -51 123468933;-19876601409529 -50 123468932;-3762\
    391282413 -49 123468910;-7789095012443 -51 123468908;717456428219 -50 123468905;-105666360\
    16487 -50 123468902;-205079311777 -44 123468900;973725776365 -46 123468899;23397159535715 \
    -49 123468848;10600460478597 -51 123468847;-17876600468449 -50 123468846;50028748488923 -5\
    1 123468844;10813921285363 -49 123468842;-9508565026019 -49 123468841;18342122367343 -51 1\
    23468839;-9284489619693 -51 123468838;7098291932955 -51 123468837;-50767842558855 -51 1234\
    68836;-1074488211871 -50 123468835;19102582718711 -50 123468834;-3291685361229 -49 1234688\
    33;-3790644156961 -51 123468814;-20660592812809 -49 123468812;-21518922018871 -51 12346880\
    9;-40543139644237 -51 123468806;-19254606518835 -51 123468804;-20440128845265 -50 12346880\
    3;872594738923 -47 123468801;6677731729519 -51 123468800;-8769477328495 -50 123468240;-274\
    1145904259 -49 123468238;-11928171412659 -48 123468176;-6702646764837 -51 123468175;-19328\
    000468829 -49 123468174;71039208525925 -51 123468172;70973000922437 -51 123468080;-1406132\
    8077255 -51 123468079;32685390243087 -51 123468078;118528341414737 -51 123468076;631696331\
    9849 -48 123468074;112051271553205 -51 123468073;62249292382569 -51 123467984;528307470493\
    3 -47 123467983;-19104220099281 -51 123467982;-13175035154853 -51 123467980;-532944080620\
    9 -48 123467978;29371265211055 -50 123467977;-23314236878911 -50 123467975;8166715531537 -\
    49 123467974;-122324802630253 -51 123467920;48417619390479 -51 123467919;30873776159831 -5\
    0 123467918;-11013166927155 -50 123467916;88437480184733 -50 123467914;25082283471353 -50 \
    123467913;4709697236031 -49 123467911;70149091346289 -51 123467910;-7896143024727 -50 1234\
    67909;-6810265457741 -48 123467908;-12452286477949 -50 123467886;-11132900379951 -51 12346\
    7884;-67392847881001 -51 123467881;-600572269117 -45 123467878;-12050346701589 -49 1234678\
    76;14564141631039 -51 123467875;51006674099843 -50 123467824;37430685702457 -50 123467823;\
    4922262700755 -49 123467822;-2297993112899 -46 123467820;16078483018459 -49 123467818;-155\
    14195237123 -50 123467817;3508984669411 -51 123467815;-14201949538609 -51 123467814;933784\
    03782409 -51 123467813;-13312043368109 -51 123467812;-17796218072443 -50 123467811;-135963\
    24306103 -50 123467810;-11541419591225 -51 123467809;123511349451039 -51 123465232;6464255\
    5196807 -50 123465200;6004581463131 -48 123465199;1549806683989 -49 123465168;-21933735792\
    679 -50 123465167;-21563125478325 -50 123465166;-9743158518149 -50 123465104;5723897710801\
    5 -51 123465103;-3125791774543 -49 123465102;-28713609271909 -51 123465100;-3215351714251 \
    -47 123465040;-838266118313 -51 123465039;17227052864067 -51 123465038;13970442117565 -50 \
    123465036;-69831556518963 -51 123465034;-2677724656315 -48 123465008;-97189465380425 -51 1\
    23465007;48491201483163 -51 123465006;703765991443 -49 123465004;-16363017198857 -49 12346\
    5002;-976001116027 -49 123465001;8492662836727 -50 123464944;-15776776825999 -51 123464943\
    \x3b-38603971368823 -50 123464942;-14344471679443 -50 123464940;-5959386538839 -50 1234649\
    38;-11809548192751 -51 123464937;-8144449178813 -49 123464935;49868211131621 -51 123464912\
    \x3b114166031155551 -51 123464911;55986931790411 -50 123464910;61906378270647 -51 12346490\
    8;-15064254771431 -49 123464906;-71537746655637 -51 123464905;-8140672080035 -51 123464903\
    \x3b564947477785 -47 123464902;-65308251983747 -51 123464880;-17887273081509 -51 123464879\
    \x3b37392660432025 -51 123464878;-98257949501755 -51 123464876;35862414397881 -51 12346487\
    4;-42382430576175 -51 123464873;-33530901747741 -51 123464871;768417662149 -48 123464870;1\
    989344815625 -51 123464869;66533376340249 -51 123464848;26251177235117 -51 123464847;17019\
    939037721 -50 123464846;-5183106721931 -51 123464844;288646797019 -48 123464842;-303045223\
    71321 -51 123464841;-40787341291387 -50 123464839;-23339500153541 -51 123464838;1451504914\
    0065 -49 123464837;-2225132298681 -51 123464836;-93024963955647 -51 123464816;-88865383570\
    17 -50 123464815;-15430143770903 -51 123464814;59600740664235 -51 123464812;-1003170701108\
    5 -50 123464810;44758911929199 -51 123464809;-2175828319985 -50 123464807;54574889981747 -\
    51 123464806;42170843692999 -50 123464805;-2554415290371 -51 123464804;-47147504679319 -5\
    1 123464803;33454117337969 -50 123464752;-91527132404447 -51 123464751;1428666600059 -49 1\
    23464750;26778363522561 -51 123464748;-6067918185775 -50 123464746;15627299076185 -50 1234\
    64745;-15812617717069 -51 123464743;-23976736608113 -49 123464742;-4834054730107 -49 12346\
    4741;8298120876471 -51 123464740;34712740203517 -50 123464739;28408135671373 -51 123464737\
    \x3b30624891829555 -50 123464720;454087087377 -47 123464719;28058525219239 -51 123464718;1\
    995307036313 -49 123464716;16047095108275 -51 123464714;-138388141702917 -51 123464713;464\
    63899050231 -51 123464711;-27768218027149 -50 123464710;14661233471221 -51 123464709;68032\
    688406777 -51 123464708;56765418765833 -51 123464707;-124261040025 -44 123464705;628459195\
    56009 -51 123464704;18070328088481 -51 123464208;112450984247719 -51 123464176;32924445606\
    535 -51 123464175;135222610927635 -51 123464144;36929733855633 -51 123464143;3021510284535\
    3 -50 123464142;27200808224187 -50 123464080;155838393261165 -51 123464079;-2541795063203\
    3 -51 123464078;51763688628949 -51 123464076;4176034169577 -46 123464016;11426928472943 -5\
    0 123464015;132291779121881 -50 123464014;114239999645593 -51 123464012;37936927732877 -5\
    1 123464010;111540274278367 -50 123463984;-15328830759845 -50 123463983;139333430583433 -5\
    1 123463982;54484140505981 -51 123463980;38877312481259 -49 123463978;7049754365929 -51 12\
    3463977;59061175658137 -50 123463920;-176881284266351 -51 123463919;-30151595246369 -51 12\
    3463918;-112588206787371 -51 123463916;-100369643626097 -50 123463914;-39334360713581 -50 \
    123463913;-17299872746953 -49 123463911;23154977873399 -49 123463888;1342651245081 -49 123\
    463887;40387742278865 -50 123463886;-40885101783919 -50 123463884;8579250752953 -49 123463\
    882;-711484712371 -45 123463881;-32893869368017 -50 123463879;-57329255887215 -51 12346387\
    8;-20360049221149 -47 123463856;16983497016939 -48 123463855;29563169613799 -51 123463854;\
    9956989222383 -50 123463852;-110023419670955 -51 123463850;-138438714503147 -51 123463849;\
    -282522707206119 -51 123463847;86898232149877 -51 123463846;-1416269415053 -47 123463845;-\
    10447868625335 -49 123463824;957445865735 -51 123463823;-34719223272071 -51 123463822;6479\
    4948667235 -51 123463820;-28965626662835 -51 123463818;85724920571833 -51 123463817;-46350\
    306537721 -51 123463815;-6590445197245 -50 123463814;-4876684329541 -47 123463813;18776430\
    759159 -51 123463812;-423857776107757 -51 123463792;-162335068104507 -51 123463791;-117144\
    1627603 -45 123463790;54963561192587 -51 123463788;-155210798374951 -50 123463786;-1243510\
    45757951 -51 123463785;-152199942090695 -50 123463783;-57968701324827 -51 123463782;-11399\
    514487049 -51 123463781;-141921521700061 -50 123463780;-37619659095475 -50 123463779;25120\
    036506453 -50 123463728;4234785880779 -46 123463727;5776539292001 -51 123463726;6395160582\
    735 -49 123463724;-61291193711751 -50 123463722;42420797128831 -51 123463721;-255667050372\
    47 -50 123463719;51560993876015 -51 123463718;29504207617829 -48 123463717;5457919821423 -\
    48 123463716;-38222604225009 -50 123463715;7393306551299 -50 123463713;326908165847643 -5\
    1 123463120;188345223421887 -51 123463118;21950912096117 -47 123463056;-6430039743275 -51 \
    123463055;-151254394337237 -50 123463054;165013016101447 -51 123463052;35801837633939 -51 \
    123462960;16035412048493 -47 123462959;-139786901156233 -50 123462958;94141777047661 -51 1\
    23462956;-33912183475129 -51 123462954;7093323386339 -51 123462953;21641101340691 -48 1234\
    62864;34480385466397 -50 123462863;299694686803911 -51 123462862;-221460344455687 -51 1234\
    62860;-12228064282953 -50 123462858;5818057580775 -51 123462857;-17637041986567 -49 123462\
    855;-61418424695081 -51 123462854;223139243087117 -51 123462800;-1025636686375283 -51 1234\
    62799;46674315020881 -50 123462798;-267077231461611 -51 123462796;-172096773664659 -50 123\
    462794;16229892422161 -51 123462793;85727138336817 -51 123462791;-231872215347553 -51 1234\
    62790;33099045280181 -48 123462789;-1893972171277 -51 123462788;18123118012591 -49 1234627\
    66;75976217681449 -51 123462764"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 1978).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.rows).drop 442).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 442 512
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 6037).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows).drop 405).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 405 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 1978).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 6037).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "110769434504309 -51 123462761;-617591\
    83147687 -49 123462758;-62223797441449 -51 123462756;-12369171698763 -48 123462755;-126188\
    536760183 -51 123462670;110096748865815 -51 123462668;51793905147329 -51 123462665;-131494\
    52842665 -51 123462662;-16038894367195 -49 123462660;-23015305714709 -50 123462659;-228756\
    6300173 -50 123462656;263968505733407 -51 123462096;146582467592015 -50 123462094;12763142\
    80899589 -51 123461840;931486134003173 -51 123461838;12397351419583 -50 123461834;15284665\
    727377 -51 123461833;5350819257111 -51 123461831;271989371102711 -51 123461830;90043952488\
    551 -48 123461776;112343999717549 -50 123461775;1237818880372843 -51 123461774;19578228419\
    6237 -51 123461772;512215728276021 -51 123461770;144303727504853 -50 123461769;64093165022\
    0091 -51 123461767;-8042491066669 -51 123461766;240460861562377 -50 123461765;819566788021\
    321 -51 123461764;475511063177593 -51 123461742;-513699836403813 -51 123461734;65235663836\
    69 -51 123461732;27785197184445 -51 123461731;-142586166307189 -51 123338224;198999442037\
    3 -47 123338223;123213271096397 -51 123338064;-41820107860031 -51 123338063;-1311179086356\
    1 -49 123338062;-3593818453593 -51 123338058;62698601304729 -50 123338032;-64483365627337 \
    -51 123338031;10003183756941 -51 123338030;-38827195607311 -51 123338028;4643744792267 -4\
    6 123338026;-60558102461 -48 123338025;23534798990037 -50 123337935;12759773895957 -49 123\
    337930;-3723459846139 -47 123337929;2667764893077 -51 123337926;18864202229157 -50 1233379\
    03;-16886544968813 -50 123337898;24697308021201 -51 123337897;-13152596415329 -49 12333789\
    4;4273365649271 -49 123337893;-17487461357825 -49 123337840;-93465834548689 -51 123337839;\
    9963265128585 -51 123337838;-9034762525223 -49 123337836;19170619253873 -51 123337834;-975\
    96238410359 -51 123337833;-1554868440595 -50 123337830;-16927413793511 -49 123337829;-2579\
    5187069777 -51 123337828;-10929346096903 -49 123337827;333111773277 -48 123337807;17213137\
    476047 -51 123337802;-8193612540743 -51 123337801;-20595575373271 -50 123337798;-817068196\
    5651 -50 123337797;-38783820154667 -50 123337795;22447921472875 -51 123337794;-65132788530\
    477 -51 123337744;2372533511409 -49 123337743;88266047156925 -51 123337742;667786512961 -5\
    0 123337740;8549296716163 -51 123337738;-18594272139535 -49 123337737;4617003783725 -49 12\
    3337734;-51454704742743 -51 123337733;-69651970510097 -51 123337732;-52681606864371 -50 12\
    3337731;3684046441169 -48 123337730;-25068874459931 -50 123337729;29832104833601 -51 12333\
    7728;23783215329891 -51 123336208;17179425482601 -51 123336176;22893302381775 -49 12333617\
    5;40185823899037 -50 123336144;101022046986717 -51 123336143;60599218700047 -51 123336142;\
    -52875399654341 -49 123336080;-61536165243751 -51 123336079;112846107275249 -51 123336078;\
    54588852027801 -50 123336076;75001120579957 -51 123336016;22227555466259 -50 123336015;361\
    87118498199 -50 123336014;4350038808555 -48 123336012;-77844226631691 -51 123336010;290145\
    0147615 -46 123335984;-11428792097859 -50 123335983;-2517460034839 -48 123335982;-23533404\
    631527 -51 123335980;-87871282323317 -51 123335978;-23634299289971 -51 123335977;-32618509\
    210625 -51 123335888;38788490224851 -50 123335887;-12633304649363 -49 123335886;-698109228\
    20389 -51 123335884;-349566496983 -44 123335882;32076002992569 -50 123335881;2562837054735\
    7 -51 123335878;10823339563395 -51 123335856;44995114635429 -51 123335855;1590211284421 -4\
    5 123335854;35883167953577 -50 123335852;3503953968925 -47 123335850;-99846288227575 -51 1\
    23335849;-45883575414053 -51 123335846;-13248307133877 -49 123335845;-75011020823011 -50 1\
    23335824;-82488565681617 -51 123335823;8293963100723 -50 123335822;6587718379103 -51 12333\
    5820;-36143124395109 -49 123335818;-12646776166453 -49 123335817;-13195316034261 -50 12333\
    5814;42036285593367 -50 123335813;-8066300229277 -50 123335812;-24249067257667 -51 1233357\
    92;18211773303501 -51 123335791;-112027172525043 -51 123335790;-4647094341239 -48 12333578\
    8;-115818115393413 -51 123335786;-161307815129597 -51 123335785;-60516303233179 -51 123335\
    782;14172647356375 -51 123335781;40921002170871 -51 123335780;-1007450679345 -49 123335779\
    \x3b-4846035429013 -51 123335760;-60755495708903 -51 123335759;1431130253761 -48 123335758\
    \x3b-9675447590119 -48 123335756;62847365643315 -50 123335754;-454732597029 -49 123335753;\
    19016989502495 -50 123335750;37228203028257 -51 123335749;-82800123215141 -51 123335748;61\
    32707093243 -50 123335747;-13165552988107 -50 123335746;-77939441430925 -51 123335696;-350\
    5376016601 -51 123335695;181409781838833 -51 123335694;-17724811910961 -50 123335692;25830\
    0337339 -46 123335690;-2628914898893 -49 123335689;7010217728421 -51 123335686;-2739088526\
    7741 -51 123335685;55955773187393 -51 123335684;-18535012200635 -48 123335683;-11382732560\
    3225 -51 123335682;-67788570728281 -51 123335680;-167644544417153 -51 123335152;2349806305\
    479 -47 123335151;8610549698405 -50 123334992;-35989161493819 -50 123334991;4259050284553 \
    -51 123334990;133287275644565 -51 123334986;56970873523425 -51 123334960;14699787366205 -5\
    0 123334959;39147029292213 -48 123334958;13270403562011 -51 123334956;219371665306049 -51 \
    123334954;254546698243683 -50 123334953;-68699692397989 -51 123334863;253908159899587 -51 \
    123334858;142430867528637 -51 123334857;-30985951044175 -51 123334854;-40458701593061 -50 \
    123334831;-42248195056285 -51 123334826;-43000637479017 -50 123334825;-42808848798853 -51 \
    123334822;-277825949439 -46 123334821;-223809220737347 -50 123334768;-50601323449383 -49 1\
    23334767;-45983718495123 -48 123334766;-143919656173885 -51 123334764;-4856743563043 -49 1\
    23334762;141395067379921 -51 123334761;-40558208891269 -51 123334758;-118762108177563 -50 \
    123334757;2392527983641 -45 123334756;217112630965543 -51 123334755;14184434377789 -49 123\
    334735;47169384328729 -51 123334730;72008887466111 -50 123334729;7164376317499 -51 1233347\
    26;12449214688501 -51 123334725;17580946947447 -51 123334723;11050464699269 -51 123334722;\
    -95918623013191 -50 123334128;134013231035625 -51 123334127;43308117148571 -51 123333968;7\
    1406930930889 -51 123333967;11607086118977 -49 123333966;1217714700099 -48 123333962;-6249\
    1744078985 -51 123333936;-3337067944147 -49 123333935;54025205651849 -50 123333934;1003911\
    3502505 -50 123333932;131568477498473 -51 123333930;-7916744109767 -51 123333929;-40170299\
    45381 -51 123333839;131500143448619 -51 123333834;77362077929683 -51 123333833;83427442090\
    31 -48 123333830;-66737749677863 -49 123333807;-46260711461055 -50 123333802;-353427153017\
    807 -51 123333801;-171716241042279 -50 123333798;9476870355273 -48 123333797;-135958964454\
    297 -51 123333744;-46560391174803 -50 123333743;7648556528127 -50 123333742;-4092824348815\
    5 -50 123333740;-26523977613827 -50 123333738;2831329590851 -49 123333737;-38020868439325 \
    -48 123333734;-38491599894689 -51 123333733;-6711901847255 -48 123333732;23541427733659 -5\
    1 123333731;-2222533829963 -50 123333648;-20714822361801 -51 123333647;8740546894987 -51 1\
    23333646;-24189165906291 -51 123333644;46401775919683 -51 123333642;-4957553852925 -50 123\
    333641;-88530159959245 -51 123333638;138956242984589 -51 123333637;3050767422289 -50 12333\
    3636;41314474122425 -51 123333635;19691654213635 -51 123333633;18171784001797 -51 12333363\
    2;8613409426147 -51 123272494;331920885481 -47 123272492;-27219796701293 -51 123272490;851\
    2445450803 -51 123272489;-19614971271 -47 123272206;-75296438765813 -50 123272204;11608761\
    84409 -47 123272201;56272510261255 -51 123272196;27871343536251 -51 123272195;-12598421353\
    107 -51 123272193;2192366498507 -50 123272192;-12749150826165 -50 117439888;29445738997230\
    7 -52 117439887;3595620621813 -49 117439885;-20548965086529 -50 117439884;-7780324755885 -\
    51 117439852;3417173591133 -49 117439851;34244859005045 -50 117439660;-11776877795255 -51 \
    117439659;-139000714575 -45 117439658;179301355534453 -52 117439653;14651211263 -41 117439\
    597;-77783008770221 -51 117439596;15164934127333 -51 117439595;23007102710015 -51 11743959\
    4;-299897356321 -46 117439593;-46427290668763 -51 117439592;579048875515 -45 117439589;-10\
    077091994927 -51 117439588;379980404063479 -52 117439587;28408870705757 -50 117439535;8657\
    5199966067 -51 117439532;-1252189756427 -50 117439531;-9082973946241 -50 117439530;-284169\
    54405359 -50 117439528;-51641464684327 -51 117439527;-5112285378475 -49 117439526;-1149227\
    0014011 -51 117439525;24417134989853 -51 117439523;38099631240085 -50 117439522;-324880794\
    733 -50 117439521;39169654333953 -51 117439500;-5670506974493 -51 117439499;-2807644186130\
    9 -51 117439493;101327572242725 -51 117439491;-13684626196719 -51 117439489;14293233451701\
    7 -52 117439488;9910451617917 -51 117438864;27069309195345 -49 117438863;60736807401381 -5\
    1 117438861;5930470130755 -51 117438860;-9228781189635 -51 117438828;2521836688873 -48 117\
    438827;47401249557335 -51 117438636;-1372478517817 -46 117438635;935134606889 -46 11743863\
    4;72801218111455 -50 117438629;3677269658587 -49 117438573;-126484877384619 -51 117438572;\
    2343936735177 -51 117438571;-19446044679123 -49 117438570;-44128065314617 -51 117438569;-1\
    6756069472103 -50 117438568;-2105196116179 -49 117438565;13011121969237 -51 117438564;2000\
    05059458723 -51 117438563;-31697351429811 -51 117438511;-20921876395055 -51 117438508;1140\
    7534061441 -49 117438507;5722502404697 -51 117438506;65006769984197 -50 117438504;-5412578\
    587005 -48 117438503;-15764081642823 -49 117438502;-12302661037711 -51 117438501;-43704364\
    90859 -49 117438499;243441462358995 -52 117438498;202883354499641 -52 117438497;2375561643\
    81075 -52 117308912;52475104118893 -51 117308911;14002001923329 -50 117308816;-58782908078\
    5 -46 117308815;40062413457245 -52 117308813;809262167665 -47 117308812;-2676347918163 -4\
    9 117308783;8463843199379 -50 117308780;10306322361531 -50 117308779;23955755646973 -51 11\
    7308751;78082632464019 -51 117308748;-48156736872571 -51 117308747;89039142167845 -52 1173\
    08746;47978894957395 -51 117308688;68068056306791 -51 117308687;340123677027 -49 117308685\
    \x3b-87833782024873 -51 117308684;-24777497428947 -51 117308683;49124260301353 -51 1173086\
    82;-1944978409961 -51 117308681;-21376101980725 -50 117308680;-1444210724467 -46 117308623\
    \x3b-32487807933079 -51 117308620;7037855840595 -50 117308619;-54572552575599 -51 11730861\
    8;-15357452418393 -51 117308616;110111868350157 -52 117308614;-16825489085999 -50 11730859\
    1;21761185797903 -49 117308588;-854942875955 -50 117308587;12999279721121 -51 117308586;25\
    538680559911 -50 117308584;-7727067266461 -49 117308582;68057353799385 -51 117308581;19250\
    411394271 -51 117308528;-17662212250165 -51 117308527;-2783599518345 -49 117308525;-523110\
    99641591 -51 117308524;61437636254825 -51 117308523;-1217671249393 -49 117308522;-25325571\
    990997 -51 117308521;-17866372395935 -51 117308520;37585133999985 -51 117308518;-557052599\
    79255 -51 117308517;27913106798047 -50 117308516;-20924010634281 -50 117308515;-2323185485\
    41 -45 117308495;-30186010135187 -51 117308492;-33309856031647 -51 117308491;-99007511018\
    7 -47 117308490;1162577046947 -47 117308488;-5078402885145 -49 117308486;-19705044163047 -\
    50 117308485;-2798826605549 -49 117308483;62879219682811 -52 117308482;20324974686989 -51 \
    117308463;23974735974241 -50 117308460;-882261002103 -46 117308459;409665932673 -49 117308\
    458;-30978726486819 -51 117308456;239689500519 -50 117308454;-21553856097269 -51 117308453\
    \x3b10405758093199 -49 117308451;-46738447967363 -51 117308450;18485613490895 -51 11730844\
    9;67863017948407 -51 117308431;-52903459843613 -51 117308428;-13929181325715 -51 117308427\
    \x3b20061942753165 -51 117308426;11822297482981 -51 117308424;-2609869079503 -49 117308422\
    \x3b12331198605339 -51 117308421;-697020723951 -46 117308419;-19496979468209 -50 117308418\
    \x3b9508991628309 -51 117308417;71855290892675 -51 117308416;191469589582699 -52 117307888\
    \x3b3594382656825 -50 117307887;8360498380723 -51 117307792;-1777609984689 -48 117307791;1\
    80027452791397 -52 117307789;-3619364063007 -50 117307788;-156764254432467 -51 117307759;-\
    18056107648661 -49 117307756;64794617485343 -52 117307755;-256563305021299 -51 117307727;-\
    79404389847113 -51 117307724;-7746869799981 -48 117307723;15976182305805 -52 117307722;-73\
    448782809843 -51 117307664;-55365252429953 -50 117307663;-13567126653723 -50 117307661;-90\
    264643122035 -50 117307660;-49152604116411 -51 117307659;-24913988970567 -49 117307658;-12\
    426586065423 -52 117307657;-27806381461141 -51 117307656;-22649367876901 -51 117307599;712\
    01132585325 -51 117307596;4500989559585 -51 117307595;28896494229533 -51 117307594;-147701\
    43439767 -51 117307592;27303490669025 -51 117307590;-114241202828893 -51 117307567;3442549\
    1325381 -51 117307564;-57400004018183 -51 117307563;-18737965271661 -49 117307562;40606330\
    87641 -49 117307560;9570642286071 -49 117307558;29029274440649 -52 117307557;913974917283\
    5 -49 117307504;-13386934582733 -50 117307503;-9283690642193 -50 117307501;-3869648519253 \
    -48 117307500;46992282494925 -50 117307499;1564173193723 -50 117307498;13640910740637 -51 \
    117307497;-1480573938577 -46 117307496;91685166476247 -51 117307494;-10234943850613 -49 11\
    7307493;-16797724716987 -52 117307492;-7815146262773 -51 117307491;25648293989339 -50 1173\
    07471;14602431368023 -50 117307468;-20383423508683 -51 117307467;21335437281291 -51 117307\
    466;33221550738011 -51 117307464;-10494589823273 -50 117307462;-60388217345145 -50 1173074\
    61;108238471036139 -51 117307459;101156883883619 -52 117307458;42675308233269 -50 11730743\
    9;21691520105185 -51 117307436;32809274430109 -51 117307435;-1210839862437 -49 117307434;2\
    1447322486977 -51 117307432;-63188860653481 -51 117307430;-37115700986691 -51 117307429;14\
    982356298603 -51 117307427;17583850425681 -51 117307426;80232334831903 -51 117307425;-4306\
    309949685 -49 117306768;-26612249770603 -51 117306767;95908112348125 -51 117306765;5798067\
    0052157 -51 117306764;-44031127219529 -51 117306732;24021306986591 -51 117306731;-57018976\
    91029 -49 117306543;554848089955 -48 117306540;19830777270201 -51 117306539;1430509266201\
    1 -49 117306538;21089484580501 -52 117306533;23021224556413 -51 117306480;-5663449584581 -\
    50 117306479;248662433929 -50 117306477;6247886165011 -48 117306476;-2766688071463 -50 117\
    306475;50390889816471 -51 117306474;39015811874623 -51 117306473;-5984107593189 -51 117306\
    472;35012637741685 -50 117306469;40913831817563 -51 117306468;24836964493245 -51 117306467\
    \x3b-13767430986213 -50 117306447;-4226253512425 -50 117306444;-6195700103465 -49 11730644\
    3;-2922112608595 -50 117306442;-25189368455819 -51 117306440;1550686942671 -47 117306438;2\
    1876243470605 -51 117306437;15903109809035 -50 117306435;67045661843705 -52 117306434;1685\
    651004085 -49 117306380;-2978884677493 -51 117306379;-8848406438283 -51 117306373;-5963132\
    143999 -51 117306371;-2831387563081 -47 117306370;105763007831 -48 117306368;-220841558596\
    01 -51 117305744;-45580234005989 -51 117305743;260164425632409 -51 117305741;371368840037 \
    -47 117305740;-37611404220569 -50 117305708;46129591338775 -50 117305707;-98078992949869 -\
    51 117305519;-107924486230675 -51 117305516;-43964765392337 -51 117305515;-54846846864807 \
    -49 117305514;106113384202613 -50 117305509;91636588298767 -50 117305456;66820558799137 -5\
    1 117305455;-17260412418263 -50 117305453"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 2490).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.rows).drop 442).take 506 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 442 506 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 6549).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows).drop 405).take 511 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 405 511 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1017
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 2490).take 506)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 6549).take 511) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013
end
end

/- ENReplay.Coefficients.Merge04Part0060Slice014 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "22750746742359 -51 117305452;-2090532\
    05064235 -51 117305451;-51130080193103 -51 117305450;-30770092460087 -50 117305449;1800221\
    522543 -51 117305448;-215546073374675 -50 117305445;196053934616147 -52 117305444;-5527570\
    360585 -51 117305443;-49670991541175 -51 117305423;123495544687231 -51 117305420;-24099296\
    161453 -51 117305419;22299885661955 -49 117305418;-150010932074027 -51 117305416;169436594\
    58097 -49 117305414;30662745982553 -51 117305413;-21538787854159 -51 117305411;33575350714\
    5803 -52 117305410;61379199482807 -51 117304816;40568763348567 -50 117304815;853259512857 \
    -45 117304720;-13805165762195 -51 117304719;39414337307167 -51 117304717;8119927112571 -5\
    1 117304716;5004471056363 -50 117304687;21860665797197 -51 117304684;59139217561319 -52 11\
    7304683;1944351834331 -50 117304495;-39966967914285 -51 117304492;37792597944667 -50 11730\
    4491;-4400813704421 -48 117304490;3977562620321 -48 117304485;137280834242473 -51 11730443\
    2;38356808852677 -50 117304431;2969783473977 -47 117304429;-7673197237283 -48 117304428;26\
    798190549935 -50 117304427;-35469628722965 -51 117304426;-3727946948635 -48 117304425;-756\
    5000395433 -51 117304424;41078721528487 -50 117304421;74809062877793 -51 117304420;7317159\
    4570087 -51 117304419;113136117215391 -51 117304367;-2592896225717 -49 117304364;192553154\
    68379 -51 117304363;-60356444373523 -51 117304362;6250362735145 -50 117304360;606187474599\
    9 -51 117304358;73259425741307 -51 117304357;64631985264723 -50 117304355;91087571805099 -\
    52 117304353;29120177162311 -50 117304335;-1128869831313 -51 117304332;-26385532652603 -5\
    1 117304331;-1459598917573 -51 117304325;1125068350831 -49 117304323;-25463969094243 -51 1\
    17304321;2188299514093 -48 117304320;1361629044389847670185 -77 117303792;3472997353052426\
    59571 -73 117303791;571426832234393223101 -76 117303696;-336558609792690598815 -73 1173036\
    95;-33691142978155 -51 117303693;-400247074391 -49 117303692;26255842512181731395445 -77 1\
    17303663;-21489400816407 -51 117303660;-65753185606041 -52 117303659;716079062903536008978\
    1 -77 117303471;5071140127232092909243 -76 117303468;-2922131190281468257039 -75 117303467\
    \x3b-853142950330830694791 -73 117303466;2847562614781194348677 -75 117303461;201686262164\
    87265458587 -76 117303408;-17057145750052491373665 -77 117303407;-307842906415904930195 -7\
    6 117303405;-475555008296242837551 -77 117303404;28584706320181188049901 -77 117303403;909\
    9112549938108281749 -77 117303402;454830802272920674101 -74 117303401;-7712095186009399589\
    25 -73 117303400;23365584384752680456109 -77 117303397;-253450818710334278853 -75 11730339\
    6;-7797443692124715556045 -77 117303395;25845729282799714269017 -76 117303343;-31763705124\
    097 -51 117303340;-67518330378195 -51 117303339;-1864269391826023100617 -76 117303338;2282\
    5073892479081010171 -77 117303336;6913547945911 -49 117303334;-378014350109280266853 -74 1\
    17303333;6928472562166809810435 -76 117303331;127166387765157 -52 117303329;1267598727908\
    5 -50 117243280;90950638364797 -50 117243279;159258143291409 -51 117243277;7118028485249 -\
    49 117243276;-22949135437653 -51 117243244;43673956147915 -51 117243243;147872459272007 -5\
    1 117243212;4954747241303 -50 117243211;364789934538959 -52 117243210;-14093429245255 -49 \
    117243149;16765830342541 -50 117243148;5667151072305 -49 117243147;-1412067679289 -51 1172\
    43146;159073306451725 -52 117243145;433795651922709 -52 117243144;-35004602557229 -51 1172\
    43052;-21703377190391 -51 117243051;-12650800441989 -49 117243050;-41625802301675 -50 1172\
    43048;42479918252921 -49 117243045;27230851200537 -51 117242989;36725296309551 -51 1172429\
    88;-3655508737877 -47 117242987;67670396139183 -51 117242986;-933742123297 -47 117242985;-\
    3528084335637 -49 117242984;-37475443539127 -51 117242981;191552603624929 -52 117242980;18\
    2298549488747 -51 117242979;1181309651389 -51 117242927;-3969793573917 -48 117242924;97589\
    00653353 -50 117242923;-67883129051745 -51 117242922;-54606598624809 -50 117242920;4433421\
    0805321 -51 117242917;-67770156120705 -51 117242915;91093815369903 -51 117242914;395308474\
    595403 -52 117242913;17124287681321 -51 117242892;-4899760813727 -50 117242891;-9784880346\
    613 -49 117242890;-2231083809611 -51 117242888;44296258406563 -51 117242885;1963008718767\
    5 -51 117242883;-34690616254147 -51 117242881;324168874102341 -52 117242880;6862218120486\
    1 -49 117242256;906323150325605 -52 117242255;222089704824847 -52 117242253;2634159843910\
    3 -49 117242252;10383986810813 -49 117242220;-28297617333959 -52 117242219;47137549292243 \
    -51 117242188;56656088746669 -51 117242187;-7754637434619 -50 117242186;5811298832095 -46 \
    117242125;128132929883273 -51 117242124;2116483534493 -48 117242123;-94757940564529 -50 11\
    7242122;-61360365875289 -51 117242121;59545087463955 -50 117242120;-19440291239241 -50 117\
    242028;-18572223609941 -50 117242027;-3228833234777 -47 117242026;-20350464783131 -51 1172\
    42024;52266137587717 -49 117242021;-76289817174765 -50 117241965;-257959763331939 -51 1172\
    41964;12612393175743 -49 117241963;-59292982862067 -50 117241962;40732602950919 -50 117241\
    961;-428748601109 -46 117241960;-3111435598627 -48 117241957;-14212149800681 -52 117241956\
    \x3b13057015910269 -47 117241955;95200462197739 -50 117241903;-73427052468913 -51 11724190\
    0;42639912849777 -51 117241899;-45260968297115 -51 117241898;-149189779712363 -51 11724189\
    6;-50398315751875 -50 117241893;-7524867834839 -49 117241891;77353609246255 -50 117241890;\
    36249573707091 -50 117241889;331550746488811 -52 117239280;142215537768841 -51 117239279;-\
    108418118031295 -51 117239184;-20924360791817 -51 117239183;109023009283175 -52 117239181;\
    7552779309803 -48 117239180;75992280976085 -51 117239151;-93038930772395 -51 117239148;356\
    02278813145 -52 117239147;45528796156741 -49 117239119;-43169200105877 -51 117239116;93334\
    76564675 -48 117239115;83423931558441 -51 117239114;10346566502527 -48 117239056;208090387\
    46709 -49 117239055;-107254978375181 -51 117239053;-37319124201167 -50 117239052;547023412\
    06417 -51 117239051;-20049133927391 -51 117239050;35134570562065 -49 117239049;57151678021\
    835 -51 117239048;-12166409261671 -49 117238959;-104628999601047 -51 117238956;-7122878595\
    191 -51 117238955;-64128163737401 -51 117238954;-53169235184789 -51 117238952;138717880738\
    45 -49 117238949;15750090537533 -51 117238896;34069144891595 -50 117238895;-5197765620965\
    9 -50 117238893;-101778857035731 -51 117238892;-30370741870845 -50 117238891;-145453374896\
    057 -51 117238890;-28433695231145 -50 117238889;-169479835851813 -51 117238888;58819755043\
    259 -51 117238885;96095798864199 -51 117238884;108102460044117 -51 117238883;-259679529203\
    01 -51 117238831;-15905291290977 -50 117238828;939434813225 -48 117238827;-62345073043865 \
    -51 117238826;61874724264525 -51 117238824;-43488594181213 -51 117238821;59745599051997 -5\
    1 117238819;33040573705945 -51 117238817;2201886435721 -50 117238799;-2631589307777 -49 11\
    7238796;-4321808476297 -48 117238795;4954009681015 -46 117238794;16649861601269 -50 117238\
    792;908324674699 -50 117238789;38839098620843 -51 117238787;4545040079781 -50 117238785;79\
    77381354939 -51 117238784;-10803273240953577720979 -77 117238256;20574352164191879806235 -\
    77 117238255;1786430363032900298039 -77 117238160;14874428894663550141015 -76 117238159;10\
    2918624567239 -51 117238157;136062509284279 -51 117238156;2129759906446772161605 -77 11723\
    8127;8751042404377 -50 117238124;1143117049515 -50 117238123;-6889354516768629990381 -76 1\
    17238095;-5527861479858877090997 -77 117238092;1990686543030819489895 -76 117238091;-37082\
    33823091449696259 -77 117238090;790297858100115791453 -74 117238032;-159099687394624981533\
    73 -77 117238031;-380517583052609858067 -76 117238029;-1997184031124082699185 -76 11723802\
    8;-1069290786010621149457 -75 117238027;-42221057047899299482955 -77 117238026;-8729102584\
    86477236831 -74 117238025;-368590358433241697043 -74 117238024;-133717934620777292703 -68 \
    117237935;-1260617412795394964667 -73 117237932;-1955754246867999411097 -77 117237931;-111\
    3607346460209082969 -75 117237930;4653829653248734946645 -77 117237928;1206119660980134989\
    3373 -77 117237925;-9449228260405701831667 -76 117237872;-411575140752722630231 -73 117237\
    871;-1612788591876618577991 -75 117237869;-7378889508256172264701 -77 117237868;5263584345\
    754561308857 -77 117237867;-13476509693403417675969 -76 117237866;6297110901059190025045 -\
    76 117237865;-10048121004594068148163 -75 117237864;4118094727810534477469 -77 117237861;1\
    0663779838572952021403 -77 117237860;-44792883714104578955 -73 117237859;-8744640895886034\
    318333 -77 117237807;-18682537767821 -49 117237804;17422673533443 -49 117237803;4384211538\
    28491592741 -73 117237802;707483286907642337191 -77 117237800;-4336695445038653347047 -76 \
    117237797;-10752970908595707486501 -77 117237795;-3240879319771 -50 117237793;-41465614938\
    389 -50 117237136;267147121142945 -52 117237135;-16307179864425 -51 117237133;403957728318\
    61 -50 117237132;-3331277539649 -50 117237100;186677118729 -50 117237099;-87897686236553 -\
    51 117236908;-18358067441593 -50 117236907;-19162861041861 -50 117236906;328155361407149 -\
    52 117236901;-3245059381953 -45 117236845;-36225810132101 -50 117236844;33951643015241 -5\
    0 117236843;-199360618375065 -51 117236842;25977472167425 -51 117236841;-29464375964407 -5\
    1 117236840;2396900741559 -50 117236837;51525324852291 -50 117236836;119674769327117 -50 1\
    17236835;-36098598638367 -51 117236748;-33060459278931 -51 117236747;3727294608587 -49 117\
    236741;9468875963765 -51 117236739;167450200762887 -52 117236736;-1947787837521 -52 116915\
    632;-39567032072217 -51 116915629;36973457318711 -50 116915600;113063047587169 -51 1169155\
    99;-11988226553909 -50 116915597;-3129657253409 -49 116915596;25962425785811 -50 116915565\
    \x3b-16621093474545 -51 116915564;4839323318283 -51 116915563;-14299476591559 -51 11691553\
    3;-6305855341253 -51 116915532;-24114608714815 -51 116915531;19534954434843 -50 116915530;\
    -7568538071565 -49 116915469;-29303521266161 -50 116915468;-9621921486185 -51 116915467;-3\
    590986134917 -48 116915466;45305890319663 -51 116915464;26132392503017 -49 116915408;14597\
    063623945 -50 116915407;6300395019381 -49 116915405;594551807279 -50 116915404;-1059918036\
    2831 -50 116915403;-4203830069669 -51 116915402;-22840481089093 -51 116915400;-58886985242\
    81 -52 116915399;-23268858703765 -51 116915398;245660455041 -43 116915373;-24354711050387 \
    -50 116915372;-2330680820301 -50 116915371;701828890799 -50 116915370;28575787121515 -51 1\
    16915368;8158194828635 -51 116915366;16089770505487 -52 116915365;242725269709 -51 1169153\
    41;12895910926243 -51 116915340;41163191960507 -51 116915339;410187338751 -49 116915338;-1\
    314539886615 -47 116915336;-9736409813431 -50 116915334;2196068491079 -50 116915333;782863\
    18527077 -52 116915332;-91365939923351 -51 116915309;-30801939087475 -50 116915308;2169420\
    6821607 -50 116915307;4099489957361 -49 116915306;-16196804938377 -50 116915304;1065649831\
    3487 -49 116915302;-27983423557991 -50 116915301;-47957835742005 -51 116915300;13985033567\
    2755 -52 116915299;-22404325767787 -51 116915248;4419408888147 -51 116915247;222188903849\
    5 -50 116915245;14949503146455 -49 116915244;25741490571759 -50 116915243;3297862639981 -5\
    0 116915242;3079151762155 -49 116915240;-13520969176257 -49 116915239;-2658125955777 -49 1\
    16915238;-3194375499125 -51 116915237;-9623646609033 -49 116915236;1989127547483 -47 11691\
    5235;5260452320465 -51 116915234;11148181789873 -51 116915233;-2856599533709 -51 116915213\
    \x3b-16996759561497 -50 116915212;9625970290557 -49 116915211;-12915921637611 -50 11691521\
    0;-19655645077621 -51 116915208;-10191365327517 -49 116915206;1355028375093 -51 116915205;\
    1481924832213 -47 116915204;40605640056003 -51 116915203;-18136156345763 -51 116915201;360\
    3399335483 -48 116915200;140653393443143 -52 116914608;-4561475742907 -50 116914605;698718\
    20568471 -51 116914576;31809726103641 -50 116914575;248527933099 -45 116914573;-1192221582\
    5543 -50 116914572;5225552357091 -49 116914541;-27780924183773 -51 116914540;-353902602231\
    17 -51 116914539;-14105710983523 -51 116914509;18992367766567 -50 116914508;-948649505137 \
    -50 116914507;71865100167249 -52 116914506;43030441770907 -50 116914445;10976891641131 -4\
    9 116914444;-31966060295751 -50 116914443;52601040400863 -51 116914442;71229920167981 -50 \
    116914440;-7841865876073 -50 116914384;7519080855309 -50 116914383;669989257595 -51 116914\
    381;26703365367001 -51 116914380;26568428859611 -50 116914379;2768206051431 -49 116914378;\
    10559112951369 -50 116914376;66128217613501 -52 116914375;10468237043009 -49 116914374;729\
    68917433195 -50 116914349;7030588629267 -49 116914348;-13310376104933 -49 116914347;225557\
    42519155 -49 116914346;9013735822651 -49 116914344;54205580319033 -51 116914342;5224159159\
    2289 -51 116914341;-55892717071841 -51 116914317;-6352644318555 -50 116914316;168375742032\
    7 -48 116914315;-47100297049329 -51 116914314;-8466749829211 -49 116914312;-5905719654711\
    9 -51 116914310;22305811029133 -51 116914309;35274220746241 -50 116914308;-32906272511027 \
    -50 116914285;-27914726471425 -51 116914284;-14585085068679 -50 116914283;34085472491001 -\
    50 116914282;-65588350253715 -51 116914280;-5643495886687 -49 116914278;-77069390314059 -5\
    1 116914277;6271423038013 -47 116914276;164687345352435 -52 116914275;-30001003674405 -50 \
    116914224;-18367276737071 -51 116914223;-16868686387723 -50 116914221;-19497480195929 -50 \
    116914220;-37640362984871 -50 116914219;-31726674200987 -49 116914218;2592400700241 -50 11\
    6914216;12780668041545 -51 116914215;-1255715015749 -51 116914214;-736235609939 -48 116914\
    213;66157990473363 -51 116914212;196150059707 -46 116914211;23995007286309 -49 116914210;-\
    1241909936921 -48 116914209;54492651500895 -51 116911632;184717980141297 -51 116911600;529\
    98904641273 -51 116911599;-20154748212933 -51 116911536;9616729216189 -48 116911535;-72375\
    74276817 -51 116911533;24161919092677 -50 116911504;-21193229288583 -50 116911503;-4596356\
    121573 -51 116911501;1819696425449 -47 116911500;568756153447 -47 116911472;-5087690262361\
    9 -51 116911471;-324951282455 -48 116911469;8338831260385 -49 116911468;-13944017947813 -5\
    1 116911467;31839609461879 -50 116911440;18279522581549 -50 116911439;-80810106565151 -51 \
    116911437;-79010293928557 -51 116911436;5001453484611 -51 116911435;-16200017027999 -51 11\
    6911434;-1627226208871 -47 116911376;87149491088855 -51 116911375;9060636654155 -49 116911\
    373;-7588029743247 -51 116911372;-20814595614899 -50 116911371;-2739605213137 -51 11691137\
    0;-15695855049815 -50 116911368;-46559735086997 -51 116911344;-33977775805359 -51 11691134\
    3;-56698959763363 -50 116911341;-80786386370261 -51 116911340;-23185132517013 -50 11691133\
    9;50159483043567 -51 116911338;22092177603745 -51 116911336;1308610889801 -48 116911335;-2\
    726244776713 -49 116911312;26499199495763 -51 116911311;32871058070671 -51 116911309;30501\
    252194861 -51 116911308;-62667332494417 -51 116911307;-51165176981945 -51 116911306;-35234\
    297476405 -50 116911304;5000050442925 -48 116911303;-3974941956455 -51 116911302;-15135191\
    834841 -49 116911280;-72168183917083 -51 116911279;26495471534071 -50 116911277;-145728281\
    00265 -50 116911276;-1055785642661 -45 116911275;-48726822301553 -51 116911274;-5319000236\
    109 -51 116911272;-52333561020417 -51 116911271;-63084499700281 -51 116911270;179219728796\
    55 -50 116911269;-249993968265 -48 116911248;51168162737523 -51 116911247;-36965623906643 \
    -51 116911245;63399262169977 -51 116911244;-2451063853471 -49 116911243;1399764543697 -49 \
    116911242;-66199355600419 -51 116911240;37744971625641 -51 116911239;-41439448930631 -51 1\
    16911238;-21929573927929 -49 116911237;48753311397101 -51 116911236;27233626895197 -51 116\
    911216;9501868825117 -51 116911215;-61636070491921 -51 116911213;6809931244639 -50 1169112\
    12"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 2996).take 504) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows).drop 436).take 504 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 436 504 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 7060).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows).drop 404).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 404 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1016
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 2996).take 504)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 7060).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-23021045247057 -50 116911211;3022285\
    6486363 -50 116911210;22522840281135 -51 116911208;24741256076347 -49 116911207;1126922767\
    2215 -49 116911206;6226812771261 -51 116911205;52337018967651 -51 116911204;-3200875076717\
    9 -51 116911203;-1477053516835 -49 116911152;32650968498671 -51 116911151;-6052385871351 -\
    51 116911149;-50608716530011 -51 116911148;-29488159169837 -51 116911147;-40973612634293 -\
    51 116911146;377406888811 -49 116911144;13491049956651 -51 116911143;25910753979777 -51 11\
    6911142;383740433993 -51 116911141;26265985990113 -50 116911140;-17196727162679 -50 116911\
    139;8618610904481 -50 116911137;28076504695969 -51 116911120;64723397058797 -51 116911119;\
    -15892348891011 -49 116911117;-6371645374967 -49 116911116;20836065760353 -51 116911115;-7\
    4633229336325 -51 116911114;-7431116180291 -48 116911112;-52909945172925 -51 116911111;224\
    62542682393 -51 116911110;-5937064920589 -49 116911109;116306092230341 -51 116911108;-2371\
    4561497187 -51 116911107;-14045523483207 -51 116911105;31350298747177 -51 116911104;378955\
    77461307 -50 116910608;13416832970471 -49 116910576;654181072519 -49 116910575;-3639122611\
    2085 -51 116910512;1214516389691 -51 116910511;14249103043021 -50 116910509;8575882400330\
    7 -51 116910480;1888133800207 -49 116910479;5717977999061 -48 116910477;3323790559171 -51 \
    116910476;166250743496641 -51 116910448;31935587472289 -50 116910447;21188710610733 -50 11\
    6910445;-16881888542473 -49 116910444;-40653066344871 -51 116910443;15806333599427 -49 116\
    910416;99690860048093 -51 116910415;133311895743337 -51 116910413;131386968716419 -51 1169\
    10412;47085384384625 -50 116910411;-45528728481129 -51 116910410;197709453945775 -51 11691\
    0352;261534881977873 -51 116910351;-23932705372479 -51 116910349;39941078454121 -49 116910\
    348;14706757329025 -50 116910347;106490349946425 -51 116910346;72684396242545 -50 11691034\
    4;-4639680448647 -50 116910320;-7765224265887 -50 116910319;-619174907927 -50 116910317;47\
    335932161213 -50 116910316;126232973453165 -51 116910315;-19378560607007 -51 116910314;-17\
    92417020901 -46 116910312;-95080067447079 -51 116910311;62550460971463 -51 116910288;11294\
    55606579 -51 116910287;-55733661656855 -50 116910285;-25934788347633 -51 116910284;9225011\
    3258375 -51 116910283;-95559792454413 -51 116910282;194157653099595 -51 116910280;27724945\
    335441 -49 116910279;-2068584217113 -49 116910278;85873263788913 -51 116910256;-7724509889\
    1825 -50 116910255;12292288194693 -50 116910253;19479355640953 -48 116910252;1760374563004\
    27 -51 116910251;-59179221270451 -50 116910250;-84936837238461 -51 116910248;-142758388865\
    9 -46 116910247;-40654136862247 -49 116910246;44598222821875 -49 116910245;-18636737518416\
    1 -51 116910224;-31187810808543 -50 116910223;-29081938773999 -50 116910221;-8031416925478\
    1 -51 116910220;-115407108981075 -51 116910219;-266268127815613 -51 116910218;-68425398805\
    97 -48 116910216;-55857068299317 -49 116910215;-31267878731471 -50 116910214;234046149105\
    9 -51 116910213;41233559359711 -51 116910212;-40129203920387 -51 116910192;-1652941982963\
    5 -51 116910191;-24741147458775 -51 116910189;102550563907877 -51 116910188;-1728645260749\
    1 -49 116910187;95477869699725 -51 116910186;97854746033535 -51 116910184;940536575203 -4\
    9 116910183;9138724931889 -50 116910182;-8942573392327 -51 116910181;1527859758399 -46 116\
    910180;93623228229199 -51 116910179;-385415643061 -47 116910128;9353844487049 -48 11691012\
    7;-72414313229149 -51 116910125;29513009518855 -51 116910124;-81440206141657 -51 116910123\
    \x3b-49147776347 -47 116910122;-2173491503143 -47 116910120;-25659791760331 -51 116910119;\
    -4024908110967 -51 116910118;-27417095818819 -51 116910117;-7885377656571 -50 116910116;15\
    6120183004115 -51 116910115;-26096393510493 -51 116910113;42511494664427 -49 116909488;255\
    06170640423 -50 116909485;4667879430411 -46 116909456;47849976160249 -50 116909455;2185618\
    88544161 -51 116909453;140857323454733 -51 116909452;10320208935001 -49 116909421;13328249\
    171781 -48 116909420;2906962491785 -51 116909419;2450811040655 -47 116909389;-355664110779\
    3 -48 116909388;-47048053468783 -50 116909387;139362854257083 -52 116909386;6912249138457\
    7 -51 116909325;71169145848081 -50 116909324;-5309902840893 -49 116909323;-37843296754081 \
    -51 116909322;84193469788011 -52 116909320;-21494889934451 -50 116909264;-31774370764133 -\
    50 116909263;10053244611923 -49 116909261;545173333189 -49 116909260;-4867635114207 -50 11\
    6909259;39770052357025 -50 116909258;22331542446053 -51 116909256;32735258239567 -51 11690\
    9255;-34676114761965 -51 116909254;72754362120157 -51 116909229;50890141245529 -50 1169092\
    28;4917247805241 -48 116909227;4802894525055 -51 116909226;-3502204524291 -51 116909224;-1\
    1592939248741 -50 116909222;5018648985173 -50 116909221;20814981235367 -48 116909197;22090\
    8223075947 -51 116909196;-4200009247419 -50 116909195;11489983917823 -51 116909194;1530870\
    8134577 -51 116909192;65690210644173 -51 116909190;-18519620100151 -50 116909189;158663464\
    163097 -52 116909188;54358454634173 -49 116909165;65119135160945 -50 116909164;-1573929941\
    0789 -51 116909163;-16337144456153 -51 116909162;57770733130719 -51 116909160;583421140205\
    67 -50 116909158;-48735120377 -43 116909157;-574529549477 -49 116909156;5269189503793 -48 \
    116909155;2991212337825 -50 116909069;-102151195362921 -51 116909068;-48093901498631 -50 1\
    16909067;-3353595851639 -51 116909066;-156802185649 -51 116909064;4783007425473 -48 116909\
    062;39981344199923 -51 116909061;40237284779467 -51 116909060;9196906833089 -51 116909059;\
    39830430428063 -51 116909056;121132709991299 -50 116908464;5139513953171 -46 116908461;109\
    293002944415 -51 116908432;203227197972475 -50 116908431;19773661765459 -51 116908429;1500\
    45757301757 -51 116908428;22666521770687 -49 116908397;-88944904536643 -51 116908396;37528\
    047968957 -51 116908395;-19842351853935 -51 116908365;87015832750203 -50 116908364;-105192\
    016545441 -51 116908363;222484673198461 -51 116908362;54782604472381 -50 116908301;1849563\
    53642011 -51 116908300;-80246412571933 -51 116908299;118523988196857 -51 116908298;3264672\
    54077067 -52 116908296;10267878176233 -49 116908240;-56949235022589 -51 116908239;-3766487\
    7751543 -50 116908237;9117861634921 -49 116908236;5818290028153 -51 116908235;-18108681196\
    297 -51 116908234;-27983110337717 -50 116908232;52647427333877 -51 116908231;5322440505739\
    5 -51 116908230;63218278419915 -50 116908205;-127781178372573 -51 116908204;20248940225977\
    7 -51 116908203;151743821246369 -51 116908202;19403539379499 -49 116908200;16359706469829 \
    -51 116908198;-34756022647883 -50 116908197;27441438009303 -49 116908173;288404416640833 -\
    51 116908172;-13054570957121 -49 116908171;353126963955599 -51 116908170;511568577685 -46 \
    116908168;-205041216860053 -51 116908166;-1830879557387 -46 116908165;84952090595347 -49 1\
    16908164;76653608533495 -51 116908141;184223711900351 -51 116908140;-123326597543195 -51 1\
    16908139;101034029793177 -50 116908138;120836848208761 -50 116908136;-43546683685795 -49 1\
    16908134;152998704705485 -51 116908133;51292025317271 -49 116908132;421029286765593 -52 11\
    6908131;-51567815680125 -51 116907408;45367126898041 -51 116907407;-55970649139245 -51 116\
    907405;9782503594179 -50 116907404;996639508837 -49 116907372;-12574356526897 -51 11690737\
    1;-30582693348709 -51 116907181;5138945005957 -49 116907180;-10982381141663 -50 116907179;\
    66622233115233 -51 116907178;62693320245851 -52 116907173;-34163706028915 -50 116907149;98\
    150869087035 -51 116907148;-11045158915707 -49 116907147;-16963580760325 -49 116907146;-12\
    332854146211 -51 116907144;-15216138063 -51 116907141;3468907380057 -49 116907140;83131794\
    94743 -49 116907056;-57787317108043 -51 116907055;-10143137372251 -49 116907053;-225115872\
    5551 -49 116907052;74019625496233 -51 116907051;649299085251 -49 116907050;-7756745967426\
    1 -51 116907048;2756071209285 -48 116907047;-37992585719123 -51 116907046;32993519588791 -\
    51 116907045;33556951804339 -51 116907044;-1025207709043 -48 116907042;-10763109765467 -4\
    9 116907041;15936844840917 -51 116907020;-27912020851061 -51 116907019;10559073792799 -50 \
    116907013;-5237026214377 -50 116907012;34544238215023 -51 116907009;38315695591865 -51 116\
    907008;-17655059224561 -50 116906384;19324538023881 -50 116906383;10888458845271 -51 11690\
    6381;-261279638369 -50 116906380;129594904937 -42 116906348;9662128022715 -50 116906347;-2\
    667480554457 -51 116906157;-32264278086635 -51 116906156;12239015017521 -51 116906155;-220\
    0865855303 -50 116906154;3413913639699 -51 116906149;-7912606456711 -51 116906125;36921171\
    377127 -51 116906124;19338795305715 -50 116906123;9711514481893 -50 116906122;240709556838\
    9 -48 116906120;-18302373518817 -51 116906117;12593909428009 -49 116906116;-4735140358501 \
    -50 116906032;5804921664279 -51 116906031;-5402693096779 -51 116906029;-44079683416059 -5\
    1 116906028;-409434277391 -46 116906027;-56029461282509 -51 116906026;101178912761897 -51 \
    116906024;82957664082815 -51 116906023;46857411156169 -51 116906022;12158652277317 -48 116\
    906021;-28819506501045 -50 116906020;2472908704123 -49 116906018;5892332843693 -49 1169060\
    17;-7438150343629 -49 116898989;8218352969377 -49 116898986;-3209538695661 -50 116898981;-\
    3558107883267 -49 116898925;-29598112149985 -51 116898924;32549365653153 -50 116898922;-88\
    58979573125 -51 116898920;-15830640669237 -49 116898917;47044035330937 -51 116898915;82216\
    14279319 -49 116898858;24588076120453 -51 116898856;1621796221479 -48 116898855;-245252858\
    78809 -50 116898853;6762476905569 -51 116898851;57695975416107 -51 116898850;-33955121580\
    9 -51 116898849;2292526047843 -48 116898829;29360321466175 -51 116898828;-4691343497249 -5\
    1 116898827;3278908518963 -51 116898821;-7169918946283 -50 116898819;5245281293555 -51 116\
    898817;-10345442299815 -51 116898816;2124401145245 -51 116784656;44714209287043 -51 116784\
    624;4944011081117 -49 116784623;-194381062451 -47 116784560;7859429627619 -51 116784559;27\
    328425752309 -51 116784557;-2829536231063 -51 116784528;49317362676835 -51 116784527;90372\
    81824117 -51 116784525;-9384757033937 -51 116784524;11513696289301 -50 116784496;234272394\
    0071 -47 116784495;27859360310753 -50 116784493;-24638334235 -50 116784492;3715747008783 -\
    50 116784491;-55183384188893 -51 116784464;39192723970715 -50 116784463;15439976772905 -5\
    1 116784461;6157493280011 -51 116784460;63517019723425 -51 116784459;26182500324207 -51 11\
    6784458;10777785989239 -49 116784400;-13282341614627 -49 116784399;24472632878983 -51 1167\
    84397;-23747950223111 -51 116784396;5886329390667 -50 116784395;44487612822767 -51 1167843\
    94;-28673885544061 -51 116784392;-38839374466343 -51 116784336;-81237938528505 -51 1167843\
    35;-16964571875009 -51 116784333;52180997908999 -51 116784332;12565407702165 -50 116784331\
    \x3b9460776568465 -49 116784330;-336172479809 -44 116784328;-27190022432541 -50 116784326;\
    65539833799375 -51 116784304;-65608743357895 -51 116784303;1698543464633 -50 116784301;-23\
    501927827753 -51 116784300;1356235741487 -48 116784299;7553958391497 -50 116784298;4086235\
    9867389 -51 116784296;18125617498159 -51 116784294;2564913513 -47 116784293;3702118847621\
    5 -50 116784272;18736171096689 -49 116784271;9591351322295 -50 116784269;14667433173691 -5\
    0 116784268;-6421194305785 -49 116784267;-11590154079801 -50 116784266;1649523226241 -49 1\
    16784264;44433294153303 -51 116784262;-73649432532223 -51 116784261;5206781645827 -48 1167\
    84260;-117797535250157 -51 116784240;1532672526583 -51 116784239;-52423674403407 -50 11678\
    4237;-16961893836707 -49 116784236;12186751801783 -51 116784235;-23745727141701 -50 116784\
    234;-30153515814817 -51 116784232;-139277729605 -49 116784230;41792851454373 -51 116784229\
    \x3b70459713291475 -51 116784228;-1891558931965 -47 116784227;-37603819740195 -51 11678420\
    8;-7020956260959 -51 116784207;87230323596259 -51 116784205;22455899096105 -51 116784204;-\
    2632943526965 -50 116784203;49184597680849 -50 116784202;-35798767070951 -51 116784200;571\
    63944108741 -51 116784198;-21308123964991 -49 116784197;19192467270689 -51 116784196;-1892\
    1678649177 -51 116784195;-1184484169449 -51 116784194;-53525868222403 -51 116784176;-16353\
    796921221 -49 116784175;75780176009599 -51 116784173;-7372489061079 -50 116784172;-1002749\
    1970981 -49 116784171;32818792691139 -51 116784170;54554151875225 -51 116784168;-300832158\
    7703 -47 116784166;11053319558555 -48 116784165;46555903483115 -51 116784164;-183397754864\
    51 -51 116784163;-20279676404879 -50 116784162;-2377786538217 -51 116784161;2104680007262\
    5 -50 116784144;-11298752512063 -50 116784143;-2461176507491 -48 116784141;-1751925650834\
    9 -49 116784140;45181896188857 -51 116784139;-1419256639543 -51 116784138;11956754352655 -\
    49 116784136;33020800924055 -51 116784134;71150595865039 -51 116784133;-3335016893821 -50 \
    116784132;-29531360312031 -51 116784131;-19464350604253 -51 116784130;-30411600578831 -50 \
    116784129;-8976542336445 -51 116784128;-17042339708307 -50 116783632;60067961583963 -51 11\
    6783600;7714755943411 -50 116783599;-36722483701007 -51 116783536;-6791376165331 -51 11678\
    3535;-15677529456553 -49 116783533;38977637873869 -51 116783504;38604861443575 -51 1167835\
    03;1672127286975 -46 116783501;-19214469368815 -51 116783500;2429083344779 -51 116783472;-\
    51158549271891 -51 116783471;-20607716646123 -49 116783469;-23402143309941 -49 116783468;9\
    15555669703 -50 116783467;-81657218052091 -51 116783440;-23437511490455 -49 116783439;1349\
    7796550685 -50 116783437;7001163329673 -50 116783436;-28716738477609 -50 116783435;6597628\
    742235 -49 116783434;-14164121722945 -49 116783376;14586646156861 -49 116783375;-437201749\
    56745 -51 116783373;28868483664977 -50 116783372;-27056156476163 -51 116783371;74273784125\
    157 -51 116783370;70627700373837 -51 116783368;11173322484313 -49 116783312;-1601238316708\
    03 -51 116783311;-8378726629275 -49 116783309;110584117503607 -51 116783308;-6941557742413\
    5 -51 116783307;13732732337517 -50 116783306;-22570082886759 -51 116783304;-3059212609105\
    5 -50 116783302;-26318536681195 -51 116783280;48241305311587 -50 116783279;-1289167067481 \
    -51 116783277;-953959008069 -47 116783276;-77120885977471 -51 116783275;-3293435004053 -5\
    0 116783274;-7225167566195 -51 116783272;33151336436447 -51 116783270;-19652448079207 -51 \
    116783269;-16606523322829 -50 116783248;-36761097591853 -50 116783247;16484225146603 -50 1\
    16783245;-456964682241 -45 116783244;54432698409987 -50 116783243;-42487083020385 -50 1167\
    83242;-13104116887297 -50 116783240;-42123125816629 -51 116783238;-137763196407231 -51 116\
    783237;19176229151635 -49 116783236;-56837091728265 -51 116783216;1560957541891 -50 116783\
    215;-1582828465597 -45 116783213;-94277560061317 -51 116783212;-18416783580963 -50 1167832\
    11;-44107301722543 -51 116783210;-69724712617677 -50 116783208;-22964089808987 -51 1167832\
    06;13714392042713 -49 116783205;-13141702373379 -50 116783204;62543045790507 -51 116783203\
    \x3b-81856934659109 -51 116783184;-3839572238551 -50 116783183;25321671213789 -49 11678318\
    1;-16916495392021 -49 116783180;-12643044911253 -49 116783179;24501171363313 -49 116783178\
    \x3b31637532997551 -51 116783176;-40724871541395 -51 116783174;-10181458974513 -49 1167831\
    73;9961889810529 -48 116783172;7451657934773 -51 116783171;-3303693263767 -51 116783170"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 3500).take 504) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows).drop 428).take 504 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 428
    504 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 7572).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows).drop 404).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 404
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1016
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 3500).take 504)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 7572).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-24851723505889 -50 116783152;-350298\
    79226373 -50 116783151;9875785592943 -50 116783149;-28414214891551 -49 116783148;854857940\
    55771 -51 116783147;-42658411470597 -50 116783146;1829284295721 -49 116783144;-15943716150\
    7337 -51 116783142;-20922589937175 -51 116783141;-11490259345815 -51 116783140;37758665709\
    023 -50 116783139;85456792665843 -51 116783138;6384656868019 -50 116783137;10715331596251 \
    -51 116782608;-16358460705231 -51 116782576;-14363468945903 -51 116782575;-19520913920123 \
    -49 116782512;-5710096714589 -50 116782511;26142648233745 -50 116782509;54262550299465 -5\
    1 116782480;-124363365305737 -51 116782479;147911366148373 -50 116782477;15365010720043 -4\
    8 116782476;2217409282575 -49 116782448;-23008033173819 -51 116782447;60537054652511 -51 1\
    16782445;-35048078442325 -51 116782444;-30593982736605 -51 116782443;58677935660731 -51 11\
    6782416;15937430162565 -51 116782415;-57498510998763 -51 116782413;-17522845451549 -51 116\
    782412;2074035851517 -47 116782411;19490264750007 -51 116782410;-54356941528425 -51 116782\
    352;46922538571319 -51 116782351;-37806430028635 -51 116782349;10633182794697 -49 11678234\
    8;-34490554960403 -51 116782347;-18323018364459 -51 116782346;-21766605853023 -51 11678234\
    4;-14901823375045 -49 116782288;44071603516757 -50 116782287;-19926447754453 -51 116782285\
    \x3b-12503358548399 -51 116782284;-9135016419673 -48 116782283;-267567168447 -47 116782282\
    \x3b17952093021983 -51 116782280;850193950045 -51 116782278;30450711794077 -49 116782256;3\
    340632291561 -51 116782255;-61177504800271 -51 116782253;-31259701895899 -51 116782252;224\
    8683392083 -49 116782251;-6696141502507 -50 116782250;-89401007768513 -51 116782248;-14933\
    230698611 -48 116782246;-2837679900805 -49 116782245;-41504749073239 -51 116782224;-120332\
    34167491 -51 116782223;-29371740854473 -50 116782221;12181397988301 -51 116782220;-2392613\
    935459 -49 116782219;27814585787545 -51 116782218;6084463021299 -51 116782216;129249196584\
    9 -51 116782214;-22705925361905 -50 116782213;8208863127893 -48 116782212;-10479845760677 \
    -50 116782192;5119941528189 -48 116782191;-25380410382173 -51 116782189;11244261024587 -5\
    0 116782188;-63857956413213 -50 116782187;27344465016635 -51 116782186;-24444618135075 -5\
    0 116782184;-19606267729291 -51 116782182;30525271859501 -50 116782181;871691459641 -50 11\
    6782180;33756435466255 -51 116782179;34633275522329 -51 116782160;2582782976453 -48 116782\
    159;15644039967435 -50 116782157;27569124790391 -50 116782156;-2852022302093 -51 116782155\
    \x3b-48634948810253 -50 116782154;-2452679025041 -48 116782152;35020482280409 -51 11678215\
    0;-69270305104417 -51 116782149;-57152316646295 -51 116782148;62684911921251 -51 116782147\
    \x3b-12523009311425 -51 116782146;-18212798502197 -49 116782096;-1004378218363 -45 1167820\
    95;-15508707333589 -50 116782093;-20186668992359 -51 116782092;-23709636745635 -50 1167820\
    91;-65005451458265 -51 116782090;-1072482288855 -50 116782088;-51246725268821 -50 11678208\
    6;-25352962994665 -50 116782085;-26392117800349 -51 116782084;-331335253011 -47 116782083;\
    538765935331 -48 116782082;22116214354255 -51 116782080;7601941077479 -51 116781584;-51652\
    370014867 -51 116781552;13378860306415 -50 116781551;154249761947483 -51 116781488;-610486\
    52203585 -51 116781487;92226524384609 -50 116781485;-10071280466759 -49 116781456;70474831\
    382931 -51 116781455;-4944648492485 -50 116781453;141950252164229 -51 116781452;1061032139\
    261 -48 116781424;-12497916891439 -50 116781423;227378026628529 -50 116781421;151271300239\
    731 -51 116781420;23520359334791 -51 116781419;143955204171071 -50 116781392;8337353312416\
    7 -51 116781391;177638712050503 -50 116781389;-8723976890053 -50 116781388;22399720349539\
    5 -51 116781387;9184870265415 -48 116781386;48405596855065 -51 116781328;413845513447 -51 \
    116781327;142590425959315 -50 116781325;41552038845275 -49 116781324;141128762360377 -51 1\
    16781323;97870143078745 -50 116781322;32468577244327 -51 116781320;26374456691063 -49 1167\
    81264;-25436364122063 -51 116781263;69417818822277 -49 116781261;-47454023972069 -50 11678\
    1260;76731663233605 -50 116781259;-109477670071961 -51 116781258;110969711037381 -51 11678\
    1256;133739578265073 -51 116781254;163081918874167 -51 116781232;104302819861557 -51 11678\
    1231;44424558972499 -50 116781229;-333270960750181 -51 116781228;50114190446937 -51 116781\
    227;-149072067931875 -51 116781226;65492532977969 -51 116781224;-8373699478045 -50 1167812\
    22;483934688720245 -51 116781221;96762524497863 -51 116781200;-125802271214187 -51 1167811\
    99;-86646252107559 -50 116781197;-14799925306327 -51 116781196;67796580657953 -51 11678119\
    5;21920392874437 -49 116781194;46470516341321 -50 116781192;-115479173437865 -51 116781190\
    \x3b65257043227155 -50 116781189;-35355866556061 -51 116781188;65689292819253 -51 11678116\
    8;97302450645079 -51 116781167;68256659910671 -50 116781165;29776137607239 -50 116781164;-\
    213962177575951 -51 116781163;35769055395333 -50 116781162;16008855023355 -51 116781160;66\
    734505738557 -51 116781158;-25219560745619 -51 116781157;-18400142799677 -48 116781156;427\
    39066175589 -50 116781155;65795737266353 -51 116781136;-3328262877807 -51 116781135;637142\
    665503 -45 116781133;52951547685205 -51 116781132;19591970913725 -50 116781131;22094364730\
    007 -50 116781130;10954159487767 -50 116781128;16679472404997 -50 116781126;3198208546977\
    7 -50 116781125;-86560435679453 -50 116781124;7634945039911 -49 116781123;697861524963 -4\
    9 116781122;7837591516487 -49 116780560;24827824035303 -49 116780528;7973510990819 -50 116\
    780527;-5980878015581 -48 116780464;24436333088479 -50 116780463;4544387550867 -49 1167804\
    61;-14618464727909 -48 116780432;-50340633873 -43 116780431;66375395425107 -51 116780429;-\
    121681037505 -50 116780428;-21171233739019 -49 116780400;33493350659359 -51 116780399;4694\
    4290120165 -50 116780397;-50901958031673 -51 116780396;-8061622706717 -50 116780395;866489\
    61874649 -51 116780368;56412490666181 -50 116780367;891133026473 -49 116780365;-1501945125\
    9461 -51 116780364;1039962669349 -48 116780363;-53492587830499 -51 116780362;-174726919443\
    75 -50 116780304;4759796740583 -48 116780303;3703942547367 -49 116780301;-3918294306099 -4\
    9 116780300;5746560779799 -48 116780299;67584174850849 -51 116780298;-42244850034837 -51 1\
    16780296;9514346358897 -51 116780240;65466873934849 -51 116780239;-5844830902249 -47 11678\
    0237;-308549995797 -44 116780236;33394140061759 -51 116780235;-21487561135049 -50 11678023\
    4;1493783298575 -49 116780232;-76780353680717 -51 116780230;-85157518682841 -51 116780208;\
    -762946456283 -45 116780207;102886644048999 -51 116780205;-49062444353427 -51 116780204;25\
    288682544273 -51 116780203;54216050230021 -51 116780202;29326633693091 -51 116780200;15284\
    46313993 -47 116780198;68420744689885 -51 116780197;-33005831986359 -50 116780176;63904798\
    425719 -51 116780175;-11883607208821 -50 116780173;-16219059439763 -50 116780172;126257993\
    06951 -50 116780171;40973056816419 -51 116780170;29247824315867 -50 116780168;-38584506443\
    575 -50 116780166;13328774740401 -49 116780165;41203855788281 -51 116780164;-662102550126\
    5 -50 116780144;17927534466099 -50 116780143;465288277 -40 116780141;900462071207 -47 1167\
    80140;-7074191474959 -49 116780139;-10546326225483 -51 116780138;16117142137157 -51 116780\
    136;6219172121097 -50 116780134;-15522964682995 -49 116780133;18872984858813 -51 116780132\
    \x3b-3564847894245 -50 116780131;-29453658051363 -51 116780080;66717125808779 -51 11678007\
    9;-36073134542675 -51 116780077;-5709042112029 -50 116780076;31775928911861 -51 116780075;\
    51851865101137 -51 116780074;10348835568319 -51 116780072;14680191403341 -51 116780070;186\
    14197974695 -51 116780069;12715987381981 -51 116780068;-16251444708811 -51 116780067;44005\
    61930051 -48 116780065;26386122598605 -51 116780048;2201582657435 -49 116780047;1695535387\
    3539 -50 116780045;30479212344469 -51 116780044;-12479901806843 -51 116780043;844785467553\
    21 -51 116780042;7569165720019 -50 116780040;7838517730231 -51 116780038;-22584214824233 -\
    50 116780037;-46984665370115 -50 116780036;18879927173025 -51 116780035;58630393437699 -5\
    1 116780033;12928052749249 -49 116780032;-54695732914183 -51 116779536;99914216145155 -51 \
    116779504;-1931133467143 -51 116779503;242903255615099 -51 116779440;-50691105046933 -50 1\
    16779439;-2906475865355 -51 116779437;55128462697421 -51 116779408;167646666481997 -51 116\
    779407;5632439655725 -48 116779405;-3558631756619 -50 116779404;108598285212351 -48 116779\
    376;99222850674395 -50 116779375;101243696276765 -50 116779373;-19503667936653 -51 1167793\
    72;14581107275035 -50 116779371;997186416999341 -51 116779344;160309279027401 -50 11677934\
    3;-204184697779135 -51 116779341;-144397715959323 -51 116779340;130012584392559 -50 116779\
    339;86652399562649 -50 116779338;758084460099691 -51 116779280;30360509708195 -47 11677927\
    9;30653535001743 -51 116779277;43323918371515 -51 116779276;25838776716863 -49 116779275;2\
    5317467516185 -51 116779274;-93367433247381 -51 116779272;643829931225569 -51 116779216;-1\
    2633499394627 -49 116779215;-1960591075549 -46 116779213;1965320491923 -50 116779212;27895\
    390464815 -51 116779211;-82988890733283 -49 116779210;60218987433215 -51 116779208;1662457\
    7221239 -51 116779206;194449568227291 -49 116779184;-33001474613727 -51 116779183;10054527\
    0229935 -51 116779181;-7379177864187 -48 116779180;61515466287845 -50 116779179;-163898008\
    230085 -50 116779178;-321066011467627 -51 116779176;-18438563655715 -51 116779174;26039762\
    0922575 -51 116779173;-2925808310715 -44 116779152;-148840837063321 -51 116779151;-1328583\
    5345211 -49 116779149;165049814142083 -51 116779148;623583507490531 -51 116779147;91475649\
    9145167 -51 116779146;63366105460443 -50 116779144;422404481765173 -51 116779142;930995661\
    8491 -46 116779141;82831471973117 -51 116779140;4735902609491 -47 116779120;4279620551419\
    1 -49 116779119;14184101025689 -49 116779117;16898269348677 -51 116779116;-32109343029701\
    1 -51 116779115;952133498869 -48 116779114;10228264623813 -46 116779112;-104138504603173 -\
    51 116779110;-27813253668313 -50 116779109;43563861270299 -50 116779108;45004138432055 -5\
    1 116779107;108389461673699 -49 116779056;-7867062734585 -50 116779055;-13349109967283 -5\
    0 116779053;35210655488047 -51 116779052;-218653498485 -44 116779051;-71728637310833 -51 1\
    16779050;202635106688959 -51 116779048;4960455885001 -49 116779046;72169360586441 -51 1167\
    79045;219870759062211 -51 116779044;-126977854036169 -51 116779043;48788524769333 -51 1167\
    79041;16870968818053 -49 116778512;43361371820047 -51 116778480;5763258795933 -49 11677847\
    9;4088587419531 -47 116778416;-41400362503911 -50 116778415;51965228787575 -51 116778413;2\
    7356143818609 -48 116778384;51043016384815 -50 116778383;200603155141639 -51 116778381;313\
    97714269661 -49 116778380;-3669306694487 -51 116778352;-32048596828991 -51 116778351;21257\
    23143813 -48 116778349;-16516220701821 -50 116778348;2934862329063 -50 116778347;161769192\
    662589 -51 116778320;106663912343137 -51 116778319;16427680982461 -50 116778317;1091758965\
    8563 -49 116778316;9268790404485 -51 116778315;3357175517123 -50 116778314;-2096260481514\
    5 -51 116778256;135309084191737 -51 116778255;2267933712659 -50 116778253;9229096706367 -4\
    8 116778252;-1352582666591 -51 116778251;42357612943109 -51 116778250;39052820466193 -51 1\
    16778248;-10599009077577 -48 116778192;-45490769000295 -50 116778191;3701018091275 -49 116\
    778189;1189582835991 -45 116778188;7528591421617 -51 116778187;81410201957459 -51 11677818\
    6;12750615495475 -51 116778184;-13575414469065 -50 116778182;38878633184173 -50 116778160;\
    79778569977401 -51 116778159;103574724782029 -51 116778157;180335277865831 -51 116778156;1\
    13893382649113 -51 116778155;3648529811915 -51 116778154;-6340302713117 -50 116778152;-204\
    34679462537 -49 116778150;1037178305487 -46 116778149;8786188949679 -48 116778128;52899391\
    877899 -51 116778127;89339965864935 -51 116778125;58711818290341 -50 116778124;20407838382\
    579 -51 116778123;26886035106731 -50 116778122;13967067723661 -50 116778120;15416874112164\
    9 -51 116778118;-17255355988855 -51 116778117;-10984191034903 -51 116778116;2604000915206\
    3 -49 116778096;92273275269249 -51 116778095;163443299404811 -51 116778093;20135730466237\
    7 -51 116778092;76132330494155 -51 116778091;86268634372769 -50 116778090;57272232230133 -\
    51 116778088;-42639435180699 -51 116778086;-60823524699941 -51 116778085;-38919116330735 -\
    49 116778084;-93817497243965 -51 116778083;-154209118960341 -51 116778000;-22962487833825 \
    -51 116777999;-21082907846701 -51 116777997;-99049540737997 -51 116777996;54375777600521 -\
    51 116777995;-8797149139245 -51 116777994;19076026140745 -50 116777992;3902666153321 -51 1\
    16777990;-2676081304537 -45 116777989;-43372516065463 -51 116777988;-51134912673185 -51 11\
    6777987;35436733656251 -50 116777984;49186346494849 -51 116777488;79929981962129 -51 11677\
    7456;105190822063227 -51 116777455;266875680788801 -49 116777392;-576690919787489 -51 1167\
    77391;178963865839807 -51 116777389;866266922300621 -51 116777360;635388678495441 -51 1167\
    77359;106922913587973 -51 116777357;23101888763499 -49 116777356;419882733397957 -51 11677\
    7328;11890879549377 -49 116777327;-30109091018751 -48 116777325;-76923177417799 -51 116777\
    324;18472791052461 -51 116777323;776947563563115 -51 116777296;9938508282531 -47 116777295\
    \x3b-191761321017689 -50 116777293;-450194077749341 -51 116777292;-65009166118871 -51 1167\
    77291;-80764359733525 -51 116777290;-15595361300915 -50 116777232;59933523895081 -49 11677\
    7231;-219902729266065 -51 116777229;-102647765783817 -50 116777228;-128831896155915 -51 11\
    6777227;-140648153485011 -49 116777226;-54670637150495 -51 116777224;268887267314663 -50 1\
    16777168;-111478260514387 -51 116777167;-83778969045311 -51 116777165;-21853406447397 -50 \
    116777164;-65598994684915 -50 116777163;-86895738983861 -50 116777162;-76529949012941 -50 \
    116777160;-111581552969145 -51 116777158;69275332987085 -48 116777136;-129953938839181 -5\
    1 116777135;-39490753366361 -50 116777133;-66479643555591 -51 116777132;444648653980523 -5\
    1 116777131;-82417967223635 -50 116777130;-126862683914455 -49 116777128;40959222001433 -5\
    0 116777126;216498577919883 -51 116777125;-63551105693689 -51 116777104;238611512032469 -5\
    1 116777103;79098129616813 -50 116777101;151348450007147 -49 116777100;321987931059693 -5\
    1 116777099;603757782434825 -51 116777098;-175859764171863 -51 116777096;608297973938087 -\
    51 116777094;-54342592484555 -50 116777093;45257910114933 -48 116777092;158456460919095 -5\
    1 116777072;505015400434183 -51 116777071;31775446571733 -49 116777069;243813880868521 -5\
    1 116777068;-155208941753885 -51 116777067;602287605357397 -51 116777066;3636462337155 -4\
    4 116777064;-76898622660623 -51 116777062;-18938207455959 -50 116777061;528713007298831 -5\
    1 116777060;228586623016421 -50 116777059;36077101072489 -51 116776464;6858341216203 -48 1\
    16776432;20147308301423 -51 116776431;56114838252107 -51 116776368;-22737246488515 -50 116\
    776367;-24359213625585 -51 116776365;-32329887236067 -51 116776336;-18246119475467 -50 116\
    776335;38655488922787 -51 116776333;10886466256083 -49 116776332;20321131310239 -49 116776\
    304;-39426962695061 -51 116776303;14637049808107 -49 116776301;64709143041375 -51 11677630\
    0;-42986893795587 -51 116776299;-27199637824241 -51 116776272;-25067287509371 -51 11677627\
    1"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 4004).take 507) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows).drop 420).take 507 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 420 507
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 8084).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows).drop 404).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 404 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1019
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 4004).take 507)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 8084).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-57099057778431 -51 116776269;1811230\
    970875 -47 116776268;-6139309125475 -51 116776267;4916929020687 -49 116776266;-27708693109\
    285 -51 116776208;-25603496999477 -51 116776207;-7917829733523 -51 116776205;592663888192\
    1 -50 116776204;-2582194836039 -48 116776203;-27335762492221 -50 116776202;-1205816394824\
    1 -51 116776200;-31324343939891 -51 116776144;-35355282101309 -51 116776143;2427333770609\
    5 -50 116776141;-106362884565379 -51 116776140;-43914409986687 -51 116776139;248489650569\
    1 -46 116776138;14907807607521 -51 116776136;-30964138978069 -51 116776134;53634463532991 \
    -51 116776112;23626505310223 -50 116776111;-10726310937779 -50 116776109;1206333604721 -5\
    0 116776108;-62872893681115 -51 116776107;32817741394037 -51 116776106;8514994775095 -51 1\
    16776104;2214664847317 -48 116776102;-36752828851269 -51 116776101;59391761529463 -51 1167\
    76080;38821400083829 -51 116776079;11494622051873 -51 116776077;-3101771304821 -51 1167760\
    76;155967856119 -46 116776075;-82429673895975 -51 116776074;10865860474429 -49 116776072;-\
    1909317842883 -51 116776070;-36603438152091 -51 116776069;50562506209147 -51 116776068;-37\
    582947005517 -50 116776016;-5559493334171 -51 116776015;-15360357902445 -51 116776013;-399\
    22217263185 -51 116776012;-63748444928401 -51 116776011;-23807366977527 -51 116776010;-461\
    3329210913 -48 116776008;14206328582565 -51 116776006;1129359764279 -50 116776005;-2830404\
    593875 -49 116776004;40953409504359 -51 116776002;-13039137580879 -51 116775984;-771053548\
    08617 -51 116775983;14455140345255 -51 116775981;-1007055435541 -46 116775980;489614053343\
    1 -51 116775979;-22054415202271 -50 116775978;-20465988371513 -50 116775976;3270273247173 \
    -51 116775974;-22964647923813 -50 116775973;-16360538788241 -51 116775972;-505371998579 -4\
    6 116775970;-8691883575621 -50 116775969;-44196552327159 -51 116775952;32209500080693 -51 \
    116775951;-40390812044083 -51 116775949;7431705077293 -50 116775948;-53216441089229 -51 11\
    6775947;-232451843081 -50 116775946;52235892684377 -51 116775944;30913496308403 -50 116775\
    942;-2084825307303 -49 116775941;-28885548357463 -51 116775940;-12149305918337 -50 1167759\
    38;-941853644943 -48 116775937;9160890184511 -50 116775936;11658755899061 -50 116775440;49\
    427254831929 -49 116775408;53165585044325 -51 116775407;69130958880155 -51 116775344;-6415\
    5850884871 -51 116775343;-13390898932993 -50 116775341;-90554373916375 -51 116775312;69191\
    73704801 -48 116775311;6529716302375 -51 116775309;15384922367445 -50 116775308;-355052422\
    99245 -51 116775280;3371265545127 -50 116775279;-1638712192201 -46 116775277;1108398541820\
    1 -51 116775276;-75930815509581 -51 116775275;3740047071647 -47 116775248;76405018452681 -\
    50 116775247;-181970897330759 -51 116775245;30579418452317 -51 116775244;66138195585803 -5\
    1 116775243;109126245275399 -51 116775242;24417126102501 -51 116775184;-19138916653593 -5\
    0 116775183;-60987344229613 -51 116775181;124668539128957 -51 116775180;4815025953713 -49 \
    116775179;-544054591327 -44 116775178;13831705138007 -48 116775176;-47815312327173 -51 116\
    775120;-1442666355939 -45 116775119;-72490840270355 -51 116775117;24354359748621 -49 11677\
    5116;-79608143739309 -51 116775115;12903956306039 -49 116775114;42589460835867 -51 1167751\
    12;-51081927733413 -50 116775110;-40403754354027 -51 116775088;2878040068877 -49 116775087\
    \x3b-12099338577879 -49 116775085;93600259064531 -51 116775084;-52242280646961 -50 1167750\
    83;214541357063753 -51 116775082;-30454914543803 -51 116775080;-43941178112215 -51 1167750\
    78;-3403996048797 -51 116775077;-282709340193 -50 116775056;88139584244273 -51 116775055;-\
    31771695953945 -50 116775053;181658239874903 -51 116775052;-3364996699149 -47 116775051;17\
    5433058266297 -51 116775050;55069776209001 -50 116775048;-411089584401 -50 116775046;-7746\
    0502556235 -51 116775045;-15205983454699 -51 116775044;-41093155250305 -50 116774992;65446\
    467276649 -50 116774991;19104378252983 -51 116774989;27746428672163 -50 116774988;10520752\
    7523545 -51 116774987;76245316784135 -51 116774986;60258444481419 -51 116774984;-477855131\
    77329 -51 116774982;34287488629201 -50 116774981;89161937224145 -51 116774980;623811974187\
    55 -51 116774978;46289967429249 -51 116774960;12103050165513 -51 116774959;-618763422045 -\
    48 116774957;-17235984176775 -51 116774956;-18244199664667 -51 116774955;27967013595187 -5\
    1 116774954;-20232415643283 -51 116774952;-74992543460055 -51 116774950;-29368684999023 -5\
    1 116774949;75605059503 -42 116774948;3256781802769 -48 116774946;-30382925613443 -51 1167\
    74945;-39161313358935 -51 116774319;15493624540213 -51 116774317;19988686096365 -50 116774\
    288;8718197463177 -51 116774287;16862646357471 -50 116774285;7368600215169 -49 116774284;-\
    37208352229161 -50 116774253;-21364437781179 -50 116774252;26105393768805 -51 116774251;-3\
    2451265972619 -49 116774064;-21730280097261 -51 116774063;-33035655201217 -51 116774061;-8\
    328186296829 -48 116774060;-7484497587797 -51 116774059;69346351242297 -51 116774058;89020\
    517897 -46 116774053;112592046058397 -51 116774032;57619584473617 -50 116774031;5394557562\
    1079 -51 116774029;-119477879767017 -51 116774028;54502246561503 -51 116774027;11593623498\
    0893 -51 116774026;13969885188591 -50 116774024;-17791042121063 -49 116774021;450959488829\
    25 -50 116774020;-331990788791 -46 116773968;-13583999107 -43 116773967;-32018261225181 -5\
    1 116773965;34295544496361 -50 116773964;-2288597680145 -50 116773963;-16777437591233 -51 \
    116773962;17562140099391 -51 116773960;4940965851413 -47 116773958;2597161327247 -51 11677\
    3957;-57371718774373 -51 116773956;25838280738499 -51 116773954;18407245303679 -49 1167739\
    01;31350841682601 -50 116773900;-14158400094087 -50 116773899;6813944028733 -51 116773893;\
    -26234896336769 -51 116773892;-13797426406943 -51 116773890;4623523379049 -50 116773888;-8\
    8180949558103 -51 116773295;19558575382171 -49 116773293;30292402188447 -51 116773264;-308\
    1129458431 -49 116773263;-11526390623743 -50 116773261;-20862211837795 -51 116773260;-6118\
    291538909 -47 116773229;120777440640763 -51 116773228;-38829167560909 -51 116773227;278259\
    77437647 -51 116773040;5055789560479 -46 116773039;100575067850839 -51 116773037;326909928\
    7205 -46 116773036;67146869756705 -51 116773035;-19875582849333 -51 116773034;211384506454\
    7 -46 116773029;-34039170409465 -49 116773008;93572398885859 -50 116773007;9749917074177 -\
    48 116773005;-67762727764097 -51 116773004;424207147935 -46 116773003;287344891862609 -51 \
    116773002;139476442249759 -51 116773000;104550418594297 -51 116772997;-2641176914937 -50 1\
    16772996;-8604626675323 -47 116772944;169756837601939 -51 116772943;-4674032899397 -47 116\
    772941;280934724530277 -51 116772940;3575711816297 -51 116772939;55828335154541 -50 116772\
    938;44004068869623 -50 116772936;904054235081 -47 116772934;116462501330599 -51 116772933;\
    46321143841075 -50 116772932;30128420700187 -50 116772930;-78308809335555 -51 116772336;-2\
    408125008621 -48 116772335;43832575931987 -51 116772240;-74265632552111 -51 116772239;4043\
    1746001419 -51 116772237;10695627894935 -50 116772236;3590315065929 -47 116772207;50055719\
    560205 -51 116772204;-31757817800421 -51 116772203;85830900886961 -51 116772016;-992949359\
    829 -46 116772015;3096495797687 -50 116772013;-118552577110195 -51 116772012;-233274861999\
    13 -51 116772011;-30301316852665 -51 116772010;-27019545360351 -50 116772005;1938835385730\
    5 -51 116771984;-2944049111153 -51 116771983;-23493304899071 -51 116771981;52979414577363 \
    -51 116771980;16731875772793 -50 116771979;140130275291571 -51 116771978;1876653816371 -4\
    6 116771976;53033878366193 -51 116771973;58812675602365 -51 116771972;-21625581538289 -50 \
    116771888;-33824244426935 -51 116771887;-67344065493547 -51 116771885;5283323906509 -50 11\
    6771884;-21794414471517 -51 116771883;-14333360879041 -51 116771882;88934703856119 -51 116\
    771880;-26578156380835 -51 116771878;-52961447391431 -50 116771877;-14970336455997 -51 116\
    771876;-12283316618363 -50 116771873;40976325260393 -51 116771855;-38701085659695 -50 1167\
    71852;-9844518715719 -51 116771851;-61896735268867 -51 116771845;39093725042117 -51 116771\
    844;35930877665569 -50 116771841;5669488696059 -48 116771840;89213200460567 -51 116771312;\
    -784757688573 -47 116771311;6244614112121 -50 116771216;10463559507617 -51 116771215;97658\
    16131933 -50 116771213;5915349492825 -48 116771212;-5897233502205 -50 116771183;1014906300\
    6915 -51 116771180;6458127151463 -49 116771179;31748132818657 -51 116770992;4027751999321\
    7 -51 116770991;49082634349147 -51 116770989;-122766918689 -46 116770988;-23945852792425 -\
    50 116770987;-9050662023139 -51 116770986;79232999993995 -51 116770981;-17924234914173 -4\
    9 116770960;7682200936917 -48 116770959;-10312973197607 -51 116770957;3950689581535 -49 11\
    6770956;-48834174735835 -51 116770955;75566211939447 -51 116770954;5359843670537 -50 11677\
    0952;108267474760355 -51 116770949;-33648342390813 -51 116770948;-16616647932007 -51 11677\
    0864;-44643440109833 -50 116770863;56922800175547 -51 116770861;13625722843205 -49 1167708\
    60;-33573582253635 -51 116770859;-81505797604631 -51 116770858;-6904834545635 -50 11677085\
    6;2137139087277 -48 116770854;-35404518543983 -50 116770853;-33993110804667 -51 116770852;\
    -1860616867193 -49 116770849;-14669744787561 -50 116768080;15209651204437 -51 116768074;43\
    038315866877 -51 116768016;44800435936977 -51 116768015;21763780701649 -51 116768010;-2776\
    1181883503 -51 116768008;92400786935643 -51 116767920;3347274563567 -49 116767919;52078242\
    38179 -50 116767917;-74630396828175 -51 116767914;63185473779783 -50 116767912;25214275432\
    281 -51 116767909;247826109313 -46 116767856;-125233757455 -50 116767855;-48377408005047 -\
    51 116767853;5352987648483 -49 116767852;103715742518229 -51 116767850;18125054530509 -50 \
    116767848;3546219191293 -49 116767845;8832816184361 -50 116767843;28219579627321 -51 11676\
    7824;-19384475093315 -51 116767823;12494636318711 -51 116767821;-24662234814213 -49 116767\
    820;-129226720918891 -51 116767818;-22731423151259 -51 116767816;22801513330159 -51 116767\
    814;66977469278069 -51 116767813;11403520870273 -48 116767811;9266308296563 -50 116767810;\
    -31856356103753 -50 116767786;11283448496107 -51 116767784;-1582486880819 -51 116767781;33\
    1346142241 -51 116767779;64360133020087 -51 116767778;6403594273209 -51 116767777;-9643989\
    634963 -51 116767760;37968856888751 -51 116767759;-23155832501041 -50 116767757;1073159529\
    1963 -50 116767756;29774196081473 -50 116767755;-7476112517895 -51 116767754;954357666578\
    7 -51 116767752;4941776533829 -49 116767750;39914651351795 -51 116767749;-13612068062127 -\
    51 116767747;50693017144603 -51 116767746;-27142219587985 -50 116767745;-26731694417327 -5\
    1 116767744;14983108191325 -51 116765872;5345613028559 -50 116765869;-9377476075105 -50 11\
    6765866;-10731105881023 -51 116765861;-3738355861739 -47 116765808;-77572168341023 -51 116\
    765807;20385838368885 -51 116765805;-70784798915849 -51 116765804;48059012222239 -50 11676\
    5802;-25714047104217 -50 116765800;43639881161689 -50 116765797;22608983834199 -51 1167657\
    95;-3337620125095 -48 116765770;5363518349645 -49 116765768;-10257164200925 -51 116765766;\
    -11516575758115 -50 116765765;3155924205159 -49 116765763;36735406918663 -51 116765762;384\
    91469582877 -51 116765709;-13911172349211 -51 116765708;12485089398567 -50 116765707;-7921\
    743280227 -51 116765701;-26514509711173 -51 116765699;11945459775723 -51 116765698;-564501\
    760161 -46 116765696;10109553499283 -49 116719024;-15675177305127 -51 116719021;8948891322\
    6829 -51 116718992;31732305960459 -51 116718991;-39809244752773 -50 116718989;153491802776\
    97 -51 116718988;-30142305942617 -50 116718957;-23012985302245 -51 116718956;-657979752715\
    5 -50 116718955;-124201757594929 -51 116718925;65315196779855 -51 116718924;-140829824404\
    9 -50 116718923;31638587740371 -52 116718922;-13989765328621 -50 116718861;-9124557927815 \
    -50 116718860;26517602297809 -51 116718859;-20091673872815 -50 116718858;64176259612341 -5\
    1 116718856;-18615746375297 -48 116718765;-20050064721413 -49 116718764;45755668232715 -5\
    1 116718763;4952742352947 -48 116718762;-73299335630773 -51 116718760;91530541176575 -51 1\
    16718757;67611047998525 -51 116718733;-1282259203379 -46 116718732;-65118106163183 -51 116\
    718731;4840912524877 -50 116718730;22903792508293 -51 116718728;-3462228588495 -49 1167187\
    25;73037871293897 -51 116718724;1076314873011 -46 116718701;-28774323418997 -50 116718700;\
    -9661870594441 -51 116718699;-22848892785199 -49 116718698;2045913962589 -48 116718696;-77\
    2642600043 -50 116718693;-31498415096021 -51 116718692;13902510121261 -52 116718691;-11151\
    1740401989 -51 116718640;11260050405551 -51 116718639;-82783906203887 -50 116718637;-40437\
    492992073 -51 116718636;-5520343506279 -48 116718635;21107673359055 -51 116718634;90094915\
    578205 -51 116718632;90027411722439 -51 116718629;7212290307745 -50 116718628;103140220302\
    43 -49 116718627;74163293748961 -52 116718626;-49634187392497 -51 116718625;4696652172945\
    7 -51 116718605;70607946273899 -50 116718604;-37061140565669 -50 116718603;-4376934646506\
    7 -51 116718602;-2567485942411 -51 116718600;-12393417337881 -51 116718597;48154974956843 \
    -51 116718596;-107084525145813 -51 116718595;-61634884450821 -51 116718593;26925244847687 \
    -51 116718592;125819117080611 -52 116718000;-28373171213257 -50 116717997;36732344126107 -\
    50 116717968;46223100406557 -51 116717967;-6157688074693 -51 116717965;-15016686159095 -5\
    0 116717964;11389536183041 -49 116717933;-62771600182237 -51 116717932;1385250980951 -51 1\
    16717931;23567818790535 -51 116717901;-8105031800213 -49 116717900;12930174554805 -50 1167\
    17899;-28044782833829 -51 116717898;31712992235581 -50 116717837;10286510971739 -51 116717\
    836;-53362680419493 -51 116717835;-30283570139107 -51 116717834;87342285152027 -52 1167178\
    32;-95895735251297 -51 116717741;5232908053429 -50 116717740;-1093048787977 -51 116717739;\
    35469146018693 -50 116717738;-3613903524065 -50 116717736;36025144576299 -52 116717733;-14\
    229358953799 -50 116717709;22699553255313 -51 116717708;11200240031647 -50 116717707;-5047\
    531038941 -50 116717706;-18941082557443 -49 116717704;-1078563862185 -46 116717701;8091659\
    2365695 -51 116717700;2406342949103 -48 116717677;1541342339325 -47 116717676;202512247982\
    27 -51 116717675;-2957788414175 -49 116717674;-1172898663357 -51 116717672;-4494070869095 \
    -47 116717669;-15492618319225 -51 116717668;93232063338397 -52 116717667;26816780028221 -5\
    1 116717616;51894174060221 -50 116717615;-60609732229879 -51 116717613;-40731026096927 -5\
    1 116717612;36125701332343 -51 116717611;10461531893795 -51 116717610;-8986269018177 -49 1\
    16717608;-58279807364359 -51 116717605;101426784258529 -51 116717604;-34953573827599 -50 1\
    16717603;15810924471603 -49 116717602;4873825174443 -47 116717601;-49207807159411 -51 1167\
    15024;33201428077395 -51 116714992;-22907749224349 -51 116714991;-17163930801743 -49 11671\
    4928;-69939959055611 -51 116714927;7466020966847 -50 116714925;38203541642905 -51 11671489\
    6;-21846843630033 -50 116714895;28328514128497 -51 116714893;-1465137167509 -51 116714892;\
    15246429782637 -50 116714864;164374378397 -43 116714863;-68049746645585 -51 116714861;3591\
    3266487573 -51 116714860;-19874678859639 -50 116714859;-18105383934705 -51 116714832"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 4511).take 498) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows).drop 415).take 498 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 415 498 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 8596).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows).drop 404).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 404 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1010
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 4511).take 498)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 8596).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "21639755622075 -51 116714831;67030539\
    01755 -51 116714829;1349650257995 -48 116714828;57078607531187 -51 116714827;2299032649502\
    7 -51 116714826;35077626944961 -50 116714768;-16126424499083 -51 116714767;873193083241 -4\
    7 116714765;9790832558435 -50 116714764;44660502017295 -51 116714763;-32530679145 -49 1167\
    14762;24184102857171 -51 116714760;-21806305651239 -50 116714672;-45403214159709 -51 11671\
    4671;120616005762935 -51 116714669;-17055844431493 -51 116714668;10206229254485 -50 116714\
    667;-19744551496847 -51 116714666;-18797969648401 -51 116714664;54322914200091 -50 1167146\
    61;-26627987397415 -51 116714640;21029445720035 -51 116714639;-50655300326489 -51 11671463\
    7;-46677434503489 -50 116714636;10390691349317 -51 116714635;-12022291749381 -51 116714634\
    \x3b-11088161886651 -49 116714632;23015398098367 -49 116714629;-43157088881463 -51 1167146\
    28;-791548919585 -48 116714608;2881866408961 -51 116714607;-1816277859555 -50 116714605;98\
    18163642137 -49 116714604;-31931666884823 -51 116714603;-852605015725 -48 116714602;255354\
    51161957 -51 116714600;-4590291794171 -50 116714597;-962183622553 -50 116714596;-638993816\
    8957 -50 116714595;23409832287989 -50 116714544;45417476147365 -51 116714543;433802415410\
    9 -47 116714541;12046393146599 -49 116714540;-55089310626251 -51 116714539;-1428685845997 \
    -48 116714538;5155731472683 -48 116714536;-94125995813711 -51 116714533;39278862168139 -5\
    1 116714532;1432938451343 -49 116714531;-5928608031657 -49 116714529;43385641685487 -51 11\
    6714512;66888966255745 -51 116714511;-594127904311 -49 116714509;114134836943921 -51 11671\
    4508;5489796380565 -47 116714507;-42267915959897 -51 116714506;5377381758895 -47 116714504\
    \x3b-13416819786445 -48 116714501;-50406929205453 -51 116714500;49459671505593 -51 1167144\
    99;115477286817199 -51 116714497;-21483431267445 -51 116714496;3603845729055 -48 116714000\
    \x3b353297831051477 -51 116713840;3086675517403 -48 116713837;-10949754254033 -50 11671383\
    5;386617249219689 -51 116713808;97086783587143 -49 116713803;5064670088569 -48 116713802;1\
    96642919023037 -50 116713648;70893656843901 -49 116713645;32837302459349 -49 116713643;-23\
    538917613195 -47 116713642;-16469096939787 -49 116713640;323409257312087 -51 116713637;-43\
    667413749967 -50 116713616;-4510497870575 -49 116713615;13553462395267 -51 116713613;17003\
    1752062551 -51 116713611;345856924382451 -51 116713610;-117644032232589 -51 116713608;2173\
    78678707687 -51 116713605;54458166521255 -51 116713604;-186751926214861 -51 116713584;-114\
    528763362895 -50 116713579;44122539609095 -49 116713578;14348478400791 -50 116713573;-1188\
    47069101483 -51 116713572;17629438778419 -50 116713571;63122991949807 -48 116713520;190268\
    02603887 -49 116713519;12355887550705 -50 116713517;-52265433318963 -51 116713516;10428169\
    225093 -50 116713515;39124420844753 -50 116713514;14474218614875 -47 116713512;12126428660\
    581 -48 116713509;194515025913129 -51 116713508;89094719210227 -51 116713507;9405374684092\
    1 -51 116713505;142340936137591 -52 116712880;18407263713593 -50 116712877;-6626570418428\
    3 -51 116712848;3247188894353 -47 116712847;2268829776901 -50 116712845;47596526722219 -5\
    1 116712844;-2907928918295 -46 116712813;15274854641483 -49 116712812;11642210673749 -51 1\
    16712811;-3728184827197 -50 116712781;-41549883305077 -51 116712780;-1956702179327 -48 116\
    712779;18727887235473 -50 116712778;-48843173373 -41 116712717;19554243427657 -51 11671271\
    6;58612717937285 -51 116712715;13333517029781 -50 116712714;28911556803379 -52 116712712;2\
    20999089594211 -51 116712621;186303208348209 -51 116712620;10806161853907 -49 116712619;-1\
    6658886159611 -50 116712618;67627029014783 -51 116712616;24445821671583 -52 116712613;2417\
    7777918391 -50 116712589;516981492461 -49 116712588;-23273823252619 -50 116712587;-3117159\
    981629 -51 116712586;-19233663471587 -51 116712584;20943560181919 -51 116712581;1609755056\
    7925 -52 116712580;1316696095553 -49 116712557;13770160550775 -49 116712556;8112113017813\
    1 -51 116712555;15988826852329 -49 116712554;15224162413077 -50 116712552;-18551825331371 \
    -49 116712549;-41067146914825 -49 116712548;-61955402029459 -51 116712547;-3626572977831 -\
    49 116712461;75269809796027 -51 116712460;-2479154951689 -51 116712459;45071723132021 -51 \
    116712458;25314828754565 -51 116712456;4476141403895 -48 116712453;32062096501467 -51 1167\
    12452;1762783513375 -48 116712451;12279820966979 -49 116712448;46399644529279 -52 11671083\
    2;-37531684148227 -51 116710829;29250127001377 -51 116710800;34298943441927 -49 116710799;\
    7174089665173 -50 116710797;18433967525741 -50 116710796;-8007988194035 -51 116710765;4964\
    5441685219 -51 116710764;7778675087773 -50 116710763;-28115877190417 -50 116710733;-299002\
    68358001 -50 116710732;-21333269300775 -50 116710731;141491445143107 -52 116710730;2674179\
    558071 -51 116710669;-6601234070857 -51 116710668;-7606744378357 -50 116710667;-5239150172\
    885 -50 116710666;71347101862711 -51 116710664;19591026651529 -49 116710573;991907209319 -\
    49 116710572;4114977403129 -48 116710571;6984258544057 -49 116710570;11685374416595 -49 11\
    6710568;63619181035423 -51 116710565;35780454646153 -50 116710541;4733569433857 -48 116710\
    540;-6324538861875 -50 116710539;8814444774183 -49 116710538;11758781086623 -51 116710536;\
    -1617336046065 -49 116710533;108481035451579 -52 116710532;26606665769097 -51 116710448;-2\
    902982163577 -46 116710447;-6780292311465 -51 116710445;5628436264033 -50 116710444;313318\
    95480869 -51 116710443;-27710497619859 -50 116710442;-492617122069 -50 116710440;-45099521\
    171927 -50 116710437;-50490401420143 -50 116710436;-57370105409995 -52 116710434;371979600\
    08239 -51 116710433;-16461326854013 -50 116710413;-1642745882157 -45 116710412;-5906764858\
    145 -50 116710411;33562033240817 -51 116710410;24858592540837 -49 116710408;10338984702378\
    9 -51 116710405;-37333781360557 -51 116710404;-26607858006769 -50 116710401;-637921154643\
    9 -51 116710400;-585904521529 -44 116709808;1573577919821 -51 116709805;112169868133437 -5\
    0 116709776;13646360599871 -49 116709775;-1962863547569 -50 116709773;28989382983989 -50 1\
    16709772;55246696316231 -51 116709741;21873638510653 -50 116709740;-23890990028417 -51 116\
    709739;-22333681169193 -51 116709709;-43707692483799 -50 116709708;12526005549369 -51 1167\
    09707;-14506731552549 -49 116709706;-12171297301629 -51 116709645;6937005753025 -50 116709\
    644;38149940887435 -50 116709643;33500609744651 -50 116709642;23957072774093 -49 116709640\
    \x3b109440486062741 -51 116709549;4363414586223 -46 116709548;-6220330291761 -51 116709547\
    \x3b3977841128671 -50 116709546;65588923404235 -51 116709544;44280867593251 -51 116709541;\
    40352997392181 -51 116709517;96026934477631 -50 116709516;-1957031681867 -50 116709515;108\
    842759325135 -51 116709514;106828559401573 -51 116709512;10529664169549 -51 116709509;4340\
    3206895755 -51 116709508;-22776562289851 -49 116709424;77173235513597 -51 116709423;466266\
    9357147 -47 116709421;-11320902627949 -48 116709420;3645436867335 -51 116709419;1114014485\
    20957 -50 116709418;-240307199868233 -51 116709416;48044953095009 -50 116709413;1738040208\
    36655 -51 116709412;29079313667573 -51 116709410;11491776668911 -49 116709409;534758192733\
    59 -51 116706832;-33069287165343 -51 116706800;92989498548165 -51 116706799;8104771353909 \
    -50 116706736;20926802348677 -51 116706735;147060423545495 -51 116706733;26613718577771 -4\
    9 116706704;-89484392833005 -51 116706703;-81152287347999 -51 116706701;-33368275601281 -5\
    1 116706700;5088618500203 -50 116706672;-4176897824181 -51 116706671;810779923027 -48 1167\
    06669;-67251451992675 -51 116706668;-16132005691463 -50 116706667;-105488067027335 -51 116\
    706640;-1502761731201 -45 116706639;-79318665412227 -51 116706637;-2627445970085 -51 11670\
    6636;-14470228360959 -48 116706635;13659075971147 -51 116706634;-12463676876645 -51 116706\
    576;156431704510081 -51 116706575;-6365744532995 -50 116706573;-18908746612853 -50 1167065\
    72;-58183376539569 -51 116706571;9275056065917 -51 116706570;24644823617359 -50 116706568;\
    14524665311917 -48 116706480;65494112777123 -51 116706479;-38369425698707 -49 116706477;46\
    3830057935 -47 116706476;73468276640073 -51 116706475;6082828219297 -51 116706474;41537988\
    230031 -51 116706472;21811148836725 -50 116706469;83718505018259 -50 116706448;38947642032\
    455 -51 116706447;-92121279911361 -51 116706445;49202889705635 -50 116706444;403365580811\
    7 -50 116706443;10464866909133 -50 116706442;-31331400987697 -50 116706440;40848072342483 \
    -50 116706437;32219623252327 -51 116706436;7962772554279 -50 116706352;-13521198211091 -5\
    1 116706351;-6069413386109 -50 116706349;1882304698891 -45 116706348;3204773339013 -47 116\
    706347;16705168167533 -48 116706346;39696301126365 -50 116706344;34061122003971 -51 116706\
    341;-15228262861729 -51 116706340;32587711369007 -51 116706337;43257211994085 -51 11670632\
    0;81918669165769 -51 116706319;41428722548759 -51 116706317;-34129659684449 -51 116706316;\
    4581204642205 -49 116706315;-68694640247551 -51 116706314;-88695059861717 -50 116706312;71\
    530989843839 -51 116706309;43603399579183 -51 116706308;86063665946703 -51 116706305;76631\
    44329925 -50 116706304;17945887728769 -50 116705808;673186875289 -48 116705648;27869722304\
    1275 -51 116705645;13395021542135 -49 116705643;4240523297377 -49 116705616;-2863177548759\
    5 -51 116705611;-38146921673101 -50 116705610;-4632732324541 -48 116705456;-2178177948614\
    1 -50 116705453;56880415640341 -51 116705451;-14252912159467 -50 116705450;51307697380867 \
    -51 116705448;-33191222923255 -49 116705445;-101699996923517 -51 116705424;-3005569496663\
    7 -49 116705423;3048090696169 -50 116705421;47213857621093 -49 116705419;-52409901548843 -\
    51 116705418;-21351723336743 -50 116705416;-17194919665723 -48 116705413;-37174333956081 -\
    51 116705412;-354109313231117 -51 116705328;54606766050567 -51 116705327;74237590169983 -5\
    0 116705325;9601556117323 -51 116705324;29932261763839 -51 116705323;30905479306811 -49 11\
    6705322;16502822408323 -51 116705320;13394327374297 -51 116705317;31785589347597 -50 11670\
    5316;-54719224437349 -51 116705313;-32387839600055 -49 116704656;2214550729327 -46 1167046\
    55;-149850724442041 -51 116704653;16723304029265 -50 116704652;48812640390261 -51 11670462\
    0;-1747797075957 -50 116704619;67647543866141 -50 116704429;-62713951406631 -51 116704428;\
    -1785835998939 -46 116704427;-4982101282513 -51 116704426;46661630783187 -51 116704421;772\
    67310107743 -50 116704397;-60833387565 -50 116704396;6722852515487 -50 116704395;395953467\
    7991 -46 116704394;-12603357519813 -50 116704392;7389154993443 -49 116704389;3211834889795\
    97 -52 116704388;-70600541390799 -50 116704268;-975098989195 -49 116704267;61973510673361 \
    -49 116704261;12997806420887 -51 116704260;81317752332023 -52 116704256;-1459436581317 -4\
    6 116702640;-40167105998665 -51 116702637;7140489019231 -51 116702608;4147642537917 -49 11\
    6702607;-4950979336737 -51 116702605;28811418562451 -51 116702604;-55328424287 -47 1167025\
    73;39550050732581 -51 116702572;600124639151 -50 116702571;17909593492789 -50 116702541;-6\
    46381268001 -44 116702540;5608316055827 -51 116702539;4274102196705 -51 116702538;11772730\
    093659 -50 116702477;-18819369950485 -50 116702476;-3108489600341 -50 116702475;-677571220\
    80721 -51 116702474;-1986977624517 -51 116702472;-11069787594863 -50 116702381;-1726347830\
    7359 -51 116702380;20088280581777 -51 116702379;20091071229453 -50 116702378;1513149284393\
    9 -49 116702376;-22549112711951 -51 116702373;6572402375165 -51 116702317;-3356621802941 -\
    51 116702316;-6957179286519 -51 116702315;64515459356005 -51 116702314;9751870444435 -49 1\
    16702312;-2684546072801 -51 116702309;21880088994385 -51 116702307;-12990850646339 -50 116\
    702256;1289630150597 -49 116702255;80982630587973 -51 116702253;-11500698551609 -50 116702\
    252;-41175562439517 -51 116702251;-14643393940023 -49 116702250;1539300044557 -47 11670224\
    8;19527208505311 -51 116702245;10294503593475 -49 116702243;-31564090401593 -50 116702242;\
    -5454844615587 -51 116702241;-10234980164131 -49 116702221;-3843747315785 -51 116702220;34\
    170475834383 -51 116702219;56678749755739 -51 116702218;25249299591343 -51 116702216;15541\
    89485831 -48 116702213;-11778811876241 -50 116702211;1276986308079 -47 116702209;-86717355\
    83887 -51 116702208;-22432718228697 -51 116698448;2554149135079 -50 116698442;375036518296\
    35 -51 116698384;-52888668306377 -51 116698383;-26264390262015 -51 116698378;-267236095533\
    23 -51 116698376;-45188619852233 -50 116698288;-5455302369145 -48 116698287;5106753547800\
    1 -50 116698285;-53418787474577 -51 116698282;6982939685351 -49 116698280;58025907320261 -\
    51 116698277;-77486768057289 -51 116698224;-27707339782229 -51 116698223;49323596490795 -5\
    1 116698221;-8598082591501 -49 116698220;-11545999001991 -51 116698218;-30544239449767 -5\
    0 116698216;3127223195149 -49 116698213;19626631815665 -50 116698211;-34751125225681 -50 1\
    16698154;5462727017809 -51 116698152;44325510251419 -50 116698149;115689658560707 -51 1166\
    98147;-974518132217 -51 116698145;14630380476999 -50 116698128;48301621421287 -50 11669812\
    7;-8091694800519 -51 116698125;102416897238859 -51 116698124;4530056694271 -49 116698123;-\
    46785001565323 -51 116698122;5295613722111 -51 116698120;-31804488105649 -51 116698117;191\
    127980145 -49 116698115;-20541019278083 -51 116698113;-86608840935883 -51 116698112;-32258\
    38674783 -48 116696237;533959353195 -50 116696234;-11772684413927 -51 116696229;9091558904\
    19 -51 116696173;-26420863712155 -50 116696172;9224906750651 -51 116696170;-8719164344969 \
    -49 116696168;-41235418036989 -51 116696165;25913565753695 -51 116696163;-15905058932047 -\
    49 116696077;13466180992725 -51 116696076;-824440914683 -50 116696075;8611640722987 -48 11\
    6696069;13493962957737 -51 116696067;-3346796429605 -51 116696064;-27749358603231 -51 1163\
    91181;94652443379207 -52 116391180;18251620345057 -50 116391177;48383484245781 -51 1163911\
    76;11075456142741 -51 116391119;21504003014999 -51 116391112;-32682692770751 -52 116391111\
    \x3b154219150814075 -52 116391110;-123311579554821 -51 116391080;40403587751821 -51 116391\
    078;3165816078041 -50 116391077;71541444002531 -51 116391017;7100429828797 -49 116391016;-\
    6406991355263 -49 116391014;19441820412603 -51 116391013;311140030705 -46 116391012;410458\
    31296133 -51 116391011;5751202648425 -51 116390924;51201505350611 -51 116390923;1961175523\
    4057 -51 116390920;27852844947555 -51 116390918;1722869334681 -47 116390917;-2190264993784\
    5 -50 116390915;93611098964359 -52 116390913;154026575892767 -52 116390912;30583858310119 \
    -50 116387312;45941411680169 -50 116387311;-10351164730875 -49 116387088;28949481558055 -5\
    1 116387087;17055353083349 -51 116387085;65372512647519 -52 116387084;13144706203769 -51 1\
    16387081;2134596686285 -48 116387080;-2041972421739 -49 116387055;6206390789375 -49 116387\
    052;29369019344779 -51 116387051;23494380961043 -51 116387048;3298561439131 -48 116387047;\
    -3412992175887 -49 116387023;5277581729823 -48 116387016;2669454309237 -50 116387015;30014\
    393220051 -52 116387014;-30539497712429 -51 116386991;25924696054617 -51 116386984;7092811\
    021329 -51 116386983;-24239258006261 -51 116386982;145613402251395 -52 116386981;374627997\
    0197 -48 116386928;30627107166675 -50 116386927"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 5009).take 460) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows).drop 401).take 460 := by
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
    (PrefixCheckMain.two 401 460 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 9108).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows).drop 404).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 404 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 972
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 5009).take 460)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 9108).take 512) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-49294264478637 -51 116386921;4452692\
    0532645 -51 116386920;-28860233484283 -50 116386919;24077472201419 -51 116386918;121300024\
    30979 -51 116386917;12756468184537 -50 116386916;74188354384219 -52 116386915;437545131837\
    77 -51 116386831;-4778227335067 -49 116386828;906014263045 -47 116386827;-14381724049623 -\
    51 116386824;303795820861 -50 116386823;-6888714501483 -50 116386822;-49754028594211 -51 1\
    16386821;-51435009129403 -51 116386819;1752560034631 -48 116386817;24222900365381 -51 1163\
    86816;-1627301179995 -47 116385168;183660610371467 -52 116385167;68284832548519 -50 116385\
    165;16295022488165 -48 116385164;-2096023485361 -48 116385132;42177959597743 -52 116385131\
    \x3b-74334409234311 -51 116385037;-3549971193349 -48 116385036;1898733514269 -46 116385035\
    \x3b-2852848104715 -51 116385033;61641719231717 -52 116385032;-133559412285397 -51 1163849\
    75;96995471545567 -51 116384972;4300203290083 -50 116384971;38366445589899 -50 116384968;-\
    32158063293863 -51 116384967;36669872403827 -51 116384966;-10375991738695 -50 116384940;-7\
    657787074529 -50 116384939;30869461725427 -51 116384936;1401161128701 -48 116384934;983447\
    69051067 -52 116384933;82212872614059 -51 116384877;198905048527523 -51 116384876;-1573874\
    5163803 -50 116384875;-2968814415417 -50 116384873;8597872996409 -51 116384872;-1029121186\
    7083 -50 116384870;-85783254537763 -51 116384869;64988845806873 -52 116384868;578277804749\
    75 -52 116384867;56088485785827 -51 116384780;1380067378609 -50 116384779;-12547946254957 \
    -50 116384776;-35716205913003 -51 116384774;-540946371171 -47 116384773;24083054209953 -5\
    0 116384771;33838436785261 -52 116384768;8565401202301 -48 116384013;166451200947747 -50 1\
    16384012;54954219767735 -51 116384009;272224212695641 -52 116384008;3246841389841 -50 1163\
    83951;9332618258847 -49 116383944;8594398232721 -52 116383943;6245434280735 -49 116383942;\
    130652573716911 -51 116383912;-14744476240639 -51 116383910;15941815205975 -50 116383909;1\
    9691319802633 -49 116383849;-14476322588481 -50 116383848;-47489180035871 -51 116383846;17\
    808420931659 -49 116383845;40889210064835 -51 116383844;155560569879209 -52 116383843;1368\
    64922497139 -52 116374829;34719354077287 -51 116374825;4977945690171 -50 116374797;-265450\
    39308943 -52 116374796;36486989992615 -51 116374793;-3218943774221 -51 116374792;-88002335\
    647129 -51 116374736;-9327597525165 -51 116374735;47596352701935 -51 116374729;-3551359147\
    729 -48 116374728;-740729746535 -48 116374727;5565115803303 -51 116374726;-8459009750479 -\
    49 116374697;3040041910309 -48 116374696;23295027797503 -51 116374694;40296782523745 -52 1\
    16374693;7372411487319 -50 116374633;10166088337227 -51 116374632;22165956043099 -51 11637\
    4630;-16684215939115 -51 116374629;22297129457953 -50 116374627;-941868338325 -48 11637454\
    1;62709762277819 -51 116374540;-1595988584665 -51 116374539;-429228266429 -46 116374537;35\
    426573401783 -50 116374536;10067107365183 -50 116374534;-35789809915555 -51 116374533;1684\
    5734176405 -50 116374531;88991191574087 -52 116374529;-20023714870995 -52 116374528;412158\
    6352551 -49 116370960;-25084313145379 -51 116370928;37316576997989 -51 116370927;145859350\
    477 -45 116370736;-40376062518579 -50 116370735;11267487800739 -50 116370733;-205379503027\
    3 -48 116370729;-240713362481 -48 116370704;19146759141335 -49 116370703;-22300697704393 -\
    51 116370701;36903424448353 -51 116370700;49835406205633 -51 116370697;15026209331903 -51 \
    116370696;5286785481945 -50 116370672;52040188986173 -51 116370671;1343753184463 -50 11637\
    0669;-114276893445 -49 116370668;-46850880365251 -51 116370667;-175562246591 -44 116370665\
    \x3b22971189561131 -51 116370664;-12504842164427 -50 116370663;-1167530747955 -48 11637064\
    0;1710242938959 -46 116370639;712713534303 -48 116370633;-7061205999487 -51 116370632;8896\
    319262109 -50 116370631;6951035185 -51 116370630;4830329634525 -51 116370608;1596321279484\
    5 -51 116370607;36069314837377 -51 116370601;-48615827864799 -51 116370600;-2694236549900\
    9 -51 116370599;-1581870868419 -48 116370598;-20653311323547 -51 116370597;-6934270199903 \
    -51 116370544;11612761954839 -51 116370543;33096316132273 -50 116370537;15786558675661 -5\
    0 116370536;2016637860595 -48 116370535;30851347034973 -51 116370534;17667070906961 -51 11\
    6370533;43449292919325 -51 116370531;3401716387611 -51 116370448;-74870191506535 -51 11637\
    0447;8811395922099 -48 116370445;-10788603247205 -49 116370444;75092699442955 -51 11637044\
    3;-4503087181077 -49 116370441;40788530313095 -51 116370440;332159398913 -48 116370439;618\
    357699353 -48 116370438;-44663239386465 -51 116370437;-1472687205345 -47 116370435;-102139\
    7549857 -47 116370433;-7920357567955 -51 116370432;42179719486749 -52 116368816;5198126616\
    403 -49 116368813;-27001389047855 -50 116368784;201976012680701 -52 116368783;-25668295052\
    043 -51 116368781;42491018690919 -51 116368780;-11910071370893 -51 116368749;250212590473\
    3 -51 116368748;21165023808523 -51 116368747;1872260365545 -47 116368685;-195832048740635 \
    -51 116368684;456247627967 -49 116368683;12160875089629 -52 116368681;-9353050164929 -51 1\
    16368653;2035020138823 -46 116368652;12874434536923 -51 116368651;51036524707305 -51 11636\
    8649;26315961412173 -51 116368648;-15099019937969 -50 116368592;-137457413301299 -51 11636\
    8591;22043537464851 -50 116368589;358598065575 -49 116368588;-573525443535 -47 116368587;2\
    67699785745325 -51 116368585;11287621189581 -51 116368584;46751597532949 -51 116368583;335\
    6555351223 -51 116368582;-87839959337443 -51 116368557;-15616693168619 -50 116368556;-2422\
    5104262777 -50 116368555;41021040207823 -51 116368553;15096069606169 -51 116368552;2601582\
    510085 -46 116368550;64485967983881 -51 116368549;-5009585905161 -49 116368493;34948500991\
    255 -51 116368492;-9500864887275 -50 116368491;-5254252536421 -51 116368489;25924213349 -4\
    8 116368488;-50601352213341 -51 116368486;-4680862497357 -51 116368485;11309712511135 -49 \
    116368483;-41842985609403 -51 116368397;-35242960664567 -51 116368396;-4441254337475 -51 1\
    16368395;-181490859217 -45 116368393;25504621201609 -50 116368392;31840198561193 -51 11636\
    8390;77410213225341 -51 116368389;-7607436593789 -48 116368387;213890368196233 -52 1163683\
    84;8710608302519 -51 116367661;-3738335390167 -50 116367657;-59197420651039 -51 116367629;\
    1624156187923 -49 116367628;-9868472892201 -50 116367625;-40465072498787 -51 116367624;-19\
    361321161535 -51 116367568;4123987444343 -49 116367567;91959339859193 -51 116367561;264670\
    7380007 -51 116367560;-3292592357691 -51 116367559;-3781933345561 -51 116367558;-451563191\
    4483 -48 116367529;-19313862138063 -50 116367528;-5097266834267 -49 116367526;122755781319\
    7 -51 116367525;-595194897521 -51 116367465;-42687319314997 -51 116367464;54728018056295 -\
    51 116367462;-57482711788347 -51 116367461;-5880708631613 -48 116367459;-6270057189029 -4\
    9 115342736;237726304095675 -52 115342733;6994039373287 -51 115342732;32787885234629 -51 1\
    15342508;11707985510775 -51 115342506;199993567811745 -52 115342501;9167727552785 -50 1153\
    42383;-26848175286501 -51 115342380;-1742867048711 -51 115342378;-10339394798147 -50 11534\
    2376;11052309567369 -50 115342375;-1372145305121 -47 115342374;-83702641565 -48 115342373;\
    55198894381667 -51 115342371;90585022017767 -51 115342370;387460470389657 -52 115342369;23\
    029198017317 -51 115342348;-40108758007787 -51 115342341;76343708713863 -51 115342337;1429\
    32334517017 -52 115342336;9845368506061 -51 115341712;126726578294537 -51 115341709;-12073\
    872910027 -51 115341708;19901349919331 -51 115341484;34752382079537 -51 115341482;34242227\
    31201 -46 115341477;14701560084921 -51 115341359;2712645997399 -50 115341356;-789344431479\
    7 -48 115341354;30798709001365 -50 115341352;-81601289701429 -51 115341351;-4693150182068\
    3 -51 115341350;18747904569883 -51 115341349;23978152692105 -50 115341347;166599314780481 \
    -52 115341346;218568584927751 -51 115341345;-88163857801361 -52 114818480;63301629943 -44 \
    114818477;-63054599273689 -51 114818448;16473809974705 -51 114818447;-2877935584405 -51 11\
    4818445;10286240727109 -51 114818444;10215970210043 -51 114818381;-39027016158309 -50 1148\
    18380;28325959720699 -51 114818378;-11979607842363 -49 114818317;-98417982004333 -51 11481\
    8316;4415033427767 -50 114818314;27924426525813 -51 114818312;-88955425335251 -51 11481825\
    6;-2080262357035 -46 114818255;-19977310101131 -50 114818253;-37551250007271 -51 114818252\
    \x3b17346733477711 -49 114818250;1211681652277 -50 114818248;-43187701065739 -52 114818247\
    \x3b27245584210527 -51 114818246;-35669050773501 -51 114818221;-4467939363519 -51 11481822\
    0;-26613128147459 -51 114818218;39880967709903 -51 114818216;91231310580631 -51 114818214;\
    62175948082637 -52 114818213;-16187304107225 -51 114818189;-14140303217955 -51 114818188;2\
    685935333889 -49 114818186;-6852740430583 -51 114818184;1745047730553 -51 114818182;436509\
    80650081 -51 114818181;52583606194351 -52 114818180;71428021700783 -51 114818157;-75405753\
    34607 -49 114818156;-98325053155025 -51 114818154;-24801559423319 -50 114818152;-601890823\
    99191 -50 114818150;-27711195691825 -51 114818149;-2558794516291 -50 114818148;13915421557\
    1673 -52 114818147;6281818969063 -50 114818096;18830056576637 -51 114818095;5416786710160\
    1 -51 114818093;-105065337563 -43 114818092;3210647571127 -50 114818090;-4805991672179 -5\
    0 114818088;2041185310915 -47 114818087;104152686972185 -51 114818086;12608598782237 -51 1\
    14818085;23577057537915 -51 114818084;82537003694217 -51 114818083;2789427405365 -51 11481\
    8082;-13661302491395 -50 114818081;96358780477343 -51 114818061;-8201982628949 -49 1148180\
    60;63136872296001 -51 114818058;22016224366379 -51 114818056;9803366051545 -48 114818054;-\
    5295990526805 -50 114818053;-55305192401839 -51 114818052;12632906822779 -49 114818051;-16\
    638179024617 -50 114818049;29656707602839 -50 114818048;115395895476571 -52 114817456;-380\
    0446701701 -49 114817453;-112754893689457 -51 114817424;74119335832923 -51 114817423;-5494\
    9962420889 -50 114817421;-8477665496969 -50 114817420;-68437785025337 -51 114817357;-14453\
    8171592887 -51 114817356;239054502832755 -52 114817354;35393499091133 -51 114817293;456381\
    90546971 -50 114817292;-1845630575853 -50 114817290;133379786508109 -51 114817288;-4953325\
    7232853 -51 114817232;30315977373665 -50 114817231;-9104367284697 -48 114817229;-257325729\
    9657 -46 114817228;-40460318115061 -51 114817226;3208785134211 -48 114817224;-104882137103\
    439 -52 114817223;-24763965928769 -51 114817222;-108061635138511 -50 114817197;-5792579501\
    3769 -51 114817196;1313553334891 -47 114817194;31062844469587 -51 114817192;13916123373076\
    1 -51 114817190;29896468315165 -51 114817189;89372058003657 -51 114817165;-15484732559315 \
    -50 114817164;70114338013657 -50 114817162;-3661214970123 -49 114817160;198315803689071 -5\
    1 114817158;-11546048323029 -51 114817157;42257092415169 -51 114817156;-6183929299397 -51 \
    114817133;-38780122423605 -51 114817132;-100886065289 -51 114817130;7843487396369 -51 1148\
    17128;246057819791 -46 114817126;29605033258615 -51 114817125;17547780674941 -51 114817124\
    \x3b171689477677837 -52 114817123;-4160867794243 -51 114817072;-69127985733731 -51 1148170\
    71;-7302910905693 -51 114817069;-13108691298319 -50 114817068;3547249707175 -48 114817066;\
    115484214653737 -51 114817064;-55551321140575 -50 114817063;11516978889903 -50 114817062;-\
    47495836441997 -49 114817061;-4652251443711 -48 114817060;1196613188453 -47 114817059;-971\
    89132401551 -51 114817058;-4738468312983 -51 114817057;13103204566185 -49 114814480;719066\
    26564369 -51 114814384;-17905243627413 -51 114814383;190341107449 -47 114814381;2578816749\
    9291 -50 114814352;2865522692503 -51 114814349;-1260223301219 -50 114814348;-4003408570184\
    5 -50 114814128;-12056926095507 -48 114814127;-22291097261727 -51 114814125;7232396933180\
    7 -51 114814124;1505648122479 -47 114814122;-8247677264743 -51 114814117;8241493315695 -4\
    9 114814096;26150940005587 -50 114814095;790045056601 -45 114814093;34648480275451 -51 114\
    814092;-1016044888641 -47 114814090;7747452242619 -50 114814087;-22947303958991 -50 114814\
    085;-2520190908595 -50 114814084;-36924105168777 -51 114814064;-38052666728687 -51 1148140\
    63;-76981138651497 -51 114814061;-7569393171013 -49 114814060;-73937120823005 -51 11481405\
    8;63491405387021 -51 114814055;-2344351726651 -47 114814054;1725321475719 -47 114814053;33\
    645268584069 -50 114814052;3181915806997 -49 114814051;4052937980457 -51 114814000;-553430\
    02810915 -51 114813999;9398744244367 -48 114813997;-59367332639185 -51 114813996;-64129767\
    08843 -50 114813994;1024940274671 -51 114813992;-30665239747787 -51 114813991;161131190847\
    81 -49 114813990;4329206396929 -47 114813989;5865431508031 -48 114813988;-53412372322981 -\
    51 114813987;-27612913490279 -51 114813985;-504352862571 -50 114813968;-93893845731179 -5\
    1 114813965;6191204645133 -50 114813964;865134820869 -47 114813957;6542744047863 -49 11481\
    3956;-17565131241783 -51 114813955;-342439537033 -46 114813953;17875734453031 -50 11481395\
    2;-2612255168755 -49 114813456;101279745258189 -51 114813360;139500623726739 -51 114813359\
    \x3b4687767462477 -47 114813357;132621257438883 -51 114813328;-74256848139747 -50 11481332\
    5;-14561986898975 -51 114813324;-2245828492657 -44 114813104;364727957555561 -51 114813103\
    \x3b27019549109985 -49 114813101;97912580394559 -50 114813100;-51419302079499 -51 11481309\
    8;247577941423849 -51 114813093;150922903031013 -51 114813072;4348832774869 -51 114813071;\
    164516394891303 -50 114813069;153406008624899 -51 114813068;-186387655977911 -51 114813066\
    \x3b165372905810317 -51 114813063;18799938077455 -49 114813061;246101049058303 -51 1148130\
    60;-89216420312435 -51 114813040;-10368027892521 -49 114813039;73152185070741 -50 11481303\
    7;73870404434725 -50 114813036;232903706499823 -51 114813034;49457450813095 -50 114813031;\
    -10877869907179 -50 114813030;13082863351971 -49 114813029;64585254362981 -49 114813028;63\
    2617434471 -45 114813027;92693311087793 -51 114812976;72098050676445 -51 114812975;2074475\
    7309473 -48 114812973;105425184820429 -51 114812972;-133033922390257 -51 114812970;5529085\
    921109 -49 114812968;-48427196793175 -51 114812967;82947399105977 -50 114812966;1208331647\
    85677 -50 114812965;-20164770386559 -51 114812964;270750575511865 -51 114812963;1100003263\
    68423 -51 114812961;9733102942555 -48 114810256;45206223743425 -51 114810255;1245964514778\
    9 -51 114810253;-3260682893229 -49 114810252;-11246601958413 -51 114810029;14594514759066\
    5 -51 114810028;4522290615333 -49 114810026;113341813967837 -52 114810021;-4723628376645 -\
    48 114809997;23283486676465 -50 114809996;-31120782756763 -49 114809994;-10895117931717 -5\
    0 114809992;30982701703019 -51 114809989;47242361992121 -51 114809988;90200086236671 -51 1\
    14809904;26491367352585 -49 114809903;74091741188957 -50 114809901;-11818416432529 -49 114\
    809900;49837145635611 -51 114809898;-26189065713417 -50 114809896;5728538301833 -49 114809\
    895;-886901868123 -49 114809894;146396171100741 -51 114809893;42794004012013 -51 114809892\
    \x3b24964827280249 -50 114809890;46013702100589 -50 114809889;99037947209915 -51 114809868\
    \x3b38780415718559 -51 114809861;-39448461689833 -51 114809860;1145047593535 -45 114809857\
    \x3b-2609820292245 -50 114809856;2623649635343 -51 114809232"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 5469).take 464) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows).drop 349).take 464 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 349
    464 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 9620).take 491) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows).drop 404).take 491 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 404
    491 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 955
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 5469).take 464)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 9620).take 491) = rows := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-60792102450095 -51 114809231;-280945\
    32458371 -50 114809229;78171981955903 -51 114809228;10147339995989 -51 114809005;-49848094\
    257369 -50 114809004;-20608710424351 -50 114809002;-7850482160113 -49 114808997;-420135828\
    51769 -51 114808973;11017615175851 -49 114808972;63757640585461 -51 114808970;-30701565481\
    919 -51 114808968;12512393754845 -50 114808965;-36339996775715 -50 114808964;1295680207720\
    7 -49 114808880;-3643494622257 -48 114808879;-9591194305379 -50 114808877;96086437315327 -\
    51 114808876;34847619280515 -49 114808874;69109153631857 -50 114808872;-12553759568579 -5\
    1 114808871;12951178505207 -50 114808870;-139227698849203 -51 114808869;-4700776154337 -4\
    9 114808868;-103419683496733 -51 114808866;102658267217423 -51 114808865;13076884206597 -5\
    1 114802096;-41281882746369 -51 114802093;-824551105477 -50 114802064;-12008999590945 -49 \
    114802063;-5596345123125 -48 114802061;34696826155893 -51 114802060;-66122584070535 -51 11\
    4801837;-6928065900901 -50 114801836;7677074897961 -51 114801834;2925054628231 -48 1148018\
    29;9027586166945 -51 114801773;-88926460354869 -51 114801772;2950463311317 -47 114801770;1\
    4135323352193 -51 114801768;54558171273129 -51 114801765;-38910926441327 -51 114801763;-33\
    899894563699 -51 114801712;-487626727821 -47 114801711;35322947386189 -51 114801709;-49467\
    052986317 -50 114801708;5389919900167 -49 114801706;-7108928139799 -51 114801704;302022321\
    63105 -51 114801703;3248470018451 -50 114801702;190747465197793 -51 114801701;-41160903126\
    409 -51 114801699;14938191816577 -51 114801698;1509364686873 -51 114801697;2555631507737 -\
    50 114801677;-22717147522099 -49 114801676;-14160114419453 -49 114801669;-20609766827 -41 \
    114801667;-2516477899095 -48 114801665;-11481584781381 -50 114801664;-15575715947238726047\
    473 -77 114800813;-1230181819678099103875 -76 114800810;3896791610369523363063 -76 1148008\
    05;8628166328646089027155 -76 114800749;30807153449085 -50 114800748;33340558181224231852\
    1 -77 114800746;-11466068035897 -51 114800744;-2450407344015079357941 -77 114800741;-56760\
    6974843 -48 114800739;29007161779437924207631 -77 114800682;563158356999174750417 -77 1148\
    00680;12429177961415658217515 -77 114800679;-2101935107437176296143 -77 114800677;57680265\
    4258016904517 -73 114800675;1702746327444623296189 -77 114800674;-1496970777604649900075 -\
    76 114800673;-10047746931857 -51 114687504;11032853221681 -51 114687408;-365926340273 -48 \
    114687407;-4878965996373 -48 114687405;42953062742849 -51 114687376;6329433388049 -51 1146\
    87373;-21215257231339 -51 114687372;-9527386768065 -51 114687312;-9974945042461 -50 114687\
    309;-51008411027995 -51 114687308;14326814565209 -50 114687306;51232167594607 -51 11468718\
    4;311941302151 -48 114687183;-88363322176151 -51 114687181;-26501050491229 -51 114687180;2\
    9903538139187 -50 114687178;6773066376813 -51 114687176;-57999200303937 -51 114687174;-280\
    86329542117 -51 114687152;-742261483733 -49 114687149;14780439934647 -50 114687148;5048309\
    203827 -48 114687146;30042979606563 -50 114687142;-51364458023591 -51 114687141;-186056290\
    78889 -50 114687056;31385450237479 -51 114687055;-5569174694443 -49 114687053;466685925095\
    5 -48 114687052;-2275439130965 -49 114687050;-2126497811407 -50 114687048;-17548102669047 \
    -51 114687046;28397630958143 -49 114687045;-9585377863259 -51 114687044;7057339858299 -50 \
    114687042;-20100191524137 -50 114687024;-17460603893233 -51 114687023;31785740656759 -50 1\
    14687021;-3246715841773 -49 114687020;-68372211865055 -51 114687018;-1060870864983 -48 114\
    687016;-42664556812237 -51 114687014;8809311085487 -51 114687013;34996242947827 -50 114687\
    012;-13175917919061 -51 114687011;10521864556715 -50 114687010;12118247556281 -49 11468700\
    9;-21955245895233 -51 114686992;-9797258456005 -49 114686989;2265793284249 -50 114686988;2\
    794864735637 -48 114686986;-23325840882199 -51 114686982;-2842537738597 -49 114686981;-425\
    28241713151 -50 114686978;52974435815343 -51 114686977;25634342548103 -51 114686976;-15999\
    01566055 -47 114686480;-3992443823809 -50 114686384;4732462875745 -47 114686383;4159257595\
    303 -50 114686381;34654433667307 -51 114686352;-16537350580529 -51 114686349;4500601814200\
    5 -51 114686348;-18771809932155 -51 114686288;182369488817 -51 114686285;2020562511627 -5\
    0 114686284;98228890035639 -51 114686282;76168236348149 -51 114686160;-113340361701169 -5\
    1 114686159;31502193425005 -50 114686157;52670104476479 -50 114686156;40816909862649 -51 1\
    14686154;-7614620976243 -49 114686152;17261616353539 -49 114686150;-3486034364041 -49 1146\
    86128;3600794942537 -48 114686125;-14382172168235 -51 114686124;-9137532920285 -50 1146861\
    22;-45642971665979 -50 114686118;2453900353529 -51 114686117;17829315297273 -51 114686032;\
    -22737943343 -49 114686031;44962330777143 -51 114686029;24055533510597 -50 114686028;-2142\
    1926243251 -51 114686026;17680947625507 -49 114686024;-3489322110511 -48 114686022;1830599\
    5879051 -51 114686021;-24105212533123 -50 114686020;-1156315250133 -47 114686018;-10300304\
    7110379 -51 114686000;-10994112652019 -48 114685999;-8123088547679 -49 114685997;111172784\
    9625 -49 114685996;-621454957371 -46 114685994;31754558740511 -51 114685992;-5115275031154\
    7 -51 114685990;29258209063765 -51 114685989;-35525236303863 -51 114685988;63139447535845 \
    -51 114685987;14324588937399 -50 114685986;104271183565655 -51 114685985;-3728526275777 -4\
    7 114679312;19875978703439 -49 114679280;50089741780663 -51 114679279;-1189709490327 -51 1\
    14679216;-12910626915901 -49 114679215;541852939263 -47 114679213;83366330438875 -51 11467\
    9184;25567196436011 -50 114679183;-4183045955055 -50 114679181;22612874607535 -50 11467918\
    0;-53127087470999 -51 114679120;6953331888015 -50 114679119;-44162960573347 -51 114679117;\
    -6464613126095 -51 114679116;277804789349 -49 114679114;-3678389763417 -49 114679056;-7898\
    6558997373 -51 114679055;-114596563764143 -51 114679053;3555696516589 -48 114679052;507049\
    1594869 -49 114679050;39094372743 -47 114679048;83888549576023 -51 114678992;-470995618477\
    41 -51 114678991;-5439075074861 -49 114678989;21744186984213 -50 114678988;12067468216989 \
    -51 114678986;-18056434304207 -50 114678984;704817672789 -51 114678982;-3954646788719 -49 \
    114678960;-3174605525827 -51 114678959;-6225702944831 -50 114678957;14776391256519 -51 114\
    678956;34383931983721 -51 114678954;-79513157566865 -51 114678952;-39972478116717 -51 1146\
    78950;6532083331417 -49 114678949;452894502621 -51 114678928;15165117374519 -50 114678927;\
    -16701214721023 -51 114678925;-3059162975037 -48 114678924;-17290916731939 -51 114678922;-\
    62922526092689 -51 114678920;55326619861571 -51 114678918;-699173261765 -48 114678917;-312\
    202234235 -51 114678916;-43944126179359 -51 114678864;45752596239225 -50 114678863;-127353\
    4003089 -45 114678861;-16257648122507 -50 114678860;-120662359510459 -51 114678858;-313840\
    38929169 -51 114678856;-67717474786001 -51 114678854;-61506841929539 -51 114678853;-323551\
    2870203 -49 114678852;71851251950117 -51 114678850;5024263281111 -49 114678832;12477898418\
    699 -50 114678831;88511656811589 -51 114678829;-48499020365007 -50 114678828;1147024673847\
    5 -50 114678826;8955792144039 -51 114678824;-33462504534247 -50 114678822;-57115390663379 \
    -51 114678821;2582277498653 -49 114678820;-12065334601479 -51 114678818;-9511716368697 -5\
    1 114678817;31623245075509 -49 114678800;22197969833821 -49 114678799;-25562949301995 -50 \
    114678797;829638014567 -51 114678796;10183241832671 -50 114678794;13020056222073 -51 11467\
    8792;8860452147101 -49 114678790;59124125753915 -50 114678789;-5516466511791 -47 114678788\
    \x3b-3083738205995 -48 114678786;36469313000485 -50 114678785;2012690249269 -49 114678784;\
    42632074703039 -50 114678288;-212246858459103 -51 114678256;-113205042557269 -51 114678255\
    \x3b23054215112767 -50 114678192;1845837431877 -46 114678191;39924055549293 -51 114678189;\
    -116563731969019 -51 114678160;32345760349111 -49 114678159;1333772923615 -51 114678157;10\
    8978810796785 -51 114678156;127778449478635 -51 114678096;3642801481753 -48 114678095;1009\
    83889229269 -51 114678093;115613056183603 -51 114678092;28115952629337 -48 114678090;-2084\
    84414037577 -51 114678032;-3876946033909 -47 114678031;-10315944733673 -50 114678029;12346\
    6407950161 -51 114678028;15083046937353 -49 114678026;116158594017791 -51 114678024;-26379\
    5717707803 -51 114677968;-1696440278983 -48 114677967;103118526877865 -51 114677965;831318\
    71762785 -51 114677964;217305077908573 -51 114677962;131611402399705 -51 114677960;9745201\
    0922455 -50 114677958;-13140440381139 -50 114677936;-14429660846721 -49 114677935;97832833\
    660493 -51 114677933;-112610780674919 -50 114677932;118301272356057 -51 114677930;-1047394\
    27248293 -50 114677928;7714521415881 -50 114677926;663194942277 -48 114677925;-71894834759\
    33 -51 114677904;1530640152291 -49 114677903;2096240420469 -51 114677901;-217775165427303 \
    -51 114677900;-110851150925017 -51 114677898;65832985870523 -51 114677896;-42247162200385 \
    -50 114677894;-293124565164287 -51 114677893;-27765210011259 -50 114677892;-23048237277754\
    5 -51 114677840;-329447956524949 -51 114677839;28744167699603 -51 114677837;-9725601095604\
    7 -51 114677836;-133523162957143 -51 114677834;-1934440630709 -45 114677832;-673602319988\
    7 -47 114677830;-35525953578471 -49 114677829;-456314769085581 -51 114677828;-168497780410\
    569 -51 114677826;-99281363783649 -50 114677808;-10669540011853 -47 114677807;302353550295\
    63 -50 114677805;26912133002369 -51 114677804;-32731233373947 -50 114677802;-1084526099882\
    5 -50 114677800;15524316005471 -50 114677798;-79420070664121 -51 114677797;-4108041296394\
    9 -51 114677796;-3200115341725 -47 114677794;84714764077121 -51 114677793;-14210275527871 \
    -51 114677167;-23832510559655 -51 114677165;-2266047942989 -50 114677136;227132714257843 -\
    51 114677133;-47760876726013 -51 114677132;2154857570113 -51 114676912;-23296403680713 -5\
    1 114676909;-1649164742589 -48 114676908;5822697578269 -50 114676906;107471138811 -50 1146\
    76901;202907249987581 -51 114676816;24974395420497 -49 114676815;58264008567907 -51 114676\
    813;-95423795485405 -51 114676812;41770500556823 -50 114676810;-16042155040317 -51 1146768\
    08;1267014720907 -45 114676806;75083477892313 -51 114676805;-104117742025513 -51 114676804\
    \x3b35627327669873 -51 114676802;11280634437321 -50 114676749;-1083194008603 -50 114676748\
    \x3b-48679377088543 -51 114676741;-35249838629985 -49 114676738;-6402860045943 -49 1146767\
    36;-133713344638225 -51 114676143;29367617314415 -51 114676141;46073748089093 -50 11467611\
    2;-73237055943781 -51 114676109;14926867598349 -51 114676108;-23890003127817 -50 114675888\
    \x3b-3602692042275 -46 114675885;-12708841991919 -48 114675884;-216149446149133 -51 114675\
    882;-36090879231669 -51 114675877;-42331929634917 -50 114675792;88554868428527 -51 1146757\
    91;-374489986451189 -51 114675789;-160283881393241 -51 114675788;-174821191431921 -50 1146\
    75786;12871014860059 -51 114675784;-1002403836729 -47 114675782;-80852540573077 -51 114675\
    781;-8300101076359 -51 114675780;-16888068194419 -50 114675778;-45509183398925 -50 1146711\
    20;-15091860736451 -50 114671088;2253791055863 -49 114671087;8061372732049 -49 114671024;2\
    170875736135 -48 114671023;45493551177097 -51 114671021;55714949363001 -50 114670992;15781\
    681543645 -49 114670991;-65031150227967 -50 114670989;328480572921 -47 114670988;-57580559\
    522123 -51 114670928;4552387121783 -48 114670927;25529182581985 -49 114670925;188123141810\
    77 -51 114670924;-24178058198567 -51 114670922;-115199467438253 -51 114670864;-14915969558\
    89 -51 114670863;742650609299 -49 114670861;7703109836859 -50 114670860;-30894878401543 -5\
    1 114670858;-11773275887305 -50 114670856;5408340026563 -50 114670800;-19050939271919 -50 \
    114670799;44198073454743 -51 114670797;-1429916321929 -47 114670796;24759841284867 -51 114\
    670794;21451852730561 -50 114670792;-14349007192267 -51 114670790;-102704722009069 -51 114\
    670768;3017289198975 -48 114670767;50382351129913 -51 114670765;-51636266618801 -51 114670\
    764;-1625806973055 -47 114670762;-111068634481323 -51 114670760;13510628480453 -50 1146707\
    58;1117097496611 -50 114670757;-9733955661319 -50 114670704;49518828653517 -51 114670703;8\
    89251394319 -51 114670701;-2290757975727 -51 114670700;-10010634442863 -51 114670698;23369\
    888374383 -50 114670696;41849858975079 -51 114670694;30178974571691 -51 114670693;28412847\
    53157 -48 114670691;-23408410698465 -51 114670672;-18778406053239 -51 114670671;-436721782\
    0219 -51 114670669;-17833061568745 -51 114670668;-22768182541647 -51 114670666;-1525772566\
    6353 -50 114670664;7549847667115 -49 114670662;84660036723841 -51 114670661;9459925046717 \
    -50 114670659;45600485273287 -51 114670658;24446882499051 -50 114670640;-50084350561029 -5\
    1 114670639;-7598423827137 -49 114670637;-6351681443917 -51 114670636;-5908141678227 -49 1\
    14670634;-86770323096663 -51 114670632;-20652663257849 -51 114670630;-47680085291715 -51 1\
    14670629;-13197872573387 -49 114670627;8610039340569 -51 114670626;-25366042789787 -51 114\
    670625;-67383141514947 -51 114670608;5627813470309 -48 114670607;22737648381097 -51 114670\
    605;-430823787681 -45 114670604;34790785151409 -51 114670602;-5369162355649 -49 114670600;\
    -17955364590313 -49 114670598;62465017040229 -51 114670597;-650153819593 -48 114670595;506\
    8134600941 -49 114670594;17616076749695 -49 114670593;2857884072893 -50 114670592;24119835\
    7752229 -51 114669904;142003512404777 -51 114669898;109429397378211 -51 114669840;24476156\
    962257 -51 114669839;287914810212929 -51 114669834;2869560580653 -50 114669832;18713670934\
    4561 -51 114669744;-36488783262799 -51 114669743;-1848970322629 -47 114669741;163939406483\
    57 -51 114669738;68649163334553 -50 114669736;601605827897 -45 114669733;10210725463361 -5\
    1 114669680;24716959673791 -50 114669679;65153179002485 -50 114669677;3941421876153 -47 11\
    4669676;29900262060969 -50 114669674;-78840418184925 -51 114669672;44064208249867 -50 1146\
    69669;7075294132901 -50 114669667;-3422558127083 -46 114669648;56584702372133 -50 11466964\
    7;-235687468767009 -51 114669645;-8244895738029 -47 114669644;515624055568459 -51 11466964\
    2;-36568493208371 -50 114669640;-24028075492467 -51 114669638;227762968785935 -51 11466963\
    7;26514860192517 -49 114669635;30160552319901 -51 114669634;-10368516995177 -50 114669610;\
    -149533839444339 -51 114669608;11206270569961 -48 114669605;146566918476361 -51 114669603;\
    -3979938391375 -47 114669602;3762649734009 -48 114669601;-75268325252437 -50 114668976;285\
    74186351547 -49 114668973;41147943238085 -50 114668944;5832214927307 -50 114668943;-372997\
    11608139 -51 114668941;2081913607623 -47 114668940;-38757554372339 -51 114668720;-29881626\
    255951 -50 114668719;4419253473735 -46 114668717;-7508682802751 -51 114668716;-35198695666\
    019 -51 114668714;-32237712383801 -50 114668709;-2945972272345 -50 114668656;-367795176708\
    63 -50 114668655;4748423795731 -51 114668653;-47591466707043 -51 114668652;-3738907926649\
    3 -50 114668650;7529307689359 -50 114668648;-159752537237461 -51 114668645;12066699649113 \
    -50 114668643;-29788711567193 -51 114668624;-18248174823831 -51 114668623;2163084627273 -4\
    7 114668621;-13547575608107 -50 114668620;14643490982893 -51 114668618;-5910944666241 -47 \
    114668616;-13829860092823 -50 114668614;-54851845790113 -51 114668613;-303486539849 -44 11\
    4668611;53489644816841 -51 114668610;65647503607249 -50 114668557;-19754655355009 -51 1146\
    68556;15103953537891 -48 114668549"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 5933).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows).drop 301).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 301 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 10111).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows).drop 383).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 383 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 5933).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 10111).take 512) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9101784284353 -50 114668547;85711247\
    409279 -50 114668546;47038315633899 -51 114668544;-4444350078671 -50 114667696;-4665300523\
    1631 -51 114667693;5824953323513 -50 114667690;19584497891237 -50 114667685;-1489862140648\
    7 -48 114667632;-6321785629941 -48 114667631;-123597189769225 -51 114667629;2261850099949\
    5 -50 114667628;-12008792966959 -51 114667626;-2366664709715 -51 114667624;-7170097988841 \
    -48 114667621;-8675167983849 -50 114667619;25413667161387 -51 114667594;-8247564189355 -5\
    1 114667592;-1367443934167 -49 114667590;-32907292530199 -51 114667589;-11263371756277 -5\
    0 114667587;-5779064620245 -50 114667586;-7878963569597 -49 114667024;79905480221317 -51 1\
    14666928;8596708614513 -50 114666927;-772330831509 -49 114666925;-5837515692333 -49 114666\
    896;2009783049429 -51 114666893;674866492417 -47 114666892;-17070975763583 -51 114666672;1\
    67968430604973 -51 114666669;-3530233858153 -49 114666668;-1605511687949 -49 114666666;-23\
    180255873025 -51 114666661;-26671839227345 -49 114666544;-26888543955523 -49 114666543;-26\
    242442798861 -51 114666541;-13699902336237 -49 114666540;8341930341619 -50 114666538;45181\
    9509809 -47 114666536;-14180674397199 -49 114666534;990241909409 -51 114666533;84336646155\
    067 -51 114666531;-3062705680423 -50 114666529;33646857323335 -51 114666512;-7977413381108\
    9 -51 114666509;-22454792139315 -51 114666508;17670524697953 -51 114666501;17396693822379 \
    -49 114666497;19758683807741 -51 114666496;13612906812573 -50 114294160;65073682217363 -5\
    2 114294157;-13251248180929 -51 114294156;14944507099587 -49 114293967;11892288515041 -50 \
    114293964;34477900656511 -51 114293960;-2389188555117 -52 114293959;17018323833977 -51 114\
    293958;-12029378616585 -51 114293932;12701270821407 -51 114293926;5119388141527 -49 114293\
    925;670763491307 -49 114293807;-57176965353599 -51 114293804;-48236921602267 -51 114293800\
    \x3b57879739636863 -51 114293799;10420858569335 -50 114293798;23919580365505 -51 114293797\
    \x3b-1775866856697 -51 114293795;1357594128541 -52 114293794;41507186109933 -51 114293793;\
    -786000177057 -46 114293772;331647573727 -47 114293766;-9373341636115 -50 114293765;451373\
    5587715 -50 114293761;31201205623621 -51 114293760;3701836697297 -50 114293136;27343701544\
    875 -52 114293133;-10861490538581 -50 114293132;8711588841151 -49 114292943;1739523352113\
    3 -50 114292940;-426493710735 -51 114292936;1509435267953 -45 114292935;87672983418025 -5\
    1 114292934;-21125634548859 -51 114292908;-58958585849937 -51 114292902;70751341687779 -5\
    2 114292901;5486394476857 -48 114292783;39594671604775 -51 114292780;22141822648667 -51 11\
    4292776;5948934875511 -50 114292775;11790451328097 -51 114292774;-22038692331437 -50 11429\
    2773;5047045629411 -50 114292771;6854464028251 -49 114292770;64648401382723 -52 114292769;\
    22196040821981 -52 114277808;16537003603561 -50 114277805;11289330222659 -50 114277776;101\
    199543104397 -52 114277775;51316916183669 -51 114277773;-2787285331103 -50 114277772;-2035\
    1004329247 -51 114277677;9669430642803 -48 114277676;13917594206655 -49 114277673;-1600955\
    4453269 -51 114277645;3152602294059 -51 114277644;-4171057506945 -48 114277641;37605483341\
    981 -51 114277640;-7047595770347 -51 114277584;-21780051556091 -50 114277583;-472291078438\
    35 -51 114277581;121877057267511 -51 114277580;66759800719363 -51 114277577;-1688966334373\
    3 -50 114277576;-8108824859767 -49 114277575;8518927703189 -51 114277574;-121336948048575 \
    -51 114277549;-104955920252957 -51 114277548;32872402638721 -51 114277545;-41180623778831 \
    -51 114277544;-12457113445235 -49 114277542;15238468157131 -52 114277541;-77884168836587 -\
    51 114277485;-32536834365671 -51 114277484;-19761876405705 -51 114277481;-91963219701837 -\
    51 114277480;3977989817237 -49 114277478;3580012006025 -51 114277477;41551888673905 -50 11\
    4277475;-33792028494769 -50 114277424;-10701597841621 -51 114277423;-40893320903553 -51 11\
    4277421;26234884445375 -51 114277420;-6422436762837 -50 114277417;-10389726741273 -51 1142\
    77416;16625108080265 -51 114277415;38712705520871 -51 114277414;36604740545023 -51 1142774\
    13;8124330419069 -51 114277411;100551438246459 -52 114277410;376341540179 -45 114277409;22\
    858434435005 -49 114277389;19646600874677 -49 114277388;13152789991031 -51 114277385;32168\
    73231585 -51 114277384;-16971934316023 -50 114277382;-9378414222791 -50 114277381;-2669795\
    3729069 -51 114277379;-1082528131015 -49 114277377;42265840146319 -52 114277376;-199560620\
    30867 -51 114276784;297379743525 -51 114276781;-22452075800277 -49 114276752;760213966918\
    5 -50 114276751;-21358277518293 -51 114276749;38107500520123 -51 114276748;18891894863051 \
    -48 114276653;32834571628739 -50 114276652;-2053235273779 -49 114276649;-157958000169877 -\
    51 114276621;11493669051561 -51 114276620;25915786533725 -51 114276617;-7043902659115 -51 \
    114276616;96587010421589 -51 114276560;2826509669469 -48 114276559;172068815779455 -51 114\
    276557;745792652183 -49 114276556;-5164531578283 -51 114276553;179002206085 -50 114276552;\
    4353738096835 -51 114276551;110815354755591 -51 114276550;-48852762360219 -51 114276525;-1\
    58688421815521 -51 114276524;83585860181559 -51 114276521;-67788714882689 -51 114276520;15\
    028203701201 -51 114276518;-80957823303183 -51 114276517;-59205019071141 -51 114276461;-49\
    911953603181 -51 114276460;17163468705423 -51 114276457;-57034753624043 -51 114276456;-168\
    11848412207 -51 114276454;19290220681293 -51 114276453;-3338315377709 -48 114276451;107040\
    19817783 -50 114276400;-13366378404241 -51 114276399;28253476848723 -49 114276397;-3525962\
    2954411 -50 114276396;100905489113869 -51 114276393;9100541269737 -50 114276392;-819986285\
    977 -49 114276391;93708698543429 -51 114276390;-35669286569717 -49 114276389;321022331790\
    3 -49 114276387;94003964744985 -51 114276386;-39559427355663 -51 114276385;734888502033 -4\
    9 114273808;-12162383091051 -51 114273712;-28867284692151 -50 114273711;7592197141583 -50 \
    114273709;25664404262867 -51 114273680;-6531223321565 -51 114273677;9684219316573 -51 1142\
    73676;-8543554504067 -48 114273520;16390433911357 -51 114273519;-1426648104277 -49 1142735\
    17;14037912344519 -49 114273516;-36939392937169 -51 114273513;-15846245893141 -50 11427351\
    1;-11236161577811 -50 114273488;16755670478877 -50 114273487;103969099904547 -51 114273485\
    \x3b5919975332125 -51 114273484;-2440486747051 -47 114273481;3653022609297 -51 114273480;3\
    8997162066713 -51 114273479;-5684820356503 -51 114273478;18639134683319 -50 114273456;1077\
    42590972247 -51 114273453;4156835445327 -50 114273452;-5680815414869 -48 114273447;-553779\
    1216519 -48 114273446;2056150770069 -50 114273445;12229388727427 -50 114273328;36700407414\
    85 -48 114273327;19027920643311 -50 114273325;-104977431642095 -51 114273324;-376219669674\
    9 -49 114273321;-23085677184893 -50 114273320;-55737411426765 -51 114273319;-1681382388227\
    9 -51 114273318;1693018125715 -46 114273317;2006369825801 -51 114273315;25411277996415 -5\
    1 114273313;19604918811653 -51 114273296;-723677791007 -51 114273293;-11336481193253 -51 1\
    14273292;-205918675005 -49 114273287;32236581319793 -51 114273286;46009357731793 -51 11427\
    3285;-72075786951261 -51 114273281;-2506647835895 -49 114273280;-1228068358281 -47 1142727\
    84;-6208118528437 -50 114272688;-27941027059311 -50 114272687;4143121590829 -49 114272685;\
    7667187738929 -51 114272656;47550638286051 -51 114272653;16560971333723 -51 114272652;2064\
    9307236773 -50 114272496;-403560212089 -49 114272495;-6149483228867 -50 114272493;61356918\
    04649 -51 114272492;-68892326906321 -50 114272489;-15484934250203 -51 114272487;-362635251\
    30405 -51 114272464;-10748891898383 -48 114272463;171024621009999 -51 114272461;-528515684\
    0329 -51 114272460;10002834503883 -50 114272457;-36266229394685 -50 114272456;-68907029469\
    791 -50 114272455;30394111331131 -51 114272454;-249493874325 -47 114272432;-3380204218036\
    1 -50 114272429;-20339814650063 -50 114272428;1347568444399 -47 114272423;-23542084334091 \
    -51 114272422;1777615632777 -50 114272421;48488912795821 -51 114272304;4624817722317 -48 1\
    14272303;55137971220863 -51 114272301;58356996140849 -51 114272300;98202385403887 -51 1142\
    72297;-60781541902921 -51 114272296;429183579365 -46 114272295;-25311109898243 -51 1142722\
    94;-17648308154105 -48 114272293;-32848100218789 -50 114272291;-45866045824879 -51 1142722\
    89;37271788982117 -51 67107983;-1357540890261 -50 67107978;1129022199255 -49 67107977;-736\
    21840994015 -51 67107973;-2699069462303 -49 67107972;1916439939535 -51 67107919;-142467741\
    85053 -50 67107913;15323076861015 -50 67107912;-4910320749665 -51 67107911;30027471678631 \
    -51 67107908;19202777855033 -51 67107907;-59862627424405 -51 67107906;-12142651830193 -51 \
    67107855;15314750859055 -51 67107853;-23247451179593 -51 67107851;-6990764223003 -51 67107\
    844;-12548494815847 -51 67107842;-2306575456889 -48 67107841;-5825282249351 -50 67107840;-\
    2998500729431 -49 67042799;27925129647815 -51 67042607;-13618343488677 -50 67042606;-13534\
    357578289 -50 67042605;-7660469627345 -50 67042602;23250848708183 -50 67042601;36598041629\
    39 -51 67042543;-160670713980757 -51 67042541;-8667690631575 -48 67042540;-26431392865657 \
    -51 67042539;4835468893683 -51 67042537;-48942490932607 -51 67042536;-36553658228197 -50 6\
    7042535;3461404949181 -50 67042447;13683260065605 -49 67042442;29510322984047 -51 67042441\
    \x3b12105811755649 -49 67042439;31870008551109 -51 67042437;8851601971797 -51 67042436;-41\
    30972511609 -49 67042383;-2383928640145 -46 67042377;7116476625531 -51 67042376;3963885030\
    019 -51 67042375;45927534369013 -51 67042372;-43083870467557 -51 67042371;-1800262996089 -\
    51 67042370;14689201086631 -50 67042319;-44499397887685 -51 67042317;4803458127251 -49 670\
    42315;4337304548173 -48 67042313;-16537562468595 -51 67042311;-42607017992929 -51 67042308\
    \x3b15038449677623 -51 67042306;567122964121 -49 67042305;-1038955610607 -49 67042304;-110\
    77704002427 -51 67040751;-70716592388227 -51 67040687;-15759802712069 -49 67040686;-417364\
    54167989 -51 67040685;-5268503404059 -50 67040623;-207481166180917 -51 67040621;-230305907\
    68829 -51 67040620;-4309150127355 -50 67040619;6038784905225 -50 67040399;1383236073913 -5\
    0 67040398;-89807245032627 -50 67040397;-10130971070545 -48 67040395;-93991669664167 -51 6\
    7040394;-140681012705485 -51 67040393;43606501772203 -51 67040389;68411021876179 -50 67040\
    388;-28581046539167 -50 67040335;1592599757609 -50 67040333;-69308625574619 -51 67040332;2\
    87411192047 -46 67040331;-92759802318371 -51 67040329;22649018144843 -49 67040328;69841916\
    9833 -47 67040327;202693305132951 -51 67040324;104254903095809 -51 67040323;4307970180767\
    1 -51 67040322;3400275891817 -51 67040271;180686064291 -43 67040269;-26802274150699 -51 67\
    040267;-16728228198827 -50 67040260;4104185639197 -47 67040258;-4468543904133 -51 67040256\
    \x3b16261127875765 -51 67039727;-890674175292026600069 -75 67039375;2845015950531147952606\
    8940625 -99 67039370;611927867021473189926574945 -93 67039369;653927570013327905295472892\
    7 -99 67039365;5938981220088446512272718953 -96 67039364;-306189239337948051063 -74 670393\
    11;65244929371366878448201499933 -99 67039305;-4121755517149407288027237545 -96 67039304;4\
    65611981079167572523 -73 67039303;3400187018844328801265600203 -98 67039300;-3647470689555\
    8825035640932385 -100 67039299;1898174500882533770823 -75 67039298;326212720855 -47 629140\
    31;7748340111485 -51 62913967;-14785560192399 -51 62913966;-5521113154083 -50 62913965;-20\
    133057619869 -50 62913903;-26505147463141 -50 62913901;-18089238130879 -50 62913899;364049\
    810783 -45 62913679;-6405604868137 -50 62913678;-86222861923165 -51 62913677;-324038777239\
    33 -50 62913675;-18918755547779 -51 62913674;-25729630701567 -51 62913673;-68630793471457 \
    -51 62913669;-6425973883857 -51 62913668;-26740457594173 -50 62913647;93165723827193 -51 6\
    2913645;-18421178071871 -50 62913643;8006121922297 -51 62913641;-4013216884923 -49 6291364\
    0;-2450386413129 -51 62913636;-9505447996835 -51 62913635;-3884909530079 -48 62913615;1448\
    808860071 -49 62913613;15496660880087 -51 62913611;5501127196865 -49 62913609;-18437718199\
    899 -51 62913608;-6067502509507 -51 62913607;-120556745557 -47 62913604;63613405958255 -5\
    1 62913603;-37324841179029 -50 62913602;3321274377029 -49 62913583;93906479929073 -51 6291\
    3581;5133858125469 -49 62913579;-14818449011865 -49 62913577;-4251659951745 -49 62913576;1\
    2750593691839 -49 62913575;-1697217334787 -51 62913574;82866484122653 -51 62913572;-632271\
    50142671 -51 62913571;6265005636827 -48 62913570;-22615156134347 -50 62913569;543868900985\
    29 -51 62913551;53034795019061 -51 62913549;-38861057149723 -51 62913547;-62425926576401 -\
    51 62913540;6173589883149 -51 62913539;-8827141280723 -48 62913538;-6035948119797 -51 6291\
    3537;-31678032103729 -51 62913536;-7076977019967 -50 62913007;11128839870135 -51 62912943;\
    1292969463433 -49 62912942;-13153514599957 -51 62912941;780563082199 -51 62912879;12527988\
    076579 -51 62912877;-3210723471097 -51 62912875;-21142231568653 -49 62912655;5077725020698\
    9 -51 62912654;-35051945482235 -50 62912653;-12867690981459 -49 62912651;-13130493736249 -\
    50 62912650;-18367992415591 -50 62912649;62228048162709 -51 62912645;76377366126687 -51 62\
    912644;91958603608247 -51 62912623;46012106299991 -51 62912621;-3640533742543 -51 62912619\
    \x3b8790345533177 -49 62912617;29640253028681 -51 62912616;3611670732379 -48 62912612;-129\
    02336621399 -50 62912611;-50806336202559 -51 62912591;9927384860219 -48 62912589;764399252\
    67781 -51 62912587;-131565267144355 -51 62912585;-83183969170783 -51 62912584;-79839695501\
    33 -51 62912583;135709668645769 -51 62912580;73481328103443 -51 62912579;-3425308250183 -5\
    0 62912578;21370317390815 -50 62912559;-27033265128617 -51 62912557;-78948995677541 -51 62\
    912555;16109470879463 -50 62912553;-37684602301039 -50 62912552;-3030088077235 -49 6291255\
    1;-1351344905663 -50 62912550;85773236296599 -51 62912548;6440389769361 -51 62912547;-2591\
    4075569677 -51 62912546;3155899820215 -48 62912545;3052628823255 -51 62848495;-12828420135\
    13 -48 62848431;89440412959427 -50 62848430;138393986898157 -51 62848429;-1560858903735 -4\
    7 62848367;-90828441874417 -51 62848365;7411256557525 -49 62848363;19903424200195 -51 6284\
    8303;-34741689833837 -49 62848302;78733879355315 -51 62848301;21145941782059 -49 62848299;\
    2970504773713 -51 62848298;5871014915903 -48 62848297;29413635043217 -50 62848271;-2040332\
    22905 -45 62848269;-138213179745973 -51 62848267;2797443247903 -50 62848265;3094331841002\
    9 -51 62848264;-20444606744433 -50 62848239;122502502464805 -51 62848237;10085066884459 -5\
    0 62848235;73654319920539 -50 62848233;3468061508943 -48 62848232;-42707214945145 -51 6284\
    8231;-26595389271217 -50 62848143;-67497935217927 -51 62848142;54114426335489 -51 62848141\
    \x3b-46367536630893 -50 62848139;-47471653472551 -50 62848138;-144021470804479 -51 6284813\
    7;15163856860395 -50 62848136;1584578086375 -50 62848135;-79588762315969 -51 62848133;2282\
    276045875 -47 62848132;-19842617512053 -51 62848111;13433029569931 -50 62848109;-690223895\
    2955 -49 62848107;-83650077370447 -50 62848105;-23366235162767 -50 62848104;2057877658579 \
    -51 62848103;8027852205639 -51 62848100;-27628808342743 -51 62848099"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 6445).take 495) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows).drop 301).take 495 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 301 495 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 10623).take 483) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows).drop 383).take 483 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 383 483 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 978
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 6445).take 495)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 10623).take 483) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3498333800443 -49 62848079;-102575633\
    352491 -50 62848077;73562908981073 -51 62848075;-1606590889897 -51 62848073;-285152865723\
    7 -47 62848072;33112828875907 -50 62848071;6392778685941 -50 62848068;-28944732479605 -51 \
    62848067;53783082070297 -51 62848066;-12877272911449 -50 62848047;-830040116357 -43 628480\
    45;12053997776157 -50 62848043;-60569899766481 -51 62848041;334763322851 -47 62848040;4547\
    1019388861 -51 62848039;16725985557633 -51 62848036;21980772287019 -51 62848035;2322339839\
    1553 -50 62848034;-782875712533 -51 62848033;14525270664825 -50 62848015;-103234058058413 \
    -50 62848013;35960304747335 -51 62848011;74805540395943 -51 62848009;70475223383083 -51 62\
    848008;22058910878251 -50 62848007;-53448135823081 -50 62848004;-93517942178065 -51 628480\
    03;-5094819844157 -49 62848002;-26412864855051 -51 62848001;-27557565004027 -51 62848000;7\
    9398364708531 -52 62847471;-172381087438833 -51 62847407;142298360773419 -52 62847406;-149\
    606400385429 -51 62847405;-20674623454479 -50 62847343;19173597451895 -49 62847341;9210784\
    6714685 -51 62847339;-37680438015715 -49 62847279;-28382109007157 -51 62847278;-4224288466\
    21877 -51 62847277;-55027507182791 -48 62847275;-40351699327493 -50 62847274;-537040840631\
    31 -51 62847273;504995200267 -47 62847247;-299632135183305 -51 62847245;-220565958372643 -\
    51 62847243;-83565789365417 -51 62847241;-4922326670529 -51 62847240;-20493811662221 -51 6\
    2847215;-256383851073553 -51 62847213;9196630702865 -48 62847211;-145354225619771 -51 6284\
    7209;-17394060114911 -49 62847208;172840666478919 -52 62847207;-16398495215161 -50 6284711\
    9;58576906806063 -51 62847118;-34535969358739 -49 62847117;-136714895743 -45 62847115;3498\
    3810437269 -50 62847114;61246120882663 -50 62847113;37616469244919 -51 62847112;-427382951\
    45883 -51 62847111;190627172736521 -52 62847109;14859648925099 -49 62847108;5452662165595 \
    -51 62847087;-41752515847 -43 62847085;792185451995 -47 62847083;78694458808471 -51 628470\
    81;-785594708225 -49 62847080;7673972463417 -51 62847079;19641233609741 -49 62847076;-1903\
    2292555489 -52 62847075;-12217430181619 -50 62847055;2883464370639 -50 62847053;-241810865\
    4201 -51 62847051;-23224056770863 -48 62847049;10800078485515 -51 62847048;-2994418860809 \
    -50 62847047;-45943260153 -42 62847044;130341486408085 -51 62847043;48096806686991 -52 628\
    47042;-67082092718505 -51 62847023;13904100776145 -48 62847021;49517134437665 -50 62847019\
    \x3b15901963207899 -51 62847017;15016011947105 -50 62847016;-39250831062679 -50 62847015;-\
    145639055498751 -51 62847012;-13303477552273 -50 62847011;-5018249588161 -51 62847010;8392\
    4820709061 -51 62847009;84042663565463 -52 62846447;-367520125969519 -51 62846383;-5598390\
    4372201 -51 62846382;-74180655440645 -50 62846381;-17287864772391 -48 62846319;55934104885\
    35 -48 62846317;37859798979831 -50 62846315;-124274628724363 -50 62846095;131781575530547 \
    -51 62846094;-36393796291861 -50 62846093;82254636270737 -50 62846091;-24217455299417 -51 \
    62846090;-290061791819 -46 62846089;453431627681539 -52 62846085;-4498417624909 -49 628460\
    84;-99808415127789 -51 62846063;291035677947 -50 62846061;14713939765907 -48 62846059;4629\
    645059035 -51 62846057;-37709007937487 -51 62846056;57618497735887 -50 62846052;2537001335\
    31329 -52 62846051;-108951382747525 -51 62846031;-204587262359655 -50 62846029;-1085253716\
    137 -50 62846027;-227871135610653 -51 62846025;50988192925759 -50 62846024;-1848713854965\
    7 -51 62846023;48450555231383 -51 62846020;-4821433311027 -50 62846019;311999542631651 -5\
    2 62846018;-37837475921039 -51 62845967;-116918176581899 -51 62845965;-29012182391351 -51 \
    62845963;-12040890163721 -48 62845956;-48025066444131 -51 62845955;3489492359351 -51 62845\
    954;26354483459123 -50 62845952;-5209361721175 -49 62845423;5121271470269872513973 -77 628\
    45359;145946305954401747463644944093 -101 62845358;331977167770933835619712548873 -100 628\
    45357;-627501744097990482881 -75 62845295;271845951079167066783803378957 -100 62845293;280\
    190941992090084497 -74 62845291;-31727778742880735080605 -77 62845071;26845853350045917941\
    8075533495 -99 62845070;131884551455330673432896465443 -99 62845069;5239882586718067315914\
    1911157 -101 62845067;81355607305164077532960693317 -100 62845066;128527600791364264366119\
    81711 -101 62845065;511074877800359932901838066639 -101 62845061;3988112238684270707297415\
    1093 -101 62845060;-15055363179725483208593 -76 62845039;-8822330106428436217617136761 -10\
    0 62845037;-522516910435405828138254659107 -101 62845035;-523036583658873992973330042227 -\
    100 62845033;-1037268779572402620987 -77 62845032;-330182640061300400990913978391 -100 628\
    45028;-691670872264528844175 -77 62845027;-1062066866704110418531 -74 62845007;11902663109\
    87862761771401455733 -101 62845005;884689670063813839071 -74 62845003;69837144498815260656\
    022527875 -98 62845001;377415129967593474334238887687 -101 62845000;197337115690601977051 \
    -75 62844999;169298195331290270347039610775 -100 62844996;-37308022079920885527522527055 -\
    99 62844995;1475120060555293541321 -75 62844994;-15524452229007 -51 62782959;222842192653\
    9 -49 62782767;-12536132259389 -50 62782766;14543700325779 -50 62782765;-22372881810601 -5\
    1 62782762;1526068960863 -49 62782761;-7797818195413 -48 62782735;9101744190447 -48 627827\
    33;14584757778345 -50 62782731;76392927205041 -51 62782729;-2430589645321 -51 62782728;961\
    1485420661 -50 62782671;51035657121179 -51 62782665;-11642917036113 -49 62782664;-50062564\
    2121 -49 62782662;-23451950755709 -49 62782607;-37365075497387 -50 62782602;-1193840851880\
    7 -50 62782601;-641395450953 -49 62782600;-30799149198285 -51 62782598;-228578448747 -48 6\
    2782597;-20332182142453 -50 62782596;-636812402525 -50 62782543;-28212111410809 -51 627825\
    41;-52025017759143 -51 62782539;23582714487629 -51 62782537;39966565915123 -51 62782536;-3\
    652040216995 -51 62782534;-71725024252351 -51 62782532;-5129810337267 -50 62782531;2438916\
    25283 -49 62782530;-6784936120559 -48 62782479;27880801126379 -51 62782477;2890503566725 -\
    49 62782475;-9215129949107 -49 62782473;-53393190846171 -51 62782472;835959622239 -48 6278\
    2470;24386188712703 -50 62782468;-38846098359221 -51 62782467;-17794698996793 -51 62782466\
    \x3b-25578900887685 -51 62782465;-25924135508899 -51 62782464;210448073281213 -52 62780911\
    \x3b59300307161687 -51 62780847;81815878294281 -50 62780846;-67770320107901 -51 62780845;1\
    2770506211705 -51 62780783;-7522683447335 -48 62780781;5286851943465 -47 62780779;51238947\
    36323 -48 62780719;2228383215393 -50 62780718;-15457032616623 -49 62780717;7266929838577 -\
    49 62780715;80044549923377 -51 62780714;-4524148333321 -49 62780713;-5810048926039 -49 627\
    80687;-135001709279309 -51 62780685;-2445450856289 -49 62780683;4787494033421 -51 62780681\
    \x3b16307730090505 -51 62780680;-9262060943503 -51 62780623;-24136955213165 -50 62780621;1\
    329699323221 -46 62780619;-99617424606241 -51 62780617;-9578291652529 -50 62780616;1759055\
    70649639 -52 62780614;64697961495919 -51 62780559;-46832722897421 -49 62780558;-2906488916\
    5997 -48 62780557;-34229764835 -45 62780555;56207928292617 -51 62780554;-254942661609683 -\
    51 62780553;10147675326837 -51 62780552;-35520634463155 -50 62780550;305183924367845 -52 6\
    2780549;-19593812604837 -51 62780548;-31578424223555 -51 62780527;23751021102171 -51 62780\
    525;-32898865717171 -50 62780523;348908247123 -51 62780521;-12158846668669 -49 62780520;-2\
    4138460350455 -50 62780518;-22935682421005 -49 62780516;73572330855297 -51 62780515;140117\
    6576823 -49 62780495;-14230732267139 -48 62780493;75960320681879 -51 62780491;-10634165519\
    3123 -51 62780489;-10502109350749 -49 62780488;-1226336813187 -51 62780486;-9037449783958\
    1 -51 62780484;-66940589975651 -51 62780483;31014269074189 -50 62780482;-33056703769585 -5\
    1 62780431;-3326249795773 -50 62780429;32708464549831 -50 62780427;-19860848365829 -50 627\
    80425;-69398084220367 -51 62780424;15903113578725 -50 62780422;-102224485745575 -51 627804\
    20;-15055926714899 -49 62780419;-21125078188727 -49 62780418;78688089342831 -51 62780416;-\
    81027045591117 -52 62779887;-55439003061757 -49 62779695;-131282352772101 -51 62779694;-45\
    384121654045 -49 62779693;113464012539917 -51 62779690;-87864348975981 -50 62779689;811875\
    5020749 -51 62779663;-286314853390465 -51 62779661;-8630291970231 -51 62779659;13307023184\
    1617 -51 62779657;-72783293360311 -52 62779656;-34975515323863 -50 62779599;-2960293463856\
    7 -49 62779593;30859450920345 -51 62779592;81334163880439 -52 62779590;-271917190530753 -5\
    1 62779535;-11982003466005 -48 62779530;-125452043906211 -50 62779529;-9033688919411 -48 6\
    2779528;119149375230739 -51 62779526;69049515566509 -51 62779525;-65930528813145 -51 62779\
    524;-21393414098679 -48 62779471;-195678684645059 -51 62779469;157544842876215 -51 6277946\
    7;-180891646591765 -51 62779465;-141358747803963 -50 62779464;-695100267875 -48 62779462;-\
    37844870211671 -51 62779460;-168745016117155 -51 62779459;22211187855461 -51 62779458;6012\
    69433983097233709 -76 62717423;2729452467256368391133 -77 62717231;-2597525181500521195750\
    9 -77 62717230;-239760559910249122281 -74 62717229;908971230333565782603 -76 62717226;-308\
    1370241842964433799 -76 62717225;-2503722521866194309165 -75 62717199;-8260032407400665580\
    357 -77 62717197;-466383758752195078493 -74 62717195;-22013172753711314867481 -77 62717193\
    \x3b3045072223048227892071 -77 62717192;1555560504195032744335 -76 62717071;-3918401933885\
    151208465 -77 62717066;6440514340072143580853 -77 62717065;2610261023517972887051 -76 6271\
    7064;124392697521519 -52 62717061;14631657113103 -49 62717060;-1069854238175430147807 -76 \
    62717007;7980937787441380197139 -77 62717005;645618787042034427569 -77 62717003;5336406155\
    105707011821 -77 62717001;1725840215591441231065 -77 62717000;-71682247320641 -51 62716996\
    \x3b-2002097987581 -49 62716995;55339854081565 -51 62716994;110818141264879196705 -72 6271\
    6943;3519588040323542653135 -77 62716941;3712759359148277115225 -77 62716939;5378822456054\
    964677737 -77 62716937;-2296405834545274957447 -77 62716936;37698697374093 -50 62716932;-2\
    672499315067 -48 62716931;6492623302267 -51 62716930;2607469997145 -48 62716929;6707946496\
    0645 -52 62716928;-913168355411701058979 -76 62715375;-35867714854053931522327 -76 6271531\
    1;8254358424963817768555 -77 62715310;6017579264635802353355 -75 62715309;1760664237559693\
    3960379 -77 62715247;-32819077478353554930837 -77 62715245;14637403699969675369501 -77 627\
    15243;-6621544763104476213683 -75 62715183;14425346492205436457 -71 62715182;1678348207250\
    909851241 -76 62715181;247820455129142409009 -76 62715179;-15397181750477417524191 -77 627\
    15178;2096730651900772567679 -77 62715177;-50461539506309699523 -76 62715151;2202578242450\
    9162322465 -76 62715149;10026037018221057325657 -77 62715147;-28731347082975955799065 -77 \
    62715145;-120105686751423680165 -75 62715144;-22665807089821080313657 -77 62715023;8987240\
    068173365609413 -75 62715022;-9666593783110373235947 -77 62715021;-5568592416076827897269 \
    -77 62715019;9399113983144002252469 -76 62715018;-329966926771478516075 -74 62715017;28150\
    32792068118031745 -74 62715016;308325570699989 -52 62715013;-16332726832409 -50 62715012;-\
    8288390368586471582953 -75 62714991;7331746443948242881657 -76 62714989;-19887268236919634\
    387137 -77 62714987;285549355896492663771 -75 62714985;3597791054155050871859 -75 62714984\
    \x3b-169892969773541 -51 62714980;30183948034783 -50 62714979;-1563851643639269950045 -77 \
    62714959;910896828514038490381 -76 62714957;-929133217899127094213 -74 62714955;-536371603\
    8820247949853 -77 62714953;3467025562614663278613 -75 62714952;96010745947337 -50 62714948\
    \x3b-17537558774323 -50 62714947;57462144202753 -51 62714946;2458094383802277416675 -75 62\
    714895;334020796027055538625 -76 62714893;-16427923804881672480463 -77 62714891;9362897756\
    93447750125 -77 62714889;4309156108715351506029 -76 62714888;2368992973651 -51 62714884;58\
    142998155045 -50 62714883;-79348363181833 -51 62714882;144323745674459 -52 62714880;519948\
    6008292309739225 -75 62714351;506369862037434119938421746777 -101 62714159;-26377394260996\
    50872701071207577 -103 62714158;772445015448889583208857585319 -102 62714157;4383369898442\
    06857898870935581 -100 62714154;4213458131882889828236438084863 -102 62714153;595412667104\
    695242945992494265 -103 62714127;6367943084001148093583243933653 -103 62714125;40606625716\
    26362059185152678581 -103 62714123;2248969761924722244861814416415 -103 62714121;411372847\
    298679102339096784665 -100 62714120;1263094694818351361518601342439 -102 62713999;24062603\
    22161851663284361184051 -103 62713994;-1706064581342776922203292935445 -102 62713993;72289\
    6957060873497360464619037 -100 62713992;30099029732564119152288514789 -100 62713989;384958\
    17262870932771334452927 -102 62713988;-3663610520987760084785031077161 -102 62713935;-1159\
    936907714665581513375109333 -103 62713933;480797599407506565546395863229 -103 62713931;-27\
    30827259426997493924859699511 -102 62713929;2060903643799866177580823736567 -103 62713928;\
    -2157663037189036185165200194967 -103 62713924;114317141868916693213209302003 -100 6271392\
    3;-291470628429810277499 -75 62713922;3157499604747 -49 62651887;6344248687769 -49 6265169\
    5;-194468015585 -47 62651694;21755617913065 -51 62651693;11639980840445 -51 62651690;-2671\
    8211324491 -50 62651689;5724787145339 -50 62651631;-21060042860883 -51 62651629;1881043118\
    4463 -51 62651627;-150628844786887 -51 62651625;-55202031852405 -51 62651623;3608412054275\
    9 -51 62651599;29466560922187 -49 62651593;-7959174814417 -51 62651591;-23856891363267 -5\
    1 62651590;-122008261851289 -51 62651535;-39905881352975 -50 62651530;-114902124713595 -5\
    1 62651529;22691215284933 -50 62651527;1579415081279 -50 62651526;-31559200413783 -51 6265\
    1525;37758730863173 -51 62651524;1213841083923 -51 62651503;75410688005067 -51 62651497;-1\
    2957052197477 -51 62651495;8472447921 -46 62651494;32862558467597 -51 62651492;-4227088810\
    0995 -51 62651491;-54680968734577 -51 62651471;-5558517954317 -47 62651465;-1405407113236\
    9 -50 62651463;20260622722233 -50 62651462;-15570326372677 -50 62651460;-4124507091871 -5\
    1 62651459;14776725889175 -51 62651458;29621203305065 -50 62651407;-23009300999873 -50 626\
    51405;30310586619499 -51 62651403;13708569240921 -50 62651401;33512656753225 -51 62651399;\
    5335046970753 -49 62651398;-125136672911325 -51 62651396;-39776106828141 -51 62651395;-606\
    26856976421 -51 62651394;2208233556747 -49 62651393;-49926795803687 -51 62651392;142456587\
    86943 -49 62649839;-11528868809409 -46 62649775;375623888773119 -52 62649774;6378703193718\
    5 -51 62649773;-61741792538219 -51 62649711;-88884863888737 -49 62649709;26830974356177 -5\
    0 62649707;-192674569874331 -51 62649647;-86973837895505 -51 62649646;-31256712830067 -50 \
    62649645;-112885182944315 -51 62649643;-25797349486483 -51 62649642;-2142204857453 -48 626\
    49641;9106054531071 -49 62649583;-246813520733797 -51 62649581;8684730685579 -48 62649579;\
    3609746517573 -51 62649577;-30291273455763 -52 62649575;77918586176291 -51 62649551;118517\
    17204439 -48 62649549;72677557536811 -51 62649547;-15588508603693 -51 62649545;-1189460930\
    7849 -49 62649543;67708841869611 -52 62649542;-96023765320569 -50 62649487;-4537362984043\
    5 -50 62649486;-54873788567603 -51 62649485;-29693924275765 -51 62649483;54515743247963 -5\
    1 62649482;-1478258136201 -46 62649481;-20198864482947 -50 62649479;-102689666233959 -51 6\
    2649478;181176191129549 -52 62649477;18489737330547 -51 62649476;47996083490173 -51 626494\
    55;11930374849337 -49 62649453;-80348089084795 -51 62649451;-130190521547395 -51 62649449;\
    7536054508043 -50 62649447;-12739952019153 -50 62649446;97292297412319 -51 62649444;138180\
    29186375 -51 62649443;-808013136577 -48 62649423;-2795170873401 -47 62649421;380814788848\
    9 -47 62649419;1853840445031 -48 62649417;6050763583883 -49 62649415;17536432368585 -50 62\
    649414;37670752659625 -51 62649412;30916217747643 -50 62649411;38647073902415 -52 62649410\
    \x3b4942126396477 -48 62649359;-125462266065947 -51 62649357;13609054306259 -51 62649355;-\
    26278260472109 -50 62649353;-20157069671709 -49 62649351;-7080621368951 -50 62649350;59468\
    48170735 -51 62649348;38907767175625 -51 62649347;25480825153845 -51 62649346;162881891841\
    353 -52 62649344"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 6940).take 503) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows).drop 284).take 503 := by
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
    (PrefixCheckMain.two 284 503 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 11106).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows).drop 354).take 512 := by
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
    (PrefixCheckMain.two 354 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1015
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 6940).take 503)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 11106).take 512) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "55364882148743 -51 62648815;-72553123\
    321417 -49 62648623;-102876669669417 -50 62648622;-10643009334559 -51 62648621;20386042260\
    3687 -51 62648618;101105493265545 -51 62648617;-71591790707295 -50 62648559;-5321778644006\
    3 -51 62648557;-18355848675873 -51 62648555;86514873091091 -50 62648553;22151698753027 -5\
    0 62648551;-62952185372727 -51 62648527;-44337190124275 -51 62648521;2991100074903 -50 626\
    48519;24884588326607 -49 62648518;-300211081923581 -51 62648463;328243005344033 -51 626484\
    58;8041850564729 -48 62648457;-348232806707173 -51 62648455;39922984900775 -51 62648454;-1\
    22301274184107 -51 62648453;-115553016172945 -51 62648452;-28641493826865 -51 62648431;126\
    224052467407 -50 62648425;-54668919301599 -50 62648423;1953019140279 -50 62648422;11058263\
    6246495 -51 62648420;134978194936131 -52 62648419;51934133842239 -51 62648399;-16286211433\
    7201 -51 62648393;-14773006463077 -49 62648391;-21874982493499 -50 62648390;-7329666746991\
    7 -50 62648388;-19417590764371 -51 62648387;85483664146653 -52 62648386;65496009089149 -5\
    2 62647791;-53177915486385 -50 62647599;8927949551865 -50 62647598;-190189811159 -51 62647\
    597;182624464708615 -52 62647594;-23332568769129 -51 62647593;-10119279684717 -51 62647535\
    \x3b-1756959257063 -46 62647533;-841538713611 -51 62647531;41120405675355 -51 62647529;193\
    837515958951 -52 62647527;-6941079956557 -48 62647503;65615762304789 -51 62647497;10822145\
    660777 -49 62647495;47120191603703 -51 62647494;38480253089653 -50 62647439;-1470364894061\
    7 -49 62647434;-29516504801999 -51 62647433;38707600581649 -51 62647431;1515635553429 -46 \
    62647430;29616271239733 -50 62647429;-16441938147509 -51 62647428;-6737582931163 -49 62647\
    407;39058131990743 -51 62647401;2226032815747 -51 62647399;-8126738011119 -51 62647398;-10\
    976280338107 -50 62647396;130148752208391 -52 62647395;36676117481667 -51 62647311;-359294\
    61703117 -51 62647309;-9686146629335 -49 62647307;88721994061039 -51 62647305;207626045986\
    55 -51 62647303;-32816208690773 -51 62647302;38178382432573 -51 62647300;-21403319683367 -\
    51 62647299;-3350567178219 -49 62647297;163933304720431 -52 62647296;-22024823068779342920\
    99 -76 62645743;-15212474262724415470071 -76 62645679;77896960851120575593 -77 62645678;-4\
    388958017195078848827 -76 62645677;-14290714529657963185915 -77 62645615;-3356299010122404\
    559995 -74 62645613;9575405905235083080099 -77 62645611;712280354731012256665 -74 62645551\
    \x3b-2061870543729617519005 -77 62645550;-10614533536112187928269 -77 62645549;-3127618775\
    6771911921 -75 62645547;48180724561709 -51 62645546;5727696329109 -50 62645545;-2810387613\
    511922509801 -76 62645487;-2666599355201199351269 -77 62645485;9348662177620715176655 -77 \
    62645483;-22721451985377 -50 62645481;7473820875789 -49 62645479;-3840607754876311768445 -\
    77 62645455;-2107217755573014465817 -76 62645453;-8723103381110701681789 -77 62645451;-104\
    69955766389 -51 62645449;-52106963683309 -51 62645447;-2651776704175 -50 62645446;-5091625\
    686411128825953 -76 62645391;-24727215660230394770367 -77 62645390;-1163989800971249235363\
    9 -77 62645389;-1454812606455972700679 -73 62645387;-3995577173792542754339 -75 62645386;4\
    832918416273440991675 -76 62645385;-3340733374919470054821 -77 62645383;669568778162229510\
    0601 -77 62645382;-5123437220494551246901 -76 62645381;1843548531344432218989 -77 62645380\
    \x3b-562912915332101304893 -77 62645359;-3832345488532158491873 -76 62645357;-130224979163\
    13614377141 -77 62645355;4844433406538263834935 -76 62645353;579198533261677399613 -76 626\
    45351;636731563238651884029 -75 62645350;-15420008331596669141493 -76 62645348;19401923362\
    782374432921 -77 62645347;986731927601947427319 -75 62645263;3180769387657115628463 -77 62\
    645261;-4198851534581809587685 -77 62645259;-4968311758493 -49 62645257;43761703382077 -5\
    0 62645255;-30427956348533 -50 62645254;9894510247963443487313 -77 62645252;10462565552651\
    19080437 -76 62645251;111922679139235 -52 62645248;-9249747756938915830585 -77 62644719;-1\
    06311744698650944902725 -77 62644527;-8427358537012584741875 -76 62644526;-247204545703314\
    75619225 -77 62644525;-21070531444490955314995 -77 62644522;6522039672764906596547 -77 626\
    44521;-40222602986686883686011 -77 62644463;-1159708722692991468443 -75 62644461;388607101\
    4170081516457 -77 62644459;-1260248468774759099343 -74 62644457;4794212180745269616679 -7\
    7 62644455;-10813941085996667502745 -77 62644431;1296009695297068409343 -77 62644425;-2819\
    71582332255632293 -76 62644423;23201612166087 -51 62644422;-21070797572165609453649 -76 62\
    644367;-24349504470823630783681 -76 62644362;981038635867419459925 -73 62644361;4429588402\
    526803634003 -76 62644359;-5182662977120107982261 -76 62644358;-6167943063191814606007 -7\
    7 62644357;10941715938632718167801 -76 62644356;-22745285132981855840715 -77 62644335;-824\
    9288405336709123005 -74 62644329;-1815177624076519868027 -73 62644327;97344785038274684755\
    55 -77 62644326;-25053256432072882328749 -76 62644324;2007261525413968039665 -77 62644323;\
    16836944909645 -51 62643695;-58284285959443 -51 62643343;-10887874059521 -51 62643338;3034\
    685993131 -50 62643337;10818928828657 -50 62643333;-7686131454325 -50 62643332;-5441792345\
    653 -49 62643279;35403796999117 -50 62643273;5890101472341 -51 62643271;1399531085345 -46 \
    62643268;96524702446501 -52 62643266;37540627368283 -51 62643215;5973944483731 -51 6264321\
    3;38141473655625 -51 62643211;1265208491617 -48 62643204;-67580952236863 -51 62643202;-242\
    7469825187 -51 62643201;59523404503007 -52 62643200;912022820165599999721 -74 62586351;-11\
    96900047942747532439 -77 62586159;14300831716974477359681 -77 62586158;-503638322757294757\
    4787 -77 62586157;7565717511463901736977 -76 62586154;2391030856777048091787 -77 62586153;\
    -4469212487709540715603 -77 62586095;-31362286617122926639 -69 62586093;150667905533215801\
    9979 -76 62586091;2640804209575242968033 -76 62586089;6580714069797292425099 -76 62586087;\
    -3126471349997651447297 -76 62585999;-3166347563073727869255 -76 62585994;-150736412251547\
    952699 -74 62585993;545203904708914140507 -76 62585991;119638971198277 -51 62585989;210824\
    39755047 -50 62585988;-54623673874359999705 -73 62585967;-2946032856140962271071 -76 62585\
    961;-305946948631201190427 -72 62585959;-42451547110789 -50 62585956;235623801753157 -52 6\
    2585955;-39652587940695389819 -74 62585935;-3070067949544459103623 -76 62585929;4144718829\
    606405043163 -77 62585927;-11981072446221 -51 62585924;5689568304125 -49 62585923;26476998\
    7906467 -52 62585922;-2025822065890652570537 -75 62585871;-1627261872040037441681 -77 6258\
    5869;541480505485003998991 -76 62585867;-691242158844506366065 -75 62585865;-1669983356527\
    598677987 -77 62585863;-8076576020239 -50 62585860;-90732697662865 -51 62585859;4106060999\
    543 -49 62585858;10940786151759 -51 62585857;226989433993669 -51 62585856;-851800505354508\
    078099 -75 62584303;-26243588033287744713311 -77 62584239;10539430070642199856223 -77 6258\
    4238;-2810702648690593723497 -77 62584237;-1193103935832014576809 -76 62584175;-8896340003\
    745354402141 -76 62584173;-2373224502171763637479 -77 62584171;-647334970570272535305 -73 \
    62584111;26181107920538539091439 -76 62584110;8336474380978278411281 -77 62584109;-1337050\
    275206524548117 -76 62584107;19309952032235614346035 -77 62584106;-6342820804276611206399 \
    -77 62584105;-3970658623197337735041 -76 62584047;-10866668532062884763189 -77 62584045;50\
    26078208291442777263 -77 62584043;-2844415843101538584819 -75 62584041;3013807145343966092\
    531 -76 62584039;-20351689359867805236369 -77 62583951;6184440212843728899 -76 62583950;-1\
    45728039064027420769 -70 62583949;859554673732246356273 -76 62583947;-14276305867592691257\
    165 -77 62583946;711829596937456636145 -73 62583945;-885059559885912429419 -77 62583943;98\
    78761520379 -49 62583941;-148378023574499 -51 62583940;379051933007404854125 -73 62583919;\
    6499200319278310626869 -75 62583917;9358840501486198749023 -77 62583915;138091054471190003\
    11833 -77 62583913;4898039109731157116229 -77 62583911;-58155373475229 -51 62583908;949522\
    83888081 -52 62583907;-10675877506307442178175 -77 62583887;-19617566726883625690279 -77 6\
    2583885;1613994105809553943525 -76 62583883;-657364075536886799233 -77 62583881;-345663474\
    9445341262317 -77 62583879;-55626092647323 -49 62583876;-26815094053433 -51 62583875;14907\
    9443605771 -51 62583874;-479756812710902630469 -75 62583823;3565044951425088936173 -77 625\
    83821;1755037994256391598895 -76 62583819;4637992604855279933957 -76 62583817;447409650291\
    469880735 -76 62583815;-24277123974311 -51 62583812;-48286656884885 -51 62583811;351364486\
    89841 -50 62583810;93222831822157 -52 62583808;209367169170142412273405874567 -101 6258308\
    6;261345568901781480019716153027 -99 62583082;602692501040556077081199499783 -101 62583081\
    \x3b1480978415058132486348430264073 -101 62582922;644134889047971234425392007259 -101 6258\
    2921;175058450966269454391016534933 -99 62582919;12584932920097927174127599485 -100 625829\
    17;76382122685830146489398017753 -100 62582916;5007608216915318448575 -77 62582895;4662993\
    60710402431118830810633 -100 62582889;17597816573000933824645088343 -96 62582887;153822876\
    10286785867972276133 -97 62582884;8684317149112270212987 -77 62582883;46452750331152710022\
    641258265 -101 62582857;-66750497363690989731667873857 -100 62582852;-63175672999024963207\
    536149755 -101 62582851;-59568524496519397809 -75 62582850;3532419206039360273783 -77 6258\
    2255;52476072131488190441 -77 62582063;4959342104005573245769 -75 62582062;-13948262293856\
    741127 -75 62582061;26094406596677816425919 -77 62582058;113055769324913272975 -77 6258205\
    7;-7472352192854140790305 -76 62581999;6904799333471781702093 -77 62581997;-90390446405806\
    86422931 -77 62581995;1668893426825083253121 -74 62581993;6143747030184916909081 -77 62581\
    991;48613237953199622823 -72 62581903;3139151543645368235191 -75 62581898;-530277690249847\
    9165429 -76 62581897;2436898904220116780669 -76 62581895;10300161643661 -48 62581893;-1207\
    3612709417 -49 62581892;-11463188645646791817883 -77 62581871;-1027629477625109482681 -77 \
    62581865;-1943267668143881427115 -76 62581863;91992736116523 -51 62581860;169997528844723 \
    -52 62581859;-2783431049304306850523 -75 62581775;-1224053389027872471381 -76 62581773;-50\
    65547718444588638903 -77 62581771;-5670245281316906531327 -77 62581769;-737909896688844572\
    2067 -77 62581767;-16771065495727 -51 62581764;-100148739566359 -51 62581763;-345193137639\
    03 -51 62581761;182000019796913 -51 62581760;-21660037380506673507627 -77 62580207;-532444\
    3484057404692761 -76 62580143;8342738372045904637937 -75 62580142;7760381213217026406553 -\
    75 62580141;32490656759389161231375 -77 62580079;39355441339597523454415 -76 62580077;4629\
    7023988360189483381 -77 62580075;7994073785211661924061 -77 62580015;111640485628163921939\
    321 -77 62580014;13326776996559619886721 -77 62580013;10459260961007181058099 -75 62580011\
    \x3b26451472149791055278671 -77 62580010;-730366783418190044521 -77 62580009;2995448345648\
    4531611995 -77 62579951;96831004007609584353233 -77 62579949;4106169869997124878497 -73 62\
    579947;3640092916097727625661 -77 62579945;32453673525809588712019 -77 62579943;-264740727\
    396446586623 -69 62579855;30184280318834555558253 -77 62579854;-7789535987949433252943 -7\
    7 62579853;53772396998376688483891 -77 62579851;35390325860739520488339 -77 62579850;67322\
    5240734630877641 -75 62579849;18528602061235503998679 -76 62579847;11934007860724755491 -7\
    3 62579845;1143481798244238661779 -77 62579844;13229465500924533318165 -77 62579823;957942\
    92302981834492899 -77 62579821;17210845334252455154293 -75 62579819;6388653392469565328226\
    5 -77 62579817;23439626153537784555007 -76 62579815;-14240440852829810482157 -76 62579812;\
    18313483491811053128295 -77 62579811;26258621074907194016341 -77 62579727;3647637424398845\
    9525993 -77 62579725;9279032625126643137591 -76 62579723;9012042387161927255749 -75 625797\
    21;15770277296837410775439 -77 62579719;1129708935721163492889 -76 62579716;11309523569915\
    658830043 -77 62579715;229961632814079 -52 62579712;-2170452509469493955139349842235 -103 \
    62578990;-2438206025640488111221441924391 -103 62578986;162109627701702068104571554807 -9\
    9 62578985;2440578528503817283908844713143 -102 62578826;-2118443293171078075887414667139 \
    -103 62578825;7177098894662183503733115313601 -103 62578823;-15117833946307122002598286000\
    39 -103 62578821;2549473362614378741580744488133 -103 62578820;-23521658471440764990124080\
    4127 -100 62578799;1137752978839606488484901918163 -102 62578793;8151074161345403953523775\
    33669 -103 62578791;-8322661419270280012939010363067 -103 62578788;-6769845263650151559155\
    58612985 -102 62578787;-5465253139198629028901 -77 62578159;-2588788350507965771973 -74 62\
    577967;15370262701363902383161 -77 62577966;7171408007717189279795 -77 62577965;8230886982\
    621089579273 -76 62577962;988139315752282312997 -76 62577961;151027978391612427213 -74 625\
    77903;1089716540253747854395 -75 62577901;1200681093384696112321 -76 62577899;349236773936\
    8372468437 -75 62577897;1173541227032195538745 -75 62577895;-10216005806074226972207 -77 6\
    2577807;3650441004991623246321 -76 62577802;2800054160848387514197 -75 62577801;-377746110\
    8190219501003 -77 62577799;-284766192995 -44 62577797;-21245533602071 -50 62577796;-511361\
    5692007424584513 -77 62577743;502888947396503410381 -76 62577737;1336927853037233941667 -7\
    5 62577735;-30824359705711 -51 62577732;-1793308113567 -51 62577730;-840559199004666189941\
    3 -77 62577679;-5061864246651504251247 -77 62577677;757367270930650754797 -77 62577675;166\
    4280885198944590549 -76 62577673;7643362256613114238817 -77 62577671;18743100252765 -50 62\
    577668;-6949631048359 -48 62577666;-36830856716507 -51 62577665;86033296152619 -52 6257766\
    4;-12605439373207 -51 60816879;-1110536058579 -49 60816815;879557098865 -49 60816814;-7646\
    73695763 -51 60816813;5061415699841 -50 60816527;54509610669299 -51 60816526;-552767734872\
    69 -51 60816525;3291228031145 -49 60816522;-9787362156721 -49 60816521;5002335725213 -49 6\
    0816517;-51603904799921 -51 60816516;-54400080814597 -51 60816463;-7963267586435 -50 60816\
    461;-11836066332863 -48 60816457;3873063239639 -50 60816456;-3953642237137 -50 60816455;-3\
    8572249031451 -51 60816452;66873337868063 -51 60816451;-24240703935785 -51 60816450;185243\
    88211117 -51 60816431;15623849403379 -49 60816429;-28848854782483 -50 60816425;-2484029695\
    171 -47 60816423;245908143233 -46 60816422;51957098385791 -50 60816420;-20938026797853 -5\
    0 60816418;-11706370005205 -51 60816417;6671153887011 -50 60816399;26657643836377 -50 6081\
    6397;-2467430897 -41 60816388;14240474100353 -51 60816386;-34515399129395 -51 60816385;-20\
    027467605027 -51 60816384;27368542835159 -51 60815855;13650162338745 -50 60815791;44856414\
    093245 -52 60815790;-2330038766109 -49 60815789;70701101618413 -51 60815503;4403194537411 \
    -48 60815502;3042065397565 -49 60815501;-13627777891641 -51 60815498;-13114531842149 -50 6\
    0815497;113009303796807 -52 60815493;-31420110393393 -51 60815492;19681626733561 -48 60815\
    439;74043367613107 -51 60815437;-75082811760131 -50 60815433;-10496831102465 -50 60815432;\
    42472944223493 -51 60815431;190063057596209 -51 60815428;-2396326571893 -50 60815427;13107\
    783306187 -50 60815426;20308768496041 -49 60815407;-2523894789703 -51 60815405;-6588317927\
    7601 -51 60815401;6382780518181 -50 60815399;342304532589 -49 60815398;19279441308827 -49 \
    60815396;99415241767995 -51 60815394;19831664106087 -52 60815393;23800697196663 -50 607513\
    43;-2506517988557 -51 60751279;8120988496981 -51 60751278;32841602139847 -51 60751277;1665\
    2239552293 -50 60751151;-46413356894743 -51 60751150;-51148103721477 -51 60751149;14400508\
    7893697 -52 60751146;5317355849627 -48 60751145;11362047871641 -50 60751087;1539391170473\
    7 -48 60751085;3957776472447 -48 60751081;12895377085159 -50 60751080;17267769405753 -48 6\
    0751079;19181646706041 -50 60750991;15530278840461 -51 60750990;78120375222217 -51 6075098\
    9;55596463862001 -51 60750986;4105091199157 -51 60750985;-13779532074303 -49 60750983;-546\
    081127345 -47 60750981;-12314747785869 -50 60750980;2794739681111 -51 60750927;-3809507671\
    7101 -50 60750925;5616884964269 -51 60750921;-52841519120401 -51 60750920;-19849773012849 \
    -51 60750919;9330615166649 -51 60750916;-7610549248983 -50 60750915;233010916906575 -52 60\
    750914;28100126232251 -51 60750895;31537701141649 -51 60750893;-15875089439453 -49 6075088\
    9;-26443612914057 -51 60750887;85756101877 -42 60750884;34025266988953 -51 60750882;710266\
    18931049 -51 60750881;34094349287215 -51 60750863;31518292034757 -51 60750861;-70397947937\
    189 -51 60750857;16316397864543 -51 60750855;-16336366247917 -51 60750852;-18684012350947 \
    -50 60750850;11641592414655 -50 60750849;61316723299181 -52 60750848;-12973558018569 -51 6\
    0750319;-34617953425005 -50 60750255;238947163436739 -52 60750254;230207152061599 -51 6075\
    0253;-75331353038831 -51 60750127;-85813677510481 -51 60750126;17100724799277 -50 60750125\
    \x3b-1067755161523 -48 60750122;54496032529947 -51 60750121;-55372094947815 -51 60750063;8\
    4036095777861 -49 60750061;-67046454674307 -50 60750057;316010355633353 -52 60750056;48111\
    145469963 -51 60750055"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 7443).take 503) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows).drop 275).take 503 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 275
    503 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 11618).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows).drop 354).take 511 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 354
    511 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1014
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 7443).take 503)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 11618).take 511) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "36928898024577 -50 60749967;815461829\
    6791 -51 60749966;159679620718327 -51 60749965;-923228721185 -45 60749962;142787305030813 \
    -51 60749961;-4278862828795 -49 60749959;8758186841905 -51 60749957;66950898463555 -50 607\
    49956;11763940699433 -51 60749903;50949550236605 -51 60749901;1757155562389 -50 60749897;4\
    577490521287 -51 60749896;-11114552619437 -50 60749895;1688368749183 -50 60749892;27438212\
    5579921 -52 60749891;-125602299318029 -52 60749890;-3961558678261 -48 60749871;46974236287\
    943 -51 60749869;70675142912667 -50 60749865;-31069005592993 -51 60749863;-591996499763 -4\
    7 60749860;-15546780688137 -51 60749858;129708924496503 -52 60749857;234939176715 -46 6074\
    9295;-21221274016769 -51 60749231;-12733024377889 -48 60749230;30909301826055 -52 60749229\
    \x3b-41010083532393 -51 60748943;-293814777167883 -51 60748942;-92501539305405 -49 6074894\
    1;-96479997068285 -50 60748938;-171178197637783 -51 60748937;32186420164477 -51 60748933;2\
    35023273472265 -52 60748932;-107921968885 -47 60748879;-215463605249489 -50 60748877;-1181\
    78060139979 -48 60748873;-38328777410883 -47 60748872;-609475263621 -44 60748871;241941632\
    379491 -51 60748868;553789570478503 -52 60748867;56546697610619 -51 60748866;-885768314487\
    1 -51 60748815;-34485034712335 -50 60748813;-90356690656865 -51 60748804;-7014991052713 -4\
    9 60748802;60211127536607 -52 60748800;-24259506048213 -51 60748271;-569435781155833494082\
    3 -77 60748207;-42621233691178737874133697887 -101 60748206;176421857946062637410193705662\
    9 -104 60748205;3910999390901825342373 -76 60747919;-3735813736655451651167710460005 -103 \
    60747918;-1504444746738784411131491283705 -102 60747917;-1076814581144085316650252255183 -\
    103 60747914;-1200315311307340902026942467775 -103 60747913;-43152535280414507552982103061\
    5 -103 60747909;441081760493119796326776347367 -101 60747908;-8940530881945362997477 -77 6\
    0747855;-1737011439500692959620771472037 -102 60747853;-4527867458254199945270669891359 -1\
    02 60747849;-2021172123996259974222553542413 -103 60747848;-12224097146203164017573 -76 60\
    747847;-704245155541625196945550851689 -102 60747844;3689874189947797403228555898771 -104 \
    60747843;945938333243786712445 -74 60747842;16510194207511 -50 60554735;-1840369959829 -5\
    0 60554671;36338540215867 -50 60554670;-28384461285275 -51 60554669;32010078095689 -50 605\
    54543;-92452664419619 -51 60554542;2357347774587 -46 60554541;2960337409101 -49 60554538;-\
    5482582382635 -51 60554537;58738307907487 -51 60554479;-14214722120935 -50 60554477;-58970\
    425817537 -51 60554473;11720879147921 -49 60554471;-2921334950569 -50 60554447;60956688966\
    201 -51 60554445;-2008841041955 -48 60554441;-72657238179293 -51 60554439;74788368567991 -\
    52 60554438;-87212770791579 -51 60554383;-13862302073101 -48 60554382;4274492648725 -51 60\
    554381;-53417040136071 -51 60554378;32412302011339 -50 60554377;1474713560479 -51 60554375\
    \x3b-78668190371579 -51 60554374;-52844559203743 -51 60554373;-66884361713499 -51 60554372\
    \x3b-27871959849457 -51 60554351;-1259227777387 -47 60554349;-30450808390007 -50 60554345;\
    -10073173824243 -51 60554343;-45842876009077 -51 60554342;52006536683 -46 60554340;1226482\
    11011027 -52 60554339;-55510210239079 -51 60554319;4198563348077 -49 60554317;-73649878639\
    097 -51 60554313;-15113934498839 -50 60554311;-25741250195835 -51 60554310;-3518891112507 \
    -50 60554308;-30879953153757 -50 60554307;41289724278199 -52 60554306;-53829919987869 -51 \
    60554287;-52590087985067 -51 60554285;-13565706923509 -49 60554281;-18301792729709 -49 605\
    54279;-3159983613353 -51 60554278;19422583509735 -51 60554276;-10742354229995 -51 60554275\
    \x3b-10400665916513 -49 60554274;8104256939227 -50 60554273;54581016682029 -51 60554255;-2\
    1214040943277 -50 60554253;-782244175859 -45 60554249;-41737756021781 -51 60554247;1008257\
    5712717 -50 60554246;1979528607467 -49 60554244;79317767933003 -51 60554243;-3722695460930\
    5 -50 60554242;-21413265866415 -51 60554241;-13867861108917 -51 60554240;-7810568277949 -5\
    0 60553711;-53366324911861 -51 60553647;3278545676791 -49 60553646;-9655244564015 -50 6055\
    3645;-249727465129533 -51 60553519;-24030024840335 -51 60553518;-16194712079639 -48 605535\
    17;223917421369425 -51 60553514;194256586594047 -51 60553513;21162593417451 -51 60553455;-\
    68796105276675 -50 60553453;-3177263193413 -51 60553449;18969549899247 -51 60553447;-83889\
    555403 -44 60553423;-11288640017025 -49 60553421;60588875757091 -49 60553417;-121092908143\
    15 -50 60553415;41175498302717 -52 60553414;-27062425379633 -49 60553359;8523929123143 -5\
    0 60553358;-2560057513297 -46 60553357;48156666418337 -50 60553354;-5819066126965 -49 6055\
    3353;-107983356492055 -50 60553351;6258739071443 -51 60553350;31677976384715 -51 60553349;\
    -95412308684225 -51 60553348;-3770315293519 -48 60553327;337133509779 -49 60553325;-135719\
    70914175 -48 60553321;-78794380651383 -51 60553319;6651466468557 -50 60553318;48246768985 \
    -48 60553316;-78974894669923 -51 60553315;779194366029 -50 60553295;-28657698518257 -49 60\
    553293;17601697731847 -50 60553289;-29643051790145 -51 60553287;-1739296251075 -51 6055328\
    6;-36175979452977 -50 60553284;14949520925729 -50 60553283;-5811335932885 -49 60553282;-19\
    383214360175 -49 60553263;-10977282601325 -51 60553261;50868690670333 -50 60553257;7293488\
    951909 -48 60553255;15442599011729 -51 60553254;-41420881603073 -50 60553252;-123416076508\
    325 -51 60553251;-57861547627861 -51 60553250;68605833329 -46 60553249;10331728676701 -49 \
    60552687;12239756085737 -49 60552623;8441162057379 -49 60552622;-16391731290011 -50 605526\
    21;45020820974659 -51 60552495;7732666924905 -47 60552494;44358569798805 -50 60552493;7408\
    1958023407 -51 60552490;-35108879135331 -51 60552489;-7923412643009 -50 60552431;553469481\
    3739 -49 60552429;-617985444945 -46 60552425;-15723163745877 -51 60552423;-10640590233857 \
    -51 60552399;17831260341663 -51 60552397;22680907137919 -51 60552393;5163616648337 -49 605\
    52391;18606429176159 -50 60552390;110226683503 -44 60552335;-77471341296975 -51 60552334;-\
    91809436111295 -51 60552333;50132758611021 -51 60552330;79334921353397 -51 60552329;-90696\
    98777997 -51 60552327;4409920609787 -48 60552326;73070950258253 -52 60552325;1159578784682\
    27 -51 60552324;19972384148289 -51 60552303;99823983082989 -51 60552301;-170234861339403 -\
    51 60552297;-48805069977699 -51 60552295;1691809052661 -47 60552294;41567517930303 -49 605\
    52292;95060858707667 -52 60552291;-60000842308613 -50 60552271;143001054528573 -51 6055226\
    9;165663599544479 -51 60552265;-56658308597549 -51 60552263;38401111547669 -51 60552262;99\
    125881313417 -51 60552260;7882095576437 -51 60552259;26783449902131 -52 60552258;281413272\
    0893 -47 60552207;-1275455479337 -46 60552205;-38653736041815 -51 60552201;-1123215962866\
    9 -51 60552199;21512281052319 -50 60552198;-14735596301 -42 60552196;4254815563249 -51 605\
    52195;105157905760913 -51 60552194;37671210230091 -51 60552192;16830833633101 -50 60551663\
    \x3b34801872775705 -50 60551599;2307549299807 -47 60551598;99027845985907 -50 60551597;-11\
    053146324105 -48 60551471;80913541870915 -51 60551470;4823853048261 -46 60551469;110807179\
    228057 -51 60551466;102989413498039 -51 60551465;-11490584203409 -50 60551407;-31661220914\
    997 -47 60551405;-292559201344099 -51 60551401;35754483280431 -51 60551399;-3690985133877\
    5 -49 60551375;-27839654440877 -50 60551373;321463115329659 -51 60551369;-79753470777409 -\
    51 60551367;5572395701455 -52 60551366;-118860375155781 -51 60551311;126716473754409 -51 6\
    0551310;292005360841011 -51 60551309;67332980198527 -50 60551306;-53319299649309 -51 60551\
    305;1349052935143 -45 60551303;253649598573527 -51 60551302;411988847557 -45 60551301;2529\
    514315137 -49 60551300;-8462661998221 -50 60551279;490473060936661 -51 60551277;6309138234\
    1567 -49 60551273;-5370497131233 -46 60551271;85566812550155 -51 60551270;123825568654779 \
    -51 60551268;340880732008825 -52 60551267;10262935783907 -50 60551247;335159361234837 -51 \
    60551245;-259951656542177 -51 60551241;-102434836212639 -51 60551239;-19177035337 -43 6055\
    1238;110383490536967 -51 60551236;-32407287264359 -51 60551235;2476906193151 -48 60551234;\
    14680970214277 -52 60550639;-17664194749397 -51 60550575;4517044678237 -48 60550574;-19728\
    536721941 -50 60550573;23391073542189 -50 60550287;-137079563835 -48 60550286;739277606581\
    33 -51 60550285;-1446717729789 -51 60550282;-1123692747229 -49 60550281;18615169941281 -5\
    2 60550277;-21457024965869 -51 60550276;36934045323709 -51 60550255;-41278975339479 -51 60\
    550253;-28248723521783 -51 60550249;-39730821245763 -51 60550247;71912492695823 -51 605502\
    44;198501892754663 -52 60550243;-5508897573417 -50 60550191;-64441037165055 -51 60550189;-\
    58426591457633 -51 60550185;-51388075555423 -51 60550183;-8065535543031 -50 60550182;-1081\
    9425600629 -49 60550180;-17478612926401 -51 60550179;177814614406417 -52 60550177;-2778590\
    4914583 -51 60550159;-39856442109895 -51 60550157;-32319661024903 -51 60550148;-4744783381\
    223 -48 60550147;-49103471908505 -51 60550145;133125621150831 -52 60550144;145366035911939\
    34902511 -77 60549615;-1264199347824562994335 -77 60549551;229530810210763 -52 60549550;23\
    47237196911 -49 60549549;-32219862677641680659665 -77 60549263;-886041650276919733849 -75 \
    60549262;-11284101086010534871181 -77 60549261;-8420113401651898432105 -76 60549258;-86160\
    2541689698407223 -76 60549257;1823357750369094023825 -76 60549253;4247176859018487205455 -\
    77 60549252;372792866768193244533 -75 60549231;-6309964159040760940805 -77 60549229;-51616\
    30156267945063417 -75 60549225;6712569508925484980459 -77 60549223;-2115583322047854923785\
    1 -77 60549220;8264480777420269769389 -75 60549219;-20385587059609345785123 -77 60549167;-\
    31307637580689 -51 60549165;-14511597777036574036331 -76 60549161;-3882440225017761148563 \
    -77 60549159;983143156571 -50 60549158;-7463842705689383101151 -77 60549156;-2192829100244\
    318569491 -75 60549155;40641661315111 -49 60549153;35258463416975 -50 60546543;-1273118292\
    0275 -50 60546479;11524625802237 -51 60546478;1179506459751 -50 60546477;-83691982804113 -\
    50 60546191;-29299892901895 -50 60546190;11843748776217 -49 60546189;-70115842070005 -51 6\
    0546186;-15010910508875 -51 60546185;316512715674291 -52 60546181;22713964310439 -50 60546\
    180;-37354779336661 -51 60546127;9602943782315 -51 60546125;-8302456540427 -51 60546121;-3\
    311609229551 -49 60546119;6839621672793 -50 60546116;9525118735801 -48 60546114;2154214733\
    6511 -51 60546095;3978579441261 -51 60546093;-74620555825371 -49 60546089;6124940868219 -5\
    1 60546087;-19700719214135 -49 60546086;103405709644743 -50 60546084;-76650380239421 -51 6\
    0546082;37090138486503 -51 60546081;-22176647704167 -51 60546063;6369280749759 -50 6054606\
    1;9398879747047 -49 60546052;10060168422279 -51 60546050;38450133017289 -51 60546049;97867\
    12822729 -50 60546048;1817088249056695879397 -74 60545519;-33316136533816932521 -72 605454\
    55;92168675378331 -52 60545454;-7424355435343 -49 60545453;4568836084472912389963 -77 6054\
    5167;1688464295945060415155 -76 60545166;10588855567814669379993 -77 60545165;902461015683\
    0943642127 -77 60545162;-8205540184792515492907 -77 60545161;418643617159196554065 -72 605\
    45157;3430155599977175782097 -76 60545156;2949161973230498898219 -75 60545103;-14579873117\
    207739068927 -77 60545101;4921022689035256249287 -74 60545097;3986973551802965272741 -77 6\
    0545095;24701587079822215656293 -77 60545092;3149956955628477806501 -74 60545090;121324958\
    5951438670883 -75 60545071;111562789233 -45 60545069;7076884574311010902025 -76 60545065;1\
    500036437385022973055 -75 60545063;-16961902878443 -51 60545062;21730617164435042080839 -7\
    6 60545060;-9572295857269013395581 -77 60545058;268022005096185 -52 60545057;4848098100635\
    7 -52 60489199;-23526104396453 -51 60489135;11799806493563 -50 60489134;8642871382357 -48 \
    60489133;4605185114105 -50 60489007;-87019167569309 -51 60489006;-56884391810755 -51 60489\
    005;35425386289861 -49 60489002;-37701143303325 -51 60489001;-35475489927127 -50 60488943;\
    69952758056019 -50 60488941;-57049265929977 -51 60488937;35106545431905 -51 60488935;-1644\
    1627298221 -51 60488847;24729289120153 -50 60488846;10013341566837 -50 60488845;2477075068\
    6993 -50 60488842;-2219873489963 -51 60488841;12059954976729 -49 60488839;201400170946243 \
    -52 60488837;51359979268711 -51 60488836;-20541614264493 -51 60488815;25651250100753 -50 6\
    0488813;22516958834597 -51 60488809;13370346401429 -50 60488807;-41449455095181 -51 604888\
    04;24910239893725 -51 60488803;-5543072360075 -48 60488783;-88493849811153 -51 60488781;-1\
    7171703325661 -50 60488777;-32810936123645 -50 60488775;13929119167195 -50 60488772;165028\
    56731721 -50 60488771;41613737960673 -50 60488770;-28594248354901 -50 60488751;53666852862\
    55 -49 60488749;4901633579149 -50 60488745;-5502461929379 -50 60488743;571528121853 -48 60\
    488740;5055773455693 -49 60488739;53586804618939 -51 60488738;29942032529255 -51 60488737;\
    -957542406099 -50 60488719;-77906767660157 -51 60488717;-103237973966195 -51 60488713;-877\
    7495591585 -50 60488711;-39487114466185 -51 60488708;23252802200251 -51 60488707;-38802658\
    028635 -51 60488706;2210266680709 -50 60488705;51699010744731 -52 60488704;12426285023713\
    3 -52 60488175;-30128179649939 -48 60488111;358999719911331 -52 60488110;37809306442893 -5\
    0 60488109;-263702082635 -47 60487983;75682293017599 -51 60487982;-6576484742793 -51 60487\
    981;40945167580227 -51 60487978;-16960734993781 -50 60487977;-115428854776885 -51 60487919\
    \x3b-14794606119929 -51 60487917;-23831705152925 -48 60487913;8521847739299 -49 60487911;5\
    36759176169 -43 60487823;52250012249425 -51 60487822;-9948597228227 -49 60487821;-13337500\
    1024213 -50 60487818;-172459689680365 -51 60487817;-107042926796393 -50 60487815;312656982\
    59933 -52 60487813;-129935713351979 -51 60487812;86549854243335 -51 60487791;6296839500611\
    1 -50 60487789;630185075171 -44 60487785;7829447291949 -50 60487783;-46022738619129 -50 60\
    487780;17834584959593 -49 60487779;90917261932921 -50 60487759;37075041937541 -51 60487757\
    \x3b-35146056830013 -51 60487753;-50251181316779 -51 60487751;38589120105197 -51 60487748;\
    33204959504777 -50 60487747;3794237574131 -50 60487746;-15155150142097 -51 60487727;-11895\
    762272487 -48 60487725;66870892485901 -51 60487721;21750565650453 -51 60487719;25178635427\
    413 -50 60487716;-2289242594629 -48 60487715;15959584347431 -51 60487714;-30642135501697 -\
    52 60487713;3284461885381 -50 60487151;7665114832101 -51 60487087;1103123895319 -49 604870\
    86;74555889476289 -50 60487085;29996351938929 -50 60486959;-115881567613441 -51 60486958;-\
    17648103915025 -47 60486957;11092833462727 -48 60486954;-9267014044539 -51 60486953;-29199\
    90350875 -49 60486895;-414744258787927 -50 60486893;-107672407937057 -50 60486889;71425367\
    574029 -51 60486887;164553814764135 -51 60486799;5339395252059 -47 60486798;7036894747009 \
    -48 60486797;-6330903225545 -51 60486794;-73099401952007 -49 60486793;-1140823874100969 -5\
    1 60486791;34676908511151 -51 60486789;11726858400117 -50 60486788;-1422063305755 -50 6048\
    6767;-416314548276395 -51 60486765;-662990055422957 -51 60486761;-510976097348247 -50 6048\
    6759;8181680125957 -48 60486756;-12108370472115 -49 60486755;22081639377959 -49 60486735;4\
    65515552918549 -51 60486733;-102298373691273 -51 60486729;-171460695286481 -51 60486727;21\
    9812090084225 -51 60486724;417628514385433 -51 60486723;-1020231321193 -46 60486722;101262\
    07156291 -50 60486671;-25259811315589 -51 60486669"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 7946).take 502) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows).drop 266).take 502 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 266 502
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 12129).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows).drop 353).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 353 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1014
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 7946).take 502)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 12129).take 512) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "39886121849215 -51 60486665;283683979\
    16365 -50 60486663;-9568902940069 -49 60486660;11971205800747 -49 60486659;17716699711831 \
    -49 60486658;50968639844059 -51 60486656;32883111815675 -49 60485103;-106621219781185 -50 \
    60485039;320161444330073 -52 60485038;100910530321017 -51 60485037;-88604723299205 -51 604\
    84911;27130009708359 -50 60484910;-146825716926513 -51 60484909;119518216119625 -51 604849\
    06;-12688880904877 -49 60484905;-60265385468431 -50 60484847;213226473283637 -51 60484845;\
    105148907274097 -51 60484841;82197539627179 -52 60484839;-99296952969377 -50 60484751;1763\
    7812315817 -51 60484750;26829610983275 -51 60484749;14841549949637 -49 60484746;1197076782\
    70333 -51 60484745;4154371492351 -49 60484743;-13601925758703 -51 60484741;50507016462293 \
    -51 60484740;-54724721058523 -51 60484719;-8856529390917 -50 60484717;-26715902554675 -51 \
    60484713;-1952237531649 -49 60484711;11263285044433 -50 60484708;112569781271169 -52 60484\
    707;-6899205744251 -51 60484655;43519012013139 -50 60484653;34269724172249 -50 60484649;61\
    43540313099 -48 60484647;-34846172548375 -51 60484644;-20985176374687 -51 60484643;2621820\
    4808491 -50 60484641;-160977930937133 -51 60484623;25970158592439 -51 60484621;15415119135\
    533 -49 60484617;25267454802151 -51 60484615;1136748441973 -47 60484612;36520726688875 -5\
    0 60484611;-8842897678823 -51 60484609;108874051696217 -52 60484608;425526367323503105422\
    5 -77 60484079;-8237977647261268190885 -76 60484015;-8753227147807 -50 60484014;3600922170\
    5445 -51 60484013;-23514569253982408029193 -77 60483887;-7518217423208377204137 -77 604838\
    86;-15199945925832157040099 -76 60483885;-8326724426780654803661 -77 60483882;-19961909358\
    52200078587 -76 60483881;-8399820080372265844985 -77 60483823;-244832072956823748441 -72 6\
    0483821;5127340904352814375317 -77 60483817;15077235461250917834669 -77 60483815;-34697332\
    275384589860541 -77 60483727;-31029408184663980215475 -76 60483726;-1877595076228553479916\
    7 -77 60483725;-65865060531215159590539 -77 60483722;-30122072035594530320795 -77 60483721\
    \x3b-9180935348257062115729 -75 60483719;-583576795494129796089 -72 60483717;6359459117909\
    881930319 -77 60483716;-2717626870215977292425 -77 60483695;26906873692391775397307 -77 60\
    483693;-9100664817148161367469 -76 60483689;-4178222746172087617595 -77 60483687;-59835325\
    72072079182109 -76 60483684;14184478464651042807 -77 60483683;-4301518030490591378561 -75 \
    60483631;92281907443421 -51 60483629;-14981689021537450511037 -76 60483625;147066876887562\
    064523 -71 60483623;-6329383121755373890543 -76 60483620;-958946402353604203665 -75 604836\
    19;16864605067313 -50 60483617;3160508941549 -47 60483055;-49619435445485 -50 60482991;-10\
    9415316466909 -51 60482990;-80924872671601 -51 60482989;-39150518302753 -51 60482703;-3192\
    7487774491 -47 60482702;-291469908620399 -51 60482701;-54918568210031 -50 60482698;-886541\
    64984383 -51 60482697;-228418204977 -47 60482693;157409273971 -46 60482692;-4435394412536\
    1 -50 60482671;-805159507137253 -51 60482669;-745222255894623 -51 60482665;-7691516411615\
    9 -49 60482663;-260059328858319 -51 60482660;16102958534477 -51 60482659;17164395541969 -5\
    0 60482575;-117719116105717 -51 60482573;84017549326277 -51 60482564;9246376566489 -50 604\
    82563;24261310772051 -51 60482560;75227621125757 -51 60481007;-10057899498295 -49 60480943\
    \x3b121620873108923 -52 60480942;12533083841923 -51 60480941;-68087389034627 -51 60480815;\
    9747007678917 -51 60480814;-30382602298517 -51 60480813;237937426997621 -52 60480810;-5476\
    0289315523 -51 60480809;8929683292501 -51 60480751;102193514850335 -51 60480749;-253731915\
    1399 -48 60480745;9552010567245 -49 60480743;21701493507957 -51 60480655;-7062555313283 -4\
    8 60480654;1507232841963 -45 60480653;-45093203785477 -51 60480650;-23492011392047 -51 604\
    80649;46608673105287 -50 60480647;53792541265295 -51 60480645;-18697552078605 -50 60480644\
    \x3b1435879477759 -46 60480591;808448098741 -48 60480589;970413250937 -45 60480585;-583502\
    95351195 -51 60480583;-12965602626843 -51 60480580;-25789098491285 -52 60480578;2075878334\
    0049 -50 60480559;13319480665019 -51 60480557;-83904714599629 -50 60480553;21982543327951 \
    -51 60480551;127037374383651 -51 60480548;-88684288277949 -51 60480546;98198397348103 -52 \
    60480545;-28476556602535 -50 60480527;2446170713137 -50 60480525;-22330933189021 -51 60480\
    521;14838649033013 -50 60480519;-69572813424865 -51 60480516;-2375550052645 -50 60480514;3\
    237673845087 -47 60480513;1342844138305 -47 60480512;75192383010945 -52 60423663;-85446914\
    1477 -50 60423471;1773405703893 -48 60423470;2953135091097 -49 60423469;6332207213655 -48 \
    60423466;-10987740042793 -49 60423465;5210118524713 -49 60423375;-28080659531537 -50 60423\
    369;70309609268841 -52 60423366;2287555761861 -48 60423311;-80201543666321 -51 60423306;41\
    369661917783 -51 60423305;-18207741487553 -51 60423302;21339886792503 -51 60423301;-211825\
    94596473 -51 60423300;7077767687447 -50 60423247;-16982763090127 -50 60423241;162023089147\
    31 -50 60423238;-97373282199773 -51 60423236;-2170339431073 -50 60423235;40455558972769 -5\
    1 60423234;17980834367155 -51 60423183;-3042118231885 -47 60423181;-136645268583557 -51 60\
    423177;-3689873734409 -51 60423174;-9125514352717 -49 60423172;42211197684891 -51 60423170\
    \x3b24659052880927 -51 60423169;55398252367021 -51 60423168;-7681713191545 -52 60421615;-1\
    6919925685213 -49 60421551;-38260864399297 -52 60421550;-60914249835437 -51 60421549;26970\
    921411131 -51 60421423;107426337080979 -51 60421422;5364081159233 -49 60421421;-6721274820\
    493 -52 60421418;4258168082157 -49 60421417;-16422578349679 -51 60421327;55438343837475 -5\
    1 60421325;-19975792799983 -51 60421321;40302640769631 -52 60421318;12066724542605 -50 604\
    21263;86038129505769 -51 60421262;-9312271348873 -50 60421261;15392944830307 -50 60421258;\
    30948483521251 -50 60421257;16547240964299 -50 60421254;-5972947794839 -52 60421253;-25849\
    420910603 -51 60421252;56372126530903 -51 60421199;238743250900021 -51 60421197;-276245840\
    9955 -51 60421193;-2002712460287 -50 60421190;166872890114513 -51 60421188;9237345308627 -\
    50 60421187;96715236090779 -52 60421186;24106636241595 -51 60421135;10549281933815 -50 604\
    21133;43839519017103 -51 60421129;-3247464351371 -51 60421126;67764665739973 -51 60421124;\
    -12651398644187 -51 60421122;3921129103969 -51 60421120;-3107755056557 -50 60420591;-54944\
    499649667 -51 60420399;16654098447069 -49 60420398;45904253538609 -50 60420397;-1954604222\
    3641 -51 60420394;304332528479513 -52 60420393;166779209449 -48 60420303;-13840167738295 -\
    51 60420297;22218511381151 -51 60420294;25009689830401 -50 60420239;155593753358189 -51 60\
    420234;151299398764475 -51 60420233;-27814777231127 -51 60420230;2807635807561 -47 6042022\
    9;8158711575113 -47 60420228;19635664598607 -51 60420175;445622171208001 -51 60420169;-150\
    40264990735 -49 60420166;356035309919771 -51 60420164;42762774384895 -50 60420163;65860303\
    322905 -51 60420162;21678092158869 -50 60415471;-34838954460403 -51 60415279;-170786785300\
    5 -47 60415278;-13263038942863 -50 60415277;71916629115681 -52 60415274;-12095420317623 -5\
    0 60415273;-37080462644027 -51 60415183;1279868345929 -51 60415177;13671579905527 -50 6041\
    5174;46121459280081 -50 60415119;18383462070029 -49 60415114;36871329967197 -51 60415113;4\
    7267509523623 -51 60415110;38799315015807 -51 60415109;-8075377153171 -51 60415108;2979355\
    5666859 -50 60415055;-12199264942233 -51 60415049;4576465365283 -50 60415046;8103472420578\
    5 -51 60415044;4691524545127 -51 60415042;50337625683459 -51 60414991;5431838780969 -51 60\
    414989;-32569142800399 -50 60414985;-2873009633755 -51 60414982;-30998261234909 -51 604149\
    80;-47409482007457 -51 60414978;-23446398215327 -50 60414977;250017151652797 -52 60414976;\
    -4944951377139 -51 60413423;-304629316195113 -51 60413359;89042980636041 -51 60413358;8676\
    278180177 -47 60413357;-46424939269535 -51 60413231;-58168606552393 -51 60413230;633874223\
    625 -50 60413229;317684109305 -51 60413226;18355720609961 -51 60413225;-103799856834779 -5\
    1 60413135;10600702792721 -48 60413133;909590944007 -50 60413129;-174006470503 -44 6041312\
    6;-48948577817983 -51 60413071;-24370504580223 -51 60413070;-15291998618175 -50 60413069;1\
    070195160939 -46 60413066;44067707262273 -51 60413065;46809977996273 -51 60413062;10898944\
    437193 -51 60413061;-22452785807809 -50 60413060;-119386790030123 -51 60413007;13667762480\
    8083 -51 60413005;-17511286693581 -51 60413001;14196705640083 -50 60412998;47915250486429 \
    -50 60412996;-5280725368487 -51 60412994;-34911820684259 -49 60412943;36970642405947 -50 6\
    0412941;-3770858966131 -48 60412937;-2731690922585 -49 60412934;85024852453033 -51 6041293\
    2;-66333691773355 -51 60412930;-5674981993383 -50 60412928;1711289025043 -51 60358127;1276\
    6620353925 -51 60357935;-16748205690653 -51 60357934;2357848154337 -50 60357930;1459315544\
    7687 -51 60357929;686293043005 -49 60357711;-51916589988363 -51 60357705;-4453506779547 -5\
    1 60357699;-5580815303657 -51 60357698;19334815379073 -51 60357647;-33182958833271 -51 603\
    57645;23118799784287 -51 60357641;-10386053346003 -50 60357636;-787331822313 -45 60357634;\
    11032117331173 -51 60357633;8896131649401 -50 60357632;-40049086257 -45 60349935;-37830032\
    045927 -51 60349743;-17991089418625 -51 60349742;440209222433 -51 60349738;-1282294867195 \
    -49 60349737;-232727433625 -46 60349519;-2677927585375 -47 60349513;1127098754261 -50 6034\
    9506;47875862298233 -50 60349455;13174133347379 -51 60349453;263067471325 -51 60349449;159\
    14772626047 -50 60349444;-1670161356169 -50 60349442;12435176911623 -51 60349441;444385420\
    475 -50 60349440;-12230151931499 -51 50331119;-1784770596543 -48 50331055;5783115669 -46 5\
    0331053;12255184025761 -51 50330991;-30055806400637 -51 50330989;4422811490969 -50 5033098\
    8;12961932060801 -51 50330987;9443443993453 -50 50330799;-52445060716161 -51 50330797;4289\
    4694028405 -50 50330795;-42200259613953 -51 50330794;3776805339105 -50 50330789;-551237287\
    767 -46 50330767;62111277235109 -51 50330765;-104484362869693 -51 50330763;22892494277503 \
    -51 50330762;-5879043876343 -50 50330761;272987502953 -49 50330757;2763455664891 -48 50330\
    756;-82963343601907 -51 50330703;54488226854891 -51 50330701;7172348369957 -49 50330700;-8\
    306243629983 -50 50330699;8167175161095 -50 50330698;13670458817519 -51 50330697;-14077108\
    09527 -48 50330696;-9771478050075 -51 50330695;9961795080311 -49 50330693;957373497595 -5\
    0 50330692;17016740810151 -49 50330691;-10260178355073 -49 50330690;16668726454151 -51 503\
    30671;3959796723533 -50 50330669;-13256575606349 -49 50330667;-6652293190317 -50 50330666;\
    -49341061345 -49 50330665;-28803140115841 -51 50330663;5120582493365 -50 50330662;19012953\
    541617 -50 50330661;41479003098917 -51 50330660;56951135843029 -51 50330658;-370574309862\
    5 -49 50330657;-13162759090425 -50 50330639;341035713259 -50 50330637;-1265784566365 -49 5\
    0330635;-354924950909 -45 50330629;-10458613905295 -51 50330628;-37050316333451 -51 503306\
    26;-36571730920271 -51 50330625;143147626301 -44 50330624;5417351953523 -51 50330095;-2373\
    7377134093 -50 50330031;75160566597335 -52 50330029;440249232533 -48 50329967;18935867115\
    9 -44 50329965;114890725909429 -52 50329964;5027887156239 -49 50329963;35139554820159 -50 \
    50329775;511942182289 -47 50329773;79803713925523 -51 50329771;-2293687739173 -48 50329770\
    \x3b38506507695643 -52 50329765;-32618140398285 -51 50329743;-29107590778637 -51 50329741;\
    -32591074687507 -51 50329739;-62720014798979 -50 50329738;15156167953331 -50 50329737;6658\
    5587903 -49 50329733;196504836228569 -52 50329732;7688785647669 -49 50329679;-798580702665\
    9 -49 50329677;67907673668223 -51 50329676;-56979539984761 -51 50329675;-18011942300899 -4\
    9 50329674;-5208581475313 -49 50329673;39268214058119 -51 50329672;-18291943126565 -50 503\
    29671;86324582970585 -51 50329669;25067404568153 -50 50329668;355970297568581 -52 50329667\
    \x3b8500800787093 -51 50329666;-944728502415 -51 50329647;8972972042657 -49 50329645;91974\
    275714083 -51 50329643;-106435885941 -50 50329642;-55184676426403 -51 50329641;14426655982\
    841 -50 50329639;-35640769928859 -51 50329638;3691011464309 -50 50329637;-10606196671415 -\
    49 50329636;66472397830879 -51 50329634;88506088642479 -51 50329633;-15251229237321 -51 50\
    265583;-48353256527221 -51 50265519;83454648760901 -51 50265517;15943675323199 -51 5026545\
    5;44408885928609 -49 50265453;60302063556807 -52 50265452;5973099249251 -48 50265451;-5283\
    767106743 -48 50265423;-30001532719477 -50 50265421;-22167721194381 -51 50265419;453459470\
    03637 -50 50265418;-5385932416229 -47 50265391;482245388617 -44 50265389;108272108705567 -\
    51 50265387;-21026635412529 -51 50265386;66028273583485 -52 50265385;16328280924447 -48 50\
    265327;1707278588399 -45 50265325;106876016478619 -51 50265324;-106477939624479 -51 502653\
    23;-26841228401087 -51 50265322;2598987955249 -51 50265321;89344868136231 -51 50265320;873\
    3115749917 -50 50265319;9981356574671 -50 50265263;-151508050741 -48 50265261;244576225593\
    21 -51 50265259;-4146604641355 -51 50265258;-52838849829109 -51 50265257;-98230126943011 -\
    50 50265255;105402515352649 -51 50265253;16656083422459 -49 50265231;19617660711527 -51 50\
    265229;-14185294854945 -50 50265227;92565597360879 -51 50265226;-21199337806767 -50 502652\
    25;16360530617765 -51 50265223;33105835356139 -51 50265221;91967355472653 -52 50265220;-43\
    444304212775 -51 50265167;8953575712665 -50 50265165;-84333384296647 -51 50265164;-3843940\
    8448611 -50 50265163;108338051913049 -51 50265162;81478710691591 -51 50265161;553650146347\
    97 -51 50265160;-23090657237185 -51 50265159;-19582205671551 -50 50265157;-58024650583567 \
    -51 50265156;141359044812419 -52 50265155;-1979119310135 -49 50265154;28878910797461 -50 5\
    0265135;17144614971427 -51 50265133;-21205021721415 -51 50265131;3254034619727 -49 5026513\
    0;1178563143313 -47 50265129;-12737468628477 -50 50265127;-32247530415887 -50 50265125;-19\
    700332723141 -50 50265124;-11340172697691 -50 50265122;15303873626251 -50 50265121;-458962\
    3880075 -51 50265103;15045242542217 -50 50265101;79395386555475 -51 50265099;8362361956252\
    3 -51 50265098;15632482234647 -49 50265097;-22487093168123 -51 50265095;-3223294471925 -4\
    8 50265093;-3599600517401 -48 50265092;-25465728501955 -50 50265090;-785693399793 -50 5026\
    5089;28819535084903 -51 50265088;-18480238855159 -51 50264559;-2586037755241 -49 50264495;\
    222850318725709 -52 50264493;-8925050393475 -51 50264431;344990081267265 -51 50264429;9778\
    4666953507 -51 50264428;55235661051987 -50 50264427;-75202198960739 -51 50264399;-23379534\
    2858481 -51 50264397;-315457914513793 -51 50264395;613443401423697 -52 50264394;-305490129\
    24513 -51 50264367;-65163439044661 -50 50264365;21713924664367 -50 50264363;945727503215 -\
    49 50264362;-29501961956251 -51 50264361;-55925314410071 -51 50264303;-108460135267235 -5\
    1 50264301;19699789170381 -49 50264300;20869129446477 -51 50264299;-47125536313431 -51 502\
    64298;-111872375717211 -51 50264297;-6496786332019 -52 50264296;30253095879511 -51 5026429\
    5"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 8448).take 494) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows).drop 256).take 494 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 256 494 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 12641).take 507) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows).drop 353).take 507 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 353 507 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 1001
    ((EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.drop 8448).take 494)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.drop 12641).take 507) = rows
      := by
  rw [leftWindow, rightWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025
end
end
